//! GDB Remote Serial Protocol runtime orchestration (`ir-gdb-adapter`).
//!
//! Live code revision mutation ([`Session::apply_revision`],
//! [`Session::revert_to_base`], [`Session::apply_revision_transition`]) exists
//! exclusively on [`Session<T, Gdb>`], never on [`Linux`](super::session::Linux)
//! or [`Mgba`](super::session::Mgba) sessions.

use std::{
    collections::BTreeMap,
    fmt,
    net::SocketAddr,
    path::{Path, PathBuf},
    process::Command,
    sync::Arc,
    time::{Duration, Instant},
};

use arch_common::{Isa, MachineTarget, StaticVa};
use ir_image::{AdmissionPolicy, ImageBytes, ImageRevision, ImageSource, PatchEdit, PatchSet, PlacementRequest, RevisionId, admit, elf, n64, pe};
use ir_protocol::{
    AddrSpan, Coord, ImageContract, ImageDigest, ObservableMachine, Placement, ProbeMode,
    ProbeSpec, Recording, ReturnGoal, RunUntil, StopReason, StopReport, Trigger, TruncationReason,
};

#[cfg(unix)]
use super::process::AdapterProcess;
#[cfg(unix)]
use super::session::build_session;
use super::{
    linux::parse_elf64_load_spans,
    process::{GDB_ADAPTER, GDB_ADAPTER_ENV, locate_named},
    session::{
        Gdb, LiveDiffReport, MAX_EVENTS, MutationOutcome, Session, admit_program_copy,
        admit_revision_copy, hex_bytes,
    },
};
use crate::{
    error::{Result, SdkError},
    program::{Program, Revision},
    target::{Elf64, Gba, N64, Pe64, Target},
};

/// Minimum accepted per-operation GDB timeout in milliseconds.
pub const MIN_GDB_TIMEOUT_MS: u64 = 100;
/// Default per-operation GDB timeout in milliseconds.
pub const DEFAULT_GDB_TIMEOUT_MS: u64 = 10_000;
/// Maximum accepted per-operation GDB timeout in milliseconds.
pub const MAX_GDB_TIMEOUT_MS: u64 = 60_000;
/// Outer IRPB deadline cushion so adapter Ctrl-C recovery completes cleanly.
pub const GDB_INTERRUPT_CUSHION_MS: u64 = 3_000;
/// Maximum single patch edit length forwarded via `ir-gdb-adapter` argv overlays.
pub const MAX_ARGV_PATCH_BYTES: usize = 16 * 1024;
const MAX_GDB_IMAGE_BYTES: usize = 512 << 20;

/// Behavior requested of `ir-gdb-adapter` when closing a GDB RSP connection.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum GdbClosePolicy {
    /// Remove breakpoints/watches and detach from the remote target.
    #[default]
    Detach,
    /// Request termination of the remote target on close.
    Kill,
}

impl GdbClosePolicy {
    /// Wire/CLI string representation expected by `ir-gdb-adapter`.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Detach => "detach",
            Self::Kill => "kill",
        }
    }
}

/// File-backed executable (or loadable) span passed to `ir-gdb-adapter`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GdbExecSpan {
    /// Byte offset inside the backing image file.
    pub file_offset: u64,
    /// Static virtual address of the span start.
    pub static_va: u64,
    /// Length of the span in bytes.
    pub len: u64,
}

/// Validated byte overlay passed to `ir-gdb-adapter` when attaching to an
/// already-patched remote image.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GdbPatchOverlay {
    /// Static virtual address of the edit in the revision's address space.
    pub static_va: u64,
    /// Corresponding file offset inside the unmodified base image.
    pub file_offset: u64,
    /// Expected original base bytes.
    pub original: Vec<u8>,
    /// Expected patched bytes.
    pub replacement: Vec<u8>,
}

/// Return `true` only when `endpoint` parses as a loopback `IP:PORT` with a nonzero port.
pub fn is_loopback_endpoint(endpoint: &str) -> bool {
    endpoint
        .parse::<SocketAddr>()
        .is_ok_and(|addr| addr.ip().is_loopback() && addr.port() != 0)
}

/// Validate a GDB timeout value against `[MIN_GDB_TIMEOUT_MS, MAX_GDB_TIMEOUT_MS]`.
pub fn bounded_gdb_timeout(value: Option<u64>) -> Result<u64> {
    let ms = value.unwrap_or(DEFAULT_GDB_TIMEOUT_MS);
    if !(MIN_GDB_TIMEOUT_MS..=MAX_GDB_TIMEOUT_MS).contains(&ms) {
        return Err(SdkError::invalid_argument(format!(
            "timeout_ms must be in {MIN_GDB_TIMEOUT_MS}..={MAX_GDB_TIMEOUT_MS}"
        )));
    }
    Ok(ms)
}

/// Validated image attestation descriptor forwarded to `ir-gdb-adapter`.
#[derive(Clone)]
pub struct GdbTargetSpec {
    /// Host path to the backing executable or ROM image file.
    pub image_path: PathBuf,
    /// Concrete `arch_common` target identity.
    pub target: MachineTarget,
    /// `--isa` flag value expected by `ir-gdb-adapter`.
    pub isa_flag: &'static str,
    /// `--abi` flag value expected by `ir-gdb-adapter`.
    pub abi_flag: &'static str,
    /// `--format` flag value expected by `ir-gdb-adapter`.
    pub format_flag: &'static str,
    /// Static load base passed to `--static-base`.
    pub static_base: u64,
    /// SHA-1 digest of the unmodified base image.
    pub sha1: ImageDigest,
    /// Domain-separated effective digest (equals `sha1` unless patched).
    pub effective_sha1: ImageDigest,
    /// Revision identity expected on the remote target.
    pub revision_id: RevisionId,
    /// Static base of the bound patch revision when shifted relative to `static_base`.
    pub patch_static_base: Option<u64>,
    /// Overlay edits applied on top of base attestation expectations.
    pub patch_overlays: Vec<GdbPatchOverlay>,
    /// File-backed executable spans attested at connect/stop.
    pub exec_spans: Vec<GdbExecSpan>,
    /// File-backed loadable spans used when resolving patch offsets.
    pub load_file_spans: Vec<GdbExecSpan>,
    /// Mapped virtual address spans defining module membership.
    pub map_spans: Vec<AddrSpan>,
    /// Optional wider probeable spans (for example GBA ROM including GPIO window).
    pub probe_spans: Vec<AddrSpan>,
    /// PE DIR64 relocation slots overlapping sampled head/tail windows.
    pub reloc_dir64_specs: Vec<(u64, u64, u8)>,
    /// Parsed x86-64 ELF executable when applicable.
    pub elf: Option<Arc<elf::Executable>>,
    /// PE export name-to-VA map when applicable.
    pub pe_exports: BTreeMap<String, u64>,
    /// Sorted `(context, start_addr, size, name)` entries for stop symbolization.
    pub symbol_names: Vec<(u32, u64, u64, String)>,
    /// Raw backing file bytes (or normalized `.z64` bytes for N64).
    pub raw_bytes: Vec<u8>,
}

impl fmt::Debug for GdbTargetSpec {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("GdbTargetSpec")
            .field("image_path", &self.image_path)
            .field("target", &self.target)
            .field("format_flag", &self.format_flag)
            .field("static_base", &self.static_base)
            .field("sha1", &self.sha1)
            .field("effective_sha1", &self.effective_sha1)
            .field("revision_id", &self.revision_id)
            .field("exec_spans", &self.exec_spans.len())
            .field("map_spans", &self.map_spans.len())
            .finish()
    }
}

impl GdbTargetSpec {
    /// Build a [`GdbTargetSpec`] from an admitted [`Program<Elf64>`].
    pub fn from_elf(program: &Program<Elf64>, image_path: PathBuf) -> Result<Self> {
        let elf_img = match program.image().bytes() {
            ImageBytes::Elf(e) => e.as_ref(),
            ImageBytes::Pe(_) | ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
                return Err(SdkError::target("expected Elf64 program"));
            }
        };
        let bytes = program.source_bytes().to_vec();
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let load = parse_elf64_load_spans(&bytes)?;
        if load.exec_spans.is_empty() {
            return Err(SdkError::invalid_argument(format!(
                "{}: ELF has no executable file-backed segments for attestation",
                image_path.display()
            )));
        }
        // Probe header first so PIE ELFs use link-time base 0 matching raw ELF VAs and qOffsets:Text.
        let parsed = if elf_img.pie {
            elf::Executable::load(&bytes, Some(0)).map_err(SdkError::analysis)?
        } else {
            elf::Executable::load(&bytes, None).map_err(SdkError::analysis)?
        };
        let static_base = parsed.base;
        let mut symbol_names: Vec<(u32, u64, u64, String)> = parsed
            .functions
            .iter()
            .map(|(addr, (name, size))| (0u32, addr.pc, *size, name.clone()))
            .collect();
        symbol_names.sort_by_key(|(ctx, addr, _, _)| (*ctx, *addr));
        symbol_names.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
        Ok(Self {
            image_path,
            target: MachineTarget::X86_SYSV,
            isa_flag: "x86_64",
            abi_flag: "sysv",
            format_flag: "elf",
            static_base,
            sha1,
            effective_sha1: sha1,
            revision_id: RevisionId::BASE,
            patch_static_base: None,
            patch_overlays: Vec::new(),
            exec_spans: load.exec_spans,
            load_file_spans: load.file_spans,
            map_spans: load.mapping_spans,
            probe_spans: Vec::new(),
            reloc_dir64_specs: Vec::new(),
            elf: Some(Arc::new(parsed)),
            pe_exports: BTreeMap::new(),
            symbol_names,
            raw_bytes: bytes,
        })
    }

    /// Build a [`GdbTargetSpec`] from an admitted [`Program<Pe64>`].
    ///
    /// Always derives the transport descriptor from raw file bytes at the PE
    /// preferred image base (matching `ir-gdb-adapter` relocation-slide math)
    /// while leaving `program`'s analysis load base untouched.
    pub fn from_pe(program: &Program<Pe64>, image_path: PathBuf) -> Result<Self> {
        if !matches!(program.image().bytes(), ImageBytes::Pe(_)) {
            return Err(SdkError::target("expected Pe64 program"));
        }
        let bytes = program.source_bytes().to_vec();
        let parsed = pe::Executable::load(&bytes, None).map_err(SdkError::analysis)?;
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let mut exec_spans = Vec::new();
        let mut reloc_dir64_specs = Vec::new();
        for m in parsed.mappings() {
            if m.len > 0 {
                exec_spans.push(GdbExecSpan {
                    file_offset: m.file_offset,
                    static_va: m.guest.pc,
                    len: m.len,
                });
                let head = m.len.min(4096);
                reloc_dir64_specs.extend(parsed.dir64_relocs_in(m.guest.pc, head));
                if m.len > 4096 {
                    let tail = (m.len - 4096).min(4096);
                    let tail_va = m.guest.pc + (m.len - tail);
                    reloc_dir64_specs.extend(parsed.dir64_relocs_in(tail_va, tail));
                }
            }
        }
        reloc_dir64_specs.sort_unstable();
        reloc_dir64_specs.dedup();
        let map_spans: Vec<AddrSpan> = parsed
            .section_spans()
            .into_iter()
            .map(|(va, len)| {
                AddrSpan::new(va, len).map_err(|e| SdkError::invalid_argument(e.to_string()))
            })
            .collect::<Result<Vec<_>>>()?;
        if exec_spans.is_empty() {
            return Err(SdkError::invalid_argument(format!(
                "{}: PE has no executable file-backed sections for attestation",
                image_path.display()
            )));
        }
        let mut pe_exports = BTreeMap::new();
        let mut symbol_names = Vec::new();
        for exp in &parsed.exports {
            if let Some(name) = &exp.name
                && let pe::ExportTarget::Address(addr) = exp.target
            {
                pe_exports.insert(name.clone(), addr);
                let is_exec = exec_spans
                    .iter()
                    .any(|s| addr >= s.static_va && addr < s.static_va.saturating_add(s.len));
                if is_exec {
                    symbol_names.push((0, addr, 0, name.clone()));
                }
            }
        }
        symbol_names.sort_by_key(|(ctx, addr, _, _)| (*ctx, *addr));
        symbol_names.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
        Ok(Self {
            image_path,
            target: MachineTarget::X86_WIN64,
            isa_flag: "x86_64",
            abi_flag: "win64",
            format_flag: "pe",
            static_base: parsed.base(),
            sha1,
            effective_sha1: sha1,
            revision_id: RevisionId::BASE,
            patch_static_base: None,
            patch_overlays: Vec::new(),
            load_file_spans: exec_spans.clone(),
            exec_spans,
            map_spans,
            probe_spans: Vec::new(),
            reloc_dir64_specs,
            elf: None,
            pe_exports,
            symbol_names,
            raw_bytes: bytes,
        })
    }

    /// Build a [`GdbTargetSpec`] from an admitted [`Program<Gba>`].
    pub fn from_gba(program: &Program<Gba>, image_path: PathBuf) -> Result<Self> {
        let bytes = program.source_bytes().to_vec();
        if bytes.is_empty() {
            return Err(SdkError::invalid_argument("ROM file is empty"));
        }
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let len = (bytes.len() as u64).min(0x0200_0000);
        let map_span = AddrSpan::new(gba_image::ROM, len)
            .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
        let header_cap = gba_image::HEADER_END - gba_image::ROM;
        let foldable_off = gba_image::FOLDABLE_START - gba_image::ROM;
        let mut exec_spans = vec![GdbExecSpan {
            file_offset: 0,
            static_va: gba_image::ROM,
            len: len.min(header_cap),
        }];
        if len > foldable_off {
            exec_spans.push(GdbExecSpan {
                file_offset: foldable_off,
                static_va: gba_image::FOLDABLE_START,
                len: len - foldable_off,
            });
        }
        Ok(Self {
            image_path,
            target: MachineTarget::GBA,
            isa_flag: "gba",
            abi_flag: "aapcs",
            format_flag: "gba",
            static_base: gba_image::ROM,
            sha1,
            effective_sha1: sha1,
            revision_id: RevisionId::BASE,
            patch_static_base: None,
            patch_overlays: Vec::new(),
            load_file_spans: exec_spans.clone(),
            exec_spans,
            map_spans: vec![map_span],
            probe_spans: vec![map_span],
            reloc_dir64_specs: Vec::new(),
            elf: None,
            pe_exports: BTreeMap::new(),
            symbol_names: Vec::new(),
            raw_bytes: bytes,
        })
    }

    /// Build a [`GdbTargetSpec`] from an admitted big-endian `.z64` [`Program<N64>`].
    pub fn from_n64(program: &Program<N64>, image_path: PathBuf) -> Result<Self> {
        let image = match program.image().bytes() {
            ImageBytes::N64(n) => n,
            ImageBytes::Elf(_) | ImageBytes::Pe(_) | ImageBytes::Gba { .. } => {
                return Err(SdkError::target("expected N64 program"));
            }
        };
        if image.order != n64::ByteOrder::Z64 {
            return Err(SdkError::invalid_argument(format!(
                "{}: GDB N64 attestation requires big-endian .z64 byte order (got {})",
                image_path.display(),
                image.order
            )));
        }
        let entry = image.entry.pc;
        let boot_len = (image
            .normalized
            .len()
            .min(n64::BOOT_START + 0x10_0000)
            - n64::BOOT_START) as u64;
        let span = AddrSpan::new(entry, boot_len)
            .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
        let exec_span = GdbExecSpan {
            file_offset: n64::BOOT_START as u64,
            static_va: entry,
            len: boot_len,
        };
        Ok(Self {
            image_path,
            target: MachineTarget::MIPS_O32,
            isa_flag: "mips",
            abi_flag: "o32",
            format_flag: "n64",
            static_base: entry,
            sha1: ImageDigest(image.sha1),
            effective_sha1: ImageDigest(image.sha1),
            revision_id: RevisionId::BASE,
            patch_static_base: None,
            patch_overlays: Vec::new(),
            load_file_spans: vec![exec_span.clone()],
            exec_spans: vec![exec_span],
            map_spans: vec![span],
            probe_spans: Vec::new(),
            reloc_dir64_specs: Vec::new(),
            elf: None,
            pe_exports: BTreeMap::new(),
            symbol_names: Vec::new(),
            raw_bytes: image.normalized.clone(),
        })
    }

    /// Look up the nearest symbol name and offset containing `at`.
    pub fn symbolize_coord(&self, at: Coord) -> Option<(String, u64)> {
        for (ctx, addr, size, name) in &self.symbol_names {
            if *ctx != at.context {
                continue;
            }
            if *size == 0 {
                if at.addr == *addr {
                    return Some((name.clone(), 0));
                }
            } else if at.addr >= *addr && at.addr < addr.saturating_add(*size) {
                return Some((name.clone(), at.addr - *addr));
            }
        }
        None
    }

    /// Resolve the file offset of a contiguous patch edit `[addr, addr + len)`.
    pub fn resolve_patch_file_offset(
        &self,
        addr: u64,
        len: u64,
        pe_parsed: Option<&pe::Executable>,
    ) -> Result<u64> {
        let end = addr.checked_add(len).ok_or_else(|| {
            SdkError::invalid_argument(format!("patch address {addr:#x} ({len}B) overflows"))
        })?;
        match self.format_flag {
            "gba" => {
                let off = addr.checked_sub(gba_image::ROM).ok_or_else(|| {
                    SdkError::invalid_argument(format!(
                        "GBA patch address {addr:#x} below ROM base"
                    ))
                })?;
                let off_end = off.checked_add(len).ok_or_else(|| {
                    SdkError::invalid_argument("GBA patch file offset overflow")
                })?;
                if off_end > self.raw_bytes.len() as u64 {
                    return Err(SdkError::invalid_argument(format!(
                        "GBA patch at {addr:#x} ({len}B) past end of ROM"
                    )));
                }
                Ok(off)
            }
            "n64" => {
                let off = addr
                    .checked_sub(self.static_base)
                    .and_then(|delta| delta.checked_add(n64::BOOT_START as u64))
                    .ok_or_else(|| {
                        SdkError::invalid_argument(format!(
                            "N64 patch address {addr:#x} outside boot payload"
                        ))
                    })?;
                let off_end = off.checked_add(len).ok_or_else(|| {
                    SdkError::invalid_argument("N64 patch file offset overflow")
                })?;
                let boot_end = self.raw_bytes.len().min(n64::BOOT_START + 0x10_0000) as u64;
                if off_end > boot_end {
                    return Err(SdkError::invalid_argument(format!(
                        "N64 patch at {addr:#x} ({len}B) past end of boot payload"
                    )));
                }
                Ok(off)
            }
            "pe" => {
                if len == 0 {
                    return Err(SdkError::invalid_argument(format!(
                        "PE patch at {addr:#x} must be non-empty"
                    )));
                }
                let owned;
                let parsed = match pe_parsed {
                    Some(p) => p,
                    None => {
                        owned = pe::Executable::load(&self.raw_bytes, Some(self.static_base))
                            .map_err(SdkError::analysis)?;
                        &owned
                    }
                };
                let pe_addr = addr
                    .checked_sub(self.static_base)
                    .and_then(|rva| rva.checked_add(parsed.base()))
                    .ok_or_else(|| {
                        SdkError::invalid_argument(format!(
                            "PE patch VA {addr:#x} outside parsed base {:#x}",
                            parsed.base()
                        ))
                    })?;
                let pe_end = pe_addr.checked_add(len).ok_or_else(|| {
                    SdkError::invalid_argument(format!("PE patch VA overflows at {pe_addr:#x}"))
                })?;
                let in_single_section = parsed
                    .section_spans()
                    .into_iter()
                    .any(|(va, sz)| pe_addr >= va && pe_end <= va.saturating_add(sz));
                if in_single_section
                    && let Some(start_off) = parsed.file_offset_of(StaticVa(pe_addr))
                    && let Some(last_off) = parsed.file_offset_of(StaticVa(pe_end - 1))
                    && last_off.0.checked_sub(start_off.0) == Some(len - 1)
                {
                    return Ok(start_off.0);
                }
                Err(SdkError::invalid_argument(format!(
                    "PE patch at {addr:#x} ({len}B) does not lie inside a single file-backed section"
                )))
            }
            _ => {
                for span in &self.load_file_spans {
                    if span.len == 0 {
                        continue;
                    }
                    let va_end = span.static_va.saturating_add(span.len);
                    if addr >= span.static_va && end <= va_end {
                        return Ok(span.file_offset + (addr - span.static_va));
                    }
                }
                Err(SdkError::invalid_argument(format!(
                    "ELF patch at {addr:#x} ({len}B) does not lie inside a single file-backed segment"
                )))
            }
        }
    }

    /// Overlay a validated [`ImageRevision`] onto expected remote attestation
    /// bytes without modifying the original binary on disk.
    pub fn apply_revision(&mut self, rev: &ImageRevision) -> Result<()> {
        let base_hex = self.sha1.to_string();
        if rev.base_sha1() != base_hex {
            return Err(SdkError::invalid_argument(format!(
                "patch revision {} base SHA-1 {} does not match GDB image {base_hex}",
                rev.revision_id().short(),
                rev.base_sha1()
            )));
        }
        if !rev.is_patched() {
            return Ok(());
        }
        let patch_base = rev.admitted_image().load_base();
        let use_patch_base =
            !matches!(self.format_flag, "gba" | "n64") && patch_base != self.static_base;
        let pe_parsed = if self.format_flag == "pe" {
            let req = if use_patch_base {
                Some(patch_base)
            } else {
                None
            };
            Some(pe::Executable::load(&self.raw_bytes, req).map_err(SdkError::analysis)?)
        } else {
            None
        };
        let mut overlays = Vec::with_capacity(rev.patches().edits().len());
        for edit in rev.patches().edits() {
            if edit.len() > MAX_ARGV_PATCH_BYTES {
                return Err(SdkError::invalid_argument(format!(
                    "patch edit at {:#x} ({}B) exceeds GDB CLI overlay transport limit ({MAX_ARGV_PATCH_BYTES}B)",
                    edit.addr(),
                    edit.len()
                )));
            }
            let span_va = if use_patch_base {
                edit.addr()
                    .checked_sub(patch_base)
                    .and_then(|rva| rva.checked_add(self.static_base))
                    .ok_or_else(|| {
                        SdkError::invalid_argument(format!(
                            "patch edit VA {:#x} outside revision static base {patch_base:#x}",
                            edit.addr()
                        ))
                    })?
            } else {
                edit.addr()
            };
            let span_end_va = span_va.checked_add(edit.len() as u64).ok_or_else(|| {
                SdkError::invalid_argument(format!(
                    "patch edit translated VA overflows at {span_va:#x}"
                ))
            })?;
            let file_offset =
                self.resolve_patch_file_offset(span_va, edit.len() as u64, pe_parsed.as_ref())?;
            let file_end = file_offset + edit.len() as u64;
            if let Some(pe_img) = pe_parsed.as_ref()
                && !pe_img
                    .dir64_relocs_in(edit.addr(), edit.len() as u64)
                    .is_empty()
            {
                return Err(SdkError::invalid_argument(format!(
                    "patch edit at {:#x} overlaps PE DIR64 relocation slot",
                    edit.addr()
                )));
            }
            for &(reloc_off, _, backed) in &self.reloc_dir64_specs {
                let reloc_end = reloc_off.saturating_add(u64::from(backed));
                if file_offset < reloc_end && reloc_off < file_end {
                    return Err(SdkError::invalid_argument(format!(
                        "patch edit at {:#x} overlaps PE DIR64 relocation slot at file offset {reloc_off:#x}",
                        edit.addr()
                    )));
                }
            }
            let mut matched_span = false;
            for span in &self.exec_spans {
                let span_end = span.static_va.saturating_add(span.len);
                let span_file_end = span.file_offset.saturating_add(span.len);
                let va_hit = span_va < span_end && span.static_va < span_end_va;
                let file_hit = file_offset < span_file_end && span.file_offset < file_end;
                if va_hit {
                    if span_va < span.static_va || span_end_va > span_end {
                        return Err(SdkError::invalid_argument(format!(
                            "patch edit at {:#x} straddles GDB executable span {:#x}..{span_end:#x}",
                            edit.addr(),
                            span.static_va
                        )));
                    }
                    let expected_off = span.file_offset + (span_va - span.static_va);
                    if file_offset != expected_off {
                        return Err(SdkError::invalid_argument(format!(
                            "patch edit file offset mismatch at {:#x}: expected {expected_off:#x}, got {file_offset:#x}",
                            edit.addr()
                        )));
                    }
                    matched_span = true;
                } else if file_hit {
                    return Err(SdkError::invalid_argument(format!(
                        "patch edit at {:#x} aliases executable span file offset {:#x}..{span_file_end:#x}",
                        edit.addr(),
                        span.file_offset
                    )));
                }
            }
            if !matched_span {
                return Err(SdkError::invalid_argument(format!(
                    "patch edit at {:#x} ({}B) lies outside attested GDB executable spans",
                    edit.addr(),
                    edit.len()
                )));
            }
            let raw = self
                .raw_bytes
                .get(file_offset as usize..file_end as usize)
                .ok_or_else(|| {
                    SdkError::invalid_argument(format!(
                        "patch edit at {:#x} past end of image",
                        edit.addr()
                    ))
                })?;
            if raw != edit.original() {
                return Err(SdkError::invalid_argument(format!(
                    "patch edit original byte mismatch at {:#x}",
                    edit.addr()
                )));
            }
            overlays.push(GdbPatchOverlay {
                static_va: edit.addr(),
                file_offset,
                original: edit.original().to_vec(),
                replacement: edit.replacement().to_vec(),
            });
        }
        let eff: ImageDigest = rev
            .effective_sha1()
            .parse()
            .map_err(|e: ir_protocol::RuntimeError| SdkError::analysis(e.to_string()))?;
        self.effective_sha1 = eff;
        self.revision_id = rev.revision_id();
        self.patch_static_base = use_patch_base.then_some(patch_base);
        self.patch_overlays = overlays;
        Ok(())
    }

    /// Expected `IRPB v8` contract for handshake verification.
    pub fn expected_contract(&self) -> Result<ImageContract> {
        Ok(ImageContract {
            target: self.target,
            sha1: self.effective_sha1,
            placement: Placement {
                static_base: self.static_base,
                runtime_base: self.static_base,
                mapping_spans: self.map_spans.clone(),
            },
        })
    }

    /// Build the `ir-gdb-adapter` command line for this target specification.
    #[allow(clippy::too_many_arguments)]
    pub fn command(
        &self,
        adapter: &Path,
        endpoint: &str,
        runtime_base: Option<u64>,
        timeout_ms: u64,
        max_events: usize,
        on_close: GdbClosePolicy,
        allow_unverified: bool,
    ) -> Command {
        let mut cmd = Command::new(adapter);
        cmd.arg("--connect")
            .arg(endpoint)
            .arg("--image")
            .arg(&self.image_path)
            .arg("--isa")
            .arg(self.isa_flag)
            .arg("--abi")
            .arg(self.abi_flag)
            .arg("--format")
            .arg(self.format_flag)
            .arg("--static-base")
            .arg(format!("{:#x}", self.static_base))
            .arg("--expect-sha1")
            .arg(self.sha1.to_string())
            .arg("--timeout-ms")
            .arg(timeout_ms.to_string())
            .arg("--max-events")
            .arg(max_events.to_string())
            .arg("--on-close")
            .arg(on_close.as_str());
        if let Some(rb) = runtime_base {
            cmd.arg("--runtime-base").arg(format!("{rb:#x}"));
        }
        if allow_unverified {
            cmd.arg("--allow-unverified");
        }
        for s in &self.exec_spans {
            cmd.arg("--exec-span")
                .arg(format!("{:#x}:{:#x}:{:#x}", s.file_offset, s.static_va, s.len));
        }
        for s in &self.map_spans {
            cmd.arg("--map-span")
                .arg(format!("{:#x}:{:#x}", s.start, s.len));
        }
        for s in &self.probe_spans {
            cmd.arg("--probe-span")
                .arg(format!("{:#x}:{:#x}", s.start, s.len));
        }
        for chunk in self.reloc_dir64_specs.chunks(64) {
            let list = chunk
                .iter()
                .map(|(off, word, backed)| format!("{off:#x}:{word:#x}:{backed}"))
                .collect::<Vec<_>>()
                .join(",");
            cmd.arg("--reloc-dir64-off").arg(list);
        }
        if !self.patch_overlays.is_empty() {
            if let Some(pb) = self.patch_static_base {
                cmd.arg("--patch-static-base").arg(format!("{pb:#x}"));
            }
            cmd.arg("--expect-effective-sha1")
                .arg(self.effective_sha1.to_string());
            for ov in &self.patch_overlays {
                cmd.arg("--patch-overlay").arg(format!(
                    "{:#x}:{:#x}:{}:{}",
                    ov.static_va,
                    ov.file_offset,
                    hex_bytes(&ov.original),
                    hex_bytes(&ov.replacement),
                ));
            }
        }
        cmd
    }
}

/// Options for attaching an interactive [`Session<T, Gdb>`].
#[derive(Clone, Debug)]
pub struct GdbAttachConfig {
    /// TCP stub address (`HOST:PORT`).
    pub endpoint: String,
    /// Optional explicit runtime load address override.
    pub runtime_base: Option<u64>,
    /// Per-operation timeout in milliseconds (`100..=60_000`).
    pub timeout_ms: u64,
    /// Maximum event queue capacity (`1..=MAX_EVENTS`).
    pub max_events: usize,
    /// Close behavior requested of `ir-gdb-adapter`.
    pub on_close: GdbClosePolicy,
    /// Optional explicit path to `ir-gdb-adapter`.
    pub adapter: Option<PathBuf>,
    /// Permit attachment despite remote byte mismatches or refused reads.
    pub allow_unverified: bool,
    /// Restrict endpoint strictly to loopback addresses (used by MCP).
    pub loopback_only: bool,
    /// Whether to forward adapter stderr tail on close.
    pub forward_stderr: bool,
}

impl GdbAttachConfig {
    /// Construct default attach options for `endpoint`.
    pub fn new(endpoint: impl Into<String>) -> Self {
        Self {
            endpoint: endpoint.into(),
            runtime_base: None,
            timeout_ms: DEFAULT_GDB_TIMEOUT_MS,
            max_events: 1024,
            on_close: GdbClosePolicy::Detach,
            adapter: None,
            allow_unverified: false,
            loopback_only: false,
            forward_stderr: false,
        }
    }
}

fn compare_gdb_base_fields(spec: &GdbTargetSpec, expected: &GdbTargetSpec) -> Result<()> {
    if spec.target != expected.target
        || spec.isa_flag != expected.isa_flag
        || spec.abi_flag != expected.abi_flag
        || spec.format_flag != expected.format_flag
    {
        return Err(SdkError::target(format!(
            "GdbTargetSpec transport target ({}/{}/{}) does not match program ({}/{}/{})",
            spec.isa_flag,
            spec.abi_flag,
            spec.format_flag,
            expected.isa_flag,
            expected.abi_flag,
            expected.format_flag
        )));
    }
    if spec.sha1 != expected.sha1 {
        return Err(SdkError::invalid_argument(format!(
            "GdbTargetSpec SHA-1 {} does not match program digest {}",
            spec.sha1, expected.sha1
        )));
    }
    if spec.static_base != expected.static_base {
        return Err(SdkError::invalid_argument(format!(
            "GdbTargetSpec static_base {:#x} does not match authoritative transport base {:#x}",
            spec.static_base, expected.static_base
        )));
    }
    if spec.exec_spans != expected.exec_spans {
        return Err(SdkError::invalid_argument(
            "GdbTargetSpec exec_spans do not match program executable segments",
        ));
    }
    if spec.load_file_spans != expected.load_file_spans
        || spec.map_spans != expected.map_spans
        || spec.probe_spans != expected.probe_spans
        || spec.reloc_dir64_specs != expected.reloc_dir64_specs
        || spec.elf.as_ref().map(|e| (e.pie, e.base))
            != expected.elf.as_ref().map(|e| (e.pie, e.base))
        || spec.raw_bytes != expected.raw_bytes
    {
        return Err(SdkError::invalid_argument(
            "GdbTargetSpec mapping/file/relocation metadata does not match program",
        ));
    }
    Ok(())
}

fn derive_raw_elf32_spec(image_path: PathBuf, bytes: &[u8]) -> Result<GdbTargetSpec> {
    if bytes.len() < 52 || &bytes[0..4] != b"\x7fELF" || bytes[4] != 1 {
        return Err(SdkError::invalid_argument(
            "raw GDB descriptor requires a valid 32-bit ELF image",
        ));
    }
    let big_endian = match bytes[5] {
        2 => true,
        1 => false,
        other => {
            return Err(SdkError::invalid_argument(format!(
                "raw GDB ELF has invalid endianness encoding {other}"
            )));
        }
    };
    let read_u16 = |off: usize| -> Result<u16> {
        let slice = bytes
            .get(off..off + 2)
            .ok_or_else(|| SdkError::invalid_argument("truncated raw ELF header"))?;
        let arr = [slice[0], slice[1]];
        Ok(if big_endian {
            u16::from_be_bytes(arr)
        } else {
            u16::from_le_bytes(arr)
        })
    };
    let read_u32 = |off: usize| -> Result<u32> {
        let slice = bytes
            .get(off..off + 4)
            .ok_or_else(|| SdkError::invalid_argument("truncated raw ELF header"))?;
        let arr = [slice[0], slice[1], slice[2], slice[3]];
        Ok(if big_endian {
            u32::from_be_bytes(arr)
        } else {
            u32::from_le_bytes(arr)
        })
    };
    let machine = read_u16(18)?;
    let (target, isa_flag, abi_flag, is_mips) = match (machine, big_endian) {
        (8, true) => (MachineTarget::MIPS_O32, "mips", "o32", true),
        (40, false) => (MachineTarget::GBA, "gba", "aapcs", false),
        _ => {
            return Err(SdkError::invalid_argument(format!(
                "unsupported raw GDB ELF machine={machine} big_endian={big_endian}"
            )));
        }
    };
    let phoff = usize::try_from(read_u32(28)?).map_err(|_| SdkError::invalid_argument("ELF e_phoff overflow"))?;
    let phentsize = usize::from(read_u16(42)?);
    let phnum = usize::from(read_u16(44)?);
    if phnum > 0 && phentsize < 32 {
        return Err(SdkError::invalid_argument("raw ELF e_phentsize smaller than Elf32_Phdr"));
    }
    let mut exec_spans = Vec::new();
    let mut load_file_spans = Vec::new();
    let mut map_spans = Vec::new();
    for idx in 0..phnum {
        let off = phoff
            .checked_add(idx.checked_mul(phentsize).ok_or_else(|| SdkError::invalid_argument("ELF phdr offset overflow"))?)
            .ok_or_else(|| SdkError::invalid_argument("ELF phdr offset overflow"))?;
        if off.checked_add(32).is_none_or(|end| end > bytes.len()) {
            return Err(SdkError::invalid_argument("truncated raw ELF program header table"));
        }
        let p_type = read_u32(off)?;
        if p_type != 1 {
            continue;
        }
        let file_off = u64::from(read_u32(off + 4)?);
        let raw_va = read_u32(off + 8)?;
        let file_sz = u64::from(read_u32(off + 16)?);
        let seg_size = u64::from(read_u32(off + 20)?);
        let p_flags = read_u32(off + 24)?;
        let seg_va = if is_mips {
            i64::from(raw_va as i32) as u64
        } else {
            u64::from(raw_va)
        };
        if seg_size > 0 {
            map_spans.push(AddrSpan::new(seg_va, seg_size).map_err(|e| SdkError::invalid_argument(e.to_string()))?);
        }
        if file_sz > 0 {
            let span = GdbExecSpan {
                file_offset: file_off,
                static_va: seg_va,
                len: file_sz,
            };
            load_file_spans.push(span.clone());
            if (p_flags & 1) != 0 {
                exec_spans.push(span);
            }
        }
    }
    if exec_spans.is_empty() {
        return Err(SdkError::invalid_argument(
            "raw ELF has no executable file-backed segments for attestation",
        ));
    }
    let static_base = map_spans
        .iter()
        .map(|s| s.start)
        .min()
        .unwrap_or(exec_spans[0].static_va);
    let sha1 = ImageDigest(arch_common::image_sha1(bytes));
    Ok(GdbTargetSpec {
        image_path,
        target,
        isa_flag,
        abi_flag,
        format_flag: "raw",
        static_base,
        sha1,
        effective_sha1: sha1,
        revision_id: RevisionId::BASE,
        patch_static_base: None,
        patch_overlays: Vec::new(),
        exec_spans,
        load_file_spans,
        map_spans,
        probe_spans: Vec::new(),
        reloc_dir64_specs: Vec::new(),
        elf: None,
        pe_exports: BTreeMap::new(),
        symbol_names: Vec::new(),
        raw_bytes: bytes.to_vec(),
    })
}

fn validate_gdb_spec_bytes(
    spec: &GdbTargetSpec,
    bytes: &[u8],
    allow_patched: bool,
) -> Result<()> {
    let is_patched = !spec.revision_id.is_base()
        || !spec.patch_overlays.is_empty()
        || spec.effective_sha1 != spec.sha1
        || spec.patch_static_base.is_some();
    if is_patched && !allow_patched {
        return Err(SdkError::invalid_argument(format!(
            "expected an unmodified base GdbTargetSpec (got revision {})",
            spec.revision_id.short()
        )));
    }
    let mut expected = match spec.format_flag {
        "elf" => {
            let base = Program::<Elf64>::from_elf_bytes(bytes.to_vec())?;
            GdbTargetSpec::from_elf(&base, spec.image_path.clone())?
        }
        "pe" => {
            let base = Program::<Pe64>::from_pe_bytes(bytes.to_vec())?;
            GdbTargetSpec::from_pe(&base, spec.image_path.clone())?
        }
        "gba" => {
            let base = Program::<Gba>::from_gba_bytes(
                bytes.to_vec(),
                None,
                AdmissionPolicy::AllowRawCartridge,
            )?;
            GdbTargetSpec::from_gba(&base, spec.image_path.clone())?
        }
        "n64" => {
            let base = Program::<N64>::from_n64_bytes(bytes.to_vec())?;
            GdbTargetSpec::from_n64(&base, spec.image_path.clone())?
        }
        "raw" => derive_raw_elf32_spec(spec.image_path.clone(), bytes)?,
        other => {
            return Err(SdkError::invalid_argument(format!(
                "unsupported GdbTargetSpec format_flag {other:?}"
            )));
        }
    };
    compare_gdb_base_fields(spec, &expected)?;
    if is_patched {
        let placement = match spec.format_flag {
            "elf" => {
                if expected.elf.as_ref().is_some_and(|e| e.pie) {
                    PlacementRequest::at(spec.patch_static_base.unwrap_or(expected.static_base))
                } else {
                    PlacementRequest::default()
                }
            }
            "pe" => PlacementRequest::at(spec.patch_static_base.unwrap_or(expected.static_base)),
            "gba" | "n64" => PlacementRequest::default(),
            _ => {
                return Err(SdkError::invalid_argument(
                    "patched raw ELF GdbTargetSpec is not supported",
                ));
            }
        };
        let source = match spec.format_flag {
            "elf" => ImageSource::Elf(bytes),
            "pe" => ImageSource::Pe(bytes),
            "gba" => ImageSource::Gba { rom: bytes, symbols: None },
            "n64" => ImageSource::N64(bytes.to_vec()),
            _ => unreachable!("checked above"),
        };
        let admitted = admit(source, placement, AdmissionPolicy::AllowRawCartridge)
            .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
        let edits = spec
            .patch_overlays
            .iter()
            .map(|ov| {
                PatchEdit::new(ov.static_va, ov.original.clone(), ov.replacement.clone(), None)
                    .map_err(|e| SdkError::invalid_argument(e.to_string()))
            })
            .collect::<Result<Vec<_>>>()?;
        let ps = PatchSet::from_edits(edits).map_err(|e| SdkError::invalid_argument(e.to_string()))?;
        let rev = admitted
            .with_patch_set(ps)
            .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
        expected.apply_revision(&rev)?;
        if spec.effective_sha1 != expected.effective_sha1
            || spec.revision_id != expected.revision_id
            || spec.patch_static_base != expected.patch_static_base
            || spec.patch_overlays != expected.patch_overlays
        {
            return Err(SdkError::invalid_argument(
                "GdbTargetSpec patch overlays or effective digest do not match authoritative image",
            ));
        }
    }
    Ok(())
}

#[cfg(unix)]
fn read_no_symlink_regular_file(path: &Path, limit: usize, flag: &str) -> Result<Vec<u8>> {
    #[cfg(not(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    )))]
    {
        let _ = limit;
        Err(SdkError::analysis(format!(
            "{flag} {}: unsupported platform for race-free no-symlink/non-blocking open",
            path.display()
        )))
    }
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    ))]
    {
        use std::io::Read as _;
        use std::os::unix::fs::OpenOptionsExt;

        #[cfg(any(target_arch = "x86_64", target_arch = "x86"))]
        const LINUX_O_NOFOLLOW: i32 = 0o400000;
        #[cfg(target_arch = "aarch64")]
        const LINUX_O_NOFOLLOW: i32 = 0o100000;

        let mut opts = std::fs::OpenOptions::new();
        opts.read(true).custom_flags(LINUX_O_NOFOLLOW | 0o4000 | 0o2000000);
        let mut file = match opts.open(path) {
            Ok(f) => f,
            Err(e) => {
                if std::fs::symlink_metadata(path).is_ok_and(|m| m.file_type().is_symlink()) {
                    return Err(SdkError::invalid_argument(format!(
                        "{flag} {}: refusing symlink",
                        path.display()
                    )));
                }
                return Err(SdkError::invalid_argument(format!(
                    "{flag} {}: {e}",
                    path.display()
                )));
            }
        };
        let meta = file
            .metadata()
            .map_err(|e| SdkError::invalid_argument(format!("{flag} {}: {e}", path.display())))?;
        if !meta.file_type().is_file() {
            return Err(SdkError::invalid_argument(format!(
                "{flag} {}: expected a regular file",
                path.display()
            )));
        }
        if meta.len() > limit as u64 {
            return Err(SdkError::invalid_argument(format!(
                "{flag} {}: file exceeds {limit}-byte limit",
                path.display()
            )));
        }
        let mut bytes = Vec::with_capacity(meta.len() as usize);
        (&mut file).take(limit as u64).read_to_end(&mut bytes).map_err(|e| {
            SdkError::invalid_argument(format!("{flag} {}: {e}", path.display()))
        })?;
        if bytes.len() == limit {
            let mut extra = [0u8; 1];
            match file.read(&mut extra) {
                Ok(0) => {}
                Ok(_) => {
                    return Err(SdkError::invalid_argument(format!(
                        "{flag} {}: file exceeds {limit}-byte limit",
                        path.display()
                    )));
                }
                Err(e) => {
                    return Err(SdkError::invalid_argument(format!(
                        "{flag} {}: {e}",
                        path.display()
                    )));
                }
            }
        }
        Ok(bytes)
    }
}

/// Validate that `spec` is an unmodified base descriptor derived from
/// `program` (matching target, format flags, SHA-1, transport `static_base`,
/// executable/mapping/file/probe spans, PE relocation descriptors, ELF PIE
/// metadata, and backing bytes).
///
/// For PE images, `spec.static_base` must stay at the preferred file base
/// because `ir-gdb-adapter` derives relocation slides against raw file bytes;
/// any rebased analysis load base lives solely on `program.image().load_base()`.
pub(crate) fn validate_gdb_spec_for_program<T: Target>(
    program: &Program<T>,
    spec: &GdbTargetSpec,
) -> Result<()> {
    if !spec.revision_id.is_base()
        || !spec.patch_overlays.is_empty()
        || spec.effective_sha1 != spec.sha1
        || spec.patch_static_base.is_some()
    {
        return Err(SdkError::invalid_argument(format!(
            "expected an unmodified base GdbTargetSpec (got revision {})",
            spec.revision_id.short()
        )));
    }
    if spec.target != T::MACHINE {
        return Err(SdkError::target(format!(
            "GdbTargetSpec target {:?} does not match program target {:?}",
            spec.target,
            T::MACHINE
        )));
    }
    let expected = match program.image().bytes() {
        ImageBytes::Elf(_) => {
            let base = Program::<Elf64>::from_elf_bytes(program.source_bytes().to_vec())?;
            GdbTargetSpec::from_elf(&base, spec.image_path.clone())?
        }
        ImageBytes::Pe(_) => {
            let base = Program::<Pe64>::from_pe_bytes(program.source_bytes().to_vec())?;
            GdbTargetSpec::from_pe(&base, spec.image_path.clone())?
        }
        ImageBytes::Gba { .. } => {
            let base = Program::<Gba>::from_gba_bytes(
                program.source_bytes().to_vec(),
                None,
                AdmissionPolicy::AllowRawCartridge,
            )?;
            GdbTargetSpec::from_gba(&base, spec.image_path.clone())?
        }
        ImageBytes::N64(_) => {
            let base = Program::<N64>::from_n64_bytes(program.source_bytes().to_vec())?;
            GdbTargetSpec::from_n64(&base, spec.image_path.clone())?
        }
    };
    compare_gdb_base_fields(spec, &expected)
}

impl<T: Target> Session<T, Gdb> {
    /// Attach to a running GDB RSP stub for an unmodified [`Program<T>`].
    pub fn attach_gdb(
        program: &Program<T>,
        spec: &GdbTargetSpec,
        config: &GdbAttachConfig,
    ) -> Result<Self> {
        Self::attach_gdb_with_id(1, program, spec, config)
    }

    /// Attach to a running GDB RSP stub with an explicit session identifier.
    pub fn attach_gdb_with_id(
        session_id: u64,
        program: &Program<T>,
        spec: &GdbTargetSpec,
        config: &GdbAttachConfig,
    ) -> Result<Self> {
        #[cfg(not(unix))]
        {
            let _ = (session_id, program, spec, config);
            Err(SdkError::analysis("GDB runtime requires a Unix host"))
        }
        #[cfg(unix)]
        {
            validate_gdb_spec_for_program(program, spec)?;
            if config.loopback_only && !is_loopback_endpoint(&config.endpoint) {
                return Err(SdkError::invalid_argument(format!(
                    "MCP GDB backend accepts loopback endpoints only (got {:?})",
                    config.endpoint
                )));
            }
            if config.max_events == 0 || config.max_events > MAX_EVENTS {
                return Err(SdkError::invalid_argument(format!(
                    "max_events must be in 1..={MAX_EVENTS}"
                )));
            }
            let timeout_ms = bounded_gdb_timeout(Some(config.timeout_ms))?;
            let op_timeout = Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS);
            let deadline = Instant::now() + op_timeout;
            let base_admitted = admit_program_copy(program, None)?;
            let eff_admitted = admit_program_copy(program, None)?;
            let evidence_image = if base_admitted.load_base() != spec.static_base
                && !matches!(T::MACHINE.profile().isa(), Isa::Gba | Isa::MipsO32)
            {
                Some(admit_program_copy(program, Some(spec.static_base))?)
            } else {
                None
            };
            let expected = spec.expected_contract()?;
            let adapter = locate_named(GDB_ADAPTER, GDB_ADAPTER_ENV, config.adapter.as_deref())?;
            let cmd = spec.command(
                &adapter,
                &config.endpoint,
                config.runtime_base,
                timeout_ms,
                config.max_events,
                config.on_close,
                config.allow_unverified,
            );
            let mut proc = AdapterProcess::start_command(cmd, deadline, &expected)
                .map_err(|e| SdkError::analysis(e.to_string()))?;
            proc.set_forward_stderr(config.forward_stderr);
            build_session(
                session_id,
                proc,
                op_timeout,
                base_admitted,
                eff_admitted,
                evidence_image,
                RevisionId::BASE,
                PatchSet::empty(),
                None,
            )
        }
    }

    /// Attach to a running GDB RSP stub already executing a validated [`Revision<T>`].
    pub fn attach_gdb_revision(
        rev: &Revision<T>,
        base_spec: &GdbTargetSpec,
        config: &GdbAttachConfig,
    ) -> Result<Self> {
        Self::attach_gdb_revision_with_id(1, rev, base_spec, config)
    }

    /// Attach to a running GDB RSP stub already executing a validated [`Revision<T>`]
    /// with an explicit session identifier.
    pub fn attach_gdb_revision_with_id(
        session_id: u64,
        rev: &Revision<T>,
        base_spec: &GdbTargetSpec,
        config: &GdbAttachConfig,
    ) -> Result<Self> {
        #[cfg(not(unix))]
        {
            let _ = (session_id, rev, base_spec, config);
            Err(SdkError::analysis("GDB runtime requires a Unix host"))
        }
        #[cfg(unix)]
        {
            let base_program = rev.base();
            validate_gdb_spec_for_program(&base_program, base_spec)?;
            if config.loopback_only && !is_loopback_endpoint(&config.endpoint) {
                return Err(SdkError::invalid_argument(format!(
                    "MCP GDB backend accepts loopback endpoints only (got {:?})",
                    config.endpoint
                )));
            }
            if config.max_events == 0 || config.max_events > MAX_EVENTS {
                return Err(SdkError::invalid_argument(format!(
                    "max_events must be in 1..={MAX_EVENTS}"
                )));
            }
            let timeout_ms = bounded_gdb_timeout(Some(config.timeout_ms))?;
            let op_timeout = Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS);
            let deadline = Instant::now() + op_timeout;
            let (base_admitted, eff_admitted) = admit_revision_copy(rev, None)?;
            let mut spec = base_spec.clone();
            spec.apply_revision(rev.revision())?;
            let expected = spec.expected_contract()?;
            let adapter = locate_named(GDB_ADAPTER, GDB_ADAPTER_ENV, config.adapter.as_deref())?;
            let cmd = spec.command(
                &adapter,
                &config.endpoint,
                config.runtime_base,
                timeout_ms,
                config.max_events,
                config.on_close,
                config.allow_unverified,
            );
            let mut proc = AdapterProcess::start_command(cmd, deadline, &expected)
                .map_err(|e| SdkError::analysis(e.to_string()))?;
            proc.set_forward_stderr(config.forward_stderr);
            build_session(
                session_id,
                proc,
                op_timeout,
                base_admitted,
                eff_admitted,
                None,
                rev.revision_id(),
                rev.patches().clone(),
                None,
            )
        }
    }

    /// Apply a validated non-empty [`Revision<T>`] to the live GDB target after
    /// preflight verification.
    ///
    /// Returns an honest [`MutationOutcome`] describing whether bytes matched,
    /// changed, mismatched preflight, partially applied, or ended uncertain.
    /// This method exists only on [`Session<T, Gdb>`].
    pub fn apply_revision(&mut self, rev: &Revision<T>) -> Result<MutationOutcome> {
        self.apply_revision_inner(
            rev.revision_id(),
            rev.patches(),
            rev.base_digest(),
            rev.base().image().load_base(),
            None,
            false,
        )
    }

    /// Revert all active managed patch edits back to unmodified base bytes.
    ///
    /// Note that reverting bytes does NOT rewind `code_generation` or restore
    /// base-image observation eligibility.
    pub fn revert_to_base(&mut self) -> Result<MutationOutcome> {
        let base_sha1 = self.base_digest().to_owned();
        let empty = PatchSet::empty();
        self.apply_revision_inner(RevisionId::BASE, &empty, &base_sha1, 0, None, false)
    }

    /// Apply an explicit revision transition with optional live-revision guard
    /// and `from_observed` reconciliation.
    pub fn apply_revision_transition(
        &mut self,
        revision_id: RevisionId,
        patches: &PatchSet,
        rev_base_sha1: &str,
        rev_static_base: u64,
        expected_live_revision_id: Option<RevisionId>,
        from_observed: bool,
    ) -> Result<MutationOutcome> {
        self.apply_revision_inner(
            revision_id,
            patches,
            rev_base_sha1,
            rev_static_base,
            expected_live_revision_id,
            from_observed,
        )
    }

    /// Perform a read-only comparison of live executable memory against the
    /// bound base image plus active patch revision.
    pub fn diff_live(&mut self, max_bytes: usize) -> Result<LiveDiffReport> {
        self.diff_live_inner(max_bytes)
    }
}

/// Shift a relocatable watchpoint span from static coordinates to runtime coordinates.
pub fn relocate_watch_spec(
    mut spec: ProbeSpec,
    relocatable: bool,
    static_base: u64,
    runtime_base: u64,
) -> Result<ProbeSpec> {
    if relocatable
        && let ir_protocol::Trigger::MemAccess { ref mut span, .. } = spec.trigger
    {
        let slide = runtime_base.wrapping_sub(static_base);
        *span = AddrSpan::new(span.start.wrapping_add(slide), span.len)
            .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
    }
    Ok(spec)
}

/// Run a one-shot GDB RSP recording and enforce clean adapter detach/reap.
#[allow(clippy::too_many_arguments)]
pub fn collect_gdb_recording(
    spec: &GdbTargetSpec,
    adapter: &Path,
    endpoint: &str,
    runtime_base: Option<u64>,
    timeout_ms: u64,
    max_events: usize,
    on_close: GdbClosePolicy,
    allow_unverified: bool,
    specs: &[(ProbeSpec, bool)],
) -> Result<Recording> {
    #[cfg(not(unix))]
    {
        let _ = (
            spec,
            adapter,
            endpoint,
            runtime_base,
            timeout_ms,
            max_events,
            on_close,
            allow_unverified,
            specs,
        );
        Err(SdkError::analysis("GDB runtime requires a Unix host"))
    }
    #[cfg(unix)]
    {
        validate_gdb_spec_bytes(spec, &spec.raw_bytes, true)?;
        let disk_bytes = read_no_symlink_regular_file(&spec.image_path, MAX_GDB_IMAGE_BYTES, "GDB image")?;
        validate_gdb_spec_bytes(spec, &disk_bytes, true)?;
        let expected = spec.expected_contract()?;
        let cmd = spec.command(
            adapter,
            endpoint,
            runtime_base,
            timeout_ms,
            max_events,
            on_close,
            allow_unverified,
        );
        let deadline = Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS);
        let mut proc = AdapterProcess::start_command(cmd, deadline, &expected)
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        let negotiated_base = proc.machine().contract().placement.runtime_base;
        for (probe, reloc) in specs {
            let relocated = relocate_watch_spec(probe.clone(), *reloc, spec.static_base, negotiated_base)?;
            proc.machine()
                .install(relocated)
                .map_err(|e| SdkError::analysis(e.to_string()))?;
        }
        proc.set_deadline(Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS));
        let stop = proc
            .machine()
            .run(RunUntil::Exit)
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        let events = proc
            .machine()
            .drain_events()
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        let contract = proc.machine().contract().clone();
        let attestation = proc.machine().attestation();
        let objects = proc.machine().loaded_objects().to_vec();
        let reap = proc.close_and_reap_report();
        if !reap.reaped || !reap.clean_exit {
            return Err(SdkError::analysis(format!(
                "GDB adapter cleanup failed (reaped={}, clean_exit={}): {}; check the target and any remaining breakpoints or watches before resuming",
                reap.reaped,
                reap.clean_exit,
                reap.stderr_tail.as_deref().unwrap_or("unknown error")
            )));
        }
        Ok(Recording::with_attestation(
            contract,
            attestation,
            objects,
            events,
            stop,
            TruncationReason::EventLimit,
        ))
    }
}

/// Run a GDB return-boundary check (no IR replay or memory capture).
#[allow(clippy::too_many_arguments)]
pub fn gdb_return_check(
    spec: &GdbTargetSpec,
    adapter: &Path,
    endpoint: &str,
    runtime_base: Option<u64>,
    timeout_ms: u64,
    on_close: GdbClosePolicy,
    allow_unverified: bool,
    entry: Coord,
) -> Result<StopReport> {
    #[cfg(not(unix))]
    {
        let _ = (
            spec,
            adapter,
            endpoint,
            runtime_base,
            timeout_ms,
            on_close,
            allow_unverified,
            entry,
        );
        Err(SdkError::analysis("GDB runtime requires a Unix host"))
    }
    #[cfg(unix)]
    {
        validate_gdb_spec_bytes(spec, &spec.raw_bytes, true)?;
        let disk_bytes = read_no_symlink_regular_file(&spec.image_path, MAX_GDB_IMAGE_BYTES, "GDB image")?;
        validate_gdb_spec_bytes(spec, &disk_bytes, true)?;
        let expected = spec.expected_contract()?;
        let cmd = spec.command(
            adapter,
            endpoint,
            runtime_base,
            timeout_ms,
            1024,
            on_close,
            allow_unverified,
        );
        let deadline = Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS);
        let mut proc = AdapterProcess::start_command(cmd, deadline, &expected)
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        let id = proc
            .machine()
            .install(ProbeSpec {
                trigger: Trigger::Exec(entry),
                projections: Vec::new(),
                mode: ProbeMode::Break,
            })
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        proc.set_deadline(Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS));
        let hit = proc
            .machine()
            .run(RunUntil::Trigger(id))
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        let _ = proc.machine().remove(id);
        if hit.reason != StopReason::ProbeHit(id) {
            let _ = proc.close_and_reap_report();
            return Err(SdkError::analysis(format!(
                "GDB return check did not reach entry {:#x}: {:?}; check the target's starting point and the entry address",
                entry.addr, hit.reason
            )));
        }
        proc.set_deadline(Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS));
        let ret_stop = proc
            .machine()
            .run(RunUntil::Return(ReturnGoal::Abi))
            .map_err(|e| SdkError::analysis(e.to_string()))?;
        let reap = proc.close_and_reap_report();
        if !reap.reaped || !reap.clean_exit {
            return Err(SdkError::analysis(format!(
                "GDB adapter cleanup failed (reaped={}, clean_exit={}): {}; check the target and any remaining breakpoints or watches before resuming",
                reap.reaped,
                reap.clean_exit,
                reap.stderr_tail.as_deref().unwrap_or("unknown error")
            )));
        }
        Ok(ret_stop)
    }
}
