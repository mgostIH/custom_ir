//! GDB RSP runtime orchestration over the out-of-process `ir-gdb-adapter` (`IRPB v8`).

use std::{
    collections::BTreeMap,
    io::Write,
    net::SocketAddr,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

use arch_common::{Isa, MachineTarget};
use ir_image::{ImageRevision, elf, n64, pe};
use ir_index::{ImagePlacement, WorkspaceSession};
use ir_protocol::{
    AccessKind, AddrSpan, Coord, ImageContract, ImageDigest, ObservableMachine, Placement,
    ProbeMode, ProbeSpec, Projection, Recording, ReturnGoal, RunUntil, StopReason, TransferKind,
    Trigger, TruncationReason,
};
use object::{Endianness, Object, ObjectSegment, ObjectSymbol};

use crate::format::Format;

use super::{
    DivergeRun, MAX_EVENTS, MAX_PROBES, ObserveArgs, bounded,
    process::{AdapterProcess, locate_named},
    render,
};

pub(super) const MIN_GDB_TIMEOUT_MS: u64 = 100;
pub(super) const DEFAULT_GDB_TIMEOUT_MS: u64 = 10_000;
pub(super) const MAX_GDB_TIMEOUT_MS: u64 = 60_000;
/// Outer IRPB deadline cushion so adapter Ctrl-C recovery (`2s` wait + IPC)
/// completes and returns `StopReason::Interrupted` before `DeadlineIo` fires.
pub(super) const GDB_INTERRUPT_CUSHION_MS: u64 = 3_000;

#[derive(Clone, Debug)]
pub(super) struct ExecSpanArg {
    pub file_offset: u64,
    pub static_va: u64,
    pub len: u64,
}

const MAX_ARGV_PATCH_BYTES: usize = 16 * 1024;

#[derive(Clone, Debug)]
pub(super) struct PatchOverlayArg {
    pub static_va: u64,
    pub file_offset: u64,
    pub original: Vec<u8>,
    pub replacement: Vec<u8>,
}

fn hex_lower(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut s = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        let _ = write!(s, "{b:02x}");
    }
    s
}

pub(super) struct GdbTarget {
    pub image_path: PathBuf,
    pub target: MachineTarget,
    pub isa_flag: &'static str,
    pub abi_flag: &'static str,
    pub format_flag: &'static str,
    pub static_base: u64,
    pub sha1: ImageDigest,
    pub effective_sha1: ImageDigest,
    pub revision_id: ir_image::RevisionId,
    pub patch_static_base: Option<u64>,
    pub patch_overlays: Vec<PatchOverlayArg>,
    pub exec_spans: Vec<ExecSpanArg>,
    pub map_spans: Vec<AddrSpan>,
    pub probe_spans: Vec<AddrSpan>,
    pub reloc_dir64_specs: Vec<(u64, u64, u8)>,
    pub elf: Option<elf::Executable>,
    pub pe_exports: BTreeMap<String, u64>,
    /// `(context, start_addr, size, name)`; `size == 0` requires an exact entry match.
    pub symbol_names: Vec<(u32, u64, u64, String)>,
    pub raw_bytes: Vec<u8>,
}

fn collect_elf_symbol_names(obj: &object::File<'_>, isa: Isa) -> Vec<(u32, u64, u64, String)> {
    let mut out = Vec::new();
    for sym in obj.symbols().chain(obj.dynamic_symbols()) {
        if !sym.is_definition() || sym.kind() != object::SymbolKind::Text {
            continue;
        }
        let Ok(name) = sym.name() else {
            continue;
        };
        if name.is_empty() {
            continue;
        }
        let raw_addr = sym.address();
        let (ctx, addr) = match isa {
            Isa::MipsO32 => (0, sign_extend_mips_selector(raw_addr)),
            Isa::Gba if (raw_addr & 1) != 0 => (1, raw_addr & !1),
            Isa::X86_64 | Isa::Gba => (0, raw_addr),
        };
        out.push((ctx, addr, sym.size(), name.to_string()));
    }
    out.sort_by_key(|(ctx, addr, _, _)| (*ctx, *addr));
    out.dedup_by(|a, b| a.0 == b.0 && a.1 == b.1);
    out
}

pub(super) fn is_loopback_endpoint(endpoint: &str) -> bool {
    endpoint
        .parse::<SocketAddr>()
        .is_ok_and(|addr| addr.ip().is_loopback() && addr.port() != 0)
}

pub(super) fn bounded_gdb_timeout(value: Option<u64>) -> Result<u64, String> {
    let ms = value.unwrap_or(DEFAULT_GDB_TIMEOUT_MS);
    if !(MIN_GDB_TIMEOUT_MS..=MAX_GDB_TIMEOUT_MS).contains(&ms) {
        return Err(format!("timeout_ms must be in {MIN_GDB_TIMEOUT_MS}..={MAX_GDB_TIMEOUT_MS}"));
    }
    Ok(ms)
}

const MAX_IMAGE_BYTES: usize = 512 << 20;

pub(super) fn read_regular_bounded(path: &Path) -> Result<Vec<u8>, String> {
    ir_core::io::read_file(path, MAX_IMAGE_BYTES).map_err(|e| format!("{}: {e}", path.display()))
}

fn sign_extend_mips_selector(raw: u64) -> u64 {
    if raw <= u64::from(u32::MAX) {
        i64::from(raw as u32 as i32) as u64
    } else {
        raw
    }
}

fn index_base(placement: ImagePlacement) -> Option<u64> {
    match placement {
        ImagePlacement::Elf64 { load_base, .. }
        | ImagePlacement::Pe32Plus { load_base, .. }
        | ImagePlacement::Cartridge { load_base } => Some(load_base),
        ImagePlacement::MappedBoot { entry, .. } => Some(entry),
        ImagePlacement::Unmapped => None,
    }
}

impl GdbTarget {
    pub(super) fn load_elf(path: &Path) -> Result<Self, String> {
        let bytes = read_regular_bounded(path)?;
        Self::from_elf_bytes(path, bytes)
    }

    pub(super) fn from_elf_bytes(path: &Path, bytes: Vec<u8>) -> Result<Self, String> {
        let obj = object::File::parse(&*bytes).map_err(|e| format!("{}: {e}", path.display()))?;
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let arch = obj.architecture();
        let (target, isa_flag, abi_flag, format_flag, elf_opt) = if arch == object::Architecture::X86_64 {
            // Probe header first so PIE ELFs use link-time base 0 matching raw ELF VAs and qOffsets:Text.
            let initial = elf::Executable::load(&bytes, None)?;
            let parsed = if initial.pie {
                elf::Executable::load(&bytes, Some(0))?
            } else {
                initial
            };
            (MachineTarget::X86_SYSV, "x86_64", "sysv", "elf", Some(parsed))
        } else if arch == object::Architecture::Mips {
            if obj.endianness() != Endianness::Big {
                return Err(format!("{}: only big-endian MIPS O32 ELF images are supported by GDB backend", path.display()));
            }
            (MachineTarget::MIPS_O32, "mips", "o32", "raw", None)
        } else if arch == object::Architecture::Arm {
            if obj.endianness() != Endianness::Little {
                return Err(format!("{}: only little-endian ARM/GBA ELF images are supported by GDB backend", path.display()));
            }
            (MachineTarget::GBA, "gba", "aapcs", "raw", None)
        } else {
            return Err(format!("unsupported GDB ELF architecture: {arch:?}"));
        };
        let mut exec_spans = Vec::new();
        let mut map_spans = Vec::new();
        for seg in obj.segments() {
            let (file_off, file_sz) = seg.file_range();
            let seg_size = seg.size();
            let seg_va = if arch == object::Architecture::Mips {
                sign_extend_mips_selector(seg.address())
            } else {
                seg.address()
            };
            if seg_size > 0 {
                map_spans.push(AddrSpan::new(seg_va, seg_size).map_err(|e| e.to_string())?);
            }
            let is_exec = matches!(
                seg.flags(),
                object::SegmentFlags::Elf { p_flags, .. }
                    if (p_flags & object::elf::PF_X) != object::elf::ProgramFlags(0)
            );
            if is_exec && file_sz > 0 {
                exec_spans.push(ExecSpanArg {
                    file_offset: file_off,
                    static_va: seg_va,
                    len: file_sz,
                });
            }
        }
        if exec_spans.is_empty() {
            return Err(format!("{}: ELF has no executable file-backed segments for attestation", path.display()));
        }
        let static_base = if obj.architecture() == object::Architecture::X86_64 {
            elf_opt.as_ref().map_or(0, |e| e.base)
        } else {
            map_spans.iter().map(|s| s.start).min().unwrap_or(exec_spans[0].static_va)
        };
        let symbol_names = collect_elf_symbol_names(&obj, target.profile().isa());
        Ok(Self {
            image_path: path.to_path_buf(),
            target,
            isa_flag,
            abi_flag,
            format_flag,
            static_base,
            sha1,
            effective_sha1: sha1,
            revision_id: ir_image::RevisionId::BASE,
            patch_static_base: None,
            patch_overlays: Vec::new(),
            exec_spans,
            map_spans,
            probe_spans: Vec::new(),
            reloc_dir64_specs: Vec::new(),
            elf: elf_opt,
            pe_exports: BTreeMap::new(),
            symbol_names,
            raw_bytes: bytes,
        })
    }

    pub(super) fn load_pe(path: &Path) -> Result<Self, String> {
        let bytes = read_regular_bounded(path)?;
        Self::from_pe_bytes(path, bytes)
    }

    pub(super) fn from_pe_bytes(path: &Path, bytes: Vec<u8>) -> Result<Self, String> {
        let parsed = pe::Executable::load(&bytes, None)?;
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let mut exec_spans = Vec::new();
        let mut reloc_dir64_specs = Vec::new();
        for m in parsed.mappings() {
            if m.len > 0 {
                exec_spans.push(ExecSpanArg {
                    file_offset: m.file_offset,
                    static_va: m.guest.pc,
                    len: m.len,
                });
                // Collect DIR64 relocation slots overlapping the sampled head/tail windows.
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
            .map(|(va, len)| AddrSpan::new(va, len).map_err(|e| e.to_string()))
            .collect::<Result<Vec<_>, _>>()?;
        if exec_spans.is_empty() {
            return Err(format!("{}: PE has no executable file-backed sections for attestation", path.display()));
        }
        let mut pe_exports = BTreeMap::new();
        let mut symbol_names = Vec::new();
        for exp in &parsed.exports {
            if let Some(name) = &exp.name
                && let pe::ExportTarget::Address(addr) = exp.target
            {
                pe_exports.insert(name.clone(), addr);
                // Attribute only exports inside executable mappings as `stop_function`
                // (data exports stay in `pe_exports` for watch/address resolution only).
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
            image_path: path.to_path_buf(),
            target: MachineTarget::X86_WIN64,
            isa_flag: "x86_64",
            abi_flag: "win64",
            format_flag: "pe",
            static_base: parsed.base(),
            sha1,
            effective_sha1: sha1,
            revision_id: ir_image::RevisionId::BASE,
            patch_static_base: None,
            patch_overlays: Vec::new(),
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

    pub(super) fn load_rom(path: &Path) -> Result<Self, String> {
        let bytes = read_regular_bounded(path)?;
        Self::from_rom_bytes(path, bytes)
    }

    pub(super) fn from_rom_bytes(path: &Path, bytes: Vec<u8>) -> Result<Self, String> {
        if bytes.is_empty() {
            return Err("ROM file is empty".into());
        }
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let len = (bytes.len() as u64).min(0x0200_0000);
        let map_span = AddrSpan::new(gba_image::ROM, len).map_err(|e| e.to_string())?;
        // Split immutable ROM spans around the Game Pak GPIO/RTC MMIO window
        // (0x0800_00c0..0x0800_0100) while keeping `map_spans` contiguous.
        let header_cap = gba_image::HEADER_END - gba_image::ROM;
        let foldable_off = gba_image::FOLDABLE_START - gba_image::ROM;
        let mut exec_spans = vec![ExecSpanArg {
            file_offset: 0,
            static_va: gba_image::ROM,
            len: len.min(header_cap),
        }];
        if len > foldable_off {
            exec_spans.push(ExecSpanArg {
                file_offset: foldable_off,
                static_va: gba_image::FOLDABLE_START,
                len: len - foldable_off,
            });
        }
        Ok(Self {
            image_path: path.to_path_buf(),
            target: MachineTarget::GBA,
            isa_flag: "gba",
            abi_flag: "aapcs",
            format_flag: "gba",
            static_base: gba_image::ROM,
            sha1,
            effective_sha1: sha1,
            revision_id: ir_image::RevisionId::BASE,
            patch_static_base: None,
            patch_overlays: Vec::new(),
            exec_spans,
            map_spans: vec![map_span],
            // Allow probing valid code inside the excluded 0x0800_00c0..0x0800_0100 window
            // (installing there downgrades `VerifiedAtStop` to `Unverified`).
            probe_spans: vec![map_span],
            reloc_dir64_specs: Vec::new(),
            elf: None,
            pe_exports: BTreeMap::new(),
            symbol_names: Vec::new(),
            raw_bytes: bytes,
        })
    }

    pub(super) fn load_n64(path: &Path) -> Result<Self, String> {
        let bytes = read_regular_bounded(path)?;
        Self::from_n64_bytes(path, bytes)
    }

    pub(super) fn from_n64_bytes(path: &Path, bytes: Vec<u8>) -> Result<Self, String> {
        let image = n64::Image::parse(bytes.clone())?;
        if image.order != n64::ByteOrder::Z64 {
            return Err(format!(
                "{}: GDB N64 attestation requires big-endian .z64 byte order (got {})",
                path.display(),
                image.order
            ));
        }
        let entry = image.entry.pc;
        let boot_len = (image.normalized.len().min(n64::BOOT_START + 0x10_0000) - n64::BOOT_START) as u64;
        let span = AddrSpan::new(entry, boot_len).map_err(|e| e.to_string())?;
        Ok(Self {
            image_path: path.to_path_buf(),
            target: MachineTarget::MIPS_O32,
            isa_flag: "mips",
            abi_flag: "o32",
            format_flag: "n64",
            static_base: entry,
            sha1: ImageDigest(image.sha1),
            effective_sha1: ImageDigest(image.sha1),
            revision_id: ir_image::RevisionId::BASE,
            patch_static_base: None,
            patch_overlays: Vec::new(),
            exec_spans: vec![ExecSpanArg {
                file_offset: n64::BOOT_START as u64,
                static_va: entry,
                len: boot_len,
            }],
            map_spans: vec![span],
            probe_spans: Vec::new(),
            reloc_dir64_specs: Vec::new(),
            elf: None,
            pe_exports: BTreeMap::new(),
            symbol_names: Vec::new(),
            raw_bytes: bytes,
        })
    }

    pub(super) fn symbolize_coord(&self, at: Coord) -> Option<(String, u64)> {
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

    pub(super) fn resolve_patch_file_offset(
        &self,
        addr: u64,
        len: u64,
        pe_parsed: Option<&pe::Executable>,
    ) -> Result<u64, String> {
        let end = addr
            .checked_add(len)
            .ok_or_else(|| format!("patch address {addr:#x} ({len}B) overflows"))?;
        match self.format_flag {
            "gba" => {
                let off = addr
                    .checked_sub(gba_image::ROM)
                    .ok_or_else(|| format!("GBA patch address {addr:#x} below ROM base"))?;
                let off_end = off
                    .checked_add(len)
                    .ok_or("GBA patch file offset overflow")?;
                if off_end > self.raw_bytes.len() as u64 {
                    return Err(format!("GBA patch at {addr:#x} ({len}B) past end of ROM"));
                }
                Ok(off)
            }
            "n64" => {
                let off = addr
                    .checked_sub(self.static_base)
                    .and_then(|delta| delta.checked_add(n64::BOOT_START as u64))
                    .ok_or_else(|| format!("N64 patch address {addr:#x} outside boot payload"))?;
                let off_end = off
                    .checked_add(len)
                    .ok_or("N64 patch file offset overflow")?;
                let boot_end = self.raw_bytes.len().min(n64::BOOT_START + 0x10_0000) as u64;
                if off_end > boot_end {
                    return Err(format!("N64 patch at {addr:#x} ({len}B) past end of boot payload"));
                }
                Ok(off)
            }
            "pe" => {
                if len == 0 {
                    return Err(format!("PE patch at {addr:#x} must be non-empty"));
                }
                // `object` is built without the `pe` feature; resolve contiguous file-backed
                // PE section offsets via `ir_image::pe::Executable` (reused across edit loop).
                let owned;
                let parsed = match pe_parsed {
                    Some(p) => p,
                    None => {
                        owned = pe::Executable::load(&self.raw_bytes, Some(self.static_base))?;
                        &owned
                    }
                };
                let pe_addr = addr
                    .checked_sub(self.static_base)
                    .and_then(|rva| rva.checked_add(parsed.base()))
                    .ok_or_else(|| format!("PE patch VA {addr:#x} outside parsed base {:#x}", parsed.base()))?;
                let pe_end = pe_addr
                    .checked_add(len)
                    .ok_or_else(|| format!("PE patch VA overflows at {pe_addr:#x}"))?;
                let in_single_section = parsed
                    .section_spans()
                    .into_iter()
                    .any(|(va, sz)| pe_addr >= va && pe_end <= va.saturating_add(sz));
                if in_single_section
                    && let Some(start_off) = parsed.file_offset_of(arch_common::StaticVa(pe_addr))
                    && let Some(last_off) = parsed.file_offset_of(arch_common::StaticVa(pe_end - 1))
                    && last_off.0.checked_sub(start_off.0) == Some(len - 1)
                {
                    return Ok(start_off.0);
                }
                Err(format!("PE patch at {addr:#x} ({len}B) does not lie inside a single file-backed section"))
            }
            _ => {
                let obj = object::File::parse(&*self.raw_bytes).map_err(|e| e.to_string())?;
                for seg in obj.segments() {
                    let (file_off, file_sz) = seg.file_range();
                    if file_sz == 0 {
                        continue;
                    }
                    let va = if self.target.profile().isa() == Isa::MipsO32 {
                        sign_extend_mips_selector(seg.address())
                    } else {
                        seg.address()
                    };
                    let va_end = va.saturating_add(file_sz);
                    if addr >= va && end <= va_end {
                        return Ok(file_off + (addr - va));
                    }
                }
                Err(format!("ELF patch at {addr:#x} ({len}B) does not lie inside a single file-backed segment"))
            }
        }
    }

    /// Overlay a validated `ImageRevision` onto expected remote attestation bytes
    /// without touching the original binary on disk.
    pub(super) fn apply_revision(&mut self, rev: &ImageRevision) -> Result<(), String> {
        if !rev.is_patched() {
            return Ok(());
        }
        let base_hex = self.sha1.to_string();
        if rev.base_sha1() != base_hex {
            return Err(format!(
                "patch revision {} base SHA-1 {} does not match GDB image {base_hex}",
                rev.revision_id().short(),
                rev.base_sha1()
            ));
        }
        let patch_base = rev.admitted_image().load_base();
        let use_patch_base = !matches!(self.format_flag, "gba" | "n64") && patch_base != self.static_base;
        let pe_parsed = if self.format_flag == "pe" {
            let req = if use_patch_base { Some(patch_base) } else { None };
            Some(pe::Executable::load(&self.raw_bytes, req)?)
        } else {
            None
        };
        let mut overlays = Vec::with_capacity(rev.patches().edits().len());
        for edit in rev.patches().edits() {
            if edit.len() > MAX_ARGV_PATCH_BYTES {
                return Err(format!(
                    "patch edit at {:#x} ({}B) exceeds GDB CLI overlay transport limit ({MAX_ARGV_PATCH_BYTES}B)",
                    edit.addr(),
                    edit.len()
                ));
            }
            let span_va = if use_patch_base {
                edit.addr()
                    .checked_sub(patch_base)
                    .and_then(|rva| rva.checked_add(self.static_base))
                    .ok_or_else(|| format!("patch edit VA {:#x} outside revision static base {patch_base:#x}", edit.addr()))?
            } else {
                edit.addr()
            };
            let span_end_va = span_va
                .checked_add(edit.len() as u64)
                .ok_or_else(|| format!("patch edit translated VA overflows at {span_va:#x}"))?;
            let file_offset = self.resolve_patch_file_offset(span_va, edit.len() as u64, pe_parsed.as_ref())?;
            let file_end = file_offset + edit.len() as u64;
            if let Some(pe) = pe_parsed.as_ref()
                && !pe.dir64_relocs_in(edit.addr(), edit.len() as u64).is_empty()
            {
                return Err(format!(
                    "patch edit at {:#x} overlaps PE DIR64 relocation slot",
                    edit.addr()
                ));
            }
            for &(reloc_off, _, backed) in &self.reloc_dir64_specs {
                let reloc_end = reloc_off.saturating_add(u64::from(backed));
                if file_offset < reloc_end && reloc_off < file_end {
                    return Err(format!(
                        "patch edit at {:#x} overlaps PE DIR64 relocation slot at file offset {reloc_off:#x}",
                        edit.addr()
                    ));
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
                        return Err(format!(
                            "patch edit at {:#x} straddles GDB executable span {:#x}..{span_end:#x}",
                            edit.addr(),
                            span.static_va
                        ));
                    }
                    let expected_off = span.file_offset + (span_va - span.static_va);
                    if file_offset != expected_off {
                        return Err(format!(
                            "patch edit file offset mismatch at {:#x}: expected {expected_off:#x}, got {file_offset:#x}",
                            edit.addr()
                        ));
                    }
                    matched_span = true;
                } else if file_hit {
                    return Err(format!(
                        "patch edit at {:#x} aliases executable span file offset {:#x}..{span_file_end:#x}",
                        edit.addr(),
                        span.file_offset
                    ));
                }
            }
            if !matched_span {
                return Err(format!(
                    "patch edit at {:#x} ({}B) lies outside attested GDB executable spans",
                    edit.addr(),
                    edit.len()
                ));
            }
            let raw = self
                .raw_bytes
                .get(file_offset as usize..file_end as usize)
                .ok_or_else(|| format!("patch edit at {:#x} past end of image", edit.addr()))?;
            if raw != edit.original() {
                return Err(format!("patch edit original byte mismatch at {:#x}", edit.addr()));
            }
            overlays.push(PatchOverlayArg {
                static_va: edit.addr(),
                file_offset,
                original: edit.original().to_vec(),
                replacement: edit.replacement().to_vec(),
            });
        }
        let eff: ImageDigest = rev.effective_sha1().parse().map_err(|e: ir_protocol::RuntimeError| e.to_string())?;
        self.effective_sha1 = eff;
        self.revision_id = rev.revision_id();
        self.patch_static_base = use_patch_base.then_some(patch_base);
        self.patch_overlays = overlays;
        Ok(())
    }

    pub(super) fn expected_contract(&self) -> Result<ImageContract, String> {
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

    #[allow(clippy::too_many_arguments)]
    pub(super) fn command(
        &self,
        adapter: &Path,
        endpoint: &str,
        runtime_base: Option<u64>,
        timeout_ms: u64,
        max_events: usize,
        on_close: &str,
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
            .arg(on_close);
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
                    hex_lower(&ov.original),
                    hex_lower(&ov.replacement),
                ));
            }
        }
        cmd
    }

    fn verify_index(&self, session: &WorkspaceSession) -> Result<(), String> {
        let c = &session.header().semantic_contract;
        if !self.revision_id.is_base() {
            return Err(format!(
                "cannot use --index with patched GDB revision {}; the index describes base image {}. Omit --index to probe this revision",
                self.revision_id.short(),
                c.sha1
            ));
        }
        if c.sha1 != self.effective_sha1.to_string() {
            return Err(format!(
                "--index SHA-1 {} does not match bound GDB image {}",
                c.sha1, self.effective_sha1
            ));
        }
        let expected_isa = self.target.profile().isa().as_str();
        let expected_abi = self.target.abi_id().as_str();
        if c.isa != expected_isa || c.abi != expected_abi {
            return Err(format!(
                "--index target ({}/{}) does not match bound GDB target ({expected_isa}/{expected_abi})",
                c.isa, c.abi
            ));
        }
        if self.format_flag == "n64"
            && let ImagePlacement::MappedBoot { memory, .. } = c.placement
            && memory != ir_index::BootMemory::ImmutablePayload
        {
            return Err("GDB N64 --index requires an ImmutablePayload boot contract (Mutable boot memory is not attested)".into());
        }
        Ok(())
    }

    fn resolve_coord(&self, selector: &str, index: Option<&mut WorkspaceSession>) -> Result<Coord, String> {
        if let Some(hex) = selector.strip_prefix("0x").or_else(|| selector.strip_prefix("0X")) {
            let raw = u64::from_str_radix(hex, 16)
                .map_err(|_| format!("invalid hex address {selector:?}"))?;
            let addr = if self.target.profile().isa() == Isa::MipsO32 {
                sign_extend_mips_selector(raw)
            } else {
                raw
            };
            return Ok(Coord { context: 0, addr });
        }
        if let Some(&addr) = self.pe_exports.get(selector) {
            return Ok(Coord { context: 0, addr });
        }
        if self.format_flag != "pe" && let Ok(obj) = object::File::parse(&*self.raw_bytes) {
            for sym in obj.symbols().chain(obj.dynamic_symbols()) {
                if sym.is_definition() && sym.name().ok() == Some(selector) {
                    let addr = if self.target.profile().isa() == Isa::MipsO32 {
                        sign_extend_mips_selector(sym.address())
                    } else {
                        sym.address()
                    };
                    return Ok(Coord { context: 0, addr });
                }
            }
        }
        if let Some(session) = index {
            self.verify_index(session)?;
            let idx_base = index_base(session.header().semantic_contract.placement)
                .ok_or("--index lacks placement base for GDB coordinate translation")?;
            let at = ir_workbench::coord_from_pc(session.select_entry(selector, None)?);
            let rva = at
                .addr
                .checked_sub(idx_base)
                .ok_or_else(|| format!("index coordinate {:#x} precedes index base {idx_base:#x}", at.addr))?;
            let addr = self
                .static_base
                .checked_add(rva)
                .ok_or("translated GDB coordinate overflow")?;
            return Ok(Coord { context: at.context, addr });
        }
        Err(format!("cannot resolve GDB selector {selector:?}; use a 0x address, an exact ELF symbol or a PE export name"))
    }

    fn parse_watch(
        &self,
        s: &str,
        runtime_base: Option<u64>,
        index: Option<&mut WorkspaceSession>,
    ) -> Result<(ProbeSpec, bool), String> {
        let (s, mode) = if let Some(rest) = s.strip_suffix(":break") {
            (rest, ProbeMode::Break)
        } else {
            (s, ProbeMode::Stream)
        };
        let (s, access) = if let Some(rest) = s.strip_suffix(":rw") {
            (rest, AccessKind::ReadWrite)
        } else if let Some(rest) = s.strip_suffix(":r") {
            (rest, AccessKind::Read)
        } else {
            (s.strip_suffix(":w").unwrap_or(s), AccessKind::Write)
        };
        let (sel, len_s) = s
            .rsplit_once(':')
            .ok_or_else(|| format!("invalid GDB watch {s:?}; expected ADDR_OR_SYMBOL:LEN[:r|w|rw][:break]"))?;
        let len: u32 = len_s
            .parse()
            .ok()
            .filter(|&n| n > 0 && n <= 65_536)
            .ok_or_else(|| format!("watch length must be in 1..=65536 bytes (decimal), got {len_s:?}"))?;
        let mut coord = self.resolve_coord(sel, index)?;
        let is_raw_hex = sel.starts_with("0x") || sel.starts_with("0X");
        let relocatable = !is_raw_hex && runtime_base.is_none();
        if !is_raw_hex && let Some(rb) = runtime_base {
            let slide = rb.wrapping_sub(self.static_base);
            coord.addr = coord.addr.wrapping_add(slide);
        }
        let span = AddrSpan::new(coord.addr, u64::from(len)).map_err(|e| e.to_string())?;
        // GDB RSP watchpoints do not expose decoded written bytes (`Projection::WriteDelta`).
        Ok((
            ProbeSpec {
                trigger: Trigger::MemAccess { span, access },
                projections: Vec::new(),
                mode,
            },
            relocatable,
        ))
    }

    fn parse_probe(
        &self,
        s: &str,
        runtime_base: Option<u64>,
        index: Option<&mut WorkspaceSession>,
    ) -> Result<(ProbeSpec, bool), String> {
        let (kind, rest) = s
            .split_once(':')
            .ok_or_else(|| format!("probe requires KIND:SELECTOR: {s:?}"))?;
        if kind == "watch" {
            return self.parse_watch(rest, runtime_base, index);
        }
        let mut parts = rest.split(':');
        let selector = parts.next().filter(|p| !p.is_empty()).ok_or("GDB probe requires a symbol or 0x address after the probe kind")?;
        let mut coord = self.resolve_coord(selector, index)?;
        let mut projections = Vec::new();
        let mut transfer_kind = TransferKind::IndirectCall;
        let mut mode = ProbeMode::Stream;
        for modifier in parts {
            match modifier {
                "arm" if self.target.profile().isa() == Isa::Gba => coord.context = 0,
                "thumb" if self.target.profile().isa() == Isa::Gba => coord.context = 1,
                "break" => mode = ProbeMode::Break,
                "jump" if kind == "transfer" => transfer_kind = TransferKind::IndirectJump,
                "direct" if kind == "transfer" => transfer_kind = TransferKind::DirectCall,
                "call" if kind == "transfer" => transfer_kind = TransferKind::IndirectCall,
                m if m.starts_with("regs=") => {
                    let names = &m[5..];
                    let mut regs = Vec::new();
                    for name in names.split(',') {
                        let reg = (0..68)
                            .map(ir_core::ast::RegId)
                            .find(|&r| self.target.bank().name(r) == Some(name))
                            .ok_or_else(|| format!("unknown register {name:?} for {}", self.target.profile().isa()))?;
                        regs.push(reg);
                    }
                    projections.push(Projection::Regs(regs));
                }
                other => return Err(format!("unsupported GDB probe modifier {other:?} in {s:?}; use :break or :regs=REG,..., :arm/:thumb for ARM, and :call/:jump/:direct for transfers")),
            }
        }
        let trigger = match kind {
            "exec" => Trigger::Exec(coord),
            "call" => Trigger::CallBoundary(coord),
            "transfer" => {
                projections.push(Projection::TransferTarget);
                Trigger::Transfer {
                    at: coord,
                    kind: transfer_kind,
                }
            }
            other => return Err(format!("unknown GDB probe kind {other:?}; expected exec, call, transfer or watch")),
        };
        Ok((
            ProbeSpec {
                trigger,
                projections,
                mode,
            },
            false,
        ))
    }
}

fn relocate_watch_spec(mut spec: ProbeSpec, relocatable: bool, static_base: u64, runtime_base: u64) -> Result<ProbeSpec, String> {
    if relocatable
        && let Trigger::MemAccess { ref mut span, .. } = spec.trigger
    {
        let slide = runtime_base.wrapping_sub(static_base);
        *span = AddrSpan::new(span.start.wrapping_add(slide), span.len).map_err(|e| e.to_string())?;
    }
    Ok(spec)
}

pub(super) struct GdbRunArgs {
    pub endpoint: String,
    pub runtime_base: Option<u64>,
    pub timeout_ms: Option<u64>,
    pub on_close: String,
    pub adapter: Option<PathBuf>,
    pub allow_unverified: bool,
}

pub(super) fn run_probe(
    target: &GdbTarget,
    gdb: &GdbRunArgs,
    mut index: Option<&mut WorkspaceSession>,
    observe: ObserveArgs,
    trace_out: Option<&str>,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    if let Some(session) = index.as_deref() {
        target.verify_index(session)?;
    }
    let pinned_trace = trace_out
        .map(|path| {
            let inputs: Vec<(&str, &Path)> = vec![("input image", target.image_path.as_path())];
            ir_core::io::prepare_outputs(
                &[("--trace-out", Path::new(path), ir_core::io::WritePolicy::CreateNew)],
                &inputs,
            )
            .map(|mut v| v.pop().expect("one output"))
        })
        .transpose()?;
    // Parse and validate every probe and watch BEFORE launching the adapter (especially for --on-close kill).
    let mut specs = Vec::new();
    for raw in &observe.probes {
        specs.push(target.parse_probe(raw, gdb.runtime_base, index.as_deref_mut())?);
    }
    for raw in &observe.watches {
        specs.push(target.parse_watch(raw, gdb.runtime_base, index.as_deref_mut())?);
    }
    if specs.len() > MAX_PROBES {
        return Err(format!("probe count {} exceeds {MAX_PROBES}", specs.len()));
    }
    let timeout_ms = bounded_gdb_timeout(gdb.timeout_ms)?;
    let max_events = bounded(observe.max_events, 1024, MAX_EVENTS, "max_events")?;
    let adapter = locate_named("ir-gdb-adapter", "CUSTOM_IR_GDB_ADAPTER", gdb.adapter.as_deref())?;
    let expected = target.expected_contract()?;
    let cmd = target.command(
        &adapter,
        &gdb.endpoint,
        gdb.runtime_base,
        timeout_ms,
        max_events,
        &gdb.on_close,
        gdb.allow_unverified,
    );
    let deadline = Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS);
    let mut proc = AdapterProcess::start_command(cmd, deadline, &expected).map_err(|e| e.to_string())?;
    let negotiated_base = proc.machine().contract().placement.runtime_base;
    for (spec, reloc) in specs {
        let spec = relocate_watch_spec(spec, reloc, target.static_base, negotiated_base)?;
        proc.machine().install(spec).map_err(|e| e.to_string())?;
    }
    proc.set_deadline(Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS));
    let stop = proc.machine().run(RunUntil::Exit).map_err(|e| e.to_string())?;
    let events = proc.machine().drain_events().map_err(|e| e.to_string())?;
    let contract = proc.machine().contract().clone();
    let attestation = proc.machine().attestation();
    let objects = proc.machine().loaded_objects().to_vec();
    let (reaped, exit_ok, stderr_tail) = proc.close_and_reap_report();
    if !reaped || !exit_ok {
        return Err(format!(
            "GDB adapter cleanup failed (reaped={reaped}, clean_exit={exit_ok}): {}; check the target and any remaining breakpoints or watches before resuming",
            stderr_tail.as_deref().unwrap_or("unknown error")
        ));
    }
    let recording = Recording::with_attestation(contract, attestation, objects, events, stop, TruncationReason::EventLimit);
    if let Some(pinned) = pinned_trace {
        let text = ir_workbench::to_ir_trace_v2_json(&recording).map_err(|e| format!("GDB probe finished but --trace-out was not written: {e}; export requires fully verified code at a live stop before exit"))?;
        pinned.write_atomic_with(|w| writeln!(w, "{text}"))?;
    }
    if let Some(elf) = target.elf.as_ref() {
        render::write_probe(&recording, elf, format, out)
    } else {
        render::write_probe_with(&recording, &|at| target.symbolize_coord(at), format, out)
    }
}

pub(super) fn run_diverge(
    target: &GdbTarget,
    gdb: &GdbRunArgs,
    mut index: Option<&mut WorkspaceSession>,
    observe: ObserveArgs,
    endpoint_b: &str,
    format: Format,
    out: &mut impl Write,
) -> Result<(), String> {
    if let Some(session) = index.as_deref() {
        target.verify_index(session)?;
    }
    let timeout_ms = bounded_gdb_timeout(gdb.timeout_ms)?;
    let max_events = bounded(observe.max_events, 1024, MAX_EVENTS, "max_events")?;
    let adapter = locate_named("ir-gdb-adapter", "CUSTOM_IR_GDB_ADAPTER", gdb.adapter.as_deref())?;
    let expected = target.expected_contract()?;
    let mut specs = Vec::new();
    for raw in &observe.probes {
        specs.push(target.parse_probe(raw, gdb.runtime_base, index.as_deref_mut())?);
    }
    for raw in &observe.watches {
        specs.push(target.parse_watch(raw, gdb.runtime_base, index.as_deref_mut())?);
    }
    if specs.len() > MAX_PROBES {
        return Err(format!("probe count {} exceeds {MAX_PROBES}", specs.len()));
    }
    let collect = |ep: &str| -> Result<Recording, String> {
        let cmd = target.command(&adapter, ep, gdb.runtime_base, timeout_ms, max_events, &gdb.on_close, gdb.allow_unverified);
        let deadline = Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS);
        let mut proc = AdapterProcess::start_command(cmd, deadline, &expected).map_err(|e| e.to_string())?;
        let negotiated_base = proc.machine().contract().placement.runtime_base;
        for (spec, reloc) in &specs {
            let spec = relocate_watch_spec(spec.clone(), *reloc, target.static_base, negotiated_base)?;
            proc.machine().install(spec).map_err(|e| e.to_string())?;
        }
        proc.set_deadline(Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS));
        let stop = proc.machine().run(RunUntil::Exit).map_err(|e| e.to_string())?;
        let events = proc.machine().drain_events().map_err(|e| e.to_string())?;
        let contract = proc.machine().contract().clone();
        let attestation = proc.machine().attestation();
        let objects = proc.machine().loaded_objects().to_vec();
        let (reaped, exit_ok, stderr_tail) = proc.close_and_reap_report();
        if !reaped || !exit_ok {
            return Err(format!(
                "GDB adapter cleanup failed (reaped={reaped}, clean_exit={exit_ok}): {}; check the target and any remaining breakpoints or watches before resuming",
                stderr_tail.as_deref().unwrap_or("unknown error")
            ));
        }
        Ok(Recording::with_attestation(contract, attestation, objects, events, stop, TruncationReason::EventLimit))
    };
    let rec_a = collect(&gdb.endpoint).map_err(|e| format!("GDB run A at {} failed: {e}", gdb.endpoint))?;
    let rec_b = collect(endpoint_b).map_err(|e| format!("GDB run A finished but run B at {endpoint_b} failed: {e}"))?;
    let comparison = ir_runtime::engines::find_divergence(&rec_a, &rec_b);
    let divergence = match comparison {
        ir_runtime::engines::Comparison::Diverged(d) => Some(d),
        ir_runtime::engines::Comparison::Equal => None,
        ir_runtime::engines::Comparison::Inconclusive(reason) => {
            return Err(format!("GDB comparison is inconclusive: {reason:?} reached before a difference was established; narrow the probes or increase --max-events"));
        }
    };
    let event_a = divergence.and_then(|d| rec_a.events.get(d.raw_index_a.unwrap_or(d.index)).cloned());
    let event_b = divergence.and_then(|d| rec_b.events.get(d.raw_index_b.unwrap_or(d.index)).cloned());
    let run = DivergeRun {
        arch: target.target,
        divergence,
        events_a: rec_a.events.len(),
        events_b: rec_b.events.len(),
        stop_a: rec_a.stop,
        stop_b: rec_b.stop,
        event_a,
        event_b,
    };
    if let Some(elf) = target.elf.as_ref() {
        render::write_divergence(&run, elf, format, out)
    } else {
        render::write_divergence_with(&run, &|at| target.symbolize_coord(at), format, out)
    }
}

pub(super) fn run_return_check(
    target: &GdbTarget,
    gdb: &GdbRunArgs,
    entry_selector: &str,
    force_arm: bool,
    force_thumb: bool,
    format: Format,
    out: &mut impl Write,
) -> Result<std::process::ExitCode, String> {
    if force_arm && force_thumb {
        return Err("pass at most one of --arm or --thumb".into());
    }
    if (force_arm || force_thumb) && target.target.profile().isa() != Isa::Gba {
        return Err("--arm/--thumb apply only to ARM/GBA targets".into());
    }
    let timeout_ms = bounded_gdb_timeout(gdb.timeout_ms)?;
    let adapter = locate_named("ir-gdb-adapter", "CUSTOM_IR_GDB_ADAPTER", gdb.adapter.as_deref())?;
    let expected = target.expected_contract()?;
    let mut entry = target.resolve_coord(entry_selector, None)?;
    if force_arm {
        entry.context = 0;
    } else if force_thumb {
        entry.context = 1;
    }
    target
        .target
        .pc(ir_core::ast::ContextId(entry.context), entry.addr)
        .map_err(|e| format!("invalid entry coordinate for {}: {e}", target.target.profile().isa()))?;
    let cmd = target.command(
        &adapter,
        &gdb.endpoint,
        gdb.runtime_base,
        timeout_ms,
        1024,
        &gdb.on_close,
        gdb.allow_unverified,
    );
    let deadline = Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS);
    let mut proc = AdapterProcess::start_command(cmd, deadline, &expected).map_err(|e| e.to_string())?;
    let id = proc
        .machine()
        .install(ProbeSpec {
            trigger: Trigger::Exec(entry),
            projections: vec![],
            mode: ProbeMode::Break,
        })
        .map_err(|e| e.to_string())?;
    proc.set_deadline(Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS));
    let hit = proc.machine().run(RunUntil::Trigger(id)).map_err(|e| e.to_string())?;
    let _ = proc.machine().remove(id);
    if hit.reason != StopReason::ProbeHit(id) {
        let _ = proc.close_and_reap_report();
        return Err(format!("GDB return check did not reach entry {:#x}: {:?}; check the target's starting point and the entry address", entry.addr, hit.reason));
    }
    proc.set_deadline(Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS));
    let ret_stop = proc.machine().run(RunUntil::Return(ReturnGoal::Abi)).map_err(|e| e.to_string())?;
    let (reaped, exit_ok, stderr_tail) = proc.close_and_reap_report();
    if !reaped || !exit_ok {
        return Err(format!(
            "GDB adapter cleanup failed (reaped={reaped}, clean_exit={exit_ok}): {}; check the target and any remaining breakpoints or watches before resuming",
            stderr_tail.as_deref().unwrap_or("unknown error")
        ));
    }
    let status = match ret_stop.reason {
        StopReason::Returned(_) => "Returned",
        StopReason::StepLimit
        | StopReason::ProbeHit(_)
        | StopReason::Exited(_)
        | StopReason::Fault(_)
        | StopReason::ExternalBoundary(_)
        | StopReason::MissingMemorySpan(_)
        | StopReason::Interrupted
        | StopReason::SignalStop(_) => "StoppedAtBoundary",
    };
    if format == Format::Json {
        writeln!(
            out,
            "{}",
            serde_json::json!({
                "mode": "return_boundary_only",
                "status": status,
                "entry": format!("{:#x}", entry.addr),
                "context": entry.context,
                "stop": render::stop(target.target, ret_stop.reason),
            })
        )
        .map_err(|e| e.to_string())?;
    } else {
        writeln!(out, "GDB return_boundary_only {status} for {:#x}", entry.addr).map_err(|e| e.to_string())?;
    }
    Ok(if status == "Returned" {
        std::process::ExitCode::SUCCESS
    } else {
        std::process::ExitCode::from(2)
    })
}
