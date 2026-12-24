//! GDB RSP runtime orchestration over the out-of-process `ir-gdb-adapter` (`IRPB v7`).

use std::{
    collections::BTreeMap,
    io::Write,
    net::SocketAddr,
    path::{Path, PathBuf},
    process::Command,
    time::{Duration, Instant},
};

use arch_common::{Isa, MachineTarget};
use ir_image::{elf, n64, pe};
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

pub(super) struct GdbTarget {
    pub image_path: PathBuf,
    pub target: MachineTarget,
    pub isa_flag: &'static str,
    pub abi_flag: &'static str,
    pub format_flag: &'static str,
    pub static_base: u64,
    pub sha1: ImageDigest,
    pub exec_spans: Vec<ExecSpanArg>,
    pub map_spans: Vec<AddrSpan>,
    pub probe_spans: Vec<AddrSpan>,
    pub reloc_dir64_specs: Vec<(u64, u64, u8)>,
    pub elf: Option<elf::Executable>,
    pub pe_exports: BTreeMap<String, u64>,
    pub raw_bytes: Vec<u8>,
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
        Ok(Self {
            image_path: path.to_path_buf(),
            target,
            isa_flag,
            abi_flag,
            format_flag,
            static_base,
            sha1,
            exec_spans,
            map_spans,
            probe_spans: Vec::new(),
            reloc_dir64_specs: Vec::new(),
            elf: elf_opt,
            pe_exports: BTreeMap::new(),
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
        for exp in &parsed.exports {
            if let Some(name) = &exp.name
                && let pe::ExportTarget::Address(addr) = exp.target
            {
                pe_exports.insert(name.clone(), addr);
            }
        }
        Ok(Self {
            image_path: path.to_path_buf(),
            target: MachineTarget::X86_WIN64,
            isa_flag: "x86_64",
            abi_flag: "win64",
            format_flag: "pe",
            static_base: parsed.base(),
            sha1,
            exec_spans,
            map_spans,
            probe_spans: Vec::new(),
            reloc_dir64_specs,
            elf: None,
            pe_exports,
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
            exec_spans,
            map_spans: vec![map_span],
            // Allow probing valid code inside the excluded 0x0800_00c0..0x0800_0100 window
            // (installing there downgrades `VerifiedAtStop` to `Sampled`).
            probe_spans: vec![map_span],
            reloc_dir64_specs: Vec::new(),
            elf: None,
            pe_exports: BTreeMap::new(),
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
            raw_bytes: bytes,
        })
    }

    pub(super) fn expected_contract(&self) -> Result<ImageContract, String> {
        Ok(ImageContract {
            target: self.target,
            sha1: self.sha1,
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
        cmd
    }

    fn verify_index(&self, session: &WorkspaceSession) -> Result<(), String> {
        let c = &session.header().semantic_contract;
        if c.sha1 != self.sha1.to_string() {
            return Err(format!(
                "--index SHA-1 {} does not match bound GDB image {}",
                c.sha1, self.sha1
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
        if let Ok(obj) = object::File::parse(&*self.raw_bytes) {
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
        Err(format!("cannot resolve GDB probe selector {selector:?}"))
    }

    fn parse_watch(
        &self,
        s: &str,
        runtime_base: Option<u64>,
        index: Option<&mut WorkspaceSession>,
    ) -> Result<(ProbeSpec, bool), String> {
        let (s, access) = if let Some(rest) = s.strip_suffix(":rw") {
            (rest, AccessKind::ReadWrite)
        } else if let Some(rest) = s.strip_suffix(":r") {
            (rest, AccessKind::Read)
        } else {
            (s.strip_suffix(":w").unwrap_or(s), AccessKind::Write)
        };
        let (sel, len_s) = s
            .rsplit_once(':')
            .ok_or_else(|| format!("watch requires ADDR_OR_SYMBOL:LEN[:r|w|rw]: {s:?}"))?;
        let len: u32 = len_s
            .parse()
            .ok()
            .filter(|&n| n > 0 && n <= 65_536)
            .ok_or_else(|| format!("watch length must be in 1..=65536, got {len_s:?}"))?;
        let mut coord = self.resolve_coord(sel, index)?;
        let is_raw_hex = sel.starts_with("0x") || sel.starts_with("0X");
        let relocatable = !is_raw_hex && runtime_base.is_none();
        if !is_raw_hex && let Some(rb) = runtime_base {
            let slide = rb.wrapping_sub(self.static_base);
            coord.addr = coord.addr.wrapping_add(slide);
        }
        let span = AddrSpan::new(coord.addr, u64::from(len)).map_err(|e| e.to_string())?;
        let projections = if access.writes() {
            vec![Projection::WriteDelta]
        } else {
            Vec::new()
        };
        Ok((
            ProbeSpec {
                trigger: Trigger::MemAccess { span, access },
                projections,
                mode: ProbeMode::Stream,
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
        let selector = parts.next().filter(|p| !p.is_empty()).ok_or("probe missing selector")?;
        let mut coord = self.resolve_coord(selector, index)?;
        let mut projections = Vec::new();
        let mut transfer_kind = TransferKind::IndirectCall;
        for modifier in parts {
            match modifier {
                "arm" if self.target.profile().isa() == Isa::Gba => coord.context = 0,
                "thumb" if self.target.profile().isa() == Isa::Gba => coord.context = 1,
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
                other => return Err(format!("unsupported GDB probe modifier {other:?}")),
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
            other => return Err(format!("unknown probe kind {other:?}")),
        };
        Ok((
            ProbeSpec {
                trigger,
                projections,
                mode: ProbeMode::Stream,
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
    let _ = proc.close_and_reap();
    let recording = Recording::with_attestation(contract, attestation, objects, events, stop, TruncationReason::EventLimit);
    if let Some(path) = trace_out {
        let text = ir_workbench::to_ir_trace_v2_json(&recording).map_err(|e| e.to_string())?;
        let mut file = std::fs::OpenOptions::new()
            .create_new(true)
            .write(true)
            .open(path)
            .map_err(|e| format!("{path}: {e}"))?;
        writeln!(file, "{text}").map_err(|e| e.to_string())?;
    }
    if let Some(elf) = target.elf.as_ref() {
        render::write_probe(&recording, elf, format, out)
    } else {
        render::write_probe_with(&recording, &|_| None, format, out)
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
        let _ = proc.close_and_reap();
        Ok(Recording::with_attestation(contract, attestation, objects, events, stop, TruncationReason::EventLimit))
    };
    let rec_a = collect(&gdb.endpoint)?;
    let rec_b = collect(endpoint_b)?;
    let comparison = ir_runtime::engines::find_divergence(&rec_a, &rec_b);
    let divergence = match comparison {
        ir_runtime::engines::Comparison::Diverged(d) => Some(d),
        ir_runtime::engines::Comparison::Equal => None,
        ir_runtime::engines::Comparison::Inconclusive(reason) => {
            return Err(format!("{reason:?} reached before divergence could be decided"));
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
        render::write_divergence_with(&run, &|_| None, format, out)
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
        let _ = proc.close_and_reap();
        return Err(format!("did not reach entry {:#x}: {:?}", entry.addr, hit.reason));
    }
    proc.set_deadline(Instant::now() + Duration::from_millis(timeout_ms + GDB_INTERRUPT_CUSHION_MS));
    let ret_stop = proc.machine().run(RunUntil::Return(ReturnGoal::Abi)).map_err(|e| e.to_string())?;
    let _ = proc.close_and_reap();
    let status = match ret_stop.reason {
        StopReason::Returned(_) => "Returned",
        StopReason::StepLimit
        | StopReason::ProbeHit(_)
        | StopReason::Exited(_)
        | StopReason::Fault(_)
        | StopReason::ExternalBoundary(_)
        | StopReason::MissingMemorySpan(_)
        | StopReason::Interrupted => "StoppedAtBoundary",
    };
    if format == Format::Json {
        writeln!(
            out,
            "{}",
            serde_json::json!({
                "status": status,
                "entry": format!("{:#x}", entry.addr),
                "context": entry.context,
                "stop": render::stop(target.target, ret_stop.reason),
            })
        )
        .map_err(|e| e.to_string())?;
    } else {
        writeln!(out, "GDB {status} for {:#x}", entry.addr).map_err(|e| e.to_string())?;
    }
    Ok(if status == "Returned" {
        std::process::ExitCode::SUCCESS
    } else {
        std::process::ExitCode::from(2)
    })
}
