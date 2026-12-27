//! GDB RSP CLI runtime wrapper delegating session/collection/return-check orchestration to `ir-sdk::live::gdb`.

use std::{
    collections::BTreeMap,
    io::Write,
    path::{Path, PathBuf},
};

use arch_common::{Isa, MachineTarget};
use ir_image::{AdmissionPolicy, ImageRevision, RevisionId, elf};
use ir_index::{ImagePlacement, WorkspaceSession};
use ir_protocol::{
    AccessKind, AddrSpan, Coord, ImageDigest, ProbeMode, ProbeSpec, Projection, StopReason,
    TransferKind, Trigger,
};
use ir_sdk::{
    live::{
        gdb::{
            GdbClosePolicy, GdbExecSpan, GdbProbeAddressMode, GdbProbeSpec, GdbTargetSpec,
            GdbVerificationPolicy, bounded_gdb_timeout as sdk_bounded_timeout,
            collect_gdb_recording, gdb_return_check,
        },
        process::{GDB_ADAPTER, GDB_ADAPTER_ENV},
    },
    program::Program,
    target::{Elf64, Gba, N64, Pe64},
};
use object::{Endianness, Object, ObjectSegment, ObjectSymbol};

use crate::format::Format;

use super::{DivergeRun, MAX_EVENTS, MAX_PROBES, ObserveArgs, bounded, process::locate_named, render};

pub(super) struct GdbTarget {
    pub spec: GdbTargetSpec,
    pub format_flag: &'static str,
    pub elf: Option<std::sync::Arc<elf::Executable>>,
    pub raw_bytes: Vec<u8>,
}

fn sign_extend_mips_selector(raw: u64) -> u64 {
    if raw <= u64::from(u32::MAX) {
        i64::from(raw as u32 as i32) as u64
    } else {
        raw
    }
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

pub(super) fn bounded_gdb_timeout(value: Option<u64>) -> Result<u64, String> {
    sdk_bounded_timeout(value).map_err(|e| e.to_string())
}

const MAX_IMAGE_BYTES: usize = 512 << 20;

pub(super) fn read_regular_bounded(path: &Path) -> Result<Vec<u8>, String> {
    ir_core::io::read_file(path, MAX_IMAGE_BYTES).map_err(|e| format!("{}: {e}", path.display()))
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
        let arch = obj.architecture();
        if arch == object::Architecture::X86_64 {
            let program = Program::<Elf64>::from_elf_bytes(bytes.clone()).map_err(|e| e.to_string())?;
            let mut spec = GdbTargetSpec::from_elf(&program, path.to_path_buf()).map_err(|e| e.to_string())?;
            spec.symbol_names = collect_elf_symbol_names(&obj, Isa::X86_64);
            let elf_opt = spec.elf.clone();
            return Ok(Self {
                format_flag: spec.format_flag,
                spec,
                elf: elf_opt,
                raw_bytes: bytes,
            });
        }
        let (target, isa_flag, abi_flag) = if arch == object::Architecture::Mips {
            if obj.endianness() != Endianness::Big {
                return Err(format!(
                    "{}: only big-endian MIPS O32 ELF images are supported by GDB backend",
                    path.display()
                ));
            }
            (MachineTarget::MIPS_O32, "mips", "o32")
        } else if arch == object::Architecture::Arm {
            if obj.endianness() != Endianness::Little {
                return Err(format!(
                    "{}: only little-endian ARM/GBA ELF images are supported by GDB backend",
                    path.display()
                ));
            }
            (MachineTarget::GBA, "gba", "aapcs")
        } else {
            return Err(format!("unsupported GDB ELF architecture: {arch:?}"));
        };
        let sha1 = ImageDigest(arch_common::image_sha1(&bytes));
        let mut exec_spans = Vec::new();
        let mut load_file_spans = Vec::new();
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
            if file_sz > 0 {
                let span = GdbExecSpan {
                    file_offset: file_off,
                    static_va: seg_va,
                    len: file_sz,
                };
                load_file_spans.push(span.clone());
                let is_exec = matches!(
                    seg.flags(),
                    object::SegmentFlags::Elf { p_flags, .. }
                        if (p_flags & object::elf::PF_X) != object::elf::ProgramFlags(0)
                );
                if is_exec {
                    exec_spans.push(span);
                }
            }
        }
        if exec_spans.is_empty() {
            return Err(format!(
                "{}: ELF has no executable file-backed segments for attestation",
                path.display()
            ));
        }
        let static_base = map_spans
            .iter()
            .map(|s| s.start)
            .min()
            .unwrap_or(exec_spans[0].static_va);
        let symbol_names = collect_elf_symbol_names(&obj, target.profile().isa());
        let spec = GdbTargetSpec {
            image_path: path.to_path_buf(),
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
            symbol_names,
            raw_bytes: bytes.clone(),
        };
        Ok(Self {
            spec,
            format_flag: "raw",
            elf: None,
            raw_bytes: bytes,
        })
    }

    pub(super) fn load_pe(path: &Path) -> Result<Self, String> {
        let bytes = read_regular_bounded(path)?;
        let program = Program::<Pe64>::from_pe_bytes(bytes.clone()).map_err(|e| e.to_string())?;
        let spec = GdbTargetSpec::from_pe(&program, path.to_path_buf()).map_err(|e| e.to_string())?;
        Ok(Self {
            format_flag: spec.format_flag,
            spec,
            elf: None,
            raw_bytes: bytes,
        })
    }

    pub(super) fn load_rom(path: &Path) -> Result<Self, String> {
        let bytes = read_regular_bounded(path)?;
        let program = Program::<Gba>::from_gba_bytes(
            bytes.clone(),
            None,
            AdmissionPolicy::AllowRawCartridge,
        )
        .map_err(|e| e.to_string())?;
        let spec = GdbTargetSpec::from_gba(&program, path.to_path_buf()).map_err(|e| e.to_string())?;
        Ok(Self {
            format_flag: spec.format_flag,
            spec,
            elf: None,
            raw_bytes: bytes,
        })
    }

    pub(super) fn load_n64(path: &Path) -> Result<Self, String> {
        let bytes = read_regular_bounded(path)?;
        let program = Program::<N64>::from_n64_bytes(bytes.clone()).map_err(|e| e.to_string())?;
        let spec = GdbTargetSpec::from_n64(&program, path.to_path_buf()).map_err(|e| e.to_string())?;
        Ok(Self {
            format_flag: spec.format_flag,
            spec,
            elf: None,
            raw_bytes: bytes,
        })
    }

    pub(super) fn apply_revision(&mut self, rev: &ImageRevision) -> Result<(), String> {
        self.spec.apply_revision(rev).map_err(|e| e.to_string())
    }

    fn verify_index(&self, session: &WorkspaceSession) -> Result<(), String> {
        let c = &session.header().semantic_contract;
        if !self.spec.revision_id.is_base() {
            return Err(format!(
                "cannot use --index with patched GDB revision {}; the index describes base image {}. Omit --index to probe this revision",
                self.spec.revision_id.short(),
                c.sha1
            ));
        }
        if c.sha1 != self.spec.effective_sha1.to_string() {
            return Err(format!(
                "--index SHA-1 {} does not match bound GDB image {}",
                c.sha1, self.spec.effective_sha1
            ));
        }
        let expected_isa = self.spec.target.profile().isa().as_str();
        let expected_abi = self.spec.target.abi_id().as_str();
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
            return Err(
                "GDB N64 --index requires an ImmutablePayload boot contract (Mutable boot memory is not attested)".into(),
            );
        }
        Ok(())
    }

    fn resolve_coord(
        &self,
        selector: &str,
        index: Option<&mut WorkspaceSession>,
    ) -> Result<Coord, String> {
        if let Some(hex) = selector.strip_prefix("0x").or_else(|| selector.strip_prefix("0X")) {
            let raw = u64::from_str_radix(hex, 16)
                .map_err(|_| format!("invalid hex address {selector:?}"))?;
            let addr = if self.spec.target.profile().isa() == Isa::MipsO32 {
                sign_extend_mips_selector(raw)
            } else {
                raw
            };
            return Ok(Coord { context: 0, addr });
        }
        if let Some(&addr) = self.spec.pe_exports.get(selector) {
            return Ok(Coord { context: 0, addr });
        }
        if self.format_flag != "pe"
            && let Ok(obj) = object::File::parse(&*self.raw_bytes)
        {
            for sym in obj.symbols().chain(obj.dynamic_symbols()) {
                if sym.is_definition() && sym.name().ok() == Some(selector) {
                    let addr = if self.spec.target.profile().isa() == Isa::MipsO32 {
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
            let rva = at.addr.checked_sub(idx_base).ok_or_else(|| {
                format!(
                    "index coordinate {:#x} precedes index base {idx_base:#x}",
                    at.addr
                )
            })?;
            let addr = self
                .spec
                .static_base
                .checked_add(rva)
                .ok_or("translated GDB coordinate overflow")?;
            return Ok(Coord {
                context: at.context,
                addr,
            });
        }
        Err(format!(
            "cannot resolve GDB selector {selector:?}; use a 0x address, an exact ELF symbol or a PE export name"
        ))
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
        let (sel, len_s) = s.rsplit_once(':').ok_or_else(|| {
            format!("invalid GDB watch {s:?}; expected ADDR_OR_SYMBOL:LEN[:r|w|rw][:break]")
        })?;
        let len: u32 = len_s
            .parse()
            .ok()
            .filter(|&n| n > 0 && n <= 65_536)
            .ok_or_else(|| {
                format!("watch length must be in 1..=65536 bytes (decimal), got {len_s:?}")
            })?;
        let mut coord = self.resolve_coord(sel, index)?;
        let is_raw_hex = sel.starts_with("0x") || sel.starts_with("0X");
        let relocatable = !is_raw_hex && runtime_base.is_none();
        if !is_raw_hex
            && let Some(rb) = runtime_base
        {
            let slide = rb.wrapping_sub(self.spec.static_base);
            coord.addr = coord.addr.wrapping_add(slide);
        }
        let span = AddrSpan::new(coord.addr, u64::from(len)).map_err(|e| e.to_string())?;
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
        let selector = parts
            .next()
            .filter(|p| !p.is_empty())
            .ok_or("GDB probe requires a symbol or 0x address after the probe kind")?;
        let mut coord = self.resolve_coord(selector, index)?;
        let mut projections = Vec::new();
        let mut transfer_kind = TransferKind::IndirectCall;
        let mut mode = ProbeMode::Stream;
        for modifier in parts {
            match modifier {
                "arm" if self.spec.target.profile().isa() == Isa::Gba => coord.context = 0,
                "thumb" if self.spec.target.profile().isa() == Isa::Gba => coord.context = 1,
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
                            .find(|&r| self.spec.target.bank().name(r) == Some(name))
                            .ok_or_else(|| {
                                format!(
                                    "unknown register {name:?} for {}",
                                    self.spec.target.profile().isa()
                                )
                            })?;
                        regs.push(reg);
                    }
                    projections.push(Projection::Regs(regs));
                }
                other => {
                    return Err(format!(
                        "unsupported GDB probe modifier {other:?} in {s:?}; use :break or :regs=REG,..., :arm/:thumb for ARM, and :call/:jump/:direct for transfers"
                    ));
                }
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
            other => {
                return Err(format!(
                    "unknown GDB probe kind {other:?}; expected exec, call, transfer or watch"
                ));
            }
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

pub(super) struct GdbRunArgs {
    pub endpoint: String,
    pub runtime_base: Option<u64>,
    pub timeout_ms: Option<u64>,
    pub on_close: String,
    pub adapter: Option<PathBuf>,
    pub allow_unverified: bool,
}

fn parse_close_policy(raw: &str) -> Result<GdbClosePolicy, String> {
    match raw {
        "detach" => Ok(GdbClosePolicy::Detach),
        "kill" => Ok(GdbClosePolicy::Kill),
        other => Err(format!("--on-close expects detach or kill, got {other:?}")),
    }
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
            let inputs: Vec<(&str, &Path)> = vec![("input image", target.spec.image_path.as_path())];
            ir_core::io::prepare_outputs(
                &[("--trace-out", Path::new(path), ir_core::io::WritePolicy::CreateNew)],
                &inputs,
            )
            .map(|mut v| v.pop().expect("one output"))
        })
        .transpose()?;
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
    let on_close = parse_close_policy(&gdb.on_close)?;
    let adapter = locate_named(GDB_ADAPTER, GDB_ADAPTER_ENV, gdb.adapter.as_deref())?;
    let sdk_specs: Vec<GdbProbeSpec> = specs
        .into_iter()
        .map(|(probe, relocatable)| GdbProbeSpec {
            probe,
            address_mode: if relocatable {
                GdbProbeAddressMode::Relocatable
            } else {
                GdbProbeAddressMode::Fixed
            },
        })
        .collect();
    let verification = if gdb.allow_unverified {
        GdbVerificationPolicy::AllowUnverified
    } else {
        GdbVerificationPolicy::VerifiedOnly
    };
    let recording = collect_gdb_recording(
        &target.spec,
        &adapter,
        &gdb.endpoint,
        gdb.runtime_base,
        timeout_ms,
        max_events,
        on_close,
        verification,
        &sdk_specs,
    )
    .map_err(|e| e.to_string())?;
    if let Some(pinned) = pinned_trace {
        let text = ir_workbench::to_ir_trace_v2_json(&recording).map_err(|e| {
            format!(
                "GDB probe finished but --trace-out was not written: {e}; export requires fully verified code at a live stop before exit"
            )
        })?;
        pinned.write_atomic_with(|w| writeln!(w, "{text}"))?;
    }
    if let Some(elf) = target.elf.as_ref() {
        render::write_probe(&recording, elf, format, out)
    } else {
        render::write_probe_with(&recording, &|at| target.spec.symbolize_coord(at), format, out)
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
    let on_close = parse_close_policy(&gdb.on_close)?;
    let adapter = locate_named(GDB_ADAPTER, GDB_ADAPTER_ENV, gdb.adapter.as_deref())?;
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
    let sdk_specs: Vec<GdbProbeSpec> = specs
        .into_iter()
        .map(|(probe, relocatable)| GdbProbeSpec {
            probe,
            address_mode: if relocatable {
                GdbProbeAddressMode::Relocatable
            } else {
                GdbProbeAddressMode::Fixed
            },
        })
        .collect();
    let verification = if gdb.allow_unverified {
        GdbVerificationPolicy::AllowUnverified
    } else {
        GdbVerificationPolicy::VerifiedOnly
    };
    let collect = |ep: &str| {
        collect_gdb_recording(
            &target.spec,
            &adapter,
            ep,
            gdb.runtime_base,
            timeout_ms,
            max_events,
            on_close,
            verification,
            &sdk_specs,
        )
        .map_err(|e| e.to_string())
    };
    let rec_a = collect(&gdb.endpoint)
        .map_err(|e| format!("GDB run A at {} failed: {e}", gdb.endpoint))?;
    let rec_b = collect(endpoint_b)
        .map_err(|e| format!("GDB run A finished but run B at {endpoint_b} failed: {e}"))?;
    let comparison = ir_runtime::engines::find_divergence(&rec_a, &rec_b);
    let divergence = match comparison {
        ir_runtime::engines::Comparison::Diverged(d) => Some(d),
        ir_runtime::engines::Comparison::Equal => None,
        ir_runtime::engines::Comparison::Inconclusive(reason) => {
            return Err(format!(
                "GDB comparison is inconclusive: {reason:?} reached before a difference was established; narrow the probes or increase --max-events"
            ));
        }
    };
    let event_a = divergence.and_then(|d| rec_a.events.get(d.raw_index_a.unwrap_or(d.index)).cloned());
    let event_b = divergence.and_then(|d| rec_b.events.get(d.raw_index_b.unwrap_or(d.index)).cloned());
    let run = DivergeRun {
        arch: target.spec.target,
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
        render::write_divergence_with(&run, &|at| target.spec.symbolize_coord(at), format, out)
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
    if (force_arm || force_thumb) && target.spec.target.profile().isa() != Isa::Gba {
        return Err("--arm/--thumb apply only to ARM/GBA targets".into());
    }
    let timeout_ms = bounded_gdb_timeout(gdb.timeout_ms)?;
    let on_close = parse_close_policy(&gdb.on_close)?;
    let adapter = locate_named(GDB_ADAPTER, GDB_ADAPTER_ENV, gdb.adapter.as_deref())?;
    let mut entry = target.resolve_coord(entry_selector, None)?;
    if force_arm {
        entry.context = 0;
    } else if force_thumb {
        entry.context = 1;
    }
    target
        .spec
        .target
        .pc(ir_core::ast::ContextId(entry.context), entry.addr)
        .map_err(|e| {
            format!(
                "invalid entry coordinate for {}: {e}",
                target.spec.target.profile().isa()
            )
        })?;
    let verification = if gdb.allow_unverified {
        GdbVerificationPolicy::AllowUnverified
    } else {
        GdbVerificationPolicy::VerifiedOnly
    };
    let ret_stop = gdb_return_check(
        &target.spec,
        &adapter,
        &gdb.endpoint,
        gdb.runtime_base,
        timeout_ms,
        on_close,
        verification,
        entry,
    )
    .map_err(|e| e.to_string())?;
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
                "stop": render::stop(target.spec.target, ret_stop.reason),
            })
        )
        .map_err(|e| e.to_string())?;
    } else {
        writeln!(out, "GDB return_boundary_only {status} for {:#x}", entry.addr)
            .map_err(|e| e.to_string())?;
    }
    Ok(if status == "Returned" {
        std::process::ExitCode::SUCCESS
    } else {
        std::process::ExitCode::from(2)
    })
}
