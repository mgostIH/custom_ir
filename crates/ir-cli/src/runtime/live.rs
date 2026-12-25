use std::{cell::OnceCell, path::Path, time::{Duration, Instant}};

use arch_common::{Lifted, Lifter, Transfer};
use ir_core::{ast::{Endian, Operand, RegId, Term, Width}, provenance::Address};
use ir_index::{WorkspaceSession, overlay::parse_address};
use arch_common::MachineTarget;
use arch_common::registers::x86::RFLAGS;
use ir_protocol::{AccessKind, AddrSpan, Coord, ImageContract, MemSpanQuery, MemoryMap, ObservableMachine, Placement, ProbeMode, ProbeSpec, Projection, Recording, ReturnGoal, RunUntil, RuntimeError, StateQuery, StopReason, TransferKind, Trigger, TruncationReason};
use ir_runtime::{IrEvalMachine, IrUnit, engines::{BoundaryKind, Comparison, DiffConfig, DiffSide, DifferentialReport, StackWindow, diff_exec, find_divergence}};
use object::{Object, ObjectSegment, ObjectSymbol};

use super::{DiffArgs, DiffRun, DivergeRun, LiveImage, MAX_ARGUMENT_BYTES, MAX_ARGUMENTS, MAX_CHASE_DEPTH, MAX_EVENTS, MAX_PROBES, MAX_SPANS, MAX_STACK_BYTES, MAX_STEPS, MAX_TIMEOUT_MS, ObserveArgs, ProbePlanOptions, bounded, process::{self, AdapterProcess}};
use ir_image::elf;
use crate::{eval_status, image_bytes::validate_selector, inspect::executable::elf_symbol, target::BoundTarget};

fn timeout(value: Option<u64>) -> Result<Duration, String> {
    bounded(value, 5000, MAX_TIMEOUT_MS, "timeout_ms").map(Duration::from_millis)
}

fn validate_arguments(args: &[String]) -> Result<(), String> {
    if args.len() > MAX_ARGUMENTS || args.iter().any(|arg| arg.len() > MAX_ARGUMENT_BYTES || arg.contains('\0')) {
        return Err(format!("expected at most {MAX_ARGUMENTS} arguments of {MAX_ARGUMENT_BYTES} bytes each without NUL"));
    }
    Ok(())
}

fn runtime_error(error: RuntimeError) -> String { error.to_string() }

fn reg(name: &str) -> Result<RegId, String> {
    if name == "rflags" { return Ok(RFLAGS); }
    (0..64).map(RegId).find(|&r| arch_x86::X86.register(r).is_some_and(|r| r.name == name))
        .ok_or_else(|| format!("unknown x86 register {name:?}"))
}

fn magnitude(s: &str) -> Option<u64> {
    if let Some(hex) = s.strip_prefix("0x").or_else(|| s.strip_prefix("0X")) { u64::from_str_radix(hex, 16).ok() }
    else { s.parse().ok() }
}

fn displacement(s: &str) -> Option<i64> {
    let (negative, s) = s.strip_prefix('-').map_or((false, s.trim_start_matches('+')), |rest| (true, rest));
    let n = magnitude(s)?;
    i64::try_from(if negative { -i128::from(n) } else { i128::from(n) }).ok()
}

fn reg_relative(s: &str) -> Result<(RegId, i64), String> {
    let (name, offset) = s.split_at(s.find(['+', '-']).unwrap_or(s.len()));
    Ok((reg(name)?, if offset.is_empty() { 0 } else { displacement(offset).ok_or_else(|| format!("invalid register offset {offset:?}"))? }))
}

fn sized(s: &str) -> Result<(&str, u32), String> {
    let (base, len) = s.rsplit_once(':').ok_or_else(|| format!("expected ADDRESS:LENGTH: {s:?}"))?;
    let len = magnitude(len).and_then(|n| u32::try_from(n).ok()).filter(|&n| n != 0)
        .ok_or_else(|| format!("invalid memory length {len:?}; expected a positive byte count in decimal or 0x hex"))?;
    Ok((base, len))
}

struct Image<'a> {
    input: LiveImage<'a>,
    file: object::File<'a>,
    expected: ImageContract,
}

impl<'a> Image<'a> {
    fn new(input: LiveImage<'a>) -> Result<Self, String> {
        let target = input.target.as_analysis();
        let file = object::File::parse(target.bytes()).map_err(|e| e.to_string())?;
        let sha1 = target.digest().parse().map_err(runtime_error)?;
        let mapping_spans = file.segments().filter(|s| s.size() != 0).map(|s| AddrSpan::new(s.address(), s.size()))
            .collect::<Result<Vec<_>, _>>().map_err(runtime_error)?;
        let expected = ImageContract { target: MachineTarget::X86_SYSV, sha1, placement: Placement { static_base: 0, runtime_base: 0, mapping_spans } };
        Ok(Self { input, file, expected })
    }

    fn numeric(&self, name: &str) -> Result<Option<u64>, String> {
        if let Some(hex) = name.strip_prefix("static@") {
            let addr = parse_address(hex).ok_or("static@ expects a hexadecimal address")?;
            return addr.checked_sub(self.input.elf.base).map(Some).ok_or_else(|| "address precedes the analysis load base".into());
        }
        Ok(parse_address(name).filter(|_| name.as_bytes().first().is_some_and(u8::is_ascii_digit)))
    }

    fn module_addr(&self, selector: &str, index: Option<&mut WorkspaceSession>, data: bool) -> Result<u64, String> {
        validate_selector(selector)?;
        let (name, offset) = selector.rsplit_once('+').and_then(|(name, off)| displacement(off).map(|off| (name, off)))
            .unwrap_or((selector, 0));
        let addr = if let Some(addr) = self.numeric(name)? {
            addr
        }
        else if data {
            let candidates = || self.file.symbols().chain(self.file.dynamic_symbols()).filter(ObjectSymbol::is_definition);
            let mut exact = candidates().filter(|s| s.name().ok() == Some(name)).map(|s| s.address());
            let mut partial = candidates().filter(|s| s.name().is_ok_and(|s| s.contains(name))).map(|s| s.address());
            if let Some(addr) = exact.next() {
                if exact.any(|other| other != addr) { return Err(format!("ambiguous ELF symbol {name:?}")); }
                addr
            } else if let Some(addr) = partial.next() {
                if partial.any(|other| other != addr) { return Err(format!("ambiguous ELF symbol {name:?}")); }
                addr
            } else {
                let missing = || format!("no defined ELF symbol named or containing {name:?}");
                let session = index.ok_or_else(missing)?;
                Self::index_symbol(name, session).map_err(|error| format!("{}; {error}", missing()))?
            }
        } else { self.symbol(name, index)? };
        addr.checked_add_signed(offset).ok_or_else(|| format!("address offset overflows: {selector:?}"))
    }

    fn symbol(&self, name: &str, index: Option<&mut WorkspaceSession>) -> Result<u64, String> {
        match elf_symbol(self.input.elf, name) {
            Ok(at) => at.pc.checked_sub(self.input.elf.base).ok_or_else(|| "symbol precedes the analysis load base".into()),
            Err(error) => Self::index_symbol(name, index.ok_or(error)?),
        }
    }

    fn index_symbol(name: &str, session: &mut WorkspaceSession) -> Result<u64, String> {
        let base = session.header().semantic_contract.placement.load_base();
        let at = ir_workbench::coord_from_pc(session.select_entry(name, None)?);
        at.addr.checked_sub(base).filter(|_| at.context == arch_common::registers::x86::LONG.0)
            .ok_or_else(|| format!("not an ELF coordinate: {}:{:#x}", at.context, at.addr))
    }

    /// The index describes ABI semantics, not opcodes. A computed call can
    /// be a GOT tail jump, and a computed exit can be a machine return.
    fn machine_transfer(&self, at: Coord) -> Result<Option<TransferKind>, String> {
        let elf = self.input.elf;
        let pc = elf.base.checked_add(at.addr).ok_or("transfer address overflows")?;
        let address = Address { pc, ..at.into() };
        let unit = elf.decode(address, None, &arch_x86::X86)?
            .ok_or_else(|| format!("no instruction at transfer site {:#x}", at.addr))?;
        Ok(match unit.exits.transfer {
            Transfer::DirectCall(_) => Some(TransferKind::DirectCall),
            Transfer::ComputedCall(_) => Some(TransferKind::IndirectCall),
            Transfer::Jump if unit.function.blocks.iter().any(|b| {
                matches!(b.term, Term::IndirectJump { target: Operand::Value(_), .. })
            }) => Some(TransferKind::IndirectJump),
            Transfer::Jump | Transfer::Other => None,
        })
    }

    fn open(&self, adapter: &Path, args: &[String], deadline: Instant, cap: usize) -> Result<AdapterProcess, String> {
        let mut process = AdapterProcess::start(adapter, self.input.path, args, deadline, cap, &self.expected).map_err(runtime_error)?;
        process.set_forward_stderr(self.input.forward_stderr);
        let actual = &process.machine().contract().placement;
        let mut expected = self.expected.placement.mapping_spans.iter().map(|s| Some(AddrSpan { start: s.start.checked_add(actual.runtime_base)?, len: s.len })).collect::<Option<Vec<_>>>()
            .ok_or("runtime mapping overflows")?;
        expected.sort_unstable();
        let mut observed = actual.mapping_spans.clone();
        observed.sort_unstable();
        if expected != observed || !self.input.elf.pie && actual.runtime_base != 0 { return Err("adapter runtime mappings do not match ELF load segments".into()); }
        Ok(process)
    }
}

fn watch(image: &Image<'_>, s: &str, index: Option<&mut WorkspaceSession>) -> Result<ProbeSpec, String> {
    let (s, access) = if let Some(s) = s.strip_suffix(":rw") { (s, AccessKind::ReadWrite) }
        else { (s.strip_suffix(":w").unwrap_or(s), AccessKind::Write) };
    let (addr, len) = sized(s)?;
    let start = image.module_addr(addr, index, true)?;
    let span = AddrSpan::new(start, u64::from(len)).map_err(runtime_error)?;
    Ok(ProbeSpec { trigger: Trigger::MemAccess { span, access }, projections: vec![Projection::WriteDelta], mode: ProbeMode::Stream })
}

fn is_known_modifier(token: &str) -> bool {
    matches!(token, "jump" | "direct" | "call")
        || token.starts_with("regs=")
        || token.starts_with("vptr=")
}

fn split_probe_modifiers(s: &str) -> (&str, Vec<&str>) {
    let mut parts = Vec::new();
    let mut end = s.len();
    while let Some(pos) = s[..end].rfind(':') {
        let candidate = &s[pos + 1..end];
        if !is_known_modifier(candidate) {
            break;
        }
        parts.push(candidate);
        end = pos;
    }
    parts.reverse();
    (&s[..end], parts)
}

fn spec(image: &Image<'_>, s: &str, index: Option<&mut WorkspaceSession>) -> Result<ProbeSpec, String> {
    let (kind, rest) = s.split_once(':').ok_or_else(|| format!("invalid probe {s:?}; expected exec:SEL, call:SEL, transfer:SEL or watch:ADDR:LEN"))?;
    if kind == "watch" { return watch(image, rest, index); }
    let (selector, modifiers) = split_probe_modifiers(rest);
    if selector.is_empty() { return Err(format!("probe requires a non-empty selector: {s:?}")); }
    let mut regs_spec = None;
    let mut vptr_spec = None;
    let mut transfer_kind = None;
    for modifier in modifiers {
        match kind {
            "exec" | "call" => {
                if let Some(regs) = modifier.strip_prefix("regs=") {
                    if regs_spec.replace(regs).is_some() {
                        return Err(format!("duplicate :regs= modifier on probe {s:?}"));
                    }
                } else {
                    return Err(format!("unsupported modifier ':{modifier}' on {kind}: probe {s:?}"));
                }
            }
            "transfer" => {
                let parsed_kind = match modifier {
                    "jump" => Some(TransferKind::IndirectJump),
                    "direct" => Some(TransferKind::DirectCall),
                    "call" => Some(TransferKind::IndirectCall),
                    _ => None,
                };
                if let Some(k) = parsed_kind {
                    if transfer_kind.replace(k).is_some() {
                        return Err(format!("duplicate transfer kind modifier ':{modifier}' on probe {s:?}"));
                    }
                } else if let Some(vp) = modifier.strip_prefix("vptr=") {
                    if vptr_spec.replace(vp).is_some() {
                        return Err(format!("duplicate :vptr= modifier on probe {s:?}"));
                    }
                } else {
                    return Err(format!("unsupported modifier ':{modifier}' on transfer: probe {s:?}"));
                }
            }
            _ => return Err(format!("unknown probe kind {kind:?}; expected exec, call, transfer or watch")),
        }
    }
    let at = Coord { context: 0, addr: image.module_addr(selector, index, false)? };
    let mut projections = Vec::new();
    let trigger = match kind {
        "exec" | "call" => {
            if let Some(regs) = regs_spec { projections.push(Projection::Regs(regs.split(',').map(reg).collect::<Result<_, _>>()?)); }
            if kind == "call" {
                if !matches!(image.machine_transfer(at)?, Some(TransferKind::DirectCall | TransferKind::IndirectCall)) {
                    return Err(format!("call: requires a call instruction site; {:#x} is not a call. Use exec: for a function entry", at.addr));
                }
                Trigger::CallBoundary(at)
            } else {
                Trigger::Exec(at)
            }
        }
        "transfer" => {
            let actual = image.machine_transfer(at)?
                .ok_or_else(|| format!("expected a call or indirect jump at {:#x}", at.addr))?;
            if transfer_kind.is_some_and(|expected| actual != expected) {
                return Err(format!("transfer at {:#x} is {actual:?}, not {:?}", at.addr, transfer_kind.expect("requested kind")));
            }
            let mut spec = ProbeSpec::transfer(at, actual);
            if let Some(expr) = vptr_spec {
                let (reg, offset) = reg_relative(expr)?;
                spec.projections.push(Projection::ReceiverVptr { reg, offset, vptr_offset: Some(0) });
            }
            return Ok(spec);
        }
        _ => return Err(format!("unknown probe kind {kind:?}; expected exec, call, transfer or watch")),
    };
    Ok(ProbeSpec { trigger, projections, mode: ProbeMode::Stream })
}

fn append_plan(image: &Image<'_>, session: &mut WorkspaceSession, open_only: bool, specs: &mut Vec<ProbeSpec>) -> Result<(), String> {
    let offset = session.header().semantic_contract.placement.load_base();
    let options = ProbePlanOptions { include_corroborated_sites: !open_only, ..Default::default() };
    // A coordinate has only one machine opcode, even when several semantic
    // roles or owners refer to it. Decode once, in index coordinate order.
    let mut sites: Vec<_> = options.transfer_sites(session.report_snapshot()?).map(|(_, at, _)| at).collect();
    sites.sort_unstable();
    sites.dedup();
    for mut at in sites {
        at.addr = at.addr.checked_sub(offset).ok_or("probe plan address precedes index load base")?;
        let Some(kind) = image.machine_transfer(at)? else {
            continue;
        };
        let spec = ProbeSpec::transfer(at, kind);
        if !specs.contains(&spec) {
            specs.push(spec);
            if specs.len() == MAX_PROBES {
                break;
            }
        }
    }
    Ok(())
}

fn observation_specs(image: &Image<'_>, mut index: Option<&mut WorkspaceSession>, options: ObserveArgs) -> Result<(Vec<ProbeSpec>, usize, Duration), String> {
    let ObserveArgs { plan_open, plan_all, probes, watches, max_events, timeout_ms } = options;
    let cap = bounded(max_events, MAX_EVENTS, MAX_EVENTS, "max_events")?;
    let duration = timeout(timeout_ms)?;
    if plan_open && plan_all { return Err("supply only one plan_open or plan_all".into()); }
    let count = probes.len().saturating_add(watches.len());
    if count > MAX_PROBES { return Err(format!("requested {count} explicit probes and watches; the combined limit is {MAX_PROBES}")); }
    if let Some(session) = index.as_ref() {
        let target = image.input.target.as_analysis();
        // Observation plans normalize each index PC against that index's base.
        BoundTarget::check_index(target.profile(), target.digest(), None, session.header())
            .map_err(|_| "runtime index does not match the ELF image or architecture")?;
    }
    let mut specs = Vec::new();
    for input in probes { specs.push(spec(image, &input, index.as_deref_mut())?); }
    for input in watches { specs.push(watch(image, &input, index.as_deref_mut())?); }
    if plan_open || plan_all {
        let session = index.ok_or("probe planning requires a matching index; supply --index INDEX or specify probes explicitly")?;
        if specs.len() < MAX_PROBES {
            append_plan(image, session, plan_open, &mut specs)?;
        }
    }
    for p in &specs {
        p.validate_for_arch(image.expected.target).map_err(runtime_error)?;
    }
    Ok((specs, cap, duration))
}

fn collect(image: &Image<'_>, adapter: &Path, specs: &[ProbeSpec], args: &[String], cap: usize, deadline: Instant) -> Result<Recording, String> {
    let mut process = image.open(adapter, args, deadline, cap)?;
    let machine = process.machine();
    let contract = machine.contract().clone();
    let objects = machine.loaded_objects().to_vec();
    for source in specs {
        let mut p = source.clone();
        if let Trigger::MemAccess { span, .. } = &mut p.trigger
            && image.expected.placement.contains_runtime_addr(span.start)
        {
            span.start = contract.placement.static_to_runtime(span.start).ok_or("watch address overflows after relocation")?;
        }
        machine.install(p).map_err(|error| format!("installing {:?}: {error}", source.trigger))?;
    }
    let stop = match machine.run(RunUntil::Exit) {
        Ok(stop) => stop,
        Err(RuntimeError::EventQueueFull) => return Err("Linux event queue full; use fewer probes or capture fewer registers per hit".into()),
        Err(error) => return Err(runtime_error(error)),
    };
    let events = machine.drain_events().map_err(runtime_error)?;
    let attestation = machine.attestation();
    if events.len() > cap { return Err(format!("adapter exceeded the {cap} event limit")); }
    Ok(Recording::with_attestation(contract, attestation, objects, events, stop, TruncationReason::EventLimit))
}

pub(crate) fn probe(input: LiveImage<'_>, index: Option<&mut WorkspaceSession>, options: ObserveArgs,
    args: &[String], adapter: Option<&Path>) -> Result<Recording, String> {
    let start = Instant::now();
    validate_arguments(args)?;
    let image = Image::new(input)?;
    let (specs, cap, duration) = observation_specs(&image, index, options)?;
    let deadline = start + duration;
    let adapter = process::locate(adapter)?;
    collect(&image, &adapter, &specs, args, cap, deadline)
}

pub(crate) fn diverge(input: LiveImage<'_>, index: Option<&mut WorkspaceSession>, options: ObserveArgs,
    a: &[String], b: &[String], adapter: Option<&Path>) -> Result<DivergeRun, String> {
    let start = Instant::now();
    validate_arguments(a)?;
    validate_arguments(b)?;
    let image = Image::new(input)?;
    let (specs, cap, duration) = observation_specs(&image, index, options)?;
    if specs.is_empty() { return Err("Linux diverge requires at least one probe, watch or nonempty index plan; try --probe exec:main on a program with a main symbol".into()); }
    let deadline = start + duration;
    let adapter = process::locate(adapter)?;
    let a = collect(&image, &adapter, &specs, a, cap, deadline).map_err(|e| format!("diverge run A failed: {e}"))?;
    let b = collect(&image, &adapter, &specs, b, cap, deadline).map_err(|e| format!("diverge run A finished but run B failed: {e}"))?;
    let divergence = match find_divergence(&a, &b) {
        Comparison::Diverged(d) => Some(d),
        Comparison::Equal => None,
        Comparison::Inconclusive(reason) => return Err(format!("diverge is inconclusive: {reason:?} reached before a difference was established; narrow the probes or increase the event limit")),
    };
    let (events_a, events_b) = (a.events.len(), b.events.len());
    let event_a = divergence.and_then(|d| d.raw_index_a).and_then(|i| a.events.into_iter().nth(i));
    let event_b = divergence.and_then(|d| d.raw_index_b).and_then(|i| b.events.into_iter().nth(i));
    Ok(DivergeRun { arch: a.contract.target, divergence, events_a, events_b, event_a, event_b, stop_a: a.stop, stop_b: b.stop })
}

const PAGE: usize = 256;
type LiftPage = Box<[OnceCell<Option<Box<Lifted>>>; PAGE]>;

struct Program<'a> {
    observation: ir_core::observation::ObservationContract,
    image: &'a elf::Executable,
    segments: Vec<(u64, u64, Vec<OnceCell<LiftPage>>)>,
}
impl<'a> Program<'a> {
    fn new(image: &'a elf::Executable) -> Self {
        Self { observation: eval_status::replay(eval_status::X86_LAYOUT.clone()), image, segments: image.executable_bytes().map(|(start, bytes)| (start, start+bytes.len() as u64,
            std::iter::repeat_with(OnceCell::new).take(bytes.len().div_ceil(PAGE)).collect())).collect() }
    }
    fn load(&self, at: Coord) -> Option<IrUnit<'_>> {
        let addr = self.image.base.checked_add(at.addr)?;
        if self.image.linkage_stub(addr) { return None; }
        let (start, _, pages) = self.segments.iter().find(|&&(start, end, _)| (start..end).contains(&addr))?;
        let offset = usize::try_from(addr-start).ok()?;
        let page = pages[offset/PAGE].get_or_init(|| Box::new(std::array::from_fn(|_| OnceCell::new())));
        page[offset%PAGE].get_or_init(|| {
            let mut lift = self.image.decode(Address { context: arch_common::registers::x86::LONG, pc: addr }, None, &arch_x86::X86).ok()??;
            eval_status::guard(&mut lift).ok()?;
            Some(Box::new(lift))
        }).as_deref().map(|lift| IrUnit::lifted(lift, &self.observation))
    }
}

pub(crate) fn diff(input: LiveImage<'_>, options: DiffArgs, adapter: Option<&Path>) -> Result<DiffRun, String> {
    let start = Instant::now();
    let DiffArgs { symbol, entry, mem_span, mem_abs, stack_bytes, max_steps, timeout_ms, chase_depth, args } = options;
    validate_arguments(&args)?;
    let image = Image::new(input)?;
    let addr = match (symbol, entry) {
        (Some(name), None) => {
            validate_selector(&name)?;
            image.symbol(&name, None)?
        }
        (None, Some(hex)) => image.numeric(&hex)?.ok_or("--entry expects a link-time hexadecimal address such as 0x401000 or static@HEX with the analysis base")?,
        _ => return Err("diff-exec requires exactly one --symbol or --entry".into()),
    };
    if image.input.elf.code_end(addr.checked_add(image.input.elf.base).ok_or("entry address overflows")?).is_none() {
        return Err(format!("entry {addr:#x} is outside ELF code"));
    }
    let duration = timeout(timeout_ms)?;
    let fuel = bounded(max_steps, 100_000, MAX_STEPS, "max_steps")?;
    let stack_bytes = bounded(stack_bytes, 4096, MAX_STACK_BYTES, "stack_bytes")?;
    if mem_span.len() + mem_abs.len() > MAX_SPANS { return Err(format!("at most {MAX_SPANS} explicit memory spans")); }
    let mut query = StateQuery { regs: (0..=26).map(RegId).chain((32..48).map(RegId)).chain([RFLAGS]).collect(), mem_spans: Vec::new() };
    for span in mem_span {
        let (s, len) = sized(&span)?;
        let (reg, offset) = reg_relative(s)?;
        query.mem_spans.push(MemSpanQuery::RegRelative { reg, offset, len });
    }
    if chase_depth.is_some() {
        let depth = bounded(chase_depth, 1, MAX_CHASE_DEPTH, "chase_depth")?;
        query.mem_spans.push(MemSpanQuery::PointerChase { reg: RegId(7), offsets: vec![0; depth], mode: ir_protocol::ChaseMode::ReadablePrefix, node_len: 64,
            width: Width::B64, endian: Endian::Little, offset: 0, len: 64 });
    }
    let captures = mem_abs.iter().map(|s| {
        let (addr, len) = sized(s)?;
        let (addr, module) = match parse_address(addr) {
            Some(addr) => (addr, false),
            None => (image.module_addr(addr, None, true)?, true),
        };
        Ok((addr, u64::from(len), module))
    }).collect::<Result<Vec<_>, String>>()?;
    let deadline = start + duration;
    let adapter = process::locate(adapter)?;
    let mut process = image.open(&adapter, &args, deadline, MAX_EVENTS)?;
    let machine = process.machine();
    let id = machine.install(ProbeSpec { trigger: Trigger::Exec(Coord { context: 0, addr }), projections: vec![], mode: ProbeMode::Break }).map_err(runtime_error)?;
    let stop = machine.run(RunUntil::Trigger(id)).map_err(runtime_error)?;
    if stop.reason != StopReason::ProbeHit(id) {
        let kind = match stop.reason {
            StopReason::Exited(code) => BoundaryKind::Exited(code),
            StopReason::Fault(fault) => BoundaryKind::Fault(fault),
            StopReason::StepLimit => BoundaryKind::StepLimit,
            StopReason::ProbeHit(_) | StopReason::Returned(_) | StopReason::ExternalBoundary(_) | StopReason::MissingMemorySpan(_) | StopReason::Interrupted | StopReason::SignalStop(_) =>
                return Err(format!("did not reach entry {addr:#x}: {:?}", stop.reason)),
        };
        let report = DifferentialReport::StoppedAtBoundary { side: DiffSide::Live, kind };
        return Ok(DiffRun { arch: machine.contract().target, report });
    }
    machine.remove(id).map_err(runtime_error)?;
    // Probe the full ymm0h..15h bank once (lockstep IRPB v8 peers; pre-R73 peers
    // reject RegId(48..=63) at wire decode and fail closed without reusing a closed
    // transport). Fall back cleanly when the peer reports unavailable/missing ymmh.
    let has_ymmh = match machine.snapshot(&StateQuery { regs: (48..64).map(RegId).collect(), mem_spans: Vec::new() }) {
        Ok(ps) => (48..64).all(|n| ps.regs.contains_key(&RegId(n))),
        Err(
            ir_protocol::RuntimeError::UnknownRegister(RegId(48..=63))
            | ir_protocol::RuntimeError::MissingRegister(RegId(48..=63))
            | ir_protocol::RuntimeError::UnsupportedCapability(_),
        ) => false,
        Err(err) => return Err(runtime_error(err)),
    };
    if has_ymmh {
        query.regs.extend((48..64).map(RegId));
    }
    let contract = machine.contract().clone();
    let spans = captures.into_iter().map(|(addr,len,module)| {
        let addr = if module { contract.placement.static_to_runtime(addr).ok_or("relocated capture overflows")? } else { addr };
        AddrSpan::new(addr,len).map_err(runtime_error)
    }).collect::<Result<Vec<_>, String>>()?;
    let rebased = image.input.elf.pie.then(|| {
        elf::Executable::load(image.input.target.as_analysis().bytes(), Some(contract.placement.runtime_base))
    }).transpose()?;
    let elf = rebased.as_ref().unwrap_or(image.input.elf);
    if let Some((start, end)) = elf.eval_relro {
        query.mem_spans.push(MemSpanQuery::Absolute(AddrSpan { start, len: end-start }));
    }
    let mut read_only_image = MemoryMap::default();
    for (addr, bytes) in ir_image::LoadedExecutable::Elf(elf).numeric().into_spans() {
        read_only_image.insert(addr, bytes.to_vec(), false).map_err(runtime_error)?;
    }
    let sp = RegId(4);
    let mut final_regs = [0, 3, 4, 5, 12, 13, 14, 15].map(RegId).to_vec();
    if has_ymmh {
        final_regs.extend([32, 33, 48, 49].map(RegId));
    }
    let config = DiffConfig { entry_query: query, final_regs, mem_spans: spans,
        stack_window: Some(StackWindow { sp, below: stack_bytes, above: stack_bytes.clamp(8, 256) }), read_only_image };
    let program = Program::new(elf);
    let arch = contract.target;
    let report = diff_exec(machine, |state| Ok(IrEvalMachine::new(contract, |at| program.load(at), state)?
        .with_fuel(fuel).with_deadline(deadline)),
        ReturnGoal::Abi, &config).map_err(runtime_error)?;
    Ok(DiffRun { arch, report })
}

#[cfg(test)]
mod tests {
    use super::split_probe_modifiers;

    #[test]
    fn split_probe_modifiers_preserves_cpp_scopes_and_extracts_suffixes() {
        assert_eq!(split_probe_modifiers("Foo::bar"), ("Foo::bar", vec![]));
        assert_eq!(split_probe_modifiers("foo:bar"), ("foo:bar", vec![]));
        assert_eq!(split_probe_modifiers("Foo:::regs=rdi"), ("Foo::", vec!["regs=rdi"]));
        assert_eq!(split_probe_modifiers("Foo::bar:regs=rdi,rsi"), ("Foo::bar", vec!["regs=rdi,rsi"]));
        assert_eq!(split_probe_modifiers("0x401000:jump:vptr=rdi+0"), ("0x401000", vec!["jump", "vptr=rdi+0"]));
        assert_eq!(split_probe_modifiers("sym:regs=rdi"), ("sym", vec!["regs=rdi"]));
    }
}
