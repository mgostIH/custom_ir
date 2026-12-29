mod cases;
mod host;
pub(super) use host::{ChoiceCursor, ChoiceKey};
pub use host::ChoiceCrosswalkEntry;

/// Build a presentation-only crosswalk entry from a serialized replay-tape
/// [`crate::spec::ChoiceEntry`] without altering replay numbering.
pub fn choice_crosswalk(
    entry: &crate::spec::ChoiceEntry,
    body_id: Option<[u8; 32]>,
    layer: &'static str,
    provenance: Option<&ir_core::provenance::Provenance>,
    displayed_candidates: &[Site],
) -> Result<ChoiceCrosswalkEntry, String> {
    let (key, _) = ChoiceKey::from_entry(entry)?;
    Ok(key.crosswalk(body_id, layer, provenance, displayed_candidates))
}

use std::{
    collections::{BTreeMap, HashMap},
    time::Instant,
};

use ir_core::{
    ast::{Bits, BlockId, Function, Op, RegId, ValueId},
    provenance::{Address, Site},
};
use ir_cranelift::{CompileOptions, MAX_FAST_REGIONS, Native};
use ir_eval::{Executable, Exit, Step};
use crate::proof::{OriginalReplay, ReplayService};

use self::{
    cases::Cases,
    host::{Host, PhysicalMemory, raw_word},
};
use super::{
    BinaryExit, Bus, Case, Contract, Counterexample, CutState, DifferentialOptions, Observations, Output, RegionKind,
    Source, Verdict,
};

/// Only a concrete guest fault can discharge a fault witness. Interpreter,
/// binding and observation errors are failures of replay, not of the guest.
#[derive(Debug)]
pub(super) enum StepReplayError {
    Fault(String),
    UndefinedFlags,
    OutOfFuel,
    Unexpected(String),
}

impl From<String> for StepReplayError {
    fn from(error: String) -> Self { Self::Unexpected(error) }
}

impl From<&str> for StepReplayError {
    fn from(error: &str) -> Self { Self::Unexpected(error.into()) }
}

impl std::fmt::Display for StepReplayError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            Self::Unexpected(why) | Self::Fault(why) => why,
            Self::UndefinedFlags => "unconfigured input 0",
            Self::OutOfFuel => OUT_OF_FUEL,
        })
    }
}

/// A full replay must finish both sides. Retain the exhausted side until
/// the caller chooses between a budget refusal and a diagnostic.
#[derive(Debug)]
pub(super) enum ReplayError {
    OutOfFuel(&'static str),
    Failed(String),
}

impl ReplayError {
    fn at(stage: &'static str, error: StepReplayError) -> Self {
        match error {
            StepReplayError::OutOfFuel => Self::OutOfFuel(stage),
            StepReplayError::UndefinedFlags | StepReplayError::Unexpected(_) | StepReplayError::Fault(_) => {
                Self::Failed(format!("{stage}: {error}"))
            }
        }
    }
}

impl From<String> for ReplayError {
    fn from(error: String) -> Self { Self::Failed(error) }
}

impl From<ReplayError> for String {
    fn from(error: ReplayError) -> Self {
        match error {
            ReplayError::OutOfFuel(stage) => format!("{stage}: {OUT_OF_FUEL}"),
            ReplayError::Failed(why) => why,
        }
    }
}

/// Where one concrete step of the binary (see [`step`]) ended.
pub(super) enum StepEnd {
    /// It entered cut block `block` with these parameter values, registers and memory.
    Cut {
        block: usize,
        params: Vec<Bits>,
        state: Case,
    },
    /// It completed with these observations.
    Exit(Observations),
    /// It took the edge `from -> to`, which closes a cycle avoiding every cut point.
    Uncut { from: usize, to: usize },
}

/// Runs `binary` in the IR interpreter from the start of `block` (with `values` bound)
/// in the registers and memory of `state`, until it enters a block of `cuts` or exits.
/// `entry` holds the entry registers (for the preserved-register observations).
#[allow(clippy::too_many_arguments)]
pub(super) fn step(
    binary: &Function,
    c: &Contract,
    block: usize,
    mut values: HashMap<ValueId, Bits>,
    state: &Case,
    entry: &Case,
    cuts: &[bool],
    uncut: &std::collections::BTreeSet<(usize, usize)>,
    block_budget: u64,
    undef_flags: &[(ChoiceKey, u16)],
) -> Result<StepEnd, StepReplayError> {
    let executable = Executable::new(binary)?;
    let block_id = BlockId(u32::try_from(block).map_err(|_| "block index out of range")?);
    let params = &binary.blocks.get(block).ok_or("resume block out of range")?.params;
    let live_ins = executable.block_live_ins(block_id).ok_or("resume block out of range")?;
    let bindings: Vec<_> = params
        .iter()
        .map(|param| param.id)
        .chain(live_ins)
        .filter_map(|id| values.remove(&id).map(|bits| (id, bits)))
        .collect();
    let prepared = executable
        .prepare_resume(block_id, &bindings)
        .map_err(|error| error.to_string())?;
    let mut machine = Executable::resume_prepared(prepared);
    let frozen = c.frozen(&entry.registers)?;
    let c = frozen.as_ref();
    let mut memory = PhysicalMemory::all(c);
    memory.reset_all(c, state);
    let mut registers = state.registers.clone();
    let mut stores = Vec::new();
    let mut end = None;
    {
        let mut host = Host::with_undef_flags(c, c.binary_bus, &memory, &mut registers, &mut stores, 0, ReplayFlags::Model(undef_flags));
        host.protected.extend(active_slot(c, entry));
        host.bind_return(entry)?;
        let mut stack = c.calls.as_ref().map(|p| crate::receipt::InvocationStack::new(&p.bodies, crate::receipt::wire::MAX_DEPTH));
        'blocks: for _ in 0..block_budget {
            loop {
                let site = machine.site().ok_or("missing replay site")?;
                host.set_site(site);
                let mut at = match site { Site::Term(b) => Some(b.0 as usize), Site::Inst(..) => None };
                if let Step::Exit(exit) = machine.step(&mut host).map_err(host.replay_failure)? {
                    if let Some(stack) = &mut stack
                        && let Some(Site::Term(caller)) = host.advance(stack, &mut machine, site, &exit)? {
                        at = Some(caller.0 as usize);
                    } else {
                        host.check_return(Some(site), &machine, &exit)?;
                        end = Some(Ok(exit));
                        break 'blocks;
                    }
                }
                if at.is_some() && stack.as_ref().is_some_and(|s| s.nested()) { break; }
                if let Some(from) = at {
                    if let Some(Site::Inst(next, _) | Site::Term(next)) = machine.site() {
                        let to = next.0 as usize;
                        if uncut.contains(&(from, to)) {
                            end = Some(Err(StepEnd::Uncut { from, to }));
                            break 'blocks;
                        }
                        if cuts.get(to) == Some(&true) {
                            end = Some(Err(StepEnd::Cut {
                                block: to,
                                params: Vec::new(),
                                state: Case {
                                    registers: BTreeMap::new(),
                                    memory: Vec::new(),
                                },
                            }));
                            break 'blocks;
                        }
                    }
                    break;
                }
            }
        }
    }
    match end.ok_or(StepReplayError::OutOfFuel)? {
        Err(StepEnd::Cut { block: cut, .. }) => {
            let params = binary.blocks[cut]
                .params
                .iter()
                .map(|p| machine.value(p.id).cloned().ok_or("unbound cut parameter"))
                .collect::<Result<_, _>>()?;
            let memory = memory.all_bytes(c);
            Ok(StepEnd::Cut {
                block: cut,
                params,
                state: Case { registers, memory },
            })
        }
        Err(other) => Ok(other),
        Ok(exit) => {
            let mut observations = Observations {
                outputs: Vec::new(),
                preserved: Vec::new(),
                stores,
            };
            observe(c, Side::Binary, c.binary_exit, exit, &registers, &memory, entry, &mut observations, true)?;
            Ok(StepEnd::Exit(observations))
        }
    }
}

/// Conjoin masks and choose one value per resolved physical byte. An
/// underflowing displacement or contradictory alias is not an entry state.
fn admissible(c: &Contract, input: &mut Case) -> Result<bool, String> {
    if c.dynamic_layout() {
        let Ok(frozen) = c.frozen(&input.registers) else { return Ok(false) };
        let (_, layout) = frozen.physical_layout()?;
        let mut values = BTreeMap::new();
        for (r, bytes) in frozen.regions.iter().zip(&mut input.memory) {
            let start = r.absolute_base()?;
            for (j, b) in bytes.iter_mut().enumerate() {
                let at = start + j as u64;
                let (mask, _) = layout[&at];
                *b = *values.entry(at).or_insert(mask.value | (*b & mask.free));
            }
        }
        return entry_requires_hold(&frozen, input);
    }
    entry_requires_hold(c, input)
}

/// Up to `count` admissible edge/random cases. Sampling is heuristic;
/// sparse domains still go through the full inductive checker.
pub(super) fn sample_cases(c: &Contract, seed: u64, count: usize) -> Result<Vec<Case>, String> {
    let mut cases = Cases::new(c, seed);
    let mut samples = Vec::new();
    for i in 0..count.saturating_mul(16) {
        cases.fill(i);
        if admissible(c, &mut cases.input)? {
            samples.push(cases.input.clone());
            if samples.len() == count { break; }
        }
    }
    Ok(samples)
}

pub(super) struct CutTrace {
    pub(super) visits: Vec<CutState>,
    pub(super) end: CutTraceEnd,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum CutTraceEnd {
    /// Exited or faulted without exhausting a trace resource cap.
    Finished,
    VisitLimit,
    BlockLimit,
}

/// The states in which a run of `binary` in the IR interpreter from the entry `case`
/// enters a block of `cuts`, in order: at most `max_visits`, within `block_budget`
/// blocks. A run that faults or exhausts its budget ends the trace; every recorded
/// state was reached by the run.
pub(super) fn cut_trace(
    binary: &Function,
    c: &Contract,
    case: &Case,
    cuts: &[bool],
    max_visits: usize,
    block_budget: u64,
) -> Result<CutTrace, String> {
    trace_original(binary, c, case, cuts, max_visits, block_budget, None)
}

fn trace_original(
    binary: &Function,
    c: &Contract,
    case: &Case,
    cuts: &[bool],
    max_visits: usize,
    block_budget: u64,
    tape: Option<&OriginalTape>,
) -> Result<CutTrace, String> {
    let executable = Executable::new(binary)?;
    let frozen = c.frozen(&case.registers)?;
    let c = frozen.as_ref();
    let mut memory = PhysicalMemory::all(c);
    memory.reset_all(c, case);
    let args = Side::Binary
        .arguments(c)
        .iter()
        .map(|source| match source {
            Source::Constant(value) => Ok(value.clone()),
            Source::Register(reg) => register(&case.registers, *reg),
            Source::Memory(word) => raw_word(c, &memory, *word, &case.registers),
        })
        .collect::<Result<Vec<_>, String>>()?;
    let machine = executable.start(&args)?;
    let mut registers = case.registers.clone();
    let mut stores = Vec::new();
    let flags = tape.map_or(ReplayFlags::Model(&[]), ReplayFlags::Original);
    let mut host = Host::with_undef_flags(c, c.binary_bus, &memory, &mut registers, &mut stores, 0, flags);
    host.protected.extend(active_slot(c, case));
    host.bind_return(case)?;
    let stack = c.calls.as_ref().map(|plan| crate::receipt::InvocationStack::new(&plan.bodies, crate::receipt::wire::MAX_DEPTH));
    let mut visits = Vec::new();
    let result = drive(machine, &mut host, stack, block_budget, |machine, host| {
        let Some(Site::Term(block) | Site::Inst(block, _)) = machine.site() else {
            return Err("missing original block entry".into());
        };
        let header = block.0 as usize;
        if cuts.get(header) != Some(&true) { return Ok(true); }
        if visits.len() == max_visits { return Ok(false); }
        let params = binary.blocks[header].params.iter()
            .map(|p| machine.value(p.id).cloned().ok_or("unbound cut parameter"))
            .collect::<Result<_, _>>()?;
        let state = Case { registers: host.registers().clone(), memory: memory.all_bytes(c) };
        visits.push(CutState { header, state, params });
        Ok(true)
    });
    let end = match result {
        Ok(None) => CutTraceEnd::VisitLimit,
        Err(StepReplayError::OutOfFuel) => CutTraceEnd::BlockLimit,
        Err(error) if tape.is_some() => return Err(error.to_string()),
        Err(_) => CutTraceEnd::Finished, // heuristic samples may end at a fault
        Ok(Some(exit)) => {
            if let Some(tape) = tape {
                if host.recorded_choices().len() != tape.flags.len() { return Err("surplus replay choices".into()); }
                let mut out = empty_observations(c);
                observe(c, Side::Binary, c.binary_exit, exit, host.registers(), &memory, case, &mut out, true)
                    .map_err(|e| e.to_string())?;
            }
            CutTraceEnd::Finished
        }
    };
    Ok(CutTrace { visits, end })
}

/// The spec's observations on the entry `case`, in the IR interpreter.
/// The spec's observations on `case`; `None` when it runs out of `block_budget` (not a
/// failure of the spec), an error when its run fails.
pub(super) fn spec_observations(
    spec: &Function,
    c: &Contract,
    case: &Case,
    block_budget: u64,
) -> Result<Option<Observations>, String> {
    let spec = Executable::new(spec).map_err(|error| format!("spec: {error}"))?;
    let frozen = c.frozen(&case.registers)?;
    let mut state = State::new(&frozen);
    let mut expected = empty_observations(c);
    match state.run(case, Side::Spec, 0, &mut expected, |args, host| {
        interpret(&spec, args, host, block_budget)
    }) {
        Ok(()) => Ok(Some(expected)),
        Err(StepReplayError::OutOfFuel) => Ok(None),
        Err(error) => Err(format!("spec replay: {error}")),
    }
}

/// Fills the outputs and preserved registers of `out` (its stores are the caller's)
/// for a run that ended with `exit` in `registers` and `memory`; `entry` holds the
/// entry registers (the spec side's preserved values).
#[allow(clippy::too_many_arguments)]
fn observe(
    c: &Contract,
    side: Side,
    expected_exit: BinaryExit,
    exit: Exit,
    registers: &BTreeMap<RegId, Bits>,
    memory: &PhysicalMemory,
    entry: &Case,
    out: &mut Observations,
    machine_side: bool,
) -> Result<(), StepReplayError> {
    let returns = match (expected_exit, exit) {
        (BinaryExit::Return, Exit::Return(values)) => values,
        (BinaryExit::MachineReturn, Exit::IndirectJump(actual)) => {
            let (target, sp, expected) = return_state(c, entry)?;
            if target != actual || register(registers, sp)?.low_u64() != expected {
                return Err(StepReplayError::Fault("machine return token or SP mismatch".into()));
            }
            Vec::new()
        }
        (BinaryExit::Indirect(expected), Exit::IndirectJump(actual)) if expected == actual => Vec::new(),
        (expected, actual) => return Err(StepReplayError::Fault(format!("wrong exit: expected {expected:?}, got {actual:?}"))),
    };
    out.outputs.clear();
    for &(left, right) in &c.outputs {
        let location = match side {
            Side::Binary => left,
            Side::Spec => right,
        };
        out.outputs.push(match location {
            Output::Return(index) => returns
                .get(index)
                .cloned()
                .ok_or_else(|| format!("missing return value {index}"))?,
            Output::Register(reg) => register(registers, reg)?,
            Output::Memory(word) => raw_word(c, memory, word, &entry.registers)?,
        });
    }
    if let Some(predicate) = &c.postcondition {
        use crate::receipt::{Moment, ValueSource};
        let bit = match side {
            Side::Spec => Bits::from_u64(ir_core::ast::Width::B1, 1),
            Side::Binary => {
                let args = predicate
                    .arguments()
                    .iter()
                    .map(|arg| match arg {
                        ValueSource::Register {
                            when: Moment::Entry,
                            reg,
                        } => register(&entry.registers, *reg),
                        ValueSource::Register {
                            when: Moment::Exit,
                            reg,
                        } => register(registers, *reg),
                        ValueSource::Constant(bits) => Ok(bits.clone()),
                        ValueSource::Parameter(_) | ValueSource::Bytes { .. } => {
                            Err("unsupported snapshot argument".into())
                        }
                    })
                    .collect::<Result<Vec<_>, String>>()?;
                super::exact::inductive::evaluate(predicate.body().function(), &args)?.remove(0)
            }
        };
        out.outputs.push(bit);
    }
    let preserved = match side {
        Side::Binary => registers,
        Side::Spec if machine_side => registers,
        Side::Spec => &entry.registers,
    };
    out.preserved.clear();
    for &reg in &c.preserved {
        out.preserved.push(register(preserved, reg)?);
    }
    Ok(())
}

fn active_slot(c: &Contract, case: &Case) -> Option<u64> {
    let program = c.machine.as_ref()?;
    if c.binary_exit != BinaryExit::MachineReturn || program.stack_abi().is_none() { return None; }
    case.registers.get(&program.machine_body()?.sp).map(Bits::low_u64)
}

fn return_state(c: &Contract, case: &Case) -> Result<(ir_core::provenance::Address, RegId, u64), String> {
    use arch_common::call::ReturnStorage;
    let program = c.machine.as_ref().ok_or("missing return provenance")?;
    let body = program.machine_body().ok_or("missing machine body")?;
    let boundary = program.boundary().ok_or("missing return boundary")?;
    let sp = register(&case.registers, body.sp)?.low_u64();
    if sp % u64::from(body.stack.modulus) != u64::from(body.stack.residue)
        || (c.address_rule() == super::AddressRule::MipsSignExtended32 && sp as i32 as i64 as u64 != sp) {
        return Err("invalid entry SP".into());
    }
    let (raw, next) = match boundary.storage() {
        ReturnStorage::Stack { adjust, .. } => {
            let home = u64::from(body.home);
            let window = 8u64.checked_add(home).ok_or("wrapping return window")?;
            let last = sp.checked_add(window - 1).ok_or("wrapping return window")?;
            if !arch_common::registers::x86::canonical(sp)
                || !arch_common::registers::x86::canonical(last)
                || (sp >> 63) != (last >> 63)
            {
                return Err("noncanonical return window".into());
            }
            let mut raw = [0; 8];
            for i in 0..window {
                let a = sp.checked_add(i).ok_or("wrapping return window")?;
                let (r, off) = c.locate(a, 1).ok_or("missing return window byte")?;
                if !matches!(c.regions[r].kind, super::RegionKind::Ram | super::RegionKind::ObservedRam) {
                    return Err("return window must be writable RAM".into());
                }
                if (i as usize) < raw.len() {
                    raw[i as usize] = case.memory[r][off];
                }
            }
            let next = sp.checked_add(adjust.into()).ok_or("wrapping return SP")?;
            if !arch_common::registers::x86::canonical(next) || (sp >> 63) != (next >> 63) {
                return Err("invalid return SP".into());
            }
            (u64::from_le_bytes(raw), next)
        }
        ReturnStorage::Link { reg } => (register(&case.registers, reg)?.low_u64(), sp),
    };
    let addr = boundary.capture(raw).and_then(|t| boundary.decode(t)).map_err(|_| "invalid return token")?.address();
    Ok((addr, body.sp, next))
}

/// Evaluates all pure entry preconditions in `c.requires` against a concrete `case`.
pub(crate) fn entry_requires_hold(c: &Contract, case: &Case) -> Result<bool, String> {
    let frozen = c.frozen(&case.registers)?;
    let c = frozen.as_ref();
    if c.binary_exit == BinaryExit::MachineReturn && return_state(c, case).is_err() { return Ok(false); }
    let Some(requires) = &c.requires else {
        return Ok(true);
    };
    use crate::receipt::{Moment, Requirement, ValueSource};
    for req in &requires.conjuncts {
        if let Requirement::Predicate(pred) = req {
            let mut args = Vec::with_capacity(pred.arguments().len());
            for arg in pred.arguments() {
                let value = match arg {
                    ValueSource::Register { when: Moment::Entry, reg } => register(&case.registers, *reg)?,
                    ValueSource::Bytes { when: Moment::Entry, range, endian } => {
                        let base = c.resolve(&case.registers, *range)?;
                        let width = range
                            .len
                            .get()
                            .checked_mul(8)
                            .and_then(|n| u16::try_from(n).ok())
                            .and_then(ir_core::ast::Width::new)
                            .ok_or("invalid precondition byte span width")?;
                        let mut memory = PhysicalMemory::all(c);
                        memory.reset_all(c, case);
                        memory.read_word(c, base, width, *endian)?
                    }
                    ValueSource::Constant(bits) => bits.clone(),
                    ValueSource::Register { when: Moment::Exit, .. }
                    | ValueSource::Bytes { when: Moment::Exit, .. } => {
                        return Err("exit value in entry precondition".into());
                    }
                    ValueSource::Parameter(_) => {
                        return Err("unbound parameter in entry precondition".into());
                    }
                };
                args.push(value);
            }
            let out = super::exact::inductive::evaluate(pred.body().function(), &args)?;
            if out.first().is_none_or(|b| b.low_u64() == 0) {
                return Ok(false);
            }
        } else {
            return Err("only pure entry predicates are supported in Contract.requires".into());
        }
    }
    Ok(true)
}

/// Test the contracted observations with repeatable edge cases and random inputs.
/// A mismatch is a counterexample; a successful sample is not a proof.
pub fn differential(
    binary: &Function,
    spec: &Function,
    c: &Contract,
    options: DifferentialOptions,
) -> Result<Verdict, String> {
    differential_with_register_cases(binary, spec, c, options, |_| std::iter::empty())
}

/// Override selected entry registers by case index, leaving all other sampling
/// (and the native comparison) unchanged. Overrides must lie in the contract.
pub fn differential_with_register_cases<I: IntoIterator<Item = (RegId, u64)>>(
    binary: &Function,
    spec: &Function,
    c: &Contract,
    options: DifferentialOptions,
    mut overrides: impl FnMut(usize) -> I,
) -> Result<Verdict, String> {
    c.validate(binary, spec)?;
    if options.cases == 0 {
        return Err("differential comparison requires at least one case".into());
    }
    let start = Instant::now();
    let binary_windows = window_count(binary, Side::Binary.bus(c), c);
    let spec_windows = window_count(spec, Side::Spec.bus(c), c);
    let originals = (binary, spec);
    // Native lowering has no nested activation host. In that case run the
    // original bodies directly. No sampled candidate can authorize a claim.
    let native = if c.calls.is_none() && !c.has_overlaps() && c.binary_exit != BinaryExit::MachineReturn
        && c.address_rule() != super::AddressRule::MipsSignExtended32 {
        let binary = Native::compile_with(
            binary,
            CompileOptions {
                fast_regions: binary_windows,
            },
        )
        .map_err(|error| format!("compiling binary: {error}"))?;
        let spec = Native::compile_with(
            spec,
            CompileOptions {
                fast_regions: spec_windows,
            },
        )
        .map_err(|error| format!("compiling spec: {error}"))?;
        Some((binary, spec))
    } else {
        None
    };
    let mut cases = Cases::new(c, options.seed);
    let mut state = State::new(c);
    let mut actual = empty_observations(c);
    let mut expected = empty_observations(c);
    let mut sampled = 0usize;
    let mut attempts = 0usize;
    let max_attempts = options.cases.saturating_mul(16).max(64);
    while sampled < options.cases {
        if attempts >= max_attempts {
            return Err("could not sample enough cases satisfying entry preconditions".into());
        }
        let i = attempts;
        attempts += 1;
        cases.fill(i);
        for (reg, value) in overrides(sampled) {
            match c.registers.get(&reg) {
                Some(init)
                    if init.width().bits() <= 64
                        && (init.width().bits() == 64 || value <= (u64::MAX >> (64 - init.width().bits())))
                        && init.contains(&Bits::from_u64(init.width(), value)) =>
                {
                    cases.input.registers.insert(reg, Bits::from_u64(init.width(), value));
                }
                _ => {
                    return Err(format!(
                        "case {sampled}: differential override for register {} is outside its declared range",
                        reg.0
                    ));
                }
            }
        }
        if !admissible(c, &mut cases.input)? {
            continue;
        }
        let i = sampled;
        sampled += 1;
        let undef_flags = if let Some((binary, spec)) = &native {
            state
                .run(&cases.input, Side::Binary, binary_windows, &mut actual, |args, host| {
                    run_native(binary, args, host, binary_windows, options.block_budget).map_err(Into::into)
                })
                .map_err(|error| format!("binary case {i}: {error}"))?;
            state
                .run(&cases.input, Side::Spec, spec_windows, &mut expected, |args, host| {
                    run_native(spec, args, host, spec_windows, options.block_budget).map_err(Into::into)
                })
                .map_err(|error| format!("spec case {i}: {error}"))?;
            if actual == expected {
                continue;
            }
            let (left, right, recorded) = replay_with_undef_flags_recorded(originals.0, originals.1, c, &cases.input, options.block_budget, &[])?;
            if left != actual || right != expected {
                return Err("native candidate did not reproduce on the original bodies".into());
            }
            recorded
        } else {
            // Only differential execution may sample undefined flags. Record
            // every dynamic choice, including those in receipt-backed calls.
            let flags = if c.symbolic_undefined_flags && (c.machine.is_some() || c.calls.is_some()) {
                ReplayFlags::Sample
            } else {
                ReplayFlags::Model(&[])
            };
            let (left, right, recorded) = replay_with_undef_flags_inner(binary, spec, c, &cases.input, options.block_budget, flags)?;
            actual = left;
            expected = right;
            recorded
        };
        if actual != expected {
            return Ok(Verdict::Counterexample(Box::new(Counterexample {
                inputs: cases.input,
                binary_outputs: actual,
                spec_outputs: expected,
                case: Some(i),
                undef_flags,
            })));
        }
    }
    Ok(Verdict::DifferentialPassed {
        cases: options.cases,
        elapsed_ms: start.elapsed().as_millis(),
    })
}

fn original_witness(plan: &crate::receipt::CallPlan, c: &Contract, case: &Case) -> crate::receipt::Witness {
    crate::receipt::Witness {
        subject: plan.bodies.subject(),
        initial: crate::receipt::InitialState {
            registers: case.registers.clone(),
            memory: c.regions.iter().zip(&case.memory).filter(|(r, _)| r.kind != RegionKind::MmioWrite)
                .flat_map(|(r, bytes)| bytes.iter().enumerate().map(move |(i, &b)| (r.absolute_base().expect("frozen region") + i as u64, b))).collect(),
            ..Default::default()
        },
        replies: Box::new([]),
    }
}

/// Replay a concrete case in the independent IR interpreter, with the same
/// contract and block-budget units as native execution.
pub fn replay(
    binary: &Function,
    spec: &Function,
    c: &Contract,
    case: &Case,
    block_budget: u64,
) -> Result<(Observations, Observations), String> {
    replay_with_undef_flags(binary, spec, c, case, block_budget, &[])
}

/// Replay a concrete witness with its persisted keyed undefined-flag tape.
/// The tape is always treated as explicit (including when empty): any
/// `read_input[0, bv16]` site executed during replay must be present in
/// `choices` rather than defaulting to zero.
fn decode_unique_choices(choices: &[crate::spec::ChoiceEntry]) -> Result<Vec<(ChoiceKey, u16)>, String> {
    let mut seen = std::collections::BTreeSet::new();
    let mut keyed = Vec::with_capacity(choices.len());
    for entry in choices {
        let (key, val) = ChoiceKey::from_entry(entry)?;
        if !seen.insert(key.clone()) {
            return Err(format!("duplicate choice key in explicit tape at {:?}", key.inst));
        }
        keyed.push((key, val));
    }
    Ok(keyed)
}

// Supplied IR need not have a machine binding or invocation plan. Its entry
// still names the root of every dynamic choice, including callee choices.
struct OriginalTape {
    root: Address,
    flags: Vec<(ChoiceKey, u16)>,
}

impl ReplayService {
    /// Concrete validation is against the entire requested entry domain,
    /// not the reached path or an inferred invariant. Preserve the dynamic
    /// choice order produced by the host rather than the input map order.
    /// As for [`Self::cuts`], lifted programs require their exact machine
    /// binding; only supplied IR may omit it. Calls use the original resolver,
    /// never a site-axiom plan. Each side has `block_budget` across all frames.
    pub fn compare(
        original: &crate::receipt::Program,
        reference: &Function,
        requested: &Contract,
        case: &Case,
        choices: &[crate::spec::ChoiceEntry],
        block_budget: u64,
    ) -> Result<OriginalReplay, String> {
        let tape = Self::tape(original, requested, choices)?;
        let (actual, expected, recorded) = replay_with_undef_flags_inner(
            original.original().function(), reference, requested, case, block_budget,
            ReplayFlags::Original(&tape),
        )?;
        if recorded.len() != tape.flags.len() { return Err("surplus replay choices".into()); }
        Ok(OriginalReplay { actual, expected, choices: recorded })
    }

    /// Visits from one original entry, including initial and repeated cuts.
    /// Unlike heuristic sampling, never return a clipped or faulted trace.
    pub fn cuts(
        original: &crate::receipt::Program,
        requested: &Contract,
        case: &Case,
        choices: &[crate::spec::ChoiceEntry],
        cuts: &[BlockId],
        max_visits: usize,
        block_budget: u64,
    ) -> Result<Vec<CutState>, String> {
        let binary = original.original().function();
        let tape = Self::tape(original, requested, choices)?;
        requested.validate_binary(binary)?;
        requested.validate_case(case)?;
        if !entry_requires_hold(requested, case)? { return Err("case violates entry preconditions".into()); }
        let mut selected = vec![false; binary.blocks.len()];
        for &cut in cuts {
            *selected.get_mut(cut.0 as usize).ok_or("invalid original cut")? = true;
        }
        let trace = trace_original(binary, requested, case, &selected, max_visits, block_budget, Some(&tape))?;
        match trace.end {
            CutTraceEnd::Finished => Ok(trace.visits),
            CutTraceEnd::VisitLimit => Err("cut visit limit exhausted".into()),
            CutTraceEnd::BlockLimit => Err(OUT_OF_FUEL.into()),
        }
    }

    fn tape(
        original: &crate::receipt::Program,
        requested: &Contract,
        choices: &[crate::spec::ChoiceEntry],
    ) -> Result<OriginalTape, String> {
        // SiteAxiomPlan::is_empty covers symbolic sites and premises only.
        if requested.site_axioms.as_ref().is_some_and(|p| {
            !p.is_empty() || !p.callee_bodies.is_empty() || !p.call_resumes.is_empty()
        }) {
            return Err("original replay does not accept site axioms".into());
        }
        if original.machine_body().is_some() && requested.machine.is_none() {
            return Err("missing original machine binding".into());
        }
        if requested.machine.is_some() || requested.calls.is_some() {
            let subject = crate::proof::SubjectKey::new(original);
            if requested.machine.as_ref().is_some_and(|p| crate::proof::SubjectKey::new(p) != subject) {
                return Err("original machine binding mismatch".into());
            }
            if let Some(plan) = &requested.calls
                && (plan.root() != original.entry() || plan.bodies.programs().get(&original.entry())
                    .is_none_or(|root| crate::proof::SubjectKey::new(root) != subject))
            {
                return Err("original call root mismatch".into());
            }
        }
        if !choices.is_empty() && (!requested.symbolic_undefined_flags || requested.binary_bus != Bus::Flat) {
            return Err("undefined-flag choices are disabled for this binary".into());
        }
        Ok(OriginalTape { root: original.entry(), flags: decode_unique_choices(choices)? })
    }
}

pub fn replay_with_choices(
    binary: &Function,
    spec: &Function,
    c: &Contract,
    case: &Case,
    block_budget: u64,
    choices: &[crate::spec::ChoiceEntry],
) -> Result<(Observations, Observations), String> {
    let keyed = decode_unique_choices(choices)?;
    let (actual, expected, _) = replay_with_undef_flags_inner(binary, spec, c, case, block_budget, ReplayFlags::Explicit(&keyed))?;
    Ok((actual, expected))
}

/// Replay a concrete case, feeding the SMT model's chosen `arch_x86::UNDEFINED_FLAGS`
/// (`input 0, bv16`) values by original dynamic site to the binary host.
pub(super) fn replay_with_undef_flags(
    binary: &Function,
    spec: &Function,
    c: &Contract,
    case: &Case,
    block_budget: u64,
    undef_flags: &[(ChoiceKey, u16)],
) -> Result<(Observations, Observations), String> {
    let (actual, expected, _) = replay_with_undef_flags_inner(binary, spec, c, case, block_budget, ReplayFlags::Model(undef_flags))?;
    Ok((actual, expected))
}

pub(super) fn replay_with_undef_flags_recorded(
    binary: &Function,
    spec: &Function,
    c: &Contract,
    case: &Case,
    block_budget: u64,
    undef_flags: &[(ChoiceKey, u16)],
) -> Result<(Observations, Observations, Vec<crate::spec::ChoiceEntry>), ReplayError> {
    replay_with_undef_flags_inner(binary, spec, c, case, block_budget, ReplayFlags::Model(undef_flags))
}

#[derive(Clone, Copy)]
enum ReplayFlags<'a> {
    Model(&'a [(ChoiceKey, u16)]),
    Explicit(&'a [(ChoiceKey, u16)]),
    Original(&'a OriginalTape),
    Sample,
}

fn replay_with_undef_flags_inner(
    binary: &Function,
    spec: &Function,
    c: &Contract,
    case: &Case,
    block_budget: u64,
    flags: ReplayFlags<'_>,
) -> Result<(Observations, Observations, Vec<crate::spec::ChoiceEntry>), ReplayError> {
    c.validate(binary, spec)?;
    c.validate_case(case)?;
    let frozen = c.frozen(&case.registers)?;
    let c = frozen.as_ref();
    if !entry_requires_hold(c, case)? {
        return Err(ReplayError::Failed("case violates entry preconditions".into()));
    }
    let spec = Executable::new(spec).map_err(|error| format!("spec: {error}"))?;
    let mut state = State::new(c);
    let mut actual = empty_observations(c);
    let mut expected = empty_observations(c);
    let mut recorded = Vec::new();
    // Use the full register bank and RAM even if the terminal projection
    // omits the stack pointer or a precondition input.
    let stage = if c.calls.is_some() { "original-body replay" } else { "binary replay" };
    state.run_with_undef_flags_mode_explicit(case, Side::Binary, c.binary_bus, c.binary_exit, 0, flags, true, &mut actual, |args, host| {
        host.set_dead_undef_sites(binary);
        let stack = c.calls.as_ref().map(|plan| crate::receipt::InvocationStack::new(&plan.bodies, crate::receipt::wire::MAX_DEPTH));
        let machine = Executable::new(binary)?.start(args)?;
        let exit = drive(machine, host, stack, block_budget, |_, _| Ok(true))?.expect("uninterrupted replay");
        recorded = host.recorded_choices().iter().map(|(k, v)| k.to_entry(*v)).collect();
        Ok(exit)
    }).map_err(|error| ReplayError::at(stage, error))?;
    state
        .run(case, Side::Spec, 0, &mut expected, |args, host| {
            interpret(&spec, args, host, block_budget)
        })
        .map_err(|error| ReplayError::at("spec replay", error))?;
    Ok((actual, expected, recorded))
}

/// Replay a concrete witness with persisted choice tape and authenticated
/// `site_axioms.callee_bodies` (concrete-only callee replay; zero SMT trust).
/// The choice tape is always explicit: any executed `read_input[0, bv16]` site
/// absent from `choices` fails closed.
/// The caller authenticates the site plan; replay checks targets and resumes.
/// `block_budget` is per side and includes every nested callee block.
pub fn replay_with_axioms_and_choices(
    binary: &Function,
    spec: &Function,
    c: &Contract,
    case: &Case,
    block_budget: u64,
    choices: &[crate::spec::ChoiceEntry],
) -> Result<(Observations, Observations), String> {
    let keyed = decode_unique_choices(choices)?;
    let (actual, expected, _) = replay_with_callees_inner(binary, spec, c, case, block_budget, ReplayFlags::Explicit(&keyed), &[], None, false)?;
    Ok((actual, expected))
}

/// Replay both sides concretely for `miter_with_axioms`, following direct and
/// indirect `Term::Call`s into authenticated real machine `callee_bodies` on a
/// bounded call stack. Returns `Err` if any target body is missing, a return
/// target mismatches `call_resumes`, or fuel is exhausted — callers must keep
/// such cases as `AbstractCountermodel` rather than promoting them.
#[allow(clippy::too_many_arguments)]
pub(super) fn replay_with_callees(
    left: &Function,
    right: &Function,
    c: &Contract,
    case: &Case,
    block_budget: u64,
    left_undef_flags: &[(ChoiceKey, u16)],
    right_undef_flags: &[(ChoiceKey, u16)],
    right_plan: Option<&super::SiteAxiomPlan>,
    compare_mode: bool,
) -> Result<(Observations, Observations, Vec<crate::spec::ChoiceEntry>), String> {
    replay_with_callees_inner(left, right, c, case, block_budget, ReplayFlags::Model(left_undef_flags), right_undef_flags, right_plan, compare_mode)
}

#[allow(clippy::too_many_arguments)]
fn replay_with_callees_inner(
    left: &Function,
    right: &Function,
    c: &Contract,
    case: &Case,
    block_budget: u64,
    flags: ReplayFlags<'_>,
    right_undef_flags: &[(ChoiceKey, u16)],
    right_plan: Option<&super::SiteAxiomPlan>,
    compare_mode: bool,
) -> Result<(Observations, Observations, Vec<crate::spec::ChoiceEntry>), String> {
    let left_plan = c.site_axioms.as_deref();
    if !compare_mode && left_plan.is_none_or(|p| p.callee_bodies.is_empty()) {
        return replay_with_undef_flags_inner(left, right, c, case, block_budget, flags).map_err(Into::into);
    }
    c.validate(left, right)?;
    c.validate_case(case)?;
    let frozen = c.frozen(&case.registers)?;
    let c = frozen.as_ref();
    if !entry_requires_hold(c, case)? {
        return Err("case violates entry preconditions".into());
    }
    let mut state = State::new(c);
    let mut actual = empty_observations(c);
    let mut expected = empty_observations(c);
    let mut recorded = Vec::new();
    let mut left_remaining = block_budget;
    state
        .run_with_undef_flags_mode_explicit(case, Side::Binary, c.binary_bus, c.binary_exit, 0, flags, true, &mut actual, |args, host| {
            host.set_dead_undef_sites(left);
            let res = run_callee_frame(
                None,
                left,
                left_plan,
                args,
                host,
                &mut left_remaining,
                0,
            )?
            .ok_or(StepReplayError::OutOfFuel);
            recorded.extend(host.recorded_choices().iter().map(|(k, v)| k.to_entry(*v)));
            res
        })
        .map_err(|error| format!("left replay: {error}"))?;
    let right_bus = if compare_mode { c.binary_bus } else { c.spec_bus };
    let right_exit = if compare_mode { c.binary_exit } else { BinaryExit::Return };
    let right_undef = if compare_mode { right_undef_flags } else { &[] };
    let mut right_remaining = block_budget;
    state
        .run_with_undef_flags_mode_explicit(case, Side::Spec, right_bus, right_exit, 0, ReplayFlags::Model(right_undef), compare_mode, &mut expected, |args, host| {
            if compare_mode {
                host.set_dead_undef_sites(right);
                let res = run_callee_frame(
                    None,
                    right,
                    right_plan,
                    args,
                    host,
                    &mut right_remaining,
                    0,
                )?;
                recorded.extend(host.recorded_choices().iter().map(|(k, v)| k.to_entry(*v)));
                res.ok_or(StepReplayError::OutOfFuel)
            } else {
                let exec = Executable::new(right).map_err(|error| format!("spec: {error}"))?;
                interpret(&exec, args, host, block_budget)
            }
        })
        .map_err(|error| format!("right replay: {error}"))?;
    Ok((actual, expected, recorded))
}

fn run_callee_frame(
    owner: Option<ir_core::provenance::Address>,
    function: &Function,
    plan: Option<&super::SiteAxiomPlan>,
    args: &[Bits],
    host: &mut Host<'_>,
    remaining: &mut u64,
    depth: usize,
) -> Result<Option<Exit>, String> {
    const MAX_DEPTH: usize = 32;
    let executable = Executable::new(function)?;
    let mut machine = executable.start(args)?;
    while *remaining > 0 {
        *remaining -= 1;
        loop {
            let site = machine.site();
            if let Some(s) = site {
                host.set_site(s);
            }
            let terminator = matches!(site, Some(Site::Term(_)));
            match machine.step(host)? {
                Step::Exit(Exit::Call(target)) => {
                    if depth >= MAX_DEPTH {
                        return Err("callee replay depth limit exhausted".into());
                    }
                    let evidence = plan.ok_or("missing callee replay evidence")?;
                    let Some(callee_fn) = evidence.callee_bodies.get(&target) else {
                        return Err(format!("missing callee body for {target:#x?}"));
                    };
                    let expected_resume = match site {
                        Some(Site::Term(block)) => evidence.call_resumes.get(&(owner, block)).copied(),
                        _ => None,
                    };
                    let Some((want, boundary)) = expected_resume else {
                        return Err(format!("missing resume metadata for call to {target:#x?}"));
                    };
                    let sp_before = match boundary.storage() {
                        arch_common::call::ReturnStorage::Stack { sp, adjust, width, .. } => {
                            let before = host.read_reg(sp).ok_or("missing callee stack pointer")?;
                            if before.width() != width { return Err("wrong stack pointer width".into()); }
                            Some((sp, before, u64::from(adjust)))
                        }
                        arch_common::call::ReturnStorage::Link { .. } => None,
                    };
                    // Isolate nested callee undefined-flag choices from the caller's
                    // choice stream at every nesting depth (never shift caller ordinals).
                    let call_block = match site {
                        Some(Site::Term(b)) => b,
                        _ => return Err(format!("missing call-site block for {target:#x?}")),
                    };
                    host.enter_call(call_block, callee_fn);
                    if let Some((_, sp, _)) = &sp_before { host.protected.push(sp.low_u64()); }
                    let callee_res = run_callee_frame(
                        Some(target),
                        callee_fn,
                        plan,
                        &[],
                        host,
                        remaining,
                        depth + 1,
                    );
                    if sp_before.is_some() { host.protected.pop(); }
                    host.leave_call();
                    let Some(callee_exit) = callee_res? else {
                        return Ok(None);
                    };
                    match callee_exit {
                        Exit::IndirectJump(addr) if addr == want => {}
                        Exit::IndirectJump(addr) => {
                            return Err(format!(
                                "callee return target {addr:#x?} != expected resume {want:#x?}"
                            ));
                        }
                        other @ (Exit::Return(_) | Exit::Call(_) | Exit::Trap(_)) => {
                            return Err(format!("unexpected callee exit {other:?}"));
                        }
                    }
                    if let Some((sp, before, adj)) = sp_before {
                        let after = host.read_reg(sp).ok_or("callee dropped stack pointer")?;
                        if after.width() != before.width()
                            || Some(after.low_u64()) != before.low_u64().checked_add(adj)
                        {
                            return Err(format!(
                                "callee return failed to restore SP: before={:#x}, after={:#x}, expected +{adj}",
                                before.low_u64(),
                                after.low_u64()
                            ));
                        }
                    }
                    break;
                }
                Step::Exit(exit) => {
                    if depth == 0 { host.check_return(site, &machine, &exit).map_err(|e| e.to_string())?; }
                    return Ok(Some(exit));
                }
                Step::Advanced(_) => {
                    if terminator {
                        break;
                    }
                }
            }
        }
    }
    Ok(None)
}

/// Observe a successful original prefix, including ordinary (unmonitored) RAM.
/// The return slot is checked at invocation boundaries, not made read-only:
/// doing so here would hide a store that needs to be witnessed.
pub(super) fn replay_prefix<T>(
    binary: &Function,
    c: &Contract,
    case: &Case,
    choices: &[crate::spec::ChoiceEntry],
    mut blocks: usize,
    mut observe: impl FnMut(u64, Site, &ir_eval::Machine<'_>) -> Result<Option<T>, String>,
) -> Result<(T, Vec<crate::spec::ChoiceEntry>), String> {
    if !choices.is_empty() && (!c.symbolic_undefined_flags || c.binary_bus != Bus::Flat) {
        return Err("undefined-flag choices are disabled for this binary".into());
    }
    let tape = decode_unique_choices(choices)?;
    let frozen = c.frozen(&case.registers)?;
    let c = frozen.as_ref();
    let mut memory = PhysicalMemory::all(c);
    memory.reset_all(c, case);
    let mut regs = case.registers.clone();
    let args = c.binary_args.iter().map(|v| match v {
        Source::Constant(v) => Ok(v.clone()),
        Source::Register(r) => register(&regs, *r),
        Source::Memory(w) => raw_word(c, &memory, *w, &case.registers),
    }).collect::<Result<Vec<_>, String>>()?;
    let mut stores = Vec::new();
    let mut host = Host::with_undef_flags(c, c.binary_bus, &memory, &mut regs, &mut stores, 0, ReplayFlags::Explicit(&tape));
    let mut machine = Executable::new(binary)?.start(&args)?;
    for step in 0..u64::MAX {
        if blocks == 0 { return Err(OUT_OF_FUEL.into()); }
        let site = machine.site().ok_or("missing original replay site")?;
        host.set_site(site);
        if matches!(machine.step(&mut host)?, Step::Exit(_)) { break; }
        if let Some(value) = observe(step, site, &machine)? {
            let used = host.recorded_choices().iter().map(|(key, value)| key.to_entry(*value)).collect();
            return Ok((value, used));
        }
        blocks -= usize::from(matches!(site, Site::Term(_)));
    }
    Err("original prefix did not reproduce a successful overlapping effect".into())
}

/// A reachability witness must suspend at this exact original terminator.
pub(super) fn replay_binary(
    binary: &Function,
    c: &Contract,
    case: &Case,
    mut budget: u64,
    owner: Option<ir_core::provenance::Address>,
    block: BlockId,
) -> Result<(), String> {
    c.validate_case(case)?;
    let frozen = c.frozen(&case.registers)?;
    let c = frozen.as_ref();
    if let Some(plan) = &c.calls {
        let owner = owner.unwrap_or_else(|| plan.root());
        let point = crate::receipt::ReplayPoint {
            owner, site: Site::Term(block), phase: crate::receipt::Phase::Before, occurrence: 0,
        };
        if !matches!(plan.bodies.original(owner).and_then(|f| f.function().blocks.get(block.0 as usize))
            .map(|b| &b.term), Some(ir_core::ast::Term::Call { .. })) {
            return Err("selected site is not an original call".into());
        }
        return plan.bodies.replay_blocks(original_witness(plan,c,case), Some(point), budget)
            .map(drop).map_err(|e| format!("original-body call replay: {e}"));
    }
    let binary = Executable::new(binary)?;
    let mut memory = PhysicalMemory::all(c);
    memory.reset_all(c, case);
    let mut regs = case.registers.clone();
    let mut stores = Vec::new();
    let args = c
        .binary_args
        .iter()
        .map(|v| match v {
            Source::Constant(v) => Ok(v.clone()),
            Source::Register(r) => register(&regs, *r),
            Source::Memory(w) => raw_word(c, &memory, *w, &case.registers),
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut host = Host::new(c, c.binary_bus, &memory, &mut regs, &mut stores, 0);
    host.protected.extend(active_slot(c, case));
    host.bind_return(case)?;
    let mut machine = binary.start(&args)?;
    while budget > 0 {
        let site = machine.site();
        if matches!(site, Some(Site::Term(_))) {
            budget -= 1;
        }
        if let Step::Exit(exit) = machine.step(&mut host)? {
            return if matches!(exit, Exit::Call(_)) && site == Some(Site::Term(block)) {
                Ok(())
            } else {
                Err("replay did not reach the modeled call".into())
            };
        }
    }
    Err(OUT_OF_FUEL.into())
}

fn run_native(
    program: &Native<'_>,
    args: &[Bits],
    host: &mut Host<'_>,
    windows: usize,
    block_budget: u64,
) -> Result<Exit, String> {
    let mut machine = program.start(args)?;
    if windows == 0 {
        machine.run(host, block_budget)
    } else {
        machine.run_fast(host, block_budget)
    }
}

pub(super) const OUT_OF_FUEL: &str = "interpreter block budget exhausted";

fn interpret(
    program: &Executable<'_>,
    args: &[Bits],
    host: &mut Host<'_>,
    block_budget: u64,
) -> Result<Exit, StepReplayError> {
    Ok(drive(program.start(args)?, host, None, block_budget, |_, _| Ok(true))?.expect("uninterrupted replay"))
}

/// One driver for original entries, returning callees, cut traces and the
/// reference. The visitor sees root block entries only; it cannot edit state.
fn drive<'a>(
    mut machine: ir_eval::Machine<'a>,
    host: &mut Host<'_>,
    mut stack: Option<crate::receipt::InvocationStack<'a>>,
    mut blocks: u64,
    mut visit: impl FnMut(&ir_eval::Machine<'_>, &Host<'_>) -> Result<bool, String>,
) -> Result<Option<Exit>, StepReplayError> {
    loop {
        if !stack.as_ref().is_some_and(|s| s.nested()) && !visit(&machine, host)? { return Ok(None); }
        blocks = blocks.checked_sub(1).ok_or(StepReplayError::OutOfFuel)?;
        loop {
            let site = machine.site().ok_or("missing replay site")?;
            host.set_site(site);
            if let Step::Exit(exit) = machine.step(host).map_err(host.replay_failure)? {
                if let Some(stack) = &mut stack
                    && host.advance(stack, &mut machine, site, &exit)?.is_some() { break; }
                host.check_return(Some(site), &machine, &exit)?;
                return Ok(Some(exit));
            }
            if matches!(site, Site::Term(_)) { break; }
        }
    }
}

/// Number of fast memory windows to enable. The fast-path guard checks bounds,
/// endianness and alignment, not bus transfer legality, so a single statically
/// present op the bus rejects disables windows altogether. That op may be
/// unreachable under the contract; executed ops are still checked exactly by
/// the slow-path host.
fn window_count(function: &Function, bus: Bus, c: &Contract) -> usize {
    let mut eligible = false;
    for inst in function.blocks.iter().flat_map(|block| &block.insts) {
        if let Op::ReadMem(access) | Op::WriteMem(access) = inst.op {
            if bus.physical(0, access).is_err() {
                return 0;
            }
            eligible |= matches!(access.width.bits(), 8 | 16 | 32 | 64 | 128 | 256);
        }
    }
    if !eligible {
        return 0;
    }
    c.regions
        .iter()
        .filter(|r| matches!(r.kind, RegionKind::Ram | RegionKind::ReadOnly))
        .take(MAX_FAST_REGIONS)
        .count()
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd, Hash)]
pub(crate) enum Side {
    Binary,
    Spec,
}

impl Side {
    fn bus(self, contract: &Contract) -> Bus {
        match self {
            Self::Binary => contract.binary_bus,
            Self::Spec => contract.spec_bus,
        }
    }

    fn arguments(self, contract: &Contract) -> &[Source] {
        match self {
            Self::Binary => &contract.binary_args,
            Self::Spec => &contract.spec_args,
        }
    }

    fn exit(self, contract: &Contract) -> BinaryExit {
        match self {
            Self::Binary => contract.binary_exit,
            Self::Spec => BinaryExit::Return,
        }
    }
}

fn empty_observations(c: &Contract) -> Observations {
    Observations {
        outputs: Vec::with_capacity(c.outputs.len()),
        preserved: Vec::with_capacity(c.preserved.len()),
        stores: Vec::new(),
    }
}

fn register(bank: &BTreeMap<RegId, Bits>, reg: RegId) -> Result<Bits, String> {
    bank.get(&reg)
        .cloned()
        .ok_or_else(|| format!("undefined register {}", reg.0))
}

struct State<'a> {
    contract: &'a Contract,
    memory: PhysicalMemory,
    registers: BTreeMap<RegId, Bits>,
    args: Vec<Bits>,
}

impl<'a> State<'a> {
    fn new(contract: &'a Contract) -> Self {
        Self {
            contract,
            memory: PhysicalMemory::all(contract),
            registers: BTreeMap::new(),
            args: Vec::with_capacity(contract.binary_args.len().max(contract.spec_args.len())),
        }
    }

    fn run(
        &mut self,
        case: &Case,
        side: Side,
        fast_count: usize,
        observations: &mut Observations,
        execute: impl FnOnce(&[Bits], &mut Host<'_>) -> Result<Exit, StepReplayError>,
    ) -> Result<(), StepReplayError> {
        self.run_with_undef_flags_mode_explicit(case, side, side.bus(self.contract), side.exit(self.contract),
            fast_count, ReplayFlags::Model(&[]), side == Side::Binary, observations, execute)
    }

    #[allow(clippy::too_many_arguments)]
    fn run_with_undef_flags_mode_explicit(
        &mut self,
        case: &Case,
        side: Side,
        bus: Bus,
        expected_exit: BinaryExit,
        fast_count: usize,
        flags: ReplayFlags<'_>,
        machine_side: bool,
        observations: &mut Observations,
        execute: impl FnOnce(&[Bits], &mut Host<'_>) -> Result<Exit, StepReplayError>,
    ) -> Result<(), StepReplayError> {
        let c = self.contract;
        self.memory.reset_all(c, case);
        self.registers.retain(|reg, value| {
            if let Some(input) = case.registers.get(reg) {
                value.clone_from(input);
                true
            } else {
                false
            }
        });
        for (reg, input) in &case.registers {
            self.registers.entry(*reg).or_insert_with(|| input.clone());
        }
        self.args.clear();
        for source in side.arguments(c) {
            self.args.push(match source {
                Source::Constant(value) => value.clone(),
                Source::Register(reg) => register(&case.registers, *reg)?,
                Source::Memory(word) => raw_word(c, &self.memory, *word, &case.registers)?,
            });
        }
        observations.stores.clear();
        let mut host = Host::with_undef_flags_mode(
            c,
            side,
            bus,
            &self.memory,
            &mut self.registers,
            &mut observations.stores,
            fast_count,
            flags,
        );
        if matches!(side, Side::Binary) {
            host.protected.extend(active_slot(c, case));
            host.bind_return(case)?;
        }
        let exit = execute(&self.args, &mut host)?;
        observe(
            c,
            side,
            expected_exit,
            exit,
            &self.registers,
            &self.memory,
            case,
            observations,
            machine_side,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::text::parse;

    #[test]
    fn replay_distinguishes_guest_faults_from_incomplete_and_unexpected_steps() -> Result<(), String> {
        let c = Contract::default();
        let case = Case { registers: BTreeMap::new(), memory: Vec::new() };
        let run = |body: &str, budget| {
            let f = parse(body).expect("valid test IR");
            step(&f, &c, 0, HashMap::new(), &case, &case, &[], &Default::default(), budget, &[])
        };
        assert!(matches!(run("fn @f() -> () { entry: ret }", 0), Err(StepReplayError::OutOfFuel)));
        assert!(matches!(run("fn @f() -> () { entry: trap_exit[7] }", 1), Err(StepReplayError::Fault(_))));
        assert!(matches!(run("fn @f() -> () { entry: %u:bv16 = read_input[0,bv16]\n ret }", 1),
            Err(StepReplayError::UndefinedFlags)));
        assert!(matches!(run("fn @f() -> () { entry: %u:bv8 = read_input[0,bv8]\n ret }", 1),
            Err(StepReplayError::Unexpected(_))));
        assert!(matches!(run("fn @f(%x:bv8) -> bv8 { entry: ret %x }", 1), Err(StepReplayError::Unexpected(_))));
        Ok(())
    }

    #[test]
    fn authentic_return_with_a_changed_raw_link_is_a_guest_fault() -> Result<(), String> {
        use arch_common::registers::gba::{LR, SP, THUMB};
        use crate::receipt::{MachineKind, Program};
        use ir_core::{ast::Width, provenance::Address};

        let at = Address { context: THUMB, pc: 0x0800_0000 };
        let program = Program::lift(MachineKind::GbaAapcs, &arch_common::abi::AAPCS,
            &arch_gba::Gba, at.pc, &0x4770_u16.to_le_bytes(), at)?; // bx lr
        let c = Contract { binary_exit: BinaryExit::MachineReturn, machine: Some(program), ..Default::default() };
        let binary = c.machine.as_ref().expect("lifted BX").original().function();
        let entry = Case {
            registers: [(LR, Bits::from_u64(Width::B32, 0x0800_0010)),
                        (SP, Bits::from_u64(Width::B32, 0x0300_7f00))].into(),
            memory: Vec::new(),
        };
        let run = |c: &Contract, state: &Case, entry: &Case| {
            step(binary, c, 0, HashMap::new(), state, entry, &[], &Default::default(), 8, &[])
        };
        assert!(matches!(run(&c, &entry, &entry), Ok(StepEnd::Exit(_))));
        // BX masks bit 1 in ARM mode: even a matching destination must not
        // conceal consumption of a different raw link token.
        let mut state = entry.clone();
        state.registers.insert(LR, Bits::from_u64(Width::B32, 0x0800_0012));
        assert!(matches!(run(&c, &state, &entry),
            Err(StepReplayError::Fault(why)) if why.contains("different link token")));
        state.registers.remove(&LR);
        assert!(matches!(run(&c, &entry, &state), Err(StepReplayError::Unexpected(_))));
        let unbound = Contract { binary_exit: BinaryExit::MachineReturn, ..Default::default() };
        assert!(matches!(run(&unbound, &entry, &entry), Err(StepReplayError::Unexpected(_))));

        let memory = PhysicalMemory::all(&c);
        let mut registers = entry.registers.clone();
        let mut stores = Vec::new();
        let mut host = Host::new(&c, c.binary_bus, &memory, &mut registers, &mut stores, 0);
        host.bind_return(&entry)?;
        let machine = Executable::new(binary)?.start(&[])?;
        // An unexecuted return site has no consumed SSA token.
        for site in [None, Some(Site::Term(BlockId(0)))] {
            assert!(matches!(host.check_return(site, &machine, &Exit::IndirectJump(at)),
                Err(StepReplayError::Unexpected(_))));
        }
        Ok(())
    }

    #[test]
    fn only_valid_memory_events_can_reproduce_guest_faults() {
        use ir_core::ast::{Access, Endian, Width};
        use ir_eval::{Event, MachineEnv};
        let contract = Contract { binary_bus: Bus::Gba, ..Default::default() };
        let memory = PhysicalMemory::all(&contract);
        let reject = |event| {
            let mut registers = BTreeMap::new();
            let mut stores = Vec::new();
            let mut host = Host::new(&contract, Bus::Gba, &memory, &mut registers, &mut stores, 0);
            let error = host.event(event).expect_err("rejected memory event");
            (host.replay_failure)(error)
        };
        let half = Access { width: Width::B16, endian: Endian::Little, align: 2 };
        let value = Bits::from_u64(Width::B8, 1);
        // An invalid encoding or value must not be hidden by misalignment or an unmapped address.
        assert!(matches!(reject(Event::WriteMem(1, half, &value)),
            StepReplayError::Unexpected(why) if why.contains("write width mismatch")));
        assert!(matches!(reject(Event::ReadMem(1, Access { align: 3, ..half })),
            StepReplayError::Unexpected(why) if why.contains("unsupported memory access")));
        assert!(matches!(reject(Event::ReadMem(1, Access { endian: Endian::Big, ..half })),
            StepReplayError::Unexpected(why) if why.contains("unsupported GBA bus access")));
        assert!(matches!(reject(Event::ReadMem(1, half)),
            StepReplayError::Fault(why) if why.contains("alignment precondition")));
        assert!(matches!(reject(Event::ReadMem(2, half)),
            StepReplayError::Fault(why) if why.contains("unmapped")));
    }

    #[test]
    fn protected_and_invalid_guest_addresses_remain_memory_faults() -> Result<(), String> {
        use crate::{receipt::{MachineKind, Program}, spec::{Byte, Region}};
        use ir_core::{ast::{Access, ContextId, Endian, Width}, provenance::Address};
        use ir_eval::{Event, MachineEnv};
        let mut contract = Contract {
            regions: vec![
                Region::absolute(0x1000, vec![Byte::fixed(0); 2], RegionKind::ReadOnly)?,
                Region::absolute(0x2000, vec![Byte::fixed(0); 2], RegionKind::MmioWrite)?,
            ],
            ..Default::default()
        };
        let memory = PhysicalMemory::all(&contract);
        let half = Access { width: Width::B16, endian: Endian::Little, align: 1 };
        let value = Bits::from_u64(Width::B16, 1);
        let fault = |c: &Contract, event, reason: &str| {
            let mut registers = BTreeMap::new();
            let mut stores = Vec::new();
            let mut host = Host::new(c, Bus::Flat, &memory, &mut registers, &mut stores, 0);
            host.protected.push(0x3000);
            let error = host.event(event).expect_err("guest memory fault");
            assert!(matches!((host.replay_failure)(error), StepReplayError::Fault(why) if why.contains(reason)));
        };
        fault(&contract, Event::WriteMem(0x1000, half, &value), "read-only");
        fault(&contract, Event::ReadMem(0x2000, half), "write-only");
        fault(&contract, Event::WriteMem(0x3000, half, &value), "active return slot");
        fault(&contract, Event::ReadMem(u64::MAX, half), "unmapped");
        contract.machine = Some(Program::supplied(
            Address { context: ContextId(0), pc: 0 }, MachineKind::MipsO32N64,
            &arch_common::abi::O32, parse("fn @f() -> () { entry: ret }")?,
        )?);
        fault(&contract, Event::ReadMem(0x8000_0000, half), "non-sign-extended O32");
        Ok(())
    }

    #[test]
    fn cut_trace_reports_only_actual_limit_stops() -> Result<(), String> {
        let looping = parse("fn @looping() -> () { entry: jump again\n again: jump again }")?;
        let returning = parse("fn @returning() -> () { entry: ret }")?;
        let c = Contract::default();
        let case = Case {
            registers: BTreeMap::new(),
            memory: Vec::new(),
        };
        let trace = cut_trace(&looping, &c, &case, &[false, true], 1, 8)?;
        assert_eq!((trace.end, trace.visits.len()), (CutTraceEnd::VisitLimit, 1));
        let trace = cut_trace(&looping, &c, &case, &[false, true], 1, 1)?;
        assert_eq!((trace.end, trace.visits.len()), (CutTraceEnd::BlockLimit, 1));
        let trace = cut_trace(&returning, &c, &case, &[true], 1, 1)?;
        assert_eq!((trace.end, trace.visits.len()), (CutTraceEnd::Finished, 1));
        let trace = cut_trace(&returning, &c, &case, &[false], 0, 1)?;
        assert_eq!((trace.end, trace.visits.len()), (CutTraceEnd::Finished, 0));
        Ok(())
    }

    #[test]
    fn entry_bases_are_frozen_and_alias_constraints_are_conjunctive() -> Result<(), String> {
        use crate::spec::{Base, Byte, ByteSpan, ExactLimits, MemoryWord, Region, WordInit, exact};
        use ir_core::ast::{Endian, Width};
        let span = |r| ByteSpan { base: Base::EntryReg(RegId(r)), displacement: 0, len: std::num::NonZeroU64::MIN };
        let binary = parse("fn @alias() -> () { entry:
 %a:bv64 = read_reg[0, bv64]
 write_reg[0, bv64] 0:bv64
 write_mem[bv8, le, align=1] %a, 11:bv8
 ret }")?;
        let spec = parse("fn @eleven() -> bv8 { entry: ret 11:bv8 }")?;
        let fixed = WordInit::Fixed(Bits::from_u64(Width::B64, 0x1000));
        let mut c = Contract { registers: [(RegId(0), fixed.clone()), (RegId(1), fixed)].into(),
            regions: vec![Region { span: span(0), kind: RegionKind::Ram, bytes: vec![Byte { value: 0x02, free: 0xfc }] },
                Region { span: span(1), kind: RegionKind::Ram, bytes: vec![Byte { value: 0x80, free: 0x7f }] }],
            outputs: [0,1].into_iter().map(|r| (Output::Memory(MemoryWord { span: span(r), endian: Endian::Little }), Output::Return(0))).collect(),
            ..Default::default() };
        assert!(matches!(exact(&binary, &spec, &c, ExactLimits::default())?, Verdict::ProvedEquivalent { .. }));
        c.regions[1].bytes[0] = Byte::fixed(1);
        assert!(exact(&binary, &spec, &c, ExactLimits::default()).expect_err("empty alias domain").contains("unsatisfiable"));
        c.regions[1].bytes[0] = Byte::fixed(2);
        c.regions[1].kind = RegionKind::ReadOnly;
        assert!(exact(&binary, &spec, &c, ExactLimits::default()).expect_err("immutable alias").contains("incompatible"));
        Ok(())
    }

    #[test]
    fn gba_store_checks_the_preceding_physical_byte() -> Result<(), String> {
        use crate::spec::{Byte, Region, exact};
        let binary = parse("fn @store() -> () { entry:
 write_mem[bv32, le, align=1] 0x02000003:bv32, 1:bv32
 ret }")?;
        let spec = parse("fn @empty() -> () { entry: ret }")?;
        let mut c = Contract { binary_bus: Bus::Gba,
            registers: [(RegId(0), super::super::WordInit::Full(ir_core::ast::Width::B32))].into(), preserved: vec![RegId(0)],
            regions: vec![Region::absolute(0x0200_0000, vec![Byte::ANY; 4], RegionKind::Ram)?], ..Default::default() };
        assert!(matches!(exact(&binary,&spec,&c,Default::default())?, Verdict::ProvedEquivalent { .. }));
        c.regions[0] = Region::absolute(0x0200_0001, vec![Byte::ANY; 6], RegionKind::Ram)?;
        assert!(exact(&binary, &spec, &c, Default::default()).is_err());
        Ok(())
    }

    #[test]
    fn coherent_overlapping_windows_share_physical_bytes_and_reject_conflicts() -> Result<(), String> {
        use crate::spec::{Byte, ExactLimits, Region, exact};
        use ir_core::ast::{Endian, Width};

        let bin = parse(
            "fn @alias() -> () {
                entry:
                    write_mem[bv8, le, align=1] 0x1001:bv64, 0x5a:bv8
                    %v: bv8 = read_mem[bv8, le, align=1] 0x1001:bv64
                    write_reg[0, bv8] %v
                    ret
            }",
        )?;
        let spec_fn = parse("fn @alias() -> bv8 { entry: ret 0x5a:bv8 }")?;
        let c = Contract {
            registers: [(RegId(0), crate::spec::WordInit::Full(Width::B8))].into(),
            regions: vec![
                Region::absolute(0x1000, vec![Byte::fixed(0x11), Byte { value: 0x02, free: 0xfd }], RegionKind::Ram).expect("valid region"),
                Region::absolute(0x1001, vec![Byte { value: 0x04, free: 0xfb }, Byte::ANY], RegionKind::ObservedRam).expect("valid region"),
            ],
            outputs: vec![
                (Output::Register(RegId(0)), Output::Return(0)),
                (
                    Output::Memory(crate::spec::MemoryWord::absolute(0x1001, Width::B8, Endian::Little).expect("valid word")),
                    Output::Return(0),
                ),
            ],
            ..Default::default()
        };
        assert!(c.has_overlaps());
        // Conjunctive sampling realizes identical bytes across both windows.
        let mut cases = Cases::new(&c, 42);
        cases.fill(0);
        c.validate_case(&cases.input)?;
        assert_eq!(cases.input.memory[0][1], cases.input.memory[1][0]);
        assert_eq!(cases.input.memory[0][1] & 0x06, 0x06);

        // Write through alias is immediately visible and ObservedRam dominates Ram.
        let (actual, expected) = replay(&bin, &spec_fn, &c, &cases.input, 16)?;
        assert_eq!(actual.outputs, expected.outputs);
        assert_eq!(actual.stores.len(), 1, "ObservedRam must dominate overlapping Ram");

        // Inconsistent case bytes across overlapping regions fail validation.
        let mut bad_case = cases.input.clone();
        bad_case.memory[1][0] ^= 0x80;
        assert!(c.validate_case(&bad_case).is_err());

        // Contradictory fixed bits reject immediately.
        let mut conflict = c.clone();
        conflict.regions[1].bytes[0] = Byte::fixed(0x01);
        assert!(conflict.validate_domain().is_err());

        // ReadOnly overlapping Ram rejects immediately.
        let mut mismatch = c.clone();
        mismatch.regions[1].kind = RegionKind::ReadOnly;
        assert!(mismatch.validate_domain().is_err());

        // The observed alias makes the unmatched store visible, even though
        // the register and the overlapping output byte both match.
        assert!(matches!(exact(&bin, &spec_fn, &c, ExactLimits::default())?, Verdict::Counterexample(_)));
        let mut ordinary = c.clone();
        ordinary.regions[1].kind = RegionKind::Ram;
        assert!(matches!(exact(&bin, &spec_fn, &ordinary, ExactLimits::default())?, Verdict::ProvedEquivalent { .. }));

        // Overlapping windows still forbid straddling into an unrelated adjacent ReadOnly region.
        let mut adj = c.clone();
        adj.regions.push(Region::absolute(0x1003, vec![Byte::fixed(0x99)], RegionKind::ReadOnly).expect("valid region"));
        let straddle_write = parse(
            "fn @straddle() -> () {
                entry:
                    write_mem[bv16, le, align=1] 0x1002:bv64, 0x3344:bv16
                    ret
            }",
        )?;
        let mut adj_case = Cases::new(&adj, 42);
        adj_case.fill(0);
        assert!(replay(&straddle_write, &spec_fn, &adj, &adj_case.input, 16).is_err());
        Ok(())
    }

    #[test]
    fn frozen_entry_span_resolves_negative_displacement_without_mutating() -> Result<(), String> {
        use crate::spec::{Byte, Region};
        use ir_analysis::receipt::{Base, ByteSpan, Moment, Predicate, Precondition, Requirement, ValueSource};
        use ir_core::ast::{Endian, Width};
        use std::sync::Arc;

        let span = ByteSpan {
            base: Base::EntryReg(RegId(0)),
            displacement: -4,
            len: std::num::NonZeroU64::new(4).ok_or("len")?,
        };
        let regs = [(RegId(0), Bits::from_u64(Width::B64, 0x2004))].into();
        let rule = ir_analysis::receipt::AddressRule::Flat64;
        assert_eq!(Contract::resolve_frozen_span(&regs, span, rule)?, 0x2000);
        // Underflow displacement rejects cleanly without wrapping.
        let zero_regs = [(RegId(0), Bits::from_u64(Width::B64, 2))].into();
        assert!(Contract::resolve_frozen_span(&zero_regs, span, rule).is_err());
        // O32 sign-extension resolves 0x8000_0004 - 4 to 0xffff_ffff_8000_0000.
        let o32_regs = [(RegId(0), Bits::from_u64(Width::B64, 0x8000_0004))].into();
        assert_eq!(
            Contract::resolve_frozen_span(&o32_regs, span, ir_analysis::receipt::AddressRule::MipsSignExtended32)?,
            0xffff_ffff_8000_0000
        );
        // GBA rejects > u32::MAX base.
        let gba_bad = [(RegId(0), Bits::from_u64(Width::B64, 0x1_0000_0004))].into();
        assert!(Contract::resolve_frozen_span(&gba_bad, span, ir_analysis::receipt::AddressRule::GbaPhysical).is_err());

        // Mutating r0 inside body must NOT shift entry precondition check.
        let bin = parse(
            "fn @mutate_base() -> () {
                entry:
                    write_reg[0, bv64] 0x9999:bv64
                    ret
            }",
        )?;
        let abs_span = ByteSpan::absolute(0x2000, 4).map_err(|e| e.to_string())?;
        let pred_fn = parse("fn @eq7(%w: bv32) -> bv1 { entry: %ok: bv1 = eq %w, 7:bv32\n ret %ok }")?;
        let pred_body = Arc::new(
            ir_core::verified::OwnedVerifiedFunction::verify(pred_fn).map_err(|e| e.to_string())?,
        );
        let pred_rel = Predicate::check_mapped(
            Arc::clone(&pred_body),
            Box::new([ValueSource::Bytes {
                when: Moment::Entry,
                range: span,
                endian: Endian::Little,
            }]),
            Moment::Entry,
            &[(RegId(0), Width::B64)].into(),
            &[],
            &[span],
        )?;
        let c_rel = Contract {
            registers: [(RegId(0), crate::spec::WordInit::Fixed(Bits::from_u64(Width::B64, 0x2004)))].into(),
            regions: vec![Region::absolute(0x2000, vec![Byte::fixed(7), Byte::fixed(0), Byte::fixed(0), Byte::fixed(0)], RegionKind::Ram).expect("valid region")],
            requires: Some(Precondition {
                conjuncts: Box::new([Requirement::Predicate(pred_rel)]),
            }),
            outputs: vec![(Output::Register(RegId(0)), Output::Return(0))],
            ..Default::default()
        };
        let case = Case {
            registers: regs,
            memory: vec![vec![7, 0, 0, 0]],
        };
        assert!(entry_requires_hold(&c_rel, &case)?);
        let mut bad_rel = case.clone();
        bad_rel.memory[0][0] = 8;
        assert!(!entry_requires_hold(&c_rel, &bad_rel)?);

        // End-to-end replay check with absolute entry span & mutating r0.
        let pred_abs = Predicate::check_mapped(
            pred_body,
            Box::new([ValueSource::Bytes {
                when: Moment::Entry,
                range: abs_span,
                endian: Endian::Little,
            }]),
            Moment::Entry,
            &[(RegId(0), Width::B64)].into(),
            &[],
            &[abs_span],
        )?;
        let mut c_abs = c_rel;
        c_abs.requires = Some(Precondition {
            conjuncts: Box::new([Requirement::Predicate(pred_abs)]),
        });
        let spec_fn = parse("fn @noop() -> bv64 { entry: ret 0x9999:bv64 }")?;
        let (actual, expected) = replay(&bin, &spec_fn, &c_abs, &case, 16)?;
        assert_eq!(actual.outputs, expected.outputs);
        assert!(replay(&bin, &spec_fn, &c_abs, &bad_rel, 16).is_err());
        Ok(())
    }

    #[test]
    fn nested_call_isolates_dynamic_choice_stream() -> Result<(), String> {
        use ir_core::ast::Width;
        use ir_eval::{Event, MachineEnv};

        let c = Contract { symbolic_undefined_flags: true, ..Default::default() };
        let callee = parse("fn @callee() -> () { entry: %dead:bv16 = read_input[0,bv16]\n ret }")?;
        let mem = PhysicalMemory::all(&c);
        let mut regs = BTreeMap::new();
        let mut stores = Vec::new();
        let mut cursor = ChoiceCursor::default();
        let inst = Site::Inst(BlockId(0), 0);
        let nested = cursor.child(BlockId(5)).key(&c, true, inst);
        let caller = cursor.key(&c, true, inst);
        // Model assignments need not be in execution order.
        {
            let tape = [(caller, 0xbbbb), (nested, 0xaaaa)];
            let mut modeled_host = Host::with_undef_flags_mode(
                &c,
                Side::Binary,
                Bus::Flat,
                &mem,
                &mut regs,
                &mut stores,
                0,
                ReplayFlags::Model(&tape),
            );
            modeled_host.enter_call(BlockId(5), &callee);
            assert_eq!(modeled_host.event(Event::ReadInput(0, Width::B16))?.ok_or("m0")?.low_u64(), 0xaaaa);
            modeled_host.leave_call();
            assert_eq!(modeled_host.event(Event::ReadInput(0, Width::B16))?.ok_or("m1")?.low_u64(), 0xbbbb);
        }
        let tape = [
            (cursor.key(&c, false, Site::Inst(BlockId(0), 1)), 0x1111),
            (cursor.key(&c, false, Site::Inst(BlockId(0), 2)), 0x2222),
        ];
        let mut host = Host::with_undef_flags_mode(
            &c,
            Side::Spec,
            Bus::Flat,
            &mem,
            &mut regs,
            &mut stores,
            0,
            ReplayFlags::Model(&tape),
        );
        host.set_site(Site::Inst(BlockId(0), 1));
        let first = host.event(Event::ReadInput(0, Width::B16))?.ok_or("first")?;
        assert_eq!(first.low_u64(), 0x1111);
        // Hidden callee choices do not consume either caller assignment.
        host.enter_call(BlockId(3), &callee);
        host.set_site(inst);
        let nested0 = host.event(Event::ReadInput(0, Width::B16))?.ok_or("nested0")?;
        assert_eq!(nested0.low_u64(), 0);
        host.leave_call();
        host.enter_call(BlockId(3), &callee);
        host.set_site(inst);
        let nested1 = host.event(Event::ReadInput(0, Width::B16))?.ok_or("nested1")?;
        assert_eq!(nested1.low_u64(), 0);
        host.leave_call();
        host.set_site(Site::Inst(BlockId(0), 2));
        let second = host.event(Event::ReadInput(0, Width::B16))?.ok_or("second")?;
        assert_eq!(second.low_u64(), 0x2222, "caller choice stream must not shift across nested calls");
        let recorded = host.recorded_choices();
        assert_eq!(recorded.len(), 4);
        assert_eq!(recorded[0].0.side, Side::Spec);
        assert_eq!(recorded[0].0.inst, Site::Inst(BlockId(0), 1));
        assert_eq!(recorded[1].0.call_path, vec![(BlockId(3), 0)]);
        assert_eq!(recorded[2].0.call_path, vec![(BlockId(3), 1)]);
        assert_ne!(recorded[1].0, recorded[2].0, "repeated calls to same block must not collide");
        assert_eq!(recorded[3].0.inst, Site::Inst(BlockId(0), 2));
        assert!(recorded[3].0.call_path.is_empty());
        Ok(())
    }

    #[test]
    fn missing_choices_obey_the_frame_mode_across_calls() -> Result<(), String> {
        use ir_core::ast::Width;
        use ir_eval::{Event, MachineEnv};

        let c = Contract { symbolic_undefined_flags: true, ..Default::default() };
        let memory = PhysicalMemory::all(&c);
        let callee = parse("fn @f() -> () { entry: %dead:bv16 = read_input[0,bv16]\n ret }")?;
        let original = OriginalTape {
            root: Address { context: ir_core::ast::ContextId(0), pc: 0x1000 },
            flags: Vec::new(),
        };
        for (flags, child_defaults, parent_defaults) in [
            (ReplayFlags::Model(&[]), true, false),
            (ReplayFlags::Sample, true, true),
            (ReplayFlags::Explicit(&[]), false, false),
            (ReplayFlags::Original(&original), false, false),
        ] {
            let mut regs = BTreeMap::new();
            let mut stores = Vec::new();
            let mut host = Host::with_undef_flags(&c, Bus::Flat, &memory, &mut regs, &mut stores, 0, flags);
            host.enter_call(BlockId(7), &callee);
            let read = |host: &mut Host<'_>| host.event(Event::ReadInput(0, Width::B16));
            let expected = |defaults| if defaults {
                Ok(Some(Bits::from_u64(Width::B16, 0)))
            } else {
                Err("unconfigured input 0".to_string())
            };
            assert_eq!(read(&mut host), expected(child_defaults));
            host.leave_call();
            // The same local site in the parent was not proved dead.
            assert_eq!(read(&mut host), expected(parent_defaults));
        }
        Ok(())
    }

    #[test]
    fn dead_live_and_explicit_undef_flag_replay_contract() -> Result<(), String> {
        use ir_core::ast::Width;
        let mut c = Contract {
            binary_bus: Bus::Flat,
            spec_bus: Bus::Flat,
            symbolic_undefined_flags: true,
            binary_args: vec![Source::Register(RegId(0))],
            spec_args: vec![Source::Register(RegId(0))],
            outputs: vec![(Output::Return(0), Output::Return(0))],
            ..Default::default()
        };
        c.registers.insert(RegId(0), crate::spec::WordInit::Full(Width::B64));
        let dead_bin = parse(
            "fn @dead_bin(%x: bv64) -> bv64 {
            entry:
                %unused: bv16 = read_input[0, bv16]
                ret %x
            }"
        )?;
        let live_bin = parse(
            "fn @live_bin(%x: bv64) -> bv64 {
            entry:
                %u: bv16 = read_input[0, bv16]
                %ext: bv64 = zext[bv64] %u
                %r: bv64 = add %x, %ext
                ret %r
            }"
        )?;
        let spec = parse(
            "fn @spec(%x: bv64) -> bv64 {
            entry:
                ret %x
            }"
        )?;
        let mut registers = BTreeMap::new();
        registers.insert(RegId(0), Bits::from_u64(Width::B64, 0x10));
        let case = Case { registers, memory: Vec::new() };

        // (1) Dead read_input[0, bv16] replays cleanly without needing a choice entry.
        let (actual, expected) = replay(&dead_bin, &spec, &c, &case, 16)?;
        assert_eq!(actual.outputs, expected.outputs);

        // (2) Live read_input[0, bv16] replays accurately with its SMT choice.
        let mut cursor = ChoiceCursor::default();
        let key = cursor.key(&c, true, Site::Inst(BlockId(0), 0));
        let (live_actual, _) = replay_with_undef_flags(&live_bin, &spec, &c, &case, 16, &[(key, 0x1234)])?;
        assert_eq!(live_actual.outputs[0].low_u64(), 0x1244);

        // (3) Missing required live choice AND missing explicit-witness choice (including empty tape) fail closed.
        assert!(replay(&live_bin, &spec, &c, &case, 16).is_err());
        assert!(replay_with_choices(&dead_bin, &spec, &c, &case, 16, &[]).is_err());
        let unrelated = cursor.key(&c, true, Site::Inst(BlockId(BlockId(99).0), 0)).to_entry(0x5555);
        assert!(replay_with_choices(&dead_bin, &spec, &c, &case, 16, &[unrelated]).is_err());

        // (4) Alternate axiom/callee replay path applies the same dead-only discipline.
        let mut callee_plan = crate::spec::SiteAxiomPlan::default();
        let target = arch_common::MachineTarget::X86_SYSV;
        let callee_addr = ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 0x2000 };
        let resume = target.pc(ir_core::ast::ContextId(0), 0x1004).map_err(|e| e.to_string())?;
        let boundary = target.return_boundary(resume).map_err(|e| e.to_string())?;
        let sp = target.abi().stack_pointer;
        let caller = parse(
            "fn @caller(%x: bv64) -> bv64 {
            entry:
                call 0:bv32, 0x2000:bv64, cont
            cont:
                ret %x
            }"
        )?;
        let dead_callee = parse(
            "fn @dead_callee() -> () {
            entry:
                %u: bv16 = read_input[0, bv16]
                write_reg[4, bv64] 0x3008:bv64
                indirect_jump 0:bv32, 0x1004:bv64
            }"
        )?;
        let live_callee = parse(
            "fn @live_callee() -> () {
            entry:
                %u: bv16 = read_input[0, bv16]
                %e: bv64 = zext[bv64] %u
                write_reg[0, bv64] %e
                write_reg[4, bv64] 0x3008:bv64
                indirect_jump 0:bv32, 0x1004:bv64
            }"
        )?;
        let mut c_callee = c.clone();
        c_callee.registers.insert(sp, crate::spec::WordInit::Full(Width::B64));
        let mut case_callee = case.clone();
        case_callee.registers.insert(sp, Bits::from_u64(Width::B64, 0x3000));
        callee_plan.call_resumes.insert((None, BlockId(0)), (resume.address(), boundary));
        let mut c_dead = c_callee.clone();
        callee_plan.callee_bodies.insert(callee_addr, std::sync::Arc::new(dead_callee));
        c_dead.site_axioms = Some(std::sync::Arc::new(callee_plan.clone()));
        let (out_dead, _, _) = replay_with_callees(&caller, &spec, &c_dead, &case_callee, 16, &[], &[], None, false)?;
        assert_eq!(out_dead.outputs[0].low_u64(), 0x10);
        assert!(replay_with_axioms_and_choices(&caller, &spec, &c_dead, &case_callee, 16, &[]).is_err());
        let mut c_live = c_callee;
        callee_plan.callee_bodies.insert(callee_addr, std::sync::Arc::new(live_callee));
        c_live.site_axioms = Some(std::sync::Arc::new(callee_plan));
        assert!(replay_with_callees(&caller, &spec, &c_live, &case_callee, 16, &[], &[], None, false).is_err());
        Ok(())
    }

    #[test]
    fn receipt_replay_regression_corpus() -> Result<(), String> {
        use ir_core::ast::Width;
        use ir_analysis::receipt::{Moment, Precondition, Predicate, Requirement, ValueSource};
        let mut c = Contract {
            binary_bus: Bus::Flat,
            spec_bus: Bus::Flat,
            symbolic_undefined_flags: true,
            binary_args: vec![Source::Register(RegId(0))],
            spec_args: vec![Source::Register(RegId(0))],
            outputs: vec![(Output::Return(0), Output::Return(0))],
            ..Default::default()
        };
        c.registers.insert(RegId(0), crate::spec::WordInit::Full(Width::B64));
        let target = arch_common::MachineTarget::X86_SYSV;
        let sp = target.abi().stack_pointer;
        c.registers.insert(sp, crate::spec::WordInit::Full(Width::B64));
        let spec = parse("fn @spec(%x: bv64) -> bv64 { entry: ret %x }")?;
        let resume_outer = target.pc(ir_core::ast::ContextId(0), 0x1004).map_err(|e| e.to_string())?;
        let bound_outer = target.return_boundary(resume_outer).map_err(|e| e.to_string())?;
        let resume_inner = target.pc(ir_core::ast::ContextId(0), 0x2004).map_err(|e| e.to_string())?;
        let bound_inner = target.return_boundary(resume_inner).map_err(|e| e.to_string())?;
        let addr_a = ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 0x2000 };
        let addr_b = ir_core::provenance::Address { context: ir_core::ast::ContextId(0), pc: 0x3000 };

        // Nested call: caller -> callee_a -> callee_b (reads two repeated undef choices).
        let caller = parse(
            "fn @caller(%x: bv64) -> bv64 {
            entry:
                call 0:bv32, 0x2000:bv64, cont
            cont:
                %r: bv64 = read_reg[0, bv64]
                %sum: bv64 = add %x, %r
                ret %sum
            }"
        )?;
        let callee_a = parse(
            "fn @callee_a() -> () {
            entry:
                write_reg[4, bv64] 0x3ff8:bv64
                call 0:bv32, 0x3000:bv64, inner_cont
            inner_cont:
                write_reg[4, bv64] 0x4008:bv64
                indirect_jump 0:bv32, 0x1004:bv64
            }"
        )?;
        let callee_b = parse(
            "fn @callee_b() -> () {
            entry:
                %u0: bv16 = read_input[0, bv16]
                %u1: bv16 = read_input[0, bv16]
                %a: bv64 = zext[bv64] %u0
                %b: bv64 = zext[bv64] %u1
                %s: bv64 = add %a, %b
                write_reg[0, bv64] %s
                write_reg[4, bv64] 0x4000:bv64
                indirect_jump 0:bv32, 0x2004:bv64
            }"
        )?;
        let mut plan = crate::spec::SiteAxiomPlan::default();
        plan.callee_bodies.insert(addr_a, std::sync::Arc::new(callee_a));
        plan.callee_bodies.insert(addr_b, std::sync::Arc::new(callee_b));
        plan.call_resumes.insert((None, BlockId(0)), (resume_outer.address(), bound_outer));
        plan.call_resumes.insert((Some(addr_a), BlockId(0)), (resume_inner.address(), bound_inner));
        let mut c_nested = c.clone();
        c_nested.site_axioms = Some(std::sync::Arc::new(plan.clone()));
        let mut registers = BTreeMap::new();
        registers.insert(RegId(0), Bits::from_u64(Width::B64, 0x100));
        registers.insert(sp, Bits::from_u64(Width::B64, 0x4000));
        let case = Case { registers, memory: Vec::new() };

        let mut cursor = ChoiceCursor::default();
        let mut cur_a = cursor.child(BlockId(0));
        let mut cur_b = cur_a.child(BlockId(0));
        let k0 = cur_b.key(&c_nested, true, Site::Inst(BlockId(0), 0));
        let k1 = cur_b.key(&c_nested, true, Site::Inst(BlockId(0), 1));
        // (1) Missing tape fails closed.
        assert!(replay_with_axioms_and_choices(&caller, &spec, &c_nested, &case, 32, &[]).is_err());
        // (2) Both calls and both continuations count, plus the leaf block.
        let choices = [k0.to_entry(3), k1.to_entry(7)];
        assert!(replay_with_axioms_and_choices(&caller, &spec, &c_nested, &case, 4, &choices)
            .expect_err("nested replay needs five blocks").contains(OUT_OF_FUEL));
        let (out, _) = replay_with_axioms_and_choices(&caller, &spec, &c_nested, &case, 5, &choices)?;
        assert_eq!(out.outputs[0].low_u64(), 0x10a);
        // (3) Mismatched resume target fails closed.
        let mut bad_plan = plan;
        bad_plan.call_resumes.insert((Some(addr_a), BlockId(0)), (resume_outer.address(), bound_outer));
        let mut c_bad_resume = c.clone();
        c_bad_resume.site_axioms = Some(std::sync::Arc::new(bad_plan));
        assert!(replay_with_axioms_and_choices(
            &caller, &spec, &c_bad_resume, &case, 32, &[k0.to_entry(3), k1.to_entry(7)],
        ).is_err());
        // (3b) Swapped/extra tape entries fail closed.
        assert!(replay_with_axioms_and_choices(
            &caller, &spec, &c_nested, &case, 32, &[k0.to_entry(3), k1.to_entry(7), k0.to_entry(9)],
        ).is_err());
        assert!(replay_with_axioms_and_choices(
            &caller, &spec, &c_nested, &case, 32, &[k1.to_entry(7)],
        ).is_err());
        // (4) Entry precondition: passing conditional premise succeeds; failing fails closed.
        let pass_body = std::sync::Arc::new(
            ir_core::verified::OwnedVerifiedFunction::verify(parse(
                "fn @is_100(%x: bv64) -> bv1 {
                entry:
                    %ok: bv1 = eq %x, 0x100:bv64
                    ret %ok
                }"
            )?).map_err(|e| e.to_string())?,
        );
        let pass_pred = Predicate::check_mapped(
            pass_body,
            Box::new([ValueSource::Register { when: Moment::Entry, reg: RegId(0) }]),
            Moment::Entry,
            &[(RegId(0), Width::B64)].into(),
            &[],
            &[],
        )?;
        let mut c_pass = c_nested.clone();
        c_pass.requires = Some(Precondition {
            conjuncts: Box::new([Requirement::Predicate(pass_pred)]),
        });
        let (out_pass, _) = replay_with_axioms_and_choices(
            &caller, &spec, &c_pass, &case, 32, &[k0.to_entry(3), k1.to_entry(7)],
        )?;
        assert_eq!(out_pass.outputs[0].low_u64(), 0x10a);
        let pred_body = std::sync::Arc::new(
            ir_core::verified::OwnedVerifiedFunction::verify(parse(
                "fn @is_999(%x: bv64) -> bv1 {
                entry:
                    %ok: bv1 = eq %x, 0x999:bv64
                    ret %ok
                }"
            )?).map_err(|e| e.to_string())?,
        );
        let pred = Predicate::check_mapped(
            pred_body,
            Box::new([ValueSource::Register { when: Moment::Entry, reg: RegId(0) }]),
            Moment::Entry,
            &[(RegId(0), Width::B64)].into(),
            &[],
            &[],
        )?;
        let mut c_pre = c_nested;
        c_pre.requires = Some(Precondition {
            conjuncts: Box::new([Requirement::Predicate(pred)]),
        });
        assert!(replay_with_axioms_and_choices(
            &caller, &spec, &c_pre, &case, 32, &[k0.to_entry(3), k1.to_entry(7)],
        ).is_err());
        Ok(())
    }
}
