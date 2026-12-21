mod cases;
mod host;

use std::{
    collections::{BTreeMap, HashMap},
    time::Instant,
};

use ir_core::{
    ast::{Bits, BlockId, Function, Op, RegId, ValueId},
    provenance::Site,
};
use ir_cranelift::{CompileOptions, MAX_FAST_REGIONS, Native};
use ir_eval::{Executable, Exit, Step};

use self::{
    cases::Cases,
    host::{Backing, Host, raw_word},
};
use super::{
    BinaryExit, Bus, Case, Contract, Counterexample, CutState, DifferentialOptions, Observations, Output, RegionKind,
    Source, Verdict,
};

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
    entry: &BTreeMap<RegId, Bits>,
    cuts: &[bool],
    uncut: &std::collections::BTreeSet<(usize, usize)>,
    block_budget: u64,
    undef_flags: &[u16],
) -> Result<StepEnd, String> {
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
    let mut memory = Backing::all(c);
    Backing::reset_all(&mut memory, state);
    let mut registers = state.registers.clone();
    let mut stores = Vec::new();
    let mut end = None;
    {
        let mut host = Host::with_undef_flags(c, c.binary_bus, &memory, &mut registers, &mut stores, 0, undef_flags);
        'blocks: for _ in 0..block_budget {
            loop {
                let at = match machine.site() {
                    Some(Site::Term(block)) => Some(block.0 as usize),
                    Some(Site::Inst(..)) | None => None,
                };
                if let Step::Exit(exit) = machine.step(&mut host)? {
                    end = Some(Ok(exit));
                    break 'blocks;
                }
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
    match end.ok_or(OUT_OF_FUEL)? {
        Err(StepEnd::Cut { block: cut, .. }) => {
            let params = binary.blocks[cut]
                .params
                .iter()
                .map(|p| machine.value(p.id).cloned().ok_or("unbound cut parameter"))
                .collect::<Result<_, _>>()?;
            let memory = memory.iter().map(Backing::bytes).collect();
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
            observe(c, Side::Binary, c.binary_exit, exit, &registers, &memory, entry, &mut observations)?;
            Ok(StepEnd::Exit(observations))
        }
    }
}

/// `count` entry cases drawn as [`differential`] draws them: the contract's edge values
/// first, then seeded random values.
pub(super) fn sample_cases(c: &Contract, seed: u64, count: usize) -> Vec<Case> {
    let mut cases = Cases::new(c, seed);
    (0..count)
        .map(|i| {
            cases.fill(i);
            cases.input.clone()
        })
        .collect()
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
    let executable = Executable::new(binary)?;
    let mut memory = Backing::all(c);
    Backing::reset_all(&mut memory, case);
    let args = Side::Binary
        .arguments(c)
        .iter()
        .map(|source| match source {
            Source::Constant(value) => Ok(value.clone()),
            Source::Register(reg) => register(&case.registers, *reg),
            Source::Memory(word) => raw_word(c, &memory, *word),
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut machine = executable.start(&args)?;
    let mut registers = case.registers.clone();
    let mut stores = Vec::new();
    let mut host = Host::new(c, c.binary_bus, &memory, &mut registers, &mut stores, 0);
    let mut visits = Vec::new();
    if cuts.first() == Some(&true) {
        if max_visits == 0 {
            return Ok(CutTrace {
                visits,
                end: CutTraceEnd::VisitLimit,
            });
        }
        let params = binary.blocks[0]
            .params
            .iter()
            .map(|p| machine.value(p.id).cloned().ok_or("unbound cut parameter"))
            .collect::<Result<_, _>>()?;
        visits.push(CutState {
            header: 0,
            state: case.clone(),
            params,
        });
    }
    let end = 'trace: {
        for _ in 0..block_budget {
            loop {
                let terminator = matches!(machine.site(), Some(Site::Term(_)));
                match machine.step(&mut host) {
                    Ok(Step::Exit(_)) | Err(_) => break 'trace CutTraceEnd::Finished,
                    Ok(_) => {}
                }
                if !terminator {
                    continue;
                }
                if let Some(Site::Inst(next, _) | Site::Term(next)) = machine.site()
                    && cuts.get(next.0 as usize) == Some(&true)
                {
                    if visits.len() >= max_visits {
                        break 'trace CutTraceEnd::VisitLimit;
                    }
                    let header = next.0 as usize;
                    let params = binary.blocks[header]
                        .params
                        .iter()
                        .map(|p| machine.value(p.id).cloned().ok_or("unbound cut parameter"))
                        .collect::<Result<_, _>>()?;
                    let state = Case {
                        registers: host.registers().clone(),
                        memory: memory.iter().map(Backing::bytes).collect(),
                    };
                    visits.push(CutState { header, state, params });
                }
                break;
            }
        }
        CutTraceEnd::BlockLimit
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
    let mut state = State::new(c);
    let mut expected = empty_observations(c);
    let mut out_of_fuel = false;
    let run = state.run(case, Side::Spec, 0, &mut expected, |args, host| {
        let exit = interpret(&spec, args, host, block_budget)?;
        out_of_fuel = exit.is_none();
        exit.ok_or_else(|| OUT_OF_FUEL.into())
    });
    match run {
        Ok(()) => Ok(Some(expected)),
        Err(_) if out_of_fuel => Ok(None),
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
    memory: &[Backing],
    entry: &BTreeMap<RegId, Bits>,
    out: &mut Observations,
) -> Result<(), String> {
    let returns = match (expected_exit, exit) {
        (BinaryExit::Return, Exit::Return(values)) => values,
        (BinaryExit::Indirect(expected), Exit::IndirectJump(actual)) if expected == actual => Vec::new(),
        (expected, actual) => return Err(format!("wrong exit: expected {expected:?}, got {actual:?}")),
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
            Output::Memory(word) => raw_word(c, memory, word)?,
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
                        } => register(entry, *reg),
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
        Side::Spec => entry,
    };
    out.preserved.clear();
    for &reg in &c.preserved {
        out.preserved.push(register(preserved, reg)?);
    }
    Ok(())
}

/// Evaluates all pure entry preconditions in `c.requires` against a concrete `case`.
pub(crate) fn entry_requires_hold(c: &Contract, case: &Case) -> Result<bool, String> {
    let Some(requires) = &c.requires else {
        return Ok(true);
    };
    use crate::receipt::{Base, Moment, Requirement, ValueSource};
    for req in &requires.conjuncts {
        if let Requirement::Predicate(pred) = req {
            let mut args = Vec::with_capacity(pred.arguments().len());
            for arg in pred.arguments() {
                let value = match arg {
                    ValueSource::Register { when: Moment::Entry, reg } => register(&case.registers, *reg)?,
                    ValueSource::Bytes { when: Moment::Entry, range, endian } => {
                        let base = match range.base {
                            Base::Absolute(a) => a
                                .checked_add_signed(range.displacement)
                                .ok_or("wrapping precondition byte span")?,
                            Base::EntryReg(r) => {
                                let raw = register(&case.registers, r)?;
                                if raw.width().bits() > 64 {
                                    return Err("precondition base register wider than 64 bits".into());
                                }
                                raw.low_u64()
                                    .checked_add_signed(range.displacement)
                                    .ok_or("wrapping relative precondition byte span")?
                            }
                            Base::EntrySp => {
                                return Err("symbolic EntrySp precondition byte span is unsupported".into());
                            }
                        };
                        let width = range
                            .len
                            .get()
                            .checked_mul(8)
                            .and_then(|n| u16::try_from(n).ok())
                            .and_then(ir_core::ast::Width::new)
                            .ok_or("invalid precondition byte span width")?;
                        let len = usize::try_from(range.len.get()).map_err(|_| "precondition span too large")?;
                        let (region, offset) = c
                            .locate(base, len)
                            .ok_or("unavailable precondition byte span")?;
                        if c.regions[region].kind == RegionKind::MmioWrite {
                            return Err("precondition reads write-only MMIO region".into());
                        }
                        let bytes = &case.memory[region][offset..offset + len];
                        match endian {
                            ir_core::ast::Endian::Little => Bits::from_le_bytes(width, bytes),
                            ir_core::ast::Endian::Big => Bits::from_be_bytes(width, bytes),
                        }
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
    let native = if c.calls.is_none() {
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
        if !entry_requires_hold(c, &cases.input)? {
            continue;
        }
        let i = sampled;
        sampled += 1;
        if let Some((binary, spec)) = &native {
            state
                .run(&cases.input, Side::Binary, binary_windows, &mut actual, |args, host| {
                    run_native(binary, args, host, binary_windows, options.block_budget)
                })
                .map_err(|error| format!("binary case {i}: {error}"))?;
            state
                .run(&cases.input, Side::Spec, spec_windows, &mut expected, |args, host| {
                    run_native(spec, args, host, spec_windows, options.block_budget)
                })
                .map_err(|error| format!("spec case {i}: {error}"))?;
            if actual == expected {
                continue;
            }
            let (left, right) = replay(originals.0, originals.1, c, &cases.input, options.block_budget)?;
            if left != actual || right != expected {
                return Err("native candidate did not reproduce on the original bodies".into());
            }
        } else {
            (actual, expected) = replay(binary, spec, c, &cases.input, options.block_budget)?;
        }
        if actual != expected {
            return Ok(Verdict::Counterexample(Box::new(Counterexample {
                inputs: cases.input,
                binary_outputs: actual,
                spec_outputs: expected,
                case: Some(i),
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
                .flat_map(|(r, bytes)| bytes.iter().enumerate().map(move |(i, &b)| (r.base + i as u64, b))).collect(),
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

/// Replay a concrete case, feeding the SMT model's chosen `arch_x86::UNDEFINED_FLAGS`
/// (`input 0, bv16`) sequence to the binary host.
pub(super) fn replay_with_undef_flags(
    binary: &Function,
    spec: &Function,
    c: &Contract,
    case: &Case,
    block_budget: u64,
    undef_flags: &[u16],
) -> Result<(Observations, Observations), String> {
    c.validate(binary, spec)?;
    c.validate_case(case)?;
    if !entry_requires_hold(c, case)? {
        return Err("case violates entry preconditions".into());
    }
    let spec = Executable::new(spec).map_err(|error| format!("spec: {error}"))?;
    let mut state = State::new(c);
    let mut actual = empty_observations(c);
    let mut expected = empty_observations(c);
    if let Some(plan) = &c.calls {
        if c.symbolic_undefined_flags {
            let mut evidence = super::SiteAxiomPlan::default();
            let root = plan.root();
            for (&addr, prog) in plan.bodies.programs() {
                let owner = (addr != root).then_some(addr);
                if addr != root {
                    evidence.callee_bodies.insert(addr, std::sync::Arc::new(prog.original().function().clone()));
                }
                if let Some(m) = prog.machine_body() {
                    for (&block, call) in &m.calls {
                        let boundary = prog.boundary().ok_or("missing machine return boundary")?;
                        evidence.call_resumes.insert((owner, block), (call.resume(), boundary));
                    }
                }
            }
            let mut remaining = block_budget.saturating_mul(16).max(block_budget);
            state
                .run_with_undef_flags_mode(case, Side::Binary, c.binary_bus, c.binary_exit, 0, undef_flags, false, &mut actual, |args, host| {
                    run_callee_frame(None, binary, Some(&evidence), true, args, host, &mut remaining, 0)?
                        .ok_or_else(|| OUT_OF_FUEL.into())
                })
                .map_err(|error| format!("original-body replay: {error}"))?;
        } else {
            let mut memory = Backing::all(c);
            Backing::reset_all(&mut memory, case);
            let run = plan.bodies.replay_blocks(original_witness(plan, c, case), None, block_budget)
                .map_err(|e| format!("original-body replay: {e}"))?;
            let observed = run.observation();
            for (r, backing) in c.regions.iter().zip(&mut memory) {
                if let Backing::Ram(bytes) = backing {
                    for (&a, &b) in observed
                        .memory
                        .range(r.base..)
                        .take_while(|(a, _)| **a - r.base < r.bytes.len() as u64)
                    {
                        bytes[(a - r.base) as usize].set(b);
                    }
                }
            }
            actual.stores = observed.stores.to_vec();
            let exit = match &observed.exit {
                Some(crate::receipt::Exit::Returned) => observed
                    .target
                    .map_or_else(|| Exit::Return(observed.returned.to_vec()), Exit::IndirectJump),
                Some(crate::receipt::Exit::Indirect(a)) => Exit::IndirectJump(*a),
                _ => return Err("original invocation did not complete".into()),
            };
            observe(
                c,
                Side::Binary,
                c.binary_exit,
                exit,
                &observed.registers,
                &memory,
                &case.registers,
                &mut actual,
            )?;
        }
    } else {
        let binary = Executable::new(binary).map_err(|error| format!("binary: {error}"))?;
        state
            .run_with_undef_flags(case, Side::Binary, 0, undef_flags, &mut actual, |args, host| {
                interpret(&binary, args, host, block_budget)?.ok_or_else(|| OUT_OF_FUEL.into())
            })
            .map_err(|error| format!("binary replay: {error}"))?;
    }
    state
        .run(case, Side::Spec, 0, &mut expected, |args, host| {
            interpret(&spec, args, host, block_budget)?.ok_or_else(|| OUT_OF_FUEL.into())
        })
        .map_err(|error| format!("spec replay: {error}"))?;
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
    left_undef_flags: &[u16],
    right_undef_flags: &[u16],
    right_plan: Option<&super::SiteAxiomPlan>,
    compare_mode: bool,
) -> Result<(Observations, Observations), String> {
    let left_plan = c.site_axioms.as_deref();
    if !compare_mode && left_plan.is_none_or(|p| p.callee_bodies.is_empty()) {
        return replay_with_undef_flags(left, right, c, case, block_budget, left_undef_flags);
    }
    c.validate(left, right)?;
    c.validate_case(case)?;
    let mut state = State::new(c);
    let mut actual = empty_observations(c);
    let mut expected = empty_observations(c);
    let mut left_remaining = block_budget.saturating_mul(16).max(block_budget);
    state
        .run_with_undef_flags_mode(case, Side::Binary, c.binary_bus, c.binary_exit, 0, left_undef_flags, false, &mut actual, |args, host| {
            run_callee_frame(
                None,
                left,
                left_plan,
                c.symbolic_undefined_flags,
                args,
                host,
                &mut left_remaining,
                0,
            )?
            .ok_or_else(|| OUT_OF_FUEL.into())
        })
        .map_err(|error| format!("left replay: {error}"))?;
    let right_bus = if compare_mode { c.binary_bus } else { c.spec_bus };
    let right_exit = if compare_mode { c.binary_exit } else { BinaryExit::Return };
    let right_undef = if compare_mode { right_undef_flags } else { &[] };
    let mut right_remaining = block_budget.saturating_mul(16).max(block_budget);
    state
        .run_with_undef_flags_mode(case, Side::Spec, right_bus, right_exit, 0, right_undef, false, &mut expected, |args, host| {
            if compare_mode {
                run_callee_frame(
                    None,
                    right,
                    right_plan,
                    c.symbolic_undefined_flags,
                    args,
                    host,
                    &mut right_remaining,
                    0,
                )?
            } else {
                let exec = Executable::new(right).map_err(|error| format!("spec: {error}"))?;
                interpret(&exec, args, host, block_budget)?
            }
            .ok_or_else(|| OUT_OF_FUEL.into())
        })
        .map_err(|error| format!("right replay: {error}"))?;
    Ok((actual, expected))
}

#[allow(clippy::too_many_arguments)]
fn run_callee_frame(
    owner: Option<ir_core::provenance::Address>,
    function: &Function,
    plan: Option<&super::SiteAxiomPlan>,
    allow_callee_undef_default: bool,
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
                    // Keep the caller's queued SMT undefined-flag choices strictly isolated
                    // from axiom-abstracted callee bodies (never consume caller values).
                    let saved_undef = (depth == 0 && allow_callee_undef_default)
                        .then(|| host.swap_undef_mode(None, true));
                    let callee_res = run_callee_frame(
                        Some(target),
                        callee_fn,
                        plan,
                        allow_callee_undef_default,
                        &[],
                        host,
                        remaining,
                        depth + 1,
                    );
                    if let Some((prev_q, prev_def)) = saved_undef {
                        host.swap_undef_mode(prev_q, prev_def);
                    }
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
                Step::Exit(exit) => return Ok(Some(exit)),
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
    let mut memory = Backing::all(c);
    Backing::reset_all(&mut memory, case);
    let mut regs = case.registers.clone();
    let mut stores = Vec::new();
    let args = c
        .binary_args
        .iter()
        .map(|v| match v {
            Source::Constant(v) => Ok(v.clone()),
            Source::Register(r) => register(&regs, *r),
            Source::Memory(w) => raw_word(c, &memory, *w),
        })
        .collect::<Result<Vec<_>, String>>()?;
    let mut host = Host::new(c, c.binary_bus, &memory, &mut regs, &mut stores, 0);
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

const OUT_OF_FUEL: &str = "interpreter block budget exhausted";

/// The exit of a run, or `None` if it executes `block_budget` blocks without exiting.
fn interpret(
    program: &Executable<'_>,
    args: &[Bits],
    host: &mut Host<'_>,
    block_budget: u64,
) -> Result<Option<Exit>, String> {
    let mut machine = program.start(args)?;
    for _ in 0..block_budget {
        loop {
            let terminator = matches!(machine.site(), Some(Site::Term(_)));
            if let Step::Exit(exit) = machine.step(host)? {
                return Ok(Some(exit));
            }
            // Every executed terminator starts a new block, including self-loops.
            if terminator {
                break;
            }
        }
    }
    Ok(None)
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
            eligible |= matches!(access.width.bits(), 8 | 16 | 32 | 64);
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

#[derive(Clone, Copy)]
enum Side {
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
    memory: Vec<Backing>,
    registers: BTreeMap<RegId, Bits>,
    args: Vec<Bits>,
}

impl<'a> State<'a> {
    fn new(contract: &'a Contract) -> Self {
        Self {
            contract,
            memory: Backing::all(contract),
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
        execute: impl FnOnce(&[Bits], &mut Host<'_>) -> Result<Exit, String>,
    ) -> Result<(), String> {
        self.run_with_undef_flags(case, side, fast_count, &[], observations, execute)
    }

    fn run_with_undef_flags(
        &mut self,
        case: &Case,
        side: Side,
        fast_count: usize,
        undef_flags: &[u16],
        observations: &mut Observations,
        execute: impl FnOnce(&[Bits], &mut Host<'_>) -> Result<Exit, String>,
    ) -> Result<(), String> {
        let bus = side.bus(self.contract);
        let expected_exit = side.exit(self.contract);
        self.run_with_undef_flags_mode(case, side, bus, expected_exit, fast_count, undef_flags, false, observations, execute)
    }

    #[allow(clippy::too_many_arguments)]
    fn run_with_undef_flags_mode(
        &mut self,
        case: &Case,
        side: Side,
        bus: Bus,
        expected_exit: BinaryExit,
        fast_count: usize,
        undef_flags: &[u16],
        default_undef_flags: bool,
        observations: &mut Observations,
        execute: impl FnOnce(&[Bits], &mut Host<'_>) -> Result<Exit, String>,
    ) -> Result<(), String> {
        let c = self.contract;
        Backing::reset_all(&mut self.memory, case);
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
                Source::Memory(word) => raw_word(c, &self.memory, *word)?,
            });
        }
        observations.stores.clear();
        let mut host = Host::with_undef_flags_mode(
            c,
            bus,
            &self.memory,
            &mut self.registers,
            &mut observations.stores,
            fast_count,
            undef_flags,
            default_undef_flags,
        );
        let exit = execute(&self.args, &mut host)?;
        observe(
            c,
            side,
            expected_exit,
            exit,
            &self.registers,
            &self.memory,
            &case.registers,
            observations,
        )
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::text::parse;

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
}
