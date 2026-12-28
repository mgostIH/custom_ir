//! Inductive verification at loop cut points (see [`LoopAnnotation`]): each obligation
//! is one `sat-smt` query over a single acyclic segment of the binary, from the entry or
//! from a fresh state satisfying a cut point's invariant, instead of unrolling loops.
use std::collections::{BTreeMap, BTreeSet, HashMap};

use ir_core::ast::{self, Bits, Function, Op, RegId, ValueId};
use sat_smt::{Model, Reason, SolveResult, Solver, Term, Terms, UnsatCert};

use super::{
    Engine, Entry, ExactError, Registers, Side, State, Summary, inconclusive, is_false, DRAT_ROM_LIMIT,
};
use crate::frontier::{back_edge, rpo_ranks};
use crate::spec::{
    Case, Certificate, Contract, CutState, CutValue, ExactLimits, InductiveProof, InvariantFailure, LoopAnnotation,
    MAX_SPLIT_CASES, MemoryWord, Obligation, ObligationProof, ObligationTrace, RegionKind, StepReplay, Verdict,
    native::{StepEnd, StepReplayError, spec_observations, step},
    proof::{Certified, DratStats, query_with_stats},
};
use crate::word::{self, bits_of, bv_of, is_set};

mod houdini;
pub use houdini::{HoudiniOptions, HoudiniStats, Synthesis};
pub(super) use houdini::synthesize;

/// The checked annotations: cut blocks, which blocks run before any cut point, and
/// whether anything after one writes memory.
struct Plan<'a> {
    loops: BTreeMap<usize, &'a LoopAnnotation>,
    cuts: Vec<bool>,
    /// Edges closing a cycle that avoids every cut point.
    uncut: BTreeSet<(usize, usize)>,
    /// Blocks no cut point reaches: they run at most once, before the first cut point.
    before_cuts: Vec<bool>,
    writes_after_cuts: bool,
    /// Registers some block a cut point reaches writes (the others keep their value).
    registers_after_cuts: BTreeSet<RegId>,
    /// Registers defined on every path into each block, and each register's width.
    defined: Vec<BTreeSet<RegId>>,
    /// Registers written only at call sites whose checked projection may omit them.
    may_omit_projected: BTreeSet<RegId>,
    widths: BTreeMap<RegId, ast::Width>,
    /// For each block, the cut points it is reachable from (itself included if a cut).
    reached_from: Vec<BTreeSet<usize>>,
    /// Termination is proved only with a measure at every cut point.
    termination: bool,
}

fn successors(block: &ast::Block) -> Vec<usize> {
    match &block.term {
        ast::Term::Jump(edge) => vec![edge.block.0 as usize],
        ast::Term::BranchIf { yes, no, .. } => vec![yes.block.0 as usize, no.block.0 as usize],
        ast::Term::Call { continuation, .. } => vec![continuation.block.0 as usize],
        ast::Term::Return(_) | ast::Term::IndirectJump { .. } | ast::Term::TrapExit(_) => Vec::new(),
    }
}

/// Registers defined on every path into each block, potentially omitted projected writes, and each register's width.
type Defined = (Vec<BTreeSet<RegId>>, BTreeSet<RegId>, BTreeMap<RegId, ast::Width>);

/// The registers defined on every path from the entry into each block (the contract's
/// at the entry, plus every register a block writes), and each register's width.
fn defined_registers(binary: &Function, contract: &Contract) -> Result<Defined, String> {
    let n = binary.blocks.len();
    let mut widths: BTreeMap<RegId, ast::Width> = contract.registers.iter().map(|(&r, init)| (r, init.width())).collect();
    let mut writes = vec![BTreeSet::new(); n];
    let mut may_omit_projected = BTreeSet::new();
    let mut preds = vec![Vec::new(); n];
    for (index, block) in binary.blocks.iter().enumerate() {
        for inst in &block.insts {
            if let Op::WriteReg(reg, width) = inst.op {
                if *widths.entry(reg).or_insert(width) != width {
                    return Err(format!("r{} is written at different widths", reg.0));
                }
                writes[index].insert(reg);
            }
        }
        if let Some(calls) = &contract.calls {
            for body in calls.effects(ast::BlockId(index as u32)) {
                for inst in body.blocks.iter().flat_map(|b| &b.insts) {
                    if let Op::WriteReg(reg,w) = inst.op && *widths.entry(reg).or_insert(w) != w {
                        return Err(format!("r{} has inconsistent application widths", reg.0));
                    }
                }
                // Entry-block writes dominate every successful continuation.
                // Other writes may be conditional, never definite assignments.
                for inst in &body.blocks[0].insts {
                    if let Op::WriteReg(reg,_) = inst.op
                        && calls.site(calls.root(),ast::BlockId(index as u32))
                            .is_some_and(|site| std::ptr::eq(site.program.original().function(), body))
                    {
                        writes[index].insert(reg);
                        if !calls.site_materializes(calls.root(), ast::BlockId(index as u32), reg) {
                            may_omit_projected.insert(reg);
                        }
                    }
                }
            }
        }
        for to in successors(block) {
            preds[to].push(index);
        }
    }
    let entry: BTreeSet<RegId> = contract.registers.keys().copied().collect();
    let every: BTreeSet<RegId> = widths.keys().copied().collect();
    let mut defined = vec![every; n];
    defined[0] = entry.clone();
    let mut changed = true;
    while changed {
        changed = false;
        for index in 0..n {
            let mut into = if index == 0 { entry.clone() } else { widths.keys().copied().collect() };
            for &pred in &preds[index] {
                let out: BTreeSet<RegId> = defined[pred].union(&writes[pred]).copied().collect();
                into = into.intersection(&out).copied().collect();
            }
            if into != defined[index] {
                defined[index] = into;
                changed = true;
            }
        }
    }
    Ok((defined, may_omit_projected, widths))
}

impl<'a> Plan<'a> {
    fn new(binary: &Function, contract: &'a Contract) -> Result<Self, String> {
        let n = binary.blocks.len();
        let mut loops = BTreeMap::new();
        for annotation in &contract.loops {
            if annotation.header >= n {
                return Err(format!("loop annotation at bb{} outside the binary", annotation.header));
            }
            if loops.insert(annotation.header, annotation).is_some() {
                return Err(format!("two loop annotations at bb{}", annotation.header));
            }
        }
        if contract.regions.iter().any(|r| matches!(r.kind, RegionKind::ObservedRam | RegionKind::MmioWrite)) {
            return Err("inductive verification does not support observed stores (ObservedRam or MmioWrite regions)".into());
        }
        let mut cuts = vec![false; n];
        for &header in loops.keys() {
            cuts[header] = true;
        }
        // Edges that close a cycle avoiding every cut point (back edges of a depth-first
        // search from the entry and from each cut point, with cut points as sinks): without
        // them the graph is acyclic, so each segment is finite. A path taking one is an
        // obligation of its own (it must be unreachable), never unrolled or skipped.
        let mut uncut = BTreeSet::new();
        for root in std::iter::once(0).chain(loops.keys().copied()) {
            let mut color = vec![0u8; n];
            let mut stack = vec![(root, 0usize)];
            color[root] = 1;
            while let Some(&mut (block, ref mut next)) = stack.last_mut() {
                let succ = successors(&binary.blocks[block]);
                if let Some(&to) = succ.get(*next) {
                    *next += 1;
                    if cuts[to] {
                        continue;
                    }
                    match color[to] {
                        0 => {
                            color[to] = 1;
                            stack.push((to, 0));
                        }
                        1 => {
                            uncut.insert((block, to));
                        }
                        _ => {}
                    }
                } else {
                    color[block] = 2;
                    stack.pop();
                }
            }
        }
        let mut after = vec![false; n];
        let mut work: Vec<usize> = loops.keys().copied().collect();
        while let Some(block) = work.pop() {
            if std::mem::replace(&mut after[block], true) {
                continue;
            }
            work.extend(successors(&binary.blocks[block]));
        }
        let mut writes_after_cuts = binary.blocks.iter().zip(&after)
            .any(|(block, &after)| after && block.insts.iter().any(|i| matches!(i.op, Op::WriteMem(_))));
        let mut registers_after_cuts: BTreeSet<_> = binary.blocks.iter().zip(&after)
            .filter(|&(_, &after)| after)
            .flat_map(|(block, _)| block.insts.iter().filter_map(|i| if let Op::WriteReg(reg, _) = i.op { Some(reg) } else { None }))
            .collect();
        if let Some(calls) = &contract.calls {
            for (index,_) in after.iter().enumerate().filter(|(_,v)| **v) {
                for f in calls.effects(ast::BlockId(index as u32)) {
                    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
                        if let Op::WriteReg(reg,_) = inst.op { registers_after_cuts.insert(reg); }
                        writes_after_cuts |= matches!(inst.op,Op::WriteMem(_));
                    }
                }
            }
        }
        let termination = loops.values().all(|a| a.variant.is_some()) && !contract.calls.as_ref().is_some_and(|p| p.partial());
        let (defined, may_omit_projected, widths) = defined_registers(binary, contract)?;
        let mut reached_from = vec![BTreeSet::new(); n];
        for &cut in loops.keys() {
            let mut seen = vec![false; n];
            let mut work = vec![cut];
            while let Some(block) = work.pop() {
                if std::mem::replace(&mut seen[block], true) {
                    continue;
                }
                reached_from[block].insert(cut);
                work.extend(successors(&binary.blocks[block]));
            }
        }
        let plan = Plan {
            loops, cuts, uncut, before_cuts: after.iter().map(|&a| !a).collect(), writes_after_cuts, registers_after_cuts,
            defined, may_omit_projected, widths, reached_from, termination,
        };
        plan.check_annotations(binary, contract)?;
        Ok(plan)
    }

    fn check_annotations(&self, binary: &Function, contract: &Contract) -> Result<(), String> {
        let mut measure: Option<(u16, bool)> = None;
        for (&header, annotation) in &self.loops {
            let check = |function: &Function, args: &[crate::spec::CutValue], what: &str| -> Result<Vec<u16>, String> {
                ir_core::verify::verify(function).map_err(|e| format!("bb{header} {what}: {e}"))?;
                pure_acyclic(function).map_err(|e| format!("bb{header} {what}: {e}"))?;
                if function.params.len() != args.len() {
                    return Err(format!("bb{header} {what}: {} parameters for {} values", function.params.len(), args.len()));
                }
                for (param, arg) in function.params.iter().zip(args) {
                    if let Some(width) = cut_value_width(binary, contract, header, *arg)?
                        && width != param.width.bits()
                    {
                        return Err(format!("bb{header} {what}: {arg:?} is {width} bits, the parameter {}", param.width.bits()));
                    }
                }
                Ok(function.returns.iter().map(|w| w.bits()).collect())
            };
            for predicate in std::iter::once(&annotation.invariant).chain(&annotation.extra) {
                if check(&predicate.function, &predicate.args, "invariant")? != [1] {
                    return Err(format!("bb{header} invariant must return one bv1"));
                }
            }
            if let Some(variant) = &annotation.variant {
                let returns = check(&variant.function, &variant.args, "measure")?;
                let [width] = returns[..] else { return Err(format!("bb{header} measure must return one value")) };
                if measure.is_some_and(|m| m != (width, variant.signed)) {
                    return Err("every measure must have the same width and order".into());
                }
                measure = Some((width, variant.signed));
            }
            if let Some(split) = &annotation.split {
                let distinct: BTreeSet<u64> = split.cases.iter().copied().collect();
                if split.cases.is_empty() || split.cases.len() > MAX_SPLIT_CASES || distinct.len() != split.cases.len() {
                    return Err(format!("bb{header} split must list 1 to {MAX_SPLIT_CASES} distinct values"));
                }
                let width = cut_value_width(binary, contract, header, split.value)?;
                if split.cases.iter().any(|&c| width.is_some_and(|w| w < 64 && c >> w != 0)) {
                    return Err(format!("bb{header} split case exceeds its value's width"));
                }
            }
        }
        Ok(())
    }
}

/// The width of a cut value when statically known (registers outside the contract are
/// checked when evaluated).
fn cut_value_width(binary: &Function, contract: &Contract, header: usize, value: CutValue) -> Result<Option<u16>, String> {
    Ok(match value {
        CutValue::Entry(reg) => {
            Some(contract.registers.get(&reg).ok_or_else(|| format!("entry value of r{} outside the contract", reg.0))?.width().bits())
        }
        CutValue::Register(reg) => contract.registers.get(&reg).map(|init| init.width().bits()),
        CutValue::Param(index) => {
            Some(binary.blocks[header].params.get(index).ok_or_else(|| format!("bb{header} has no parameter {index}"))?.width.bits())
        }
        CutValue::Memory(word) | CutValue::EntryMemory(word) => {
            Some(contract.memory_word(word)?.bits())
        }
    })
}

/// Only pure operations and no cycles: the function is a formula of its parameters.
pub(crate) fn pure_acyclic(function: &Function) -> Result<(), String> {
    let rank = rpo_ranks(function);
    for (index, block) in function.blocks.iter().enumerate() {
        for inst in &block.insts {
            if !matches!(
                inst.op,
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. }
                    | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect
            ) {
                return Err(format!("operation {:?} is not pure", inst.op));
            }
        }
        match &block.term {
            ast::Term::Jump(_) | ast::Term::BranchIf { .. } | ast::Term::Return(_) => {}
            ast::Term::IndirectJump { .. } | ast::Term::Call { .. } | ast::Term::TrapExit(_) => {
                return Err("only jumps, branches and returns are allowed".into());
            }
        }
        if successors(block).iter().any(|&to| back_edge(&rank, index, to)) {
            return Err("cycles are not allowed".into());
        }
    }
    Ok(())
}

/// The return values of a pure acyclic function applied to `args`, as terms: blocks in
/// reverse postorder, each reached under a condition, parameters merged over incoming
/// edges, returns merged over the returning blocks.
pub(crate) fn apply(s: &mut Terms, function: &Function, args: &[Term]) -> Result<Vec<Term>, String> {
    let rank = rpo_ranks(function);
    let mut order: Vec<usize> = (0..function.blocks.len()).filter(|&b| rank[b] < function.blocks.len()).collect();
    order.sort_by_key(|&b| rank[b]);
    let mut values: HashMap<ValueId, Term> = function.params.iter().map(|p| p.id).zip(args.iter().copied()).collect();
    let mut incoming: Vec<Vec<(Term, Vec<Term>)>> = vec![Vec::new(); function.blocks.len()];
    let tt = s.tt();
    incoming[0].push((tt, Vec::new()));
    let mut result: Option<Vec<Term>> = None;
    let operand = |s: &mut Terms, values: &HashMap<ValueId, Term>, op: &ast::Operand| match op {
        ast::Operand::Imm(bits) => Ok(word::constant(s, bits)),
        ast::Operand::Value(id) => values.get(id).copied().ok_or_else(|| "value used before its definition".to_string()),
    };
    for block_index in order {
        let arrivals = std::mem::take(&mut incoming[block_index]);
        let Some(((first_reach, first_args), rest)) = arrivals.split_first() else { continue };
        let block = &function.blocks[block_index];
        let mut reach = *first_reach;
        let mut params = first_args.clone();
        for (cond, args) in rest {
            for (p, &a) in params.iter_mut().zip(args) {
                *p = s.ite(*cond, a, *p);
            }
            reach = s.or2(reach, *cond);
        }
        values.extend(block.params.iter().map(|p| p.id).zip(params));
        for inst in &block.insts {
            let args = inst.args.iter().map(|a| operand(s, &values, a)).collect::<Result<Vec<_>, _>>()?;
            let results = word::lower(s, &inst.op, &args)?;
            values.extend(inst.results.iter().map(|r| r.id).zip(results));
        }
        let edge_args = |s: &mut Terms, values: &HashMap<ValueId, Term>, edge: &ast::Edge| {
            edge.args.iter().map(|a| operand(s, values, a)).collect::<Result<Vec<_>, String>>()
        };
        match &block.term {
            ast::Term::Jump(edge) => {
                let args = edge_args(s, &values, edge)?;
                incoming[edge.block.0 as usize].push((reach, args));
            }
            ast::Term::BranchIf { cond, yes, no } => {
                let c = operand(s, &values, cond)?;
                let c = is_set(s, c);
                let (taken, not_c) = (s.and2(reach, c), s.not(c));
                let skipped = s.and2(reach, not_c);
                let (ya, na) = (edge_args(s, &values, yes)?, edge_args(s, &values, no)?);
                incoming[yes.block.0 as usize].push((taken, ya));
                incoming[no.block.0 as usize].push((skipped, na));
            }
            ast::Term::Return(returns) => {
                let returned = returns.iter().map(|r| operand(s, &values, r)).collect::<Result<Vec<_>, _>>()?;
                result = Some(match result {
                    None => returned,
                    Some(previous) => previous.into_iter().zip(returned).map(|(old, new)| s.ite(reach, new, old)).collect(),
                });
            }
            ast::Term::IndirectJump { .. } | ast::Term::Call { .. } | ast::Term::TrapExit(_) => {
                return Err("unsupported terminator in a pure function".into());
            }
        }
    }
    result.ok_or_else(|| "the function never returns".into())
}

/// Where a segment starts: the entry, or a cut point's fresh state.
enum Start {
    Entry,
    Cut { header: usize, state: Box<State>, measure: Option<Term> },
}

struct Prover<'a> {
    measure_cost: bool,
    engine: Engine<'a>,
    entry: Entry,
    domain: Term,
    spec: Summary,
    plan: Plan<'a>,
    binary: &'a Function,
    spec_function: &'a Function,
    limits: ExactLimits,
    queries: Vec<ObligationProof>,
    /// Every query's cost, refuted or not (see [`crate::spec::exact_traced`]).
    trace: &'a mut Vec<ObligationTrace>,
}

/// Proves `binary` against `spec` with the contract's loop annotations.
pub(super) fn prove(binary: &Function, spec: &Function, contract: &Contract, limits: ExactLimits) -> Result<Verdict, String> {
    prove_traced(binary, spec, contract, limits, &mut Vec::new())
}

/// [`prove`], appending each obligation query's cost to `trace`.
pub(super) fn prove_traced(
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    limits: ExactLimits,
    trace: &mut Vec<ObligationTrace>,
) -> Result<Verdict, String> {
    prove_traced_with_telemetry(binary, spec, contract, limits, trace, None).map_err(Into::into)
}

pub(super) fn prove_traced_with_telemetry(
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    limits: ExactLimits,
    trace: &mut Vec<ObligationTrace>,
    telemetry: Option<&mut crate::spec::EliminationTelemetry>,
) -> Result<Verdict, ExactError> {
    let mut telemetry = telemetry;
    let mut planner = super::eliminate::Planner::default();
    let start = trace.len();
    loop {
        let result = attempt(binary, spec, contract, limits, trace, telemetry.as_deref_mut(), &mut planner);
        let Some(next) = planner.next() else { return result };
        // The rejected attempt does not contribute queries to the proof DAG.
        trace.truncate(start);
        planner = next;
    }
}

fn attempt(
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    limits: ExactLimits,
    trace: &mut Vec<ObligationTrace>,
    telemetry: Option<&mut crate::spec::EliminationTelemetry>,
    planner: &mut super::eliminate::Planner,
) -> Result<Verdict, ExactError> {
    let plan = Plan::new(binary, contract)?;
    let config = sat_smt::Config {
        tick_limit: Some(limits.max_ticks),
        gate_limit: u64::try_from(limits.max_gates).unwrap_or(u64::MAX),
        exhaustive_limit: limits.exhaustive_limit,
        term_limit: limits.max_terms,
        ..sat_smt::Config::default()
    };
    super::check_entry(contract, &config)?;
    let mut engine = Engine::new(Solver::with_config(config), contract, None, false);
    let (entry, domain) = engine.entry()?;
    engine.prepare_frame(binary, &entry)?;
    engine.planning = Some(std::mem::take(planner));
    let spec_summary = engine.run(spec, &entry, Side::Spec, limits)?;
    let start = engine.start(binary, &entry, Side::Binary)?;
    let (cuts, uncut) = (plan.cuts.clone(), plan.uncut.clone());
    let (exits, arrivals) = if cuts[0] {
        // An annotated entry block: the entry state arrives there before its body runs.
        (Summary::new(&mut engine.s), vec![(0, start)])
    } else {
        engine.explore(binary, 0, start, &entry, Side::Binary, limits, &cuts, &uncut)?
    };
    let mut prover = Prover {
        engine, entry, domain, spec: spec_summary, plan, binary, spec_function: spec, limits, queries: Vec::new(), trace,
        measure_cost: telemetry.is_some(),
    };
    let result = (|| -> Result<Verdict, ExactError> {
        if let Some(failure) = prover.segment(&Start::Entry, None, &exits, &arrivals)? {
            return Ok(failure);
        }
        // Each cut point starts from the entry paths of the cut points it is reachable from
        // (a cut point no entry path reaches has no obligations).
        let headers: Vec<usize> = prover.plan.loops.keys().copied().collect();
        for header in headers {
            let Some(base) = prover.base(header, &arrivals) else { continue };
            let state = prover.fresh(header, &base)?;
            if let Some(failure) = prover.cut(header, state)? {
                return Ok(failure);
            }
        }
        let proof = InductiveProof {
            cuts: prover.plan.loops.keys().copied().collect(),
            termination: prover.plan.termination,
            queries: std::mem::take(&mut prover.queries),
        };
        let certificate = Certificate::Inductive(Box::new(proof));
        Ok(if prover.plan.termination {
            Verdict::ProvedEquivalent { certificate }
        } else {
            Verdict::ProvedPartial { certificate }
        })
    })();
    *planner = prover.engine.planning.take().expect("owning induction");
    if planner.retry || !matches!(result, Ok(Verdict::ProvedEquivalent { .. } | Verdict::ProvedPartial { .. })) {
        prover.engine.telemetry.eliminated_callee_activations = 0;
        prover.engine.applications.clear();
        prover.engine.telemetry.caller_ir_key = None;
        prover.engine.telemetry.last_outcome = Some(crate::spec::ProofOutcome::NotProved);
    } else if matches!(result, Ok(Verdict::ProvedEquivalent { .. })) {
        prover.engine.telemetry.applications = std::mem::take(&mut prover.engine.applications);
        prover.engine.telemetry.caller_ir_key = Some(*crate::receipt::ir_key(binary).bytes());
        prover.engine.telemetry.last_outcome = Some(crate::spec::ProofOutcome::Equivalent);
    } else {
        prover.engine.telemetry.applications = std::mem::take(&mut prover.engine.applications);
        prover.engine.telemetry.caller_ir_key = Some(*crate::receipt::ir_key(binary).bytes());
        prover.engine.telemetry.last_outcome = Some(crate::spec::ProofOutcome::Partial);
    }
    prover.engine.telemetry.run_count = u64::from(!planner.retry);
    if planner.retry {
        for &(caller, block) in &planner.rejected {
            let slot = prover
                .engine
                .telemetry
                .site_refusals
                .entry((caller, block))
                .or_default()
                .entry("uncovered_projection".to_owned())
                .or_insert(0);
            *slot = slot.saturating_add(1);
        }
        prover.engine.telemetry.record_refusal("uncovered_projection");
    }
    if let Some(out) = telemetry {
        out.merge(&prover.engine.telemetry);
        let stats = prover.engine.s.stats().clone();
        out.record_solver_stats(&prover.engine.s, &stats);
    }
    result
}

impl Prover<'_> {
    fn s(&mut self) -> &mut Solver {
        &mut self.engine.s
    }

    /// The entry-path states at the cut points `header` is reachable from, merged: the
    /// registers defined on all of them, and the values computed on all of them (every
    /// value a later block uses dominates it, so it is on each such path).
    fn base(&mut self, header: usize, arrivals: &[(usize, State)]) -> Option<State> {
        let from = &self.plan.reached_from[header];
        let mut states = arrivals.iter().filter(|(cut, _)| from.contains(cut)).map(|(_, state)| state.clone());
        let mut base = states.next()?;
        for mut state in states {
            base.registers.retain(|reg, _| state.registers.contains_key(reg));
            state.registers.retain(|reg, _| base.registers.contains_key(reg));
            // Store events never occur without observed regions; join ignores them then.
            base.join(&mut self.engine.s, state);
        }
        Some(base)
    }

    /// A fresh state at `header`: the registers defined on every path into it,
    /// unconstrained if a block a cut point reaches writes them; unconstrained
    /// parameters and values of blocks a cut point reaches; entry-path values of blocks
    /// before every cut point (unconstrained where the entry paths do not all compute
    /// them); unconstrained writable memory if anything after a cut point writes memory.
    fn fresh(&mut self, header: usize, base: &State) -> Result<State, String> {
        let binary = self.binary;
        let s = &mut self.engine.s;
        // Defined on every path into the block, or on every entry arrival at the cut
        // points it is reachable from (each path to it passes one; nothing undefines).
        let defined: BTreeSet<RegId> = self.plan.defined[header].iter().chain(base.registers.keys()).copied().collect();
        let mut registers = Registers::new();
        for reg in defined {
            let value = if self.plan.registers_after_cuts.contains(&reg) {
                s.declare_bv(&format!("cut{header}_r{}", reg.0), u32::from(self.plan.widths[&reg].bits()))
            } else if let Some(&value) = base.registers.get(&reg) {
                // Only entry paths write it, and each defines it before the cut point.
                value
            } else if self.plan.may_omit_projected.contains(&reg) {
                // Dead scratch written by a callee whose checked projection omits it.
                // Under `force_original` or `live_clobber` fallback, `base.registers`
                // holds the register and takes the `Some` arm above.
                continue;
            } else {
                return Err(format!("r{} is undefined on an entry path to bb{header}", reg.0));
            };
            registers.insert(reg, value);
        }
        // Function parameters are bound once, at entry.
        let mut values: HashMap<ValueId, Term> =
            binary.params.iter().filter_map(|p| base.values.get(&p.id).map(|&v| (p.id, v))).collect();
        for (index, block) in binary.blocks.iter().enumerate() {
            let bindings = block.params.iter().chain(block.insts.iter().flat_map(|i| &i.results));
            if self.plan.before_cuts[index] && index != header {
                for binding in bindings {
                    let value = match base.values.get(&binding.id) {
                        Some(&value) => value,
                        None => s.declare_bv(&format!("cut{header}_v{}", binding.id.0), u32::from(binding.width.bits())),
                    };
                    values.insert(binding.id, value);
                }
            } else {
                for binding in bindings {
                    let value = s.declare_bv(&format!("cut{header}_v{}", binding.id.0), u32::from(binding.width.bits()));
                    values.insert(binding.id, value);
                }
            }
        }
        let memory = if self.plan.writes_after_cuts {
            // The cut invariant below relates this fresh map to the SAME
            // invocation-entry byte, not to an independently fresh snapshot.
            self.engine.frame.as_mut().expect("producer frame").after_cut = true;
            s.declare_array(&format!("cut{header}_ram"), 64, 8)
        } else {
            base.memory
        };
        let path = s.tt();
        Ok(State { path, values, registers, memory, stores: Vec::new(), pending: s.ff(), cursor: Default::default(),
            undef_flags: Vec::new(), entropy_ordinals: BTreeMap::new(), dispatched: Vec::new() })
    }

    /// A cut value in `state` (at cut point `header`).
    fn cut_value(&mut self, header: usize, state: &State, value: CutValue) -> Result<Term, String> {
        Ok(match value {
            CutValue::Entry(reg) => *self.entry.registers.get(&reg).ok_or("entry register outside the contract")?,
            CutValue::Register(reg) => *state.registers.get(&reg).ok_or_else(|| format!("r{} undefined at bb{header}", reg.0))?,
            CutValue::Param(index) => {
                let param = self.binary.blocks[header].params.get(index).ok_or("cut parameter out of range")?;
                *state.values.get(&param.id).ok_or("cut parameter unbound")?
            }
            CutValue::Memory(word) => self.engine.raw_word(&self.entry.registers, state.memory, word)?,
            CutValue::EntryMemory(word) => self.engine.raw_word(&self.entry.registers, self.entry.memory, word)?,
        })
    }

    fn apply(&mut self, header: usize, state: &State, function: &Function, args: &[CutValue]) -> Result<Term, String> {
        let mut terms = Vec::with_capacity(args.len());
        for &arg in args {
            let term = self.cut_value(header, state, arg)?;
            let width = self.engine.s.width(term);
            terms.push(term);
            let expected = function.params[terms.len() - 1].width.bits();
            if width != u32::from(expected) {
                return Err(format!("bb{header}: {arg:?} is {width} bits, the parameter {expected}"));
            }
        }
        let results = apply(&mut self.engine.s, function, &terms)?;
        Ok(results[0])
    }

    fn invariant(&mut self, header: usize, state: &State) -> Result<Term, String> {
        let annotation = self.plan.loops[&header];
        let mut parts = Vec::with_capacity(2 + annotation.extra.len());
        parts.push(self.engine.frame_holds(&self.entry, state.memory));
        for predicate in std::iter::once(&annotation.invariant).chain(&annotation.extra) {
            let value = self.apply(header, state, &predicate.function, &predicate.args)?;
            parts.push(is_set(&mut self.engine.s, value));
        }
        Ok(self.engine.s.and(&parts))
    }

    fn measure(&mut self, header: usize, state: &State) -> Result<Option<Term>, String> {
        let annotation = self.plan.loops[&header];
        let Some(variant) = &annotation.variant else { return Ok(None) };
        self.apply(header, state, &variant.function, &variant.args).map(Some)
    }

    /// The obligations of one cut point, once per split case.
    fn cut(&mut self, header: usize, state: State) -> Result<Option<Verdict>, ExactError> {
        let annotation = self.plan.loops[&header];
        let invariant = self.invariant(header, &state)?;
        let measure = if self.plan.termination { self.measure(header, &state)? } else { None };
        let (cuts, uncut) = (self.plan.cuts.clone(), self.plan.uncut.clone());
        let (exits, arrivals) =
            self.engine.explore(self.binary, header, state.clone(), &self.entry, Side::Binary, self.limits, &cuts, &uncut)?;
        let start = Start::Cut { header, state: Box::new(state), measure };
        let Start::Cut { state: start_state, .. } = &start else { unreachable!("a cut start") };
        let cases: Vec<Option<(Term, u64)>> = match &annotation.split {
            None => vec![None],
            Some(split) => {
                let value = self.cut_value(header, start_state, split.value)?;
                let width = self.engine.s.width(value);
                if let Some(&c) = split.cases.iter().find(|&&c| width < 64 && c >> width != 0) {
                    return Err(format!("bb{header} split case {c} exceeds its {width}-bit value").into());
                }
                let cases: Vec<_> = split.cases.iter().map(|&c| {
                    let k = self.engine.s.bv_u64(c, width);
                    Some((self.engine.s.eq(value, k), c))
                }).collect();
                // The invariant must keep the split value among the cases.
                let among: Vec<Term> = cases.iter().flatten().map(|&(eq, _)| eq).collect();
                let among = self.s().or(&among);
                let outside = self.s().not(among);
                let context = [self.domain, invariant];
                if let Some(model) = self.query(&context, outside, Obligation::SplitRange, Some(header), None)? {
                    return self.failure(&model, Obligation::SplitRange, &start, None, None, None).map(Some);
                }
                cases
            }
        };
        for case in cases {
            let mut context = vec![self.domain, invariant];
            if let Some((assumption, _)) = case {
                context.push(assumption);
            }
            let tagged = case.map(|(_, c)| c);
            if let Some(failure) = self.segment_with(&start, &context, tagged, &exits, &arrivals)? {
                return Ok(Some(failure));
            }
        }
        Ok(None)
    }

    fn segment(&mut self, start: &Start, case: Option<u64>, exits: &Summary, arrivals: &[(usize, State)]) -> Result<Option<Verdict>, ExactError> {
        let context = vec![self.domain];
        self.segment_with(start, &context, case, exits, arrivals)
    }

    /// Checks the obligations of one segment from `start` under `context`: invariants
    /// (and the measure) at every arrival, the spec's observations at every exit, and
    /// no path that does neither.
    fn segment_with(
        &mut self,
        start: &Start,
        context: &[Term],
        case: Option<u64>,
        exits: &Summary,
        arrivals: &[(usize, State)],
    ) -> Result<Option<Verdict>, ExactError> {
        let from = match start {
            Start::Entry => None,
            Start::Cut { header, .. } => Some(*header),
        };
        let reaching = if from.is_some() { Obligation::Consecution } else { Obligation::Initiation };
        let mut broken = Vec::new();
        let mut decreasing = Vec::new();
        let mut covered = vec![exits.success, exits.looped];
        for (header, state) in arrivals {
            covered.push(state.path);
            let holds = self.invariant(*header, state)?;
            let fails = self.s().not(holds);
            broken.push(self.s().and2(state.path, fails));
            if let Start::Cut { measure: Some(before), .. } = start
                && let Some(after) = self.measure(*header, state)?
            {
                let signed = self.plan.loops[header].variant.as_ref().is_some_and(|v| v.signed);
                let less = if signed { self.s().bvslt(after, *before) } else { self.s().bvult(after, *before) };
                let stays = self.s().not(less);
                decreasing.push(self.s().and2(state.path, stays));
            }
        }
        let different = exits.different(&mut self.engine.s, &self.spec);
        let spec_success = self.spec.success;
        let spec_fails = self.s().not(spec_success);
        let wrong = self.s().or2(different, spec_fails);
        let post = self.s().and2(exits.success, wrong);
        let any = self.s().or(&covered);
        let fault = self.s().not(any);
        let checks = [
            (Obligation::UncutCycle, exits.looped),
            (reaching, self.engine.s.or(&broken)),
            (Obligation::Termination, self.engine.s.or(&decreasing)),
            (Obligation::Postcondition, post),
            (Obligation::Fault, fault),
        ];
        for (obligation, violation) in checks {
            // Exploration precedes case selection. The very same missing-arm
            // condition must be discharged under EACH final split context.
            let violation = self.s().or2(violation, exits.bad_plan);
            // No answer stands past the term limit, not even one rewriting folded.
            if self.engine.s.terms().over_limit() {
                return Err(inconclusive_at(Reason::TermLimit, from));
            }
            if is_false(&self.engine.s, violation) {
                continue;
            }
            if let Some(model) = self.query(context, violation, obligation, from, case)? {
                if !is_false(&self.engine.s, exits.bad_plan) && model.eval_bool(&self.engine.s, exits.bad_plan) != Some(false) {
                    self.engine.planning.as_mut().expect("owning induction").reject();
                    return Err("uncovered call projection".into());
                }
                // A witness inside a resource cutoff is not a failure of the annotations.
                if self.holds(&model, exits.clipped) {
                    return Err(ExactError::Budget("inductive verification incomplete: block or path-state budget exhausted".into()));
                }
                return self.failure(&model, obligation, start, case, Some(exits), Some(arrivals)).map(Some);
            }
        }
        Ok(None)
    }

    fn holds(&self, model: &Model, t: Term) -> bool {
        model.eval_bool(&self.engine.s, t) == Some(true)
    }

    /// Checks `context ∧ violation`: `None` when unsatisfiable (recorded with its
    /// certificate), the model otherwise.
    fn query(
        &mut self,
        context: &[Term],
        violation: Term,
        obligation: Obligation,
        from: Option<usize>,
        case: Option<u64>,
    ) -> Result<Option<Model>, ExactError> {
        let s = &mut self.engine.s;
        if self.measure_cost {
            self.engine.telemetry.reachable_terms += super::reachable_terms(s, context, violation);
        }
        let mut drat_stats = DratStats::default();
        let started = std::time::Instant::now();
        let before = s.stats().clone();
        s.push();
        for &c in context {
            s.assert(c);
        }
        let outcome = if self.limits.drat {
            s.assert(violation);
            s.certified_cnf(DRAT_ROM_LIMIT).map_err(inconclusive).and_then(|cnf| {
                match query_with_stats(cnf.cnf(), self.limits.max_ticks, Some(&mut drat_stats))? {
                    Certified::Unsat(proof) => Ok(Err(Certificate::Drat(proof))),
                    Certified::Sat(bits) => s.certified_model(&cnf, &bits).map(Ok).map_err(inconclusive),
                }
            })
        } else {
            match s.check_sat_assuming(&[violation]) {
                SolveResult::Unsat(UnsatCert::SmtUnsat) => Ok(Err(Certificate::SmtUnsat)),
                SolveResult::Unsat(UnsatCert::Exhaustive { domain_size }) => Ok(Err(Certificate::Exhaustive { domain_size })),
                SolveResult::Unknown(reason) => Err(inconclusive_at(reason, from)),
                SolveResult::Sat(model) => Ok(Ok(model)),
            }
        };
        s.pop(1);
        let after = s.stats();
        self.engine.telemetry.clauses += drat_stats.clauses;
        self.engine.telemetry.solver_ticks += drat_stats.ticks;
        self.trace.push(ObligationTrace {
            obligation,
            from,
            case,
            outcome: match &outcome {
                Ok(Err(_)) => "unsat".into(),
                Ok(Ok(_)) => "sat".into(),
                Err(why) => why.detail().to_owned(),
            },
            micros: started.elapsed().as_micros(),
            counted: !self.limits.drat,
            ticks: after.cdcl_ticks.saturating_sub(before.cdcl_ticks)
                .saturating_add(after.linear_work.saturating_sub(before.linear_work)),
            gates: after.gates.saturating_sub(before.gates),
            div_refinements: after.div_refinements.saturating_sub(before.div_refinements),
            mul_refinements: after.mul_refinements.saturating_sub(before.mul_refinements),
        });
        match outcome? {
            Err(certificate) => {
                self.queries.push(ObligationProof { from, case, certificate });
                Ok(None)
            }
            Ok(model) => Ok(Some(model)),
        }
    }

    /// The witness of a failed obligation, decoded and replayed concretely.
    fn failure(
        &mut self,
        model: &Model,
        obligation: Obligation,
        start: &Start,
        case: Option<u64>,
        exits: Option<&Summary>,
        arrivals: Option<&[(usize, State)]>,
    ) -> Result<Verdict, ExactError> {
        let contract = self.engine.contract;
        let inputs = self.entry.decode(&self.engine.s, model, contract)?;
        let budget = u64::try_from(self.limits.max_blocks).unwrap_or(u64::MAX);
        let (from, block, values, state) = match start {
            Start::Entry => {
                // Binary parameters bound as at entry.
                let start = self.engine.start(self.binary, &self.entry, Side::Binary)?;
                let values = self.concrete_values(model, &start)?;
                (None, 0, values, inputs.clone())
            }
            Start::Cut { header, state, .. } => {
                let cut = self.cut_state(model, *header, state)?;
                let values = self.concrete_values(model, state)?;
                let case_state = cut.state.clone();
                (Some(cut), *header, values, case_state)
            }
        };
        let mut entry_undef_flags = Vec::new();
        let replay = if obligation == Obligation::SplitRange {
            let Some(cut) = &from else { return Err("split range obligation without a cut point".into()) };
            StepReplay::Start { invariant: self.concrete_invariant(cut.header, &inputs, cut)? }
        } else if from.is_none() && self.plan.cuts[0] {
            // An annotated entry block: the entry state itself is the arrival.
            let params = self.binary.blocks[0].params.iter().map(|p| values.get(&p.id).cloned().ok_or("unbound entry parameter")).collect::<Result<_, _>>()?;
            let arrived = CutState { header: 0, state, params };
            let invariant = self.concrete_invariant(0, &inputs, &arrived)?;
            StepReplay::Arrived { header: 0, state: arrived, invariant, measure_before: None, measure_after: None }
        } else {
            let s = &self.engine.s;
            let undef_flags = arrivals.and_then(|list| list.iter().find(|(_, st)| self.holds(model, st.path)))
                .map(|(_, st)| super::decode_choices(s, model, &st.undef_flags))
                .or_else(|| exits.map(|sum| sum.choices(s, model))).unwrap_or_default();
            if from.is_none() {
                entry_undef_flags = undef_flags.clone();
            }
            match step(self.binary, contract, block, values, &state, &inputs, &self.plan.cuts, &self.plan.uncut, budget, &undef_flags) {
                Err(StepReplayError::UndefinedFlags) => {
                    return Err("inductive verification inconclusive: undefined-flag replay values unavailable".into());
                }
                Err(StepReplayError::OutOfFuel) => {
                    return Err(ExactError::Budget("inductive verification inconclusive: replay ran out of blocks".into()));
                }
                Err(StepReplayError::Unexpected(error)) => {
                    return Err(format!("inductive verification inconclusive: unexpected replay error: {error}").into());
                }
                Err(StepReplayError::Fault(error)) => StepReplay::Failed(error),
                Ok(StepEnd::Uncut { from, to }) => StepReplay::UncutCycle { from, to },
                Ok(StepEnd::Exit(binary)) => match spec_observations(self.spec_function, contract, &inputs, budget) {
                    Ok(Some(spec)) => StepReplay::Exited { binary, spec },
                    Ok(None) => {
                        return Err(ExactError::Budget("inductive verification incomplete: the spec's replay of a witness ran out of blocks".into()));
                    }
                    Err(error) => StepReplay::SpecFailed { binary, error },
                },
                Ok(StepEnd::Cut { block, params, state }) => {
                    let arrived = CutState { header: block, state, params };
                    let invariant = self.concrete_invariant(block, &inputs, &arrived)?;
                    let (measure_before, measure_after) = match &from {
                        Some(cut) if self.plan.termination => (
                            self.concrete_measure(cut.header, &inputs, cut)?,
                            self.concrete_measure(block, &inputs, &arrived)?,
                        ),
                        _ => (None, None),
                    };
                    StepReplay::Arrived { header: block, state: arrived, invariant, measure_before, measure_after }
                }
            }
        };
        let reproduced = match (&replay, obligation) {
            (StepReplay::Start { invariant }, Obligation::SplitRange) => *invariant,
            (StepReplay::Arrived { invariant: false, .. }, Obligation::Initiation | Obligation::Consecution) => true,
            (StepReplay::Arrived { measure_before: Some(before), measure_after: Some(after), .. }, Obligation::Termination) => {
                let signed = self.plan.loops.values().find_map(|a| a.variant.as_ref()).is_some_and(|v| v.signed);
                let (b, a) = (bv_of(before), bv_of(after));
                !(if signed { a.slt(&b) } else { a.ult(&b) })
            }
            (StepReplay::Exited { binary, spec }, Obligation::Postcondition) => binary != spec,
            (StepReplay::SpecFailed { .. }, Obligation::Postcondition) => true,
            (StepReplay::Failed(_), Obligation::Fault) => true,
            (StepReplay::UncutCycle { .. }, Obligation::UncutCycle) => true,
            _ => false,
        };
        if !reproduced {
            return Err(format!("{obligation:?} witness did not reproduce in concrete replay: {replay:?}").into());
        }
        // Whatever the obligation, the witness's entry inputs are a real input: when the
        // whole run from them mismatches, that is a counterexample of the contract (it
        // does not depend on the invariant).
        if from.is_none()
            && let StepReplay::Exited { binary, spec } = &replay
            && binary != spec
        {
            let (binary_outputs, spec_outputs, recorded) = crate::spec::native::replay_with_undef_flags_recorded(
                self.binary, self.spec_function, contract, &inputs, budget, &entry_undef_flags,
            )?;
            return Ok(Verdict::Counterexample(Box::new(crate::spec::Counterexample {
                inputs,
                binary_outputs,
                spec_outputs,
                case: None,
                undef_flags: recorded,
            })));
        }
        if let Ok((binary_outputs, spec_outputs, recorded)) = crate::spec::native::replay_with_undef_flags_recorded(
            self.binary, self.spec_function, contract, &inputs, budget, &[],
        ) && binary_outputs != spec_outputs
        {
            return Ok(Verdict::Counterexample(Box::new(crate::spec::Counterexample {
                inputs, binary_outputs, spec_outputs, case: None, undef_flags: recorded,
            })));
        }
        Ok(Verdict::InvariantFailed(Box::new(InvariantFailure { obligation, inputs, from, case, replay })))
    }

    /// The concrete values a replay starting in `state` needs: every bound value.
    fn concrete_values(&self, model: &Model, state: &State) -> Result<HashMap<ValueId, Bits>, String> {
        let mut eval = model.evaluator(&self.engine.s);
        state.values.iter().map(|(&id, &term)| {
            let value = eval.eval_bv(term).ok_or("value without a model value")?;
            Ok((id, bits_of(&value)?))
        }).collect()
    }

    /// The cut point state of the witness: registers, parameters and memory bytes.
    fn cut_state(&mut self, model: &Model, header: usize, state: &State) -> Result<CutState, String> {
        let contract = self.engine.contract;
        let (registers, params) = {
            let mut eval = model.evaluator(&self.engine.s);
            let registers = state.registers.iter().map(|(&reg, &term)| {
                let value = eval.eval_bv(term).ok_or("register without a model value")?;
                Ok((reg, bits_of(&value)?))
            }).collect::<Result<BTreeMap<_, _>, String>>()?;
            let params = self.binary.blocks[header].params.iter().map(|p| {
                let term = state.values[&p.id];
                bits_of(&eval.eval_bv(term).ok_or("parameter without a model value")?)
            }).collect::<Result<Vec<_>, String>>()?;
            (registers, params)
        };
        let mut region_terms = Vec::with_capacity(contract.regions.len());
        for (i, region) in contract.regions.iter().enumerate() {
            let mut byte_terms = Vec::with_capacity(region.bytes.len());
            let base = self.engine.windows[i].base;
            for offset in 0..region.bytes.len() {
                let at = super::physical::add(&mut self.engine.s, base, offset as u64);
                byte_terms.push(self.engine.read(state.memory, at, 1, ast::Endian::Little));
            }
            region_terms.push(byte_terms);
        }
        let mut eval = model.evaluator(&self.engine.s);
        let mut memory = Vec::with_capacity(region_terms.len());
        for byte_terms in region_terms {
            let mut bytes = Vec::with_capacity(byte_terms.len());
            for byte in byte_terms {
                bytes.push(eval.eval_bv(byte).ok_or("memory byte without a model value")?.low_u64() as u8);
            }
            memory.push(bytes);
        }
        Ok(CutState { header, state: Case { registers, memory }, params })
    }

    /// The concrete arguments of an annotation function at a cut state.
    fn concrete_args(&self, header: usize, inputs: &Case, cut: &CutState, args: &[CutValue]) -> Result<Vec<Bits>, String> {
        concrete_args(self.engine.contract, header, inputs, cut, args)
    }

    fn concrete_invariant(&self, header: usize, inputs: &Case, cut: &CutState) -> Result<bool, String> {
        let annotation = self.plan.loops.get(&header).ok_or("arrival at an unannotated block")?;
        for predicate in std::iter::once(&annotation.invariant).chain(&annotation.extra) {
            let args = self.concrete_args(header, inputs, cut, &predicate.args)?;
            if evaluate(&predicate.function, &args)?[0].low_u64() & 1 == 0 {
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn concrete_measure(&self, header: usize, inputs: &Case, cut: &CutState) -> Result<Option<Bits>, String> {
        let Some(variant) = &self.plan.loops.get(&header).ok_or("arrival at an unannotated block")?.variant else {
            return Ok(None);
        };
        let args = self.concrete_args(header, inputs, cut, &variant.args)?;
        Ok(evaluate(&variant.function, &args)?.into_iter().next())
    }
}

/// The concrete values of cut values at a cut state reached from the entry `inputs`.
fn concrete_args(contract: &Contract, header: usize, inputs: &Case, cut: &CutState, args: &[CutValue]) -> Result<Vec<Bits>, String> {
    let word = |memory: &[Vec<u8>], word: MemoryWord| -> Result<Bits, String> {
        let width = word.width()?;
        let frozen = contract.frozen(&inputs.registers)?;
        let base = contract.resolve(&inputs.registers, word.span)?;
        let bytes = (0..word.span.len.get()).map(|i| {
            let (r, offset) = frozen.locate(base + i, 1).ok_or("memory word outside the regions")?;
            Ok::<_, String>(memory[r][offset])
        }).collect::<Result<Vec<_>, _>>()?;
        Ok(match word.endian {
            ast::Endian::Little => Bits::from_le_bytes(width, &bytes),
            ast::Endian::Big => Bits::from_be_bytes(width, &bytes),
        })
    };
    args.iter().map(|&arg| match arg {
        CutValue::Entry(reg) => inputs.registers.get(&reg).cloned().ok_or_else(|| format!("entry r{} missing", reg.0)),
        CutValue::Register(reg) => {
            cut.state.registers.get(&reg).cloned().ok_or_else(|| format!("r{} undefined at bb{header}", reg.0))
        }
        CutValue::Param(index) => cut.params.get(index).cloned().ok_or_else(|| "cut parameter out of range".into()),
        CutValue::Memory(w) => word(&cut.state.memory, w),
        CutValue::EntryMemory(w) => word(&inputs.memory, w),
    }).collect()
}

fn inconclusive_at(reason: Reason, from: Option<usize>) -> ExactError {
    let mut error = inconclusive(reason);
    let (ExactError::Budget(detail) | ExactError::Invalid(detail)) = &mut error;
    match from {
        None => detail.push_str(" (initiation)"),
        Some(header) => detail.push_str(&format!(" (obligations from bb{header})")),
    }
    error
}

/// A pure function's return values in the IR interpreter.
pub(in crate::spec) fn evaluate(function: &Function, args: &[Bits]) -> Result<Vec<Bits>, String> {
    struct NoEvents;
    impl ir_eval::MachineEnv for NoEvents {
        fn event(&mut self, _: ir_eval::Event<'_>) -> Result<Option<Bits>, String> {
            Err("annotation functions are pure".into())
        }
    }
    let executable = ir_eval::Executable::new(function)?;
    let mut machine = executable.start(args)?;
    match machine.run(&mut NoEvents, 1 << 20)? {
        ir_eval::Exit::Return(values) => Ok(values),
        other @ (ir_eval::Exit::IndirectJump(_) | ir_eval::Exit::Call(_) | ir_eval::Exit::Trap(_)) => {
            Err(format!("annotation function exited with {other:?}"))
        }
    }
}
