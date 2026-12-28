//! Bounded symbolic execution of both sides into one word-level miter over `sat-smt`.
//! One invocation-entry map over 64-bit physical addresses, with statically
//! disjoint immutable tables. A store changes every alias simultaneously.
use std::{
    collections::{BTreeMap, HashMap},
    ops::Range,
};

use ir_core::ast::{self, Access, Binary, BlockId, Edge, Endian, Function, Op, Operand, RegId, ValueId};
use ir_core::provenance::{Address, Site};
use sat_smt::{BvVal, Config, Model, Reason, RomTable, SolveResult, Solver, Term, Terms, UnsatCert};

use crate::receipt::{
    AbstractReason, Axiom, PremiseId, environment::Stream,
};
use super::{
    BinaryExit, Bus, Case, Certificate, Contract, Counterexample, ExactLimits, MemoryWord, Output, Proof, Region,
    RegionKind, Source, Verdict,
    axioms::{AxiomVerdict, SiteAxiom, SiteAxiomPlan},
    native::{ChoiceCursor, ChoiceKey, ReplayError, replay_binary, replay_with_callees, replay_with_undef_flags_recorded},
    proof::{Certified, DratStats, query, query_with_stats},
};
use crate::frontier::{Depths, Frontier, back_edge, rpo_ranks};
use crate::word::{self, bits_of, is_set};

/// Preserve the cause until the consumer selects its public error boundary.
#[derive(Debug)]
pub(crate) enum ExactError {
    Budget(String),
    Invalid(String),
}

impl ExactError {
    fn detail(&self) -> &str {
        match self { Self::Budget(why) | Self::Invalid(why) => why }
    }
}

impl From<String> for ExactError {
    fn from(why: String) -> Self { Self::Invalid(why) }
}

impl From<&str> for ExactError {
    fn from(why: &str) -> Self { Self::Invalid(why.into()) }
}

impl From<ReplayError> for ExactError {
    fn from(error: ReplayError) -> Self {
        let context = |why: String| format!("exact SAT input does not complete the contract: {why}");
        match error {
            ReplayError::OutOfFuel(_) => Self::Budget(context(error.into())),
            ReplayError::Failed(why) => Self::Invalid(context(why)),
        }
    }
}

impl From<ExactError> for String {
    fn from(error: ExactError) -> Self {
        match error { ExactError::Budget(why) | ExactError::Invalid(why) => why }
    }
}

/// Mirrors `arch_x86::UNDEFINED_FLAGS` (`arch-x86` is not a dependency of `ir-sat`).
const X86_UNDEFINED_FLAGS: u32 = 0;

/// True when `root` or any bound callee reachable from it can read undefined-flag choices.
fn subtree_reads_undef(plan: &crate::receipt::CallPlan, root: Address) -> bool {
    let mut visited = std::collections::BTreeSet::new();
    let mut stack = vec![root];
    while let Some(at) = stack.pop() {
        if !visited.insert(at) {
            continue;
        }
        let Some(program) = plan.bodies.programs().get(&at) else {
            continue;
        };
        for (idx, block) in program.original().function().blocks.iter().enumerate() {
            if block.insts.iter().any(|inst| matches!(inst.op, Op::ReadInput(X86_UNDEFINED_FLAGS, ast::Width::B16))) {
                return true;
            }
            if matches!(block.term, ast::Term::Call { .. })
                && let Some(site) = plan.site(at, BlockId(idx as u32))
            {
                stack.push(site.program.entry());
            }
        }
    }
    false
}
// Term construction work: bounds scans and constant-folded, wide bitvector operations.
const MAX_SYMBOLIC_WORK: usize = 32_000_000;
/// Most addresses per ROM read (its domain, or those touching its table) that the DRAT
/// mode instantiates eagerly.
const DRAT_ROM_LIMIT: u64 = 1 << 16;
type Registers = BTreeMap<RegId, Term>;
type Memory = Term;
mod eliminate;
pub mod emitter;
pub mod preservation;
mod live;
mod physical;
mod producer;
pub(crate) use producer::producer_bounds;

pub(super) mod inductive;
pub use inductive::{HoudiniOptions, HoudiniStats, Synthesis};

/// Synthesizes conjunctive loop invariants (Houdini) and proves the binary with them:
/// at the contract's annotated cut points next to the user's invariants, or at the
/// binary's loop headers when the contract has none. See
/// [`HoudiniOptions`] for the bounds; the verdict is the inductive checker's.
pub fn synthesize(
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    limits: ExactLimits,
    options: HoudiniOptions,
) -> Result<Synthesis, String> {
    if contract
        .regions
        .iter()
        .try_fold(0_usize, |sum, r| sum.checked_add(r.bytes.len()))
        .is_none_or(|bytes| bytes > limits.max_bytes)
    {
        return Err("exact mapped byte budget exhausted".into());
    }
    contract.validate(binary, spec)?;
    inductive::synthesize(binary, spec, contract, limits, options)
}

/// Check whether every contract input completes on both sides with equal observations.
/// `max_blocks` counts block entries along a path; `max_states` bounds exploration per side.
/// Unexplored exits are not successful exits, even when both sides hit the same limit.
/// With loop annotations in the contract, the binary is proved inductively instead (see
/// [`super::LoopAnnotation`]); the limits then bound each segment between cut points.
pub fn exact(binary: &Function, spec: &Function, contract: &Contract, limits: ExactLimits) -> Result<Verdict, String> {
    exact_traced(binary, spec, contract, limits, &mut Vec::new())
}

/// [`exact`], appending to `trace` the cost of every inductive obligation query it
/// runs, including the one that ends it inconclusive (none without loop annotations).
pub fn exact_traced(
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    limits: ExactLimits,
    trace: &mut Vec<super::ObligationTrace>,
) -> Result<Verdict, String> {
    exact_with_telemetry(binary, spec, contract, limits, trace, None)
}

/// [`exact_traced`], optionally accumulating nonsemantic call-elimination and
/// solver-cost counters in `telemetry` even when verification returns an error
/// or counterexample.
pub fn exact_with_telemetry(
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    limits: ExactLimits,
    trace: &mut Vec<super::ObligationTrace>,
    telemetry: Option<&mut super::EliminationTelemetry>,
) -> Result<Verdict, String> {
    exact_checked(binary, spec, contract, limits, trace, telemetry).map_err(Into::into)
}

pub(crate) fn exact_checked(
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    limits: ExactLimits,
    trace: &mut Vec<super::ObligationTrace>,
    telemetry: Option<&mut super::EliminationTelemetry>,
) -> Result<Verdict, ExactError> {
    if contract
        .regions
        .iter()
        .try_fold(0_usize, |sum, r| sum.checked_add(r.bytes.len()))
        .is_none_or(|bytes| bytes > limits.max_bytes)
    {
        return Err(ExactError::Budget("exact mapped byte budget exhausted".into()));
    }
    contract.validate(binary, spec)?;
    if !contract.loops.is_empty() {
        return inductive::prove_traced_with_telemetry(binary, spec, contract, limits, trace, telemetry);
    }
    // A shared, unconstrained immutable table is a stronger obligation than
    // equality for a particular ROM. Avoid bit-blasting every table byte when
    // both sides read identical indices. Only UNSAT proves the stronger claim;
    // a candidate model requires the concrete, image-bound miter below.
    let universal_tables = limits.drat && contract.regions.iter().any(large_table);
    let mut telemetry = telemetry;
    let mut planner = eliminate::Planner::default();
    loop {
        let result = miter(binary, spec, contract, limits, universal_tables, telemetry.as_deref_mut(), &mut planner);
        let Some(next) = planner.next() else { return result };
        planner = next;
    }
}

fn large_table(region: &Region) -> bool {
    region.kind == RegionKind::ReadOnly && region.bytes.len() >= 4096
}

pub(crate) fn solver_config(limits: ExactLimits) -> Config {
    Config {
        tick_limit: Some(limits.max_ticks),
        gate_limit: u64::try_from(limits.max_gates).unwrap_or(u64::MAX),
        exhaustive_limit: limits.exhaustive_limit,
        term_limit: limits.max_terms,
        ..Config::default()
    }
}

/// Count the DAG reachable from the actual query, not intermediate terms
/// discarded during normalization. Shared subterms count once per query.
fn reachable_terms(s: &Terms, context: &[Term], bad: Term) -> u64 {
    let mut seen = std::collections::HashSet::new();
    let mut work = context.to_vec();
    work.push(bad);
    while let Some(t) = work.pop() {
        if seen.insert(t) { work.extend_from_slice(s.args(t)); }
    }
    seen.len() as u64
}

fn miter(
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    limits: ExactLimits,
    universal_tables: bool,
    mut telemetry: Option<&mut super::EliminationTelemetry>,
    planner: &mut eliminate::Planner,
) -> Result<Verdict, ExactError> {
    let config = solver_config(limits);
    check_entry(contract, &config)?;
    let mut engine = Engine::new(Solver::with_config(config), contract, None, false);
    engine.planning = Some(std::mem::take(planner));
    let mut retry_concrete = false;
    let mut drat_stats = DratStats::default();
    let result = (|| -> Result<Verdict, ExactError> {
        let (entry, domain) = engine.entry_with_tables(universal_tables)?;
        engine.prepare_frame(binary, &entry)?;
        let binary_summary = engine.run(binary, &entry, Side::Binary, limits)?;
        let spec_summary = engine.run(spec, &entry, Side::Spec, limits)?;
        let s = &mut engine.s;
        // The complement of successful coverage includes all bad and incomplete paths.
        let both_succeeded = s.and2(binary_summary.success, spec_summary.success);
        let different = binary_summary.different(s, &spec_summary);
        let failed = s.not(both_succeeded);
        let violation = s.or2(failed, different);
        let violation = s.or2(violation, binary_summary.bad_plan);
        if telemetry.is_some() {
            engine.telemetry.reachable_terms = reachable_terms(s, &[domain], violation);
        }
        s.assert(domain);
        s.assert(violation);
        let proved = |certificate| {
            if contract.calls.as_ref().is_some_and(|p| p.partial()) {
                Verdict::ProvedPartial { certificate }
            } else {
                Verdict::ProvedEquivalent { certificate }
            }
        };
        let model = if limits.drat {
            let cnf = s.certified_cnf(DRAT_ROM_LIMIT).map_err(inconclusive)?;
            match query_with_stats(cnf.cnf(), limits.max_ticks, Some(&mut drat_stats))? {
                Certified::Unsat(proof) => return Ok(proved(Certificate::Drat(proof))),
                Certified::Sat(_) if universal_tables => {
                    retry_concrete = true;
                    return Err("retry concrete table miter".into());
                }
                Certified::Sat(bits) => s.certified_model(&cnf, &bits).map_err(inconclusive)?,
            }
        } else {
            match s.check_sat() {
                SolveResult::Unsat(UnsatCert::SmtUnsat) => {
                    return Ok(proved(Certificate::SmtUnsat));
                }
                SolveResult::Unsat(UnsatCert::Exhaustive { domain_size }) => {
                    return Ok(proved(Certificate::Exhaustive { domain_size }));
                }
                SolveResult::Unknown(reason) => return Err(inconclusive(reason)),
                SolveResult::Sat(model) => model,
            }
        };
        let terms: &Terms = s;
        let holds = |t: Term| model.eval_bool(terms, t) == Some(true);
        if !is_false(terms, binary_summary.bad_plan) && model.eval_bool(terms, binary_summary.bad_plan) != Some(false) {
            engine.planning.as_mut().expect("owning miter").reject();
            return Err("uncovered call projection".into());
        }
        // A witness for a resource cutoff is not necessarily a behavior difference.
        if holds(binary_summary.clipped) || holds(spec_summary.clipped) {
            return Err(ExactError::Budget("exact verification incomplete: block or path-state budget exhausted".into()));
        }
        let inputs = entry.decode(terms, &model, contract)?;
        let undef_flags = binary_summary.choices(terms, &model);
        let budget = u64::try_from(limits.max_blocks).unwrap_or(u64::MAX);
        let (binary_outputs, spec_outputs, recorded_choices) =
            replay_with_undef_flags_recorded(binary, spec, contract, &inputs, budget, &undef_flags)?;
        if !holds(both_succeeded) {
            return Err("exact SAT input reaches an unsupported symbolic path".into());
        }
        if binary_outputs == spec_outputs {
            return Err("exact SAT input did not reproduce a contract difference in concrete replay".into());
        }
        Ok(Verdict::Counterexample(Box::new(Counterexample {
            inputs,
            binary_outputs,
            spec_outputs,
            case: None,
            undef_flags: recorded_choices,
        })))
    })();
    *planner = engine.planning.take().expect("owning miter");
    if planner.retry || retry_concrete || result.is_err() {
        // Keep the work and attempted projections, but only completed
        // verdicts can earn elimination credit or site annotations.
        engine.telemetry.eliminated_callee_activations = 0;
        engine.telemetry.applications.clear();
        engine.telemetry.caller_ir_key = None;
        engine.telemetry.last_outcome = Some(crate::spec::ProofOutcome::NotProved);
    } else if matches!(result, Ok(Verdict::ProvedEquivalent { .. })) {
        engine.telemetry.applications = std::mem::take(&mut engine.applications);
        engine.telemetry.caller_ir_key = Some(*crate::receipt::ir_key(binary).bytes());
        engine.telemetry.last_outcome = Some(crate::spec::ProofOutcome::Equivalent);
    } else if matches!(result, Ok(Verdict::ProvedPartial { .. })) {
        engine.telemetry.applications = std::mem::take(&mut engine.applications);
        engine.telemetry.caller_ir_key = Some(*crate::receipt::ir_key(binary).bytes());
        engine.telemetry.last_outcome = Some(crate::spec::ProofOutcome::Partial);
    } else {
        engine.telemetry.applications.clear();
        engine.telemetry.caller_ir_key = None;
        engine.telemetry.last_outcome = Some(crate::spec::ProofOutcome::NotProved);
    }
    // Only final (non-retry) attempts count as a completed verification run.
    engine.telemetry.run_count = u64::from(!planner.retry && !retry_concrete);
    if planner.retry {
        for &(caller, block) in &planner.rejected {
            let slot = engine
                .telemetry
                .site_refusals
                .entry((caller, block))
                .or_default()
                .entry("uncovered_projection".to_owned())
                .or_insert(0);
            *slot = slot.saturating_add(1);
        }
        engine.telemetry.record_refusal("uncovered_projection");
    }
    if let Some(out) = telemetry.as_deref_mut() {
        out.merge(&engine.telemetry);
        let stats = engine.s.stats().clone();
        out.record_solver_stats(&engine.s, &stats);
        out.clauses = out.clauses.saturating_add(drat_stats.clauses);
        out.solver_ticks = out.solver_ticks.saturating_add(drat_stats.ticks);
    }
    if retry_concrete {
        return miter(binary, spec, contract, limits, false, telemetry, planner);
    }
    result
}

pub(super) fn miter_with_axioms(
    left: &Function,
    right: &Function,
    contract: &Contract,
    right_axioms: Option<std::sync::Arc<SiteAxiomPlan>>,
    compare_mode: bool,
    limits: ExactLimits,
) -> Result<AxiomVerdict, String> {
    use std::collections::BTreeSet;
    if contract
        .regions
        .iter()
        .try_fold(0_usize, |sum, r| sum.checked_add(r.bytes.len()))
        .is_none_or(|bytes| bytes > limits.max_bytes)
    {
        return Err("exact mapped byte budget exhausted".into());
    }
    contract.validate(left, right)?;
    let mut premises = contract.proof_premises();
    let mut declarations = BTreeMap::new();
    let mut channel_widths = BTreeMap::new();
    for plan in [contract.site_axioms.as_deref(), right_axioms.as_deref()]
        .into_iter()
        .flatten()
    {
        super::axioms::validate_site_axiom_plan_into(
            plan,
            &mut declarations,
            &mut channel_widths,
            &mut premises,
        )?;
    }
    let has_entropy = declarations.values().any(|a| matches!(a, Axiom::Entropy(_)));
    let config = solver_config(limits);
    check_entry(contract, &config)?;
    let mut engine = Engine::new(Solver::with_config(config), contract, None, false);
    engine.compare_mode = compare_mode;
    for (index, (&id, ax)) in declarations.iter().enumerate() {
        if let Axiom::Pure(p) = ax {
            let [codomain] = *p.results else {
                return Err("pure call-site axiom expects a single scalar result".into());
            };
            let dom: Vec<_> = p
                .arguments
                .iter()
                .map(|w| sat_smt::Sort::BitVec(u32::from(w.bits())))
                .collect();
            if dom.is_empty() {
                let c = engine
                    .s
                    .declare_bv(&format!("site_const_{index}"), u32::from(codomain.bits()));
                engine.pure_consts.insert(id, c);
            } else {
                let fun = engine.s.declare_fun(
                    &format!("site_uf_{index}"),
                    &dom,
                    sat_smt::Sort::BitVec(u32::from(codomain.bits())),
                );
                engine.pure_funs.insert(id, fun);
            }
        }
    }
    let (entry, domain) = engine.entry_with_tables(false)?;
    engine.prepare_frame(left, &entry)?;
    engine.active_axioms = contract.site_axioms.as_deref();
    engine.run_id = 0;
    let left_summary = engine.run(left, &entry, Side::Binary, limits)?;
    engine.active_axioms = right_axioms.as_deref();
    engine.run_id = 1;
    let right_summary = engine.run(right, &entry, Side::Spec, limits)?;
    let s = &mut engine.s;
    let both_succeeded = s.and2(left_summary.success, right_summary.success);
    let different = left_summary.different(s, &right_summary);
    let failed = s.not(both_succeeded);
    let violation = s.or2(failed, different);
    s.assert(domain);
    for guard in engine.dispatch_guards {
        s.assert(guard);
    }
    s.assert(violation);
    let model = match s.check_sat() {
        SolveResult::Unsat(UnsatCert::SmtUnsat) => {
            return Ok(AxiomVerdict::ProvedConditional {
                certificate: Certificate::SmtUnsat,
                premises,
            });
        }
        SolveResult::Unsat(UnsatCert::Exhaustive { domain_size }) => {
            return Ok(AxiomVerdict::ProvedConditional {
                certificate: Certificate::Exhaustive { domain_size },
                premises,
            });
        }
        SolveResult::Unknown(reason) => return Err(inconclusive(reason).into()),
        SolveResult::Sat(model) => model,
    };
    let terms: &Terms = s;
    let holds = |t: Term| model.eval_bool(terms, t) == Some(true);
    if holds(left_summary.clipped) || holds(right_summary.clipped) {
        return Err("exact verification incomplete: block or path-state budget exhausted".into());
    }
    let dispatched_target = left_summary
        .dispatched
        .iter()
        .chain(&right_summary.dispatched)
        .find(|(path, _)| holds(*path))
        .map(|(_, addr)| *addr);
    let mut assignments = BTreeMap::new();
    for (&reg, &term) in &entry.registers {
        if let Some(val) = model.eval_bv(terms, term) {
            assignments.insert(format!("r{}", reg.0), bits_of(&val)?);
        }
    }
    for ((stream, ord), &term) in &engine.entropy_draws {
        if let Some(val) = model.eval_bv(terms, term) {
            assignments.insert(format!("{stream:?}#{ord}"), bits_of(&val)?);
        }
    }
    if has_entropy {
        return Ok(AxiomVerdict::AbstractCountermodel {
            reasons: BTreeSet::from([AbstractReason::Entropy]),
            assignments,
            dispatched_target,
        });
    }
    if !holds(both_succeeded) {
        return Err("exact SAT input reaches an unsupported symbolic path under axioms".into());
    }
    let inputs = entry.decode(terms, &model, contract)?;
    let left_undef = left_summary.choices(terms, &model);
    let right_undef = right_summary.choices(terms, &model);
    let budget = u64::try_from(limits.max_blocks).unwrap_or(u64::MAX);
    // Concrete replay against the real original bodies (and authenticated callee
    // bodies): only emit ReplayedCounterexample when the concrete witness
    // genuinely reproduces the mismatch.
    if let Ok((binary_outputs, spec_outputs, recorded_choices)) = replay_with_callees(
        left,
        right,
        contract,
        &inputs,
        budget,
        &left_undef,
        &right_undef,
        right_axioms.as_deref(),
        compare_mode,
    ) && binary_outputs != spec_outputs
    {
        return Ok(AxiomVerdict::ReplayedCounterexample(Box::new(Counterexample {
            inputs,
            binary_outputs,
            spec_outputs,
            case: None,
            undef_flags: recorded_choices,
        })));
    }
    Ok(AxiomVerdict::AbstractCountermodel {
        reasons: BTreeSet::from([AbstractReason::OpaqueExternal]),
        assignments,
        dispatched_target,
    })
}

/// A binary-only query's answer (see [`reachable_call`], [`reachable_access`]).
#[derive(Debug)]
pub enum Reach<W> {
    /// No contract input reaches it. With `limits.drat`, `proof` is the query's DRAT
    /// refutation of exactly its eagerly instantiated CNF (as for an exact miter).
    Unreachable { proof: Option<Proof> },
    /// An input reaches it: the witness.
    Reached(W),
}

/// Whether a contract input drives `binary` to a `call` terminator, which the exact
/// engine does not model (such as the fallback call of a callee summary whose
/// precondition may fail): `Reach::Unreachable` proves that no input does (with its
/// DRAT refutation under `limits.drat`); `Reach::Reached((block, case))` is a witness,
/// replayed concretely to that call; a budget is an error.
pub fn reachable_call(
    binary: &Function,
    contract: &Contract,
    limits: ExactLimits,
) -> Result<Reach<(BlockId, Case)>, String> {
    let (engine, entry, summary, answer) = query_binary(binary, contract, limits, None)?;
    let model = match answer {
        Answer::Unsat(proof) => return Ok(Reach::Unreachable { proof }),
        Answer::Sat(model) => model,
    };
    let terms: &Terms = &engine.s;
    let Some(&(owner, Site::Term(block), _)) = summary
        .calls
        .iter()
        .find(|&&(_, _, path)| model.eval_bool(terms, path) == Some(true))
    else {
        return Err(OPEN_PATH.into());
    };
    let case = entry.decode(terms, &model, contract)?;
    let budget = u64::try_from(limits.max_blocks).unwrap_or(u64::MAX);
    replay_binary(binary, contract, &case, budget, owner, block)?;
    Ok(Reach::Reached((block, case)))
}

/// Whether a contract input makes a memory access of `binary` (one of `sites`, block
/// and instruction index, or any with `None`) touch a byte of `ranges` (half-open
/// physical address ranges): `Reach::Unreachable` proves that none does (with its DRAT
/// refutation under `limits.drat`); a budget, a call or an unsupported operation on the
/// way is an error.
pub fn reachable_access(
    binary: &Function,
    contract: &Contract,
    limits: ExactLimits,
    sites: Option<&[(BlockId, usize)]>,
    ranges: &[Range<u64>],
) -> Result<Reach<()>, String> {
    let sites = sites.map(|sites| sites.iter().map(|&(block, index)| (block.0 as usize, index)).collect());
    let ranges = ranges.iter().filter(|r| r.start < r.end).cloned().collect();
    let watch = Some(Watch { sites, ranges });
    let (engine, _, summary, answer) = query_binary(binary, contract, limits, watch)?;
    let model = match answer {
        Answer::Unsat(proof) => return Ok(Reach::Unreachable { proof }),
        Answer::Sat(model) => model,
    };
    if summary
        .touched
        .iter()
        .any(|&(_, _, path)| model.eval_bool(&engine.s, path) == Some(true))
    {
        Ok(Reach::Reached(()))
    } else {
        Err(OPEN_PATH.into())
    }
}

/// A binary-only query's model satisfied only a path it could not follow to the end.
const OPEN_PATH: &str = "exact verification incomplete: a block or path-state budget, a call, an uninitialized register, or an input, device, trap or barrier operation cut a path";

enum Answer {
    /// No model, with the DRAT refutation in DRAT mode.
    Unsat(Option<Proof>),
    Sat(Model),
}

/// Runs `binary` alone over the contract domain and asks whether an input satisfies
/// a watched access, or takes a path a budget, a call or an
/// unsupported operation cut (which may reach one beyond the cut): a model if so. With
/// `limits.drat`, a fresh proof-logging solve of the eager CNF decides it.
fn query_binary<'a>(
    binary: &Function,
    contract: &'a Contract,
    limits: ExactLimits,
    watch: Option<Watch>,
) -> Result<(Engine<'a>, Entry, Summary, Answer), String> {
    contract.validate_binary(binary)?;
    if contract
        .regions
        .iter()
        .try_fold(0_usize, |sum, r| sum.checked_add(r.bytes.len()))
        .is_none_or(|bytes| bytes > limits.max_bytes)
    {
        return Err("exact mapped byte budget exhausted".into());
    }
    let config = solver_config(limits);
    check_entry(contract, &config)?;
    let mut engine = Engine::new(Solver::with_config(config), contract, watch, true);
    let (entry, domain) = engine.entry()?;
    let summary = engine.run(binary, &entry, Side::Binary, limits)?;
    let s = &mut engine.s;
    // An unresolved call in any descendant is open even for a root-only watch.
    let paths: Vec<_> = summary.calls.iter().chain(&summary.touched).map(|&(_, _, path)| path).collect();
    let reached = s.or(&paths);
    let open = s.or(&[reached, summary.clipped, summary.unsupported]);
    s.assert(domain);
    s.assert(open);
    let answer = if limits.drat {
        let cnf = s.certified_cnf(DRAT_ROM_LIMIT).map_err(inconclusive)?;
        match query(cnf.cnf(), limits.max_ticks)? {
            Certified::Unsat(proof) => Answer::Unsat(Some(proof)),
            Certified::Sat(bits) => Answer::Sat(s.certified_model(&cnf, &bits).map_err(inconclusive)?),
        }
    } else {
        match s.check_sat() {
            SolveResult::Unsat(_) => Answer::Unsat(None),
            SolveResult::Unknown(reason) => return Err(inconclusive(reason).into()),
            SolveResult::Sat(model) => Answer::Sat(model),
        }
    };
    Ok((engine, entry, summary, answer))
}
fn inconclusive(reason: Reason) -> ExactError {
    let detail = format!("exact verification inconclusive: {reason}");
    match reason {
        Reason::TickLimit | Reason::RefinementLimit | Reason::GateLimit | Reason::TermLimit => ExactError::Budget(detail),
        Reason::Internal(_) | Reason::Incomplete(_) => ExactError::Invalid(detail),
    }
}

struct Entry {
    registers: Registers,
    memory: Memory,
    origin: Option<Term>,
    /// The exact entry return token; never recovered from the mutated state.
    token: Option<Term>,
}

impl Entry {
    fn decode(&self, s: &Terms, model: &Model, contract: &Contract) -> Result<Case, String> {
        let registers = self
            .registers
            .iter()
            .map(|(&id, &word)| {
                let value = model.eval_bv(s, word).ok_or("register without a model value")?;
                Ok((id, bits_of(&value)?))
            })
            .collect::<Result<_, String>>()?;
        // Unread free bytes take the array model's default, as in the model's own evaluation.
        let origin = self.origin.map(|p| model.eval_bv(s, p).map(|v| v.low_u64()).ok_or("missing RAM origin"))
            .transpose()?.unwrap_or(0);
        let frozen_bytes = if contract.regions.len() > 1 {
            contract
                .frozen(&registers)
                .ok()
                .and_then(|f| f.physical_layout().ok())
                .map(|(_, map)| map)
        } else {
            None
        };
        let memory = contract
            .regions
            .iter()
            .map(|region| {
                let start = contract.resolve(&registers, region.span)?;
                let base = model.array(self.memory);
                region
                    .bytes
                    .iter()
                    .enumerate()
                    .map(|(offset, byte)| {
                        let fallback = start
                            .checked_add(offset as u64)
                            .and_then(|addr| frozen_bytes.as_ref()?.get(&addr))
                            .map_or(0, |(merged, _)| merged.value);
                        let fresh = base.map_or(fallback, |m| {
                            let index = BvVal::from_u64((start + offset as u64).wrapping_sub(origin), 64);
                            m.entries
                                .get(&index)
                                .or(m.default.as_ref())
                                .map_or(fallback, |v| v.low_u64() as u8)
                        });
                        Ok::<_, String>(byte.value | (fresh & byte.free))
                    })
                    .collect::<Result<Vec<_>, _>>()
            })
            .collect::<Result<Vec<_>, _>>()?;
        let case = Case { registers, memory };
        contract.validate_case(&case)?;
        if !super::entry_requires_hold(contract, &case)? {
            return Err("symbolic entry is not concretely realizable".into());
        }
        Ok(case)
    }
}

#[derive(Clone)]
struct State {
    path: Term,
    values: HashMap<ValueId, Term>,
    registers: Registers,
    memory: Memory,
    stores: Vec<Event>,
    /// A physical byte omitted by an earlier call, not yet overwritten.
    pending: Term,
    cursor: ChoiceCursor,
    undef_flags: Choices,
    /// Per-stream draw ordinal along this execution path (`Axiom::Entropy`).
    entropy_ordinals: BTreeMap<Stream, usize>,
    /// Dispatched targets chosen by `SiteAxiom::ConditionalDispatch` along this path.
    dispatched: Vec<Address>,
}

impl State {
    fn operand(&self, s: &mut Terms, op: &Operand) -> Term {
        match op {
            Operand::Imm(bits) => word::constant(s, bits),
            Operand::Value(id) => self.values[id],
        }
    }

    /// Whether `other` can join this state: the same registers are defined and the
    /// stores so far have the same accesses (store counts match by the frontier key).
    fn joinable(&self, other: &State) -> bool {
        self.registers.keys().eq(other.registers.keys())
            && self.stores.iter().zip(&other.stores).all(|(a, b)| a.access == b.access)
            && self.cursor == other.cursor
            && self.undef_flags.iter().map(|(k, _)| k).eq(other.undef_flags.iter().map(|(k, _)| k))
            && self.entropy_ordinals == other.entropy_ordinals
            && self.dispatched == other.dispatched
    }

    fn size(&self) -> usize {
        self.values.len() + self.registers.len() + 1 + self.stores.len() + self.undef_flags.len()
    }

    /// Folds in `other`, which reached the same point along a disjoint path: each
    /// differing term becomes `ite(other.path, theirs, ours)`. Values defined on only one
    /// side are dropped; verified SSA makes every value used later dominate the join.
    fn join(&mut self, s: &mut Terms, other: State) {
        let path = other.path;
        self.values.retain(|id, _| other.values.contains_key(id));
        let mut ids: Vec<ValueId> = self.values.keys().copied().collect();
        ids.sort_unstable();
        for id in ids {
            if let Some(ours) = self.values.get_mut(&id) {
                merge(s, path, ours, other.values[&id]);
            }
        }
        for (id, ours) in &mut self.registers {
            merge(s, path, ours, other.registers[id]);
        }
        if self.memory != other.memory {
            self.memory = s.ite(path, other.memory, self.memory);
        }
        for (ours, theirs) in self.stores.iter_mut().zip(other.stores) {
            merge(s, path, &mut ours.address, theirs.address);
            merge(s, path, &mut ours.value, theirs.value);
        }
        for ((_, ours), (_, theirs)) in self.undef_flags.iter_mut().zip(other.undef_flags) {
            merge(s, path, ours, theirs);
        }
        self.pending = s.ite(path, other.pending, self.pending);
        self.path = s.or2(self.path, path);
    }
}

fn is_false(s: &Terms, t: Term) -> bool {
    s.bool_value(t) == Some(false)
}

/// The values some instruction or terminator of `f` reads.
fn used_values(f: &Function) -> std::collections::HashSet<ValueId> {
    let mut used = std::collections::HashSet::new();
    let mut note = |operand: &Operand| {
        if let Operand::Value(id) = operand {
            used.insert(*id);
        }
    };
    for block in &f.blocks {
        block.insts.iter().flat_map(|inst| &inst.args).for_each(&mut note);
        block.term.visit_operands(&mut note);
    }
    used
}

struct Cursor {
    state: State,
    block: usize,
    /// Block entries along each path the state stands for.
    depths: Depths,
    next_inst: usize,
    epoch: usize,
}

/// `(epoch, rank, next_inst, stores)`: see [`crate::frontier`].
type Key = (usize, usize, usize, usize);

struct Paths {
    frontier: Frontier<Key, Cursor>,
    rank: Vec<usize>,
    clipped: Term,
    max_blocks: usize,
    /// Cut point blocks (inductive mode): a path entering one stops there.
    cuts: Vec<bool>,
    /// States that entered a cut point, by block, merged where joinable.
    arrivals: Vec<(usize, State)>,
    /// Edges closing a cycle that avoids every cut point (inductive mode): a path taking
    /// one stops, and its condition joins `looped`.
    uncut: std::collections::BTreeSet<(usize, usize)>,
    looped: Term,
}

impl Paths {
    /// Queues `cursor`, merged into a waiting state at the same point if possible; the
    /// part of its path over the block budget is clipped first. Returns the merge work.
    fn push(&mut self, s: &mut Terms, mut cursor: Cursor) -> usize {
        if is_false(s, cursor.state.path)
            || !cursor
                .depths
                .clip(s, self.max_blocks, &mut cursor.state.path, &mut self.clipped)
        {
            return 0;
        }
        let key = (
            cursor.epoch,
            self.rank[cursor.block],
            cursor.next_inst,
            cursor.state.stores.len(),
        );
        let mut work = 0;
        self.frontier.insert(key, cursor, |queued, cursor| {
            if !queued.state.joinable(&cursor.state) {
                return Some(cursor);
            }
            work += queued.state.size();
            queued
                .depths
                .join(s, queued.state.path, cursor.state.path, cursor.depths);
            queued.state.join(s, cursor.state);
            None
        });
        work
    }

    /// The next state to expand; past the state budget, waiting states are clipped.
    fn pop(&mut self, s: &mut Terms, remaining: &mut usize) -> Option<Cursor> {
        while let Some(cursor) = self.frontier.pop() {
            if *remaining == 0 {
                self.clipped = s.or2(self.clipped, cursor.state.path);
                continue;
            }
            *remaining -= 1;
            return Some(cursor);
        }
        None
    }

    /// Follows `edge` out of block `from` (in `epoch`), one more block entry on each
    /// path; an edge into a cut point records an arrival instead. Returns the merge work.
    fn edge(
        &mut self,
        s: &mut Terms,
        f: &Function,
        (from, epoch): (usize, usize),
        mut depths: Depths,
        mut state: State,
        edge: &Edge,
    ) -> usize {
        if is_false(s, state.path) {
            return 0;
        }
        let block = edge.block.0 as usize;
        if self.uncut.contains(&(from, block)) {
            self.looped = s.or2(self.looped, state.path);
            return 0;
        }
        // Evaluate all incoming values before replacing any parameter (including loop phis).
        let args: Vec<_> = edge.args.iter().map(|arg| state.operand(s, arg)).collect();
        state
            .values
            .extend(f.blocks[block].params.iter().map(|p| p.id).zip(args));
        if self.cuts.get(block) == Some(&true) {
            let work = state.size();
            match self
                .arrivals
                .iter_mut()
                .find(|(at, queued)| *at == block && queued.joinable(&state))
            {
                Some((_, queued)) => queued.join(s, state),
                None => self.arrivals.push((block, state)),
            }
            return work;
        }
        let epoch = epoch + usize::from(back_edge(&self.rank, from, block));
        depths.step();
        self.push(
            s,
            Cursor {
                state,
                depths,
                block,
                next_inst: 0,
                epoch,
            },
        )
    }
}

#[derive(Clone)]
struct Event {
    access: Access,
    address: Term,
    value: Term,
}

struct Transfer {
    /// Physical byte base before RAM reindexing, meaningful on `valid` only.
    physical: Term,
    pending_hit: Term,
    valid: Term,
    observed: Term,
    read: Option<Term>,
    /// When the transfer lies in the watched region (see [`Watch`]).
    touched: Term,
}

/// Memory accesses (block and instruction index; `None`: all) watched for touching
/// half-open physical address ranges, for [`reachable_access`].
struct Watch {
    sites: Option<std::collections::BTreeSet<(usize, usize)>>,
    ranges: Vec<Range<u64>>,
}

fn byte_shift(endian: Endian, len: usize, i: usize) -> u32 {
    8 * match endian {
        Endian::Little => i,
        Endian::Big => len - i - 1,
    } as u32
}

/// `len` bytes of `array` from 64-bit `address`, assembled in `endian` order.
fn read_bytes(s: &mut Terms, array: Term, address: Term, len: usize, endian: Endian) -> Term {
    let mut value: Option<Term> = None;
    for i in (0..len).rev() {
        // Most significant byte first.
        let k = match endian {
            Endian::Little => i,
            Endian::Big => len - 1 - i,
        } as u64;
        let offset = s.bv_u64(k, 64);
        let at = s.bvadd(address, offset);
        let byte = s.select(array, at);
        value = Some(match value {
            None => byte,
            Some(high) => s.concat(high, byte),
        });
    }
    value.unwrap_or_else(|| s.bv_zero(8))
}

/// Domain existence is independent of the bad formula (and of any stronger
/// universal-ROM retry). A model must decode to one coherent concrete entry.
pub(crate) fn check_entry(contract: &Contract, config: &Config) -> Result<(), ExactError> {
    if contract.requires.is_none() && !contract.dynamic_layout() && !contract.has_overlaps()
        && contract.binary_exit != BinaryExit::MachineReturn && contract.address_rule() != super::AddressRule::MipsSignExtended32 {
        // Independent, validated ranges and masked bytes have a constructive
        // representative: all lower endpoints and all free bits clear.
        return Ok(());
    }
    let mut check = Engine::new(Solver::with_config(config.clone()), contract, None, false);
    let (entry, domain) = check.entry()?;
    if !check.incompatible.is_empty() {
        let overlap = check.s.or(&check.incompatible);
        match check.s.check_sat_assuming(&[domain, overlap]) {
            SolveResult::Sat(_) => return Err("incompatible overlapping physical policies".into()),
            SolveResult::Unknown(reason) => return Err(inconclusive(reason)),
            SolveResult::Unsat(_) => {}
        }
    }
    check.s.assert(domain);
    match check.s.check_sat() {
        SolveResult::Unsat(_) => Err(diagnose_unsat_entry(contract, config).into()),
        SolveResult::Unknown(reason) => Err(inconclusive(reason)),
        SolveResult::Sat(model) => entry.decode(&check.s, &model, contract).map(drop).map_err(Into::into),
    }
}

fn diagnose_unsat_entry(contract: &Contract, config: &Config) -> String {
    let mut hints = Vec::new();
    let requires_conflict = if contract.requires.is_some() {
        let mut relaxed = contract.clone();
        relaxed.requires = None;
        let mut check = Engine::new(Solver::with_config(config.clone()), &relaxed, None, false);
        match check.entry() {
            Ok((_, domain)) => {
                if !check.incompatible.is_empty() {
                    let overlap = check.s.or(&check.incompatible);
                    match check.s.check_sat_assuming(&[domain, overlap]) {
                        SolveResult::Sat(_) => return "incompatible overlapping physical policies".into(),
                        SolveResult::Unknown(_) => return "unsatisfiable entry precondition or physical layout (overlap check inconclusive)".into(),
                        SolveResult::Unsat(_) => {}
                    }
                }
                check.s.assert(domain);
                match check.s.check_sat() {
                    SolveResult::Sat(_) => true,
                    SolveResult::Unsat(_) => false,
                    SolveResult::Unknown(_) => return "unsatisfiable entry precondition or physical layout (relaxed check inconclusive)".into(),
                }
            }
            Err(_) => return "unsatisfiable entry precondition or physical layout".into(),
        }
    } else {
        false
    };
    if requires_conflict {
        return "unsatisfiable entry precondition: contract 'requires' conflicts with the declared entry registers or regions".into();
    }
    if contract.binary_exit == BinaryExit::MachineReturn {
        hints.push("machine_return ABI entry stack/return-slot alignment (e.g. Win64/SysV rsp % 16 == 8 or mapped return slot)");
    }
    if !contract.dynamic_layout() && contract.has_overlaps() {
        hints.push("overlapping physical memory regions");
    }
    if contract.dynamic_layout() {
        hints.push("dynamic entry-register/entry-sp region bounds or non-wrapping address range");
    }
    if contract.address_rule() == super::AddressRule::MipsSignExtended32 {
        hints.push("MIPS sign-extended 32-bit address rule");
    }
    if hints.is_empty() {
        "unsatisfiable entry precondition or physical layout".into()
    } else {
        format!("unsatisfiable physical layout: check {}", hints.join(", "))
    }
}

fn equals_u64(s: &mut Terms, word: Term, value: u64) -> Term {
    let width = s.width(word);
    if width < 64 && value >> width != 0 {
        return s.ff();
    }
    let value = s.bv_u64(value, width);
    s.eq(word, value)
}

struct Engine<'a> {
    s: Solver,
    contract: &'a Contract,
    work: usize,
    windows: Vec<physical::Window>,
    frozen: BTreeMap<super::ByteSpan, Term>,
    entry_ram: Option<Term>,
    coordinates: physical::Coordinates,
    incompatible: Vec<Term>,
    protected: Vec<Term>,
    frame: Option<producer::Frame>,
    pending_byte: Option<Term>,
    planning: Option<eliminate::Planner>,
    watch: Option<Watch>,
    observer: Option<preservation::Observer<'a>>,
    /// A binary-only query: record the paths an unmodeled operation cuts, which it treats
    /// as open. A proof never succeeds on them and reads nothing more about them.
    open: bool,
    undef_counter: usize,
    compare_mode: bool,
    run_id: usize,
    active_axioms: Option<&'a SiteAxiomPlan>,
    pure_funs: BTreeMap<PremiseId, sat_smt::FunId>,
    pure_consts: BTreeMap<PremiseId, Term>,
    entropy_draws: BTreeMap<(Stream, usize), Term>,
    dispatch_guards: Vec<Term>,
    aux_counter: usize,
    telemetry: super::EliminationTelemetry,
    applications: Vec<crate::receipt::ApplicationRecord>,
}

type DispatchReturn = (Option<(RegId, Term, i64)>, Address);

impl<'a> Engine<'a> {
    fn new(s: Solver, contract: &'a Contract, watch: Option<Watch>, open: bool) -> Self {
        Self {
            s,
            contract,
            work: MAX_SYMBOLIC_WORK,
            windows: Vec::new(),
            frozen: BTreeMap::new(),
            entry_ram: None,
            coordinates: physical::Coordinates::default(),
            incompatible: Vec::new(),
            protected: Vec::new(),
            frame: None,
            pending_byte: None,
            planning: None,
            watch,
            observer: None,
            open,
            undef_counter: 0,
            compare_mode: false,
            run_id: 0,
            active_axioms: None,
            pure_funs: BTreeMap::new(),
            pure_consts: BTreeMap::new(),
            entropy_draws: BTreeMap::new(),
            dispatch_guards: Vec::new(),
            aux_counter: 0,
            telemetry: super::EliminationTelemetry::default(),
            applications: Vec::new(),
        }
    }

    fn fresh_bv(&mut self, prefix: &str, width: u32) -> Term {
        let id = self.aux_counter;
        self.aux_counter += 1;
        self.s.declare_bv(&format!("{prefix}_{id}"), width)
    }
    fn spend(&mut self, amount: usize) -> Result<(), ExactError> {
        self.work = self.work.checked_sub(amount)
            .ok_or_else(|| ExactError::Budget("exact symbolic work budget exhausted".into()))?;
        Ok(())
    }

    /// Ends `path` at an unmodeled operation (see [`Engine::open`]).
    fn cut(&mut self, result: &mut Summary, path: Term) {
        if self.open {
            result.unsupported = self.s.or2(result.unsupported, path);
        }
    }

    fn entry(&mut self) -> Result<(Entry, Term), ExactError> {
        self.entry_with_tables(false)
    }

    fn entry_with_tables(&mut self, universal: bool) -> Result<(Entry, Term), ExactError> {
        let mut registers = Registers::new();
        let mut domain = self.s.tt();
        for (&reg, init) in &self.contract.registers {
            self.spend(usize::from(init.width().bits()))?;
            use super::WordInit::{Fixed, Full, Range};
            let value = match init {
                Full(width) => self.s.declare_bv(&format!("r{}", reg.0), u32::from(width.bits())),
                Fixed(bits) => word::constant(&mut self.s, bits),
                Range { lo, hi } => {
                    let width = u32::from(lo.width().bits());
                    let x = self.s.declare_bv(&format!("r{}", reg.0), width);
                    let (lo, hi) = (word::constant(&mut self.s, lo), word::constant(&mut self.s, hi));
                    let lower = self.s.bvule(lo, x);
                    let upper = self.s.bvule(x, hi);
                    domain = self.s.and(&[domain, lower, upper]);
                    x
                }
            };
            registers.insert(reg, value);
        }
        let memory = self.init_memory(&registers, &mut domain, universal)?;
        let token = self.capture_return(&registers, memory, &mut domain)?;
        if let Some(requires) = &self.contract.requires {
            use crate::receipt::{Moment, Requirement, ValueSource};
            let one = self.s.bv_u64(1, 1);
            for req in &requires.conjuncts {
                if let Requirement::Predicate(pred) = req {
                    let mut args = Vec::with_capacity(pred.arguments().len());
                    for arg in pred.arguments() {
                        let term = match arg {
                            ValueSource::Register { when: Moment::Entry, reg } => {
                                *registers.get(reg).ok_or_else(|| format!("missing entry register r{} for precondition", reg.0))?
                            }
                            ValueSource::Bytes { when: Moment::Entry, range, endian } => {
                                self.raw_word(&registers, memory, MemoryWord { span: *range, endian: *endian })?
                            }
                            ValueSource::Constant(bits) => word::constant(&mut self.s, bits),
                            ValueSource::Register { when: Moment::Exit, .. }
                            | ValueSource::Bytes { when: Moment::Exit, .. } => {
                                return Err("exit value in entry precondition".into());
                            }
                            ValueSource::Parameter(_) => {
                                return Err("unbound parameter in entry precondition".into());
                            }
                        };
                        args.push(term);
                    }
                    let bit = inductive::apply(&mut self.s, pred.body().function(), &args)?[0];
                    let ok = self.s.eq(bit, one);
                    domain = self.s.and2(domain, ok);
                } else {
                    return Err("only pure entry predicates are supported in Contract.requires".into());
                }
            }
        }
        Ok((
            Entry {
                registers,
                memory,
                origin: self.coordinates.origin,
                token,
            },
            domain,
        ))
    }

    fn run(&mut self, function: &Function, entry: &Entry, side: Side, limits: ExactLimits) -> Result<Summary, ExactError> {
        let state = self.start(function, entry, side)?;
        Ok(self
            .explore(function, 0, state, entry, side, limits, &[], &Default::default())?
            .0)
    }

    /// The state at `function`'s entry: its parameters bound to the contract sources.
    fn start(&mut self, function: &Function, entry: &Entry, side: Side) -> Result<State, String> {
        let c = self.contract;
        let args = match side {
            Side::Binary => &c.binary_args,
            Side::Spec => &c.spec_args,
        };
        let values = function
            .params
            .iter()
            .zip(args)
            .map(|(param, source)| {
                let value = match source {
                    Source::Constant(bits) => word::constant(&mut self.s, bits),
                    Source::Register(id) => entry.registers[id],
                    Source::Memory(word) => self.raw_word(&entry.registers, entry.memory, *word)?,
                };
                Ok::<_, String>((param.id, value))
            })
            .collect::<Result<_, _>>()?;
        Ok(State {
            path: self.s.tt(),
            values,
            registers: entry.registers.clone(),
            memory: entry.memory,
            stores: Vec::new(),
            pending: self.s.ff(),
            cursor: ChoiceCursor::default(),
            undef_flags: Vec::new(),
            entropy_ordinals: BTreeMap::new(),
            dispatched: Vec::new(),
        })
    }

    /// Explores `function` from the start of `block` in `state`: the exits' summary and
    /// the states entering the `cuts` blocks (never re-entering `block` itself unless it
    /// is a cut, as an arrival).
    #[allow(clippy::too_many_arguments)]
    fn explore(
        &mut self,
        function: &Function,
        block: usize,
        state: State,
        entry: &Entry,
        side: Side,
        limits: ExactLimits,
        cuts: &[bool],
        uncut: &std::collections::BTreeSet<(usize, usize)>,
    ) -> Result<(Summary, Vec<(usize, State)>), ExactError> {
        let depths = Depths::new(&mut self.s, 1);
        let mut remaining = limits.max_states;
        self.explore_invocation(function, block, state, entry, side, limits, cuts, uncut, None, depths, &mut remaining)
    }

    #[allow(clippy::too_many_arguments)]
    fn explore_invocation(
        &mut self,
        function: &Function,
        block: usize,
        state: State,
        entry: &Entry,
        side: Side,
        limits: ExactLimits,
        cuts: &[bool],
        uncut: &std::collections::BTreeSet<(usize, usize)>,
        invocation: Option<Invocation<'_>>,
        depths: Depths,
        remaining: &mut usize,
    ) -> Result<(Summary, Vec<(usize, State)>), ExactError> {
        self.explore_invocation_inner(function, block, state, entry, side, limits, cuts, uncut, invocation, None, None, depths, remaining)
    }

    #[allow(clippy::too_many_arguments)]
    fn explore_invocation_inner(
        &mut self,
        function: &Function,
        block: usize,
        state: State,
        entry: &Entry,
        side: Side,
        limits: ExactLimits,
        cuts: &[bool],
        uncut: &std::collections::BTreeSet<(usize, usize)>,
        invocation: Option<Invocation<'_>>,
        dispatch_return: Option<DispatchReturn>,
        owner_override: Option<Address>,
        depths: Depths,
        remaining: &mut usize,
    ) -> Result<(Summary, Vec<(usize, State)>), ExactError> {
        let c = self.contract;
        let (bus, mut exit) = match side {
            Side::Binary => (c.binary_bus, c.binary_exit),
            Side::Spec if self.compare_mode => (c.binary_bus, c.binary_exit),
            Side::Spec => (c.spec_bus, BinaryExit::Return),
        };
        if let Some((_, expected_resume)) = dispatch_return {
            exit = BinaryExit::Indirect(expected_resume);
        }
        if let Some(inv) = &invocation {
            exit = if inv.binding.program.machine_body().is_some() {
                BinaryExit::Indirect(inv.binding.invocation.boundary().continuation.resume)
            } else {
                BinaryExit::Return
            };
        }
        let mut paths = Paths {
            frontier: Frontier::new(),
            rank: rpo_ranks(function),
            clipped: self.s.ff(),
            max_blocks: limits.max_blocks,
            cuts: cuts.to_vec(),
            arrivals: Vec::new(),
            uncut: uncut.clone(),
            looped: self.s.ff(),
        };
        let owner = owner_override.or_else(|| invocation.as_ref().map(|inv| inv.binding.program.entry()));
        let live = c.calls.as_deref().filter(|_| matches!(side, Side::Binary) && !limits.force_original
            && self.planning.is_some() && function.blocks.iter().any(|b| matches!(b.term, ast::Term::Call { .. })))
            .map(|p| live::continuation(c, p, owner.unwrap_or_else(|| p.root()), invocation.as_ref().map(|i| i.live)));
        paths.push(
            &mut self.s,
            Cursor {
                state,
                block,
                depths,
                next_inst: 0,
                epoch: 0,
            },
        );
        let mut result = Summary::new(&mut self.s);
        let used = used_values(function);
        'path: while let Some(Cursor {
            mut state,
            block,
            depths,
            next_inst,
            epoch,
        }) = paths.pop(&mut self.s, remaining)
        {
            let from = (block, epoch);
            let body = &function.blocks[block];
            for (index, inst) in body.insts.iter().enumerate().skip(next_inst) {
                self.spend(1)?;
                match &inst.op {
                    Op::ReadReg(id, _) => {
                        // A register outside the contract: never a success, and open to a
                        // binary-only query (the path may reach anything beyond the read).
                        let Some(&value) = state.registers.get(id) else {
                            self.cut(&mut result, state.path);
                            continue 'path;
                        };
                        state.values.insert(inst.results[0].id, value);
                    }
                    Op::WriteReg(id, _) => {
                        let value = state.operand(&mut self.s, &inst.args[0]);
                        state.registers.insert(*id, value);
                    }
                    Op::ReadMem(access) => {
                        let address = state.operand(&mut self.s, &inst.args[0]);
                        let watched = self.watched(owner, (block, index));
                        let producer = matches!(side, Side::Binary);
                        let transfer = self.transfer(&mut state.memory, bus, *access, address, None, watched, producer)?;
                        state.path = self.s.and2(state.path, transfer.valid);
                        result.observe_pending(&mut self.s, &state, Some(transfer.pending_hit));
                        self.touch(&mut result, owner, (block, index), state.path, &transfer);
                        let value = transfer
                            .read
                            .unwrap_or_else(|| self.s.bv_zero(u32::from(access.width.bits())));
                        state.values.insert(inst.results[0].id, value);
                    }
                    Op::WriteMem(access) => {
                        let address = state.operand(&mut self.s, &inst.args[0]);
                        let value = state.operand(&mut self.s, &inst.args[1]);
                        let watched = self.watched(owner, (block, index));
                        let transfer = self.transfer(&mut state.memory, bus, *access, address, Some(value), watched, matches!(side, Side::Binary))?;
                        state.path = self.s.and2(state.path, transfer.valid);
                        if self.observer.is_some() && !is_false(&self.s, state.path) {
                            self.observe_store(&state, transfer.physical, *access)?;
                        }
                        self.touch(&mut result, owner, (block, index), state.path, &transfer);
                        if !is_false(&self.s, state.pending) {
                            result.observe_pending(&mut self.s, &state, Some(transfer.observed));
                            let untouched = self.s.not(transfer.pending_hit);
                            state.pending = self.s.and2(state.pending, untouched);
                        }
                        let taken = self.s.and2(state.path, transfer.observed);
                        if !is_false(&self.s, taken) {
                            let hidden = self.s.not(transfer.observed);
                            let skipped = self.s.and2(state.path, hidden);
                            if !is_false(&self.s, skipped) {
                                // Events advance ordinals only on paths where this store is observable.
                                let mut other = self.fork(&state)?;
                                other.path = skipped;
                                let cursor = Cursor {
                                    state: other,
                                    block,
                                    depths: depths.clone(),
                                    next_inst: index + 1,
                                    epoch,
                                };
                                let work = paths.push(&mut self.s, cursor);
                                self.spend(work)?;
                            }
                            state.path = taken;
                            let address = if c.address_rule() == super::AddressRule::MipsSignExtended32 && self.s.width(address) == 32 {
                                self.s.sext(address, 32)
                            } else { address };
                            state.stores.push(Event {
                                access: *access,
                                address,
                                value,
                            });
                        }
                    }
                    Op::Fp(fp) => {
                        // A trap is an unsuccessful exit, as `TrapExit` is.
                        let trap = if inst.results.iter().all(|r| !used.contains(&r.id)) && !word::fp_data_traps(*fp) {
                            // Nothing reads the results: only whether it completes
                            // matters, which the rounding mode decides.
                            let Some(mode) = inst.args.last() else {
                                self.cut(&mut result, state.path);
                                continue 'path;
                            };
                            let mode = state.operand(&mut self.s, mode);
                            self.spend(3)?;
                            word::fp_rounding_trap(&mut self.s, mode)
                        } else {
                            let args: Vec<Term> = inst.args.iter().map(|a| state.operand(&mut self.s, a)).collect();
                            self.spend(word::fp_work(*fp))?;
                            let Ok(lowered) = word::lower_fp(&mut self.s, *fp, &args) else {
                                self.cut(&mut result, state.path);
                                continue 'path;
                            };
                            state
                                .values
                                .extend(inst.results.iter().map(|r| r.id).zip(lowered.results));
                            self.s.or2(lowered.rounding_trap, lowered.subnormal_trap)
                        };
                        let completes = self.s.not(trap);
                        state.path = self.s.and2(state.path, completes);
                    }
                    Op::ReadInput(X86_UNDEFINED_FLAGS, ast::Width::B16)
                        if self.contract.symbolic_undefined_flags
                            && (matches!(side, Side::Binary) || self.compare_mode)
                            && self.contract.binary_bus == Bus::Flat =>
                    {
                        // Architecturally undefined x86 arithmetic flags (`AF`, etc.):
                        // model as an unconstrained symbolic bv16 so dead flags verify
                        // cleanly while any live use is soundly refuted by SMT.
                        let id = self.undef_counter;
                        self.undef_counter += 1;
                        let value = self.s.declare_bv(&format!("undef_flags_{id}"), 16);
                        let key = state.cursor.key(c, matches!(side, Side::Binary), Site::Inst(BlockId(block as u32), index));
                        state.undef_flags.push((key, value));
                        state.values.insert(inst.results[0].id, value);
                    }
                    Op::ReadInput(..)
                    | Op::Havoc(_) | Op::Observe(_)
                    | Op::Trap(_)
                    | Op::Barrier(_)
                    | Op::DeviceRead(..)
                    | Op::DeviceWrite(..) => {
                        // Unmodeled: never a success here; a binary-only query treats the
                        // path as open (it may continue past the operation).
                        self.cut(&mut result, state.path);
                        continue 'path;
                    }
                    pure @ (Op::Const(_)
                    | Op::Unary(_)
                    | Op::Binary(_)
                    | Op::Adc
                    | Op::Sbb
                    | Op::Select
                    | Op::Extract { .. }
                    | Op::Concat
                    | Op::ZExt(_)
                    | Op::SExt(_)
                    | Op::Trunc(_)
                    | Op::LaneMap { .. }
                    | Op::ByteSelect) => {
                        let args: Vec<Term> = inst.args.iter().map(|a| state.operand(&mut self.s, a)).collect();
                        let bits = args.iter().map(|&a| self.s.width(a) as usize).sum::<usize>()
                            + inst.results.iter().map(|r| usize::from(r.width.bits())).sum::<usize>();
                        let factor = operation_factor(&self.s, pure, &args);
                        self.spend(bits.saturating_mul(factor))?;
                        // Like floating point, an operation without a lowering ends the path
                        // unsuccessfully (an arm no input reaches, on a merged state); a
                        // binary-only query treats it as open.
                        if let Op::Binary(op @ (Binary::Add | Binary::Sub)) = pure
                            && let Some(value) = self.coordinates.affine(&mut self.s, *op, args[0], args[1]) {
                            state.values.insert(inst.results[0].id, value);
                            continue;
                        }
                        let Ok(values) = word::lower(&mut self.s, pure, &args) else {
                            self.cut(&mut result, state.path);
                            continue 'path;
                        };
                        state.values.extend(inst.results.iter().map(|r| r.id).zip(values));
                    }
                }
                if is_false(&self.s, state.path) {
                    continue 'path;
                }
            }
            if !matches!(body.term, ast::Term::Jump(_) | ast::Term::BranchIf { .. }) {
                // In particular, do this before any later call boundary probe,
                // entry predicate, token check or proof-only input read.
                result.observe_pending(&mut self.s, &state, None);
            }
            match (&body.term, exit) {
                (ast::Term::Jump(edge), _) => {
                    let work = paths.edge(&mut self.s, function, from, depths, state, edge);
                    self.spend(work)?;
                }
                (ast::Term::BranchIf { cond, yes, no }, _) => {
                    let cond = state.operand(&mut self.s, cond);
                    let cond = is_set(&mut self.s, cond);
                    let taken = self.s.and2(state.path, cond);
                    let not_cond = self.s.not(cond);
                    let skipped = self.s.and2(state.path, not_cond);
                    if is_false(&self.s, taken) {
                        state.path = skipped;
                        let work = paths.edge(&mut self.s, function, from, depths, state, no);
                        self.spend(work)?;
                    } else {
                        if !is_false(&self.s, skipped) {
                            let mut other = self.fork(&state)?;
                            other.path = skipped;
                            let work = paths.edge(&mut self.s, function, from, depths.clone(), other, no);
                            self.spend(work)?;
                        }
                        state.path = taken;
                        let work = paths.edge(&mut self.s, function, from, depths, state, yes);
                        self.spend(work)?;
                    }
                }
                (ast::Term::Return(returns), BinaryExit::Return) => {
                    if invocation.is_some() {
                        result.resumed.push((state, depths));
                    } else {
                        self.finish(&mut result, state, returns, entry, side)?;
                    }
                }
                (ast::Term::IndirectJump { context, target }, BinaryExit::MachineReturn) => {
                    let valid = self.machine_return(entry, &state, BlockId(block as u32), context, target)?;
                    self.require_boundary(&mut result, &mut state, valid);
                    self.finish(&mut result, state, &[], entry, side)?;
                }
                (ast::Term::IndirectJump { context, target }, BinaryExit::Indirect(expected)) => {
                    let context = state.operand(&mut self.s, context);
                    let target = state.operand(&mut self.s, target);
                    if let Some(inv) = &invocation {
                        let context_ok = equals_u64(&mut self.s, context, u64::from(expected.context.0));
                        let target_ok = equals_u64(&mut self.s, target, expected.pc);
                        let matches = self.s.and2(context_ok, target_ok);
                        self.require_boundary(&mut result, &mut state, matches);
                        if let Some((sp, entry_sp)) = inv.sp {
                            let after = state.registers.get(&sp).ok_or("missing return SP")?;
                            let after = *after;
                            let Some(raw) = crate::receipt::return_operand(&inv.binding.program, BlockId(block as u32)) else {
                                self.cut(&mut result, state.path);
                                continue;
                            };
                            let raw = state.operand(&mut self.s, raw);
                            use arch_common::call::ReturnStorage;
                            let boundary = inv.binding.invocation.boundary().return_boundary.ok_or("missing machine boundary")?;
                            let pc = boundary.target().pc(expected.context, expected.pc).map_err(|e| e.to_string())?;
                            let token = boundary.encode_resume(pc).map_err(|e| e.to_string())?.raw();
                            let valid = match boundary.storage() {
                                ReturnStorage::Link { .. } => self.s.eq(after,entry_sp),
                                ReturnStorage::Stack { adjust:8, .. } => {
                                    let eight = self.s.bv_u64(8,64);
                                    let next = self.s.bvadd(entry_sp,eight);
                                    let restored = self.s.eq(after,next);
                                    let slot = self.stack_token(&mut state.memory,entry_sp,expected.pc)?;
                                    self.s.and2(restored,slot)
                                }
                                ReturnStorage::Stack { .. } =>
                                    return Err("unsupported return boundary".into()),
                            };
                            let intact = equals_u64(&mut self.s, raw, token);
                            let matches = self.s.and2(valid, intact);
                            self.require_boundary(&mut result, &mut state, matches);
                        }
                        result.resumed.push((state, depths));
                    } else if let Some((sp_info, expected_resume)) = dispatch_return {
                        // Require real return context, destination PC, SP restoration, and intact slot token.
                        let ctx_ok = equals_u64(&mut self.s, context, u64::from(expected_resume.context.0));
                        let pc_ok = equals_u64(&mut self.s, target, expected_resume.pc);
                        let mut matches = self.s.and2(ctx_ok, pc_ok);
                        if let Some((sp, entry_sp, adjust)) = sp_info {
                            if adjust != 0
                                && let Some(&after) = state.registers.get(&sp)
                            {
                                let w = self.s.width(after);
                                let delta = self.s.bv_u64(adjust as u64, w);
                                let expected_sp = self.s.bvadd(entry_sp, delta);
                                let sp_ok = self.s.eq(after, expected_sp);
                                matches = self.s.and2(matches, sp_ok);
                            }
                            if adjust == 8 && c.binary_bus == Bus::Flat {
                                let token_ok = self.stack_token(&mut state.memory, entry_sp, expected_resume.pc)?;
                                matches = self.s.and2(matches, token_ok);
                            }
                        }
                        self.require_boundary(&mut result, &mut state, matches);
                        result.resumed.push((state, depths));
                    } else {
                        let context_ok = equals_u64(&mut self.s, context, u64::from(expected.context.0));
                        let target_ok = equals_u64(&mut self.s, target, expected.pc);
                        let matches = self.s.and2(context_ok, target_ok);
                        self.require_boundary(&mut result, &mut state, matches);
                        self.finish(&mut result, state, &[], entry, side)?;
                    }
                }
                (ast::Term::IndirectJump { .. }, BinaryExit::Return) if invocation.is_some() => {
                    self.cut(&mut result, state.path);
                }
                (ast::Term::Return(_), BinaryExit::Indirect(_) | BinaryExit::MachineReturn)
                | (ast::Term::IndirectJump { .. }, BinaryExit::Return)
                | (ast::Term::TrapExit(_), _) => {}
                (ast::Term::Call { context, target, continuation }, _) => {
                    if let Some(axiom_plan) = self.active_axioms
                        && let Some(site_axiom) = axiom_plan.get(owner, BlockId(block as u32))
                    {
                        match site_axiom {
                            SiteAxiom::Pure {
                                premise,
                                arg_regs,
                                result_regs,
                                preserved,
                                stack_pointer,
                                stack_adjust,
                                ..
                            } => {
                                let Axiom::Pure(symbol) = &axiom_plan.premises[premise] else {
                                    unreachable!("validated pure premise")
                                };
                                let args: Vec<Term> = arg_regs
                                    .iter()
                                    .zip(symbol.arguments.iter())
                                    .map(|(r, w)| {
                                        let raw = *state
                                            .registers
                                            .get(r)
                                            .ok_or("missing argument register for pure axiom")?;
                                        let rw = self.s.width(raw);
                                        let tw = u32::from(w.bits());
                                        Ok(if rw == tw {
                                            raw
                                        } else if rw > tw {
                                            self.s.extract(raw, tw - 1, 0)
                                        } else {
                                            self.s.zext(raw, tw - rw)
                                        })
                                    })
                                    .collect::<Result<_, String>>()?;
                                let result_term = if let Some(&fun) = self.pure_funs.get(premise) {
                                    self.s.apply(fun, &args)
                                } else if let Some(&c) = self.pure_consts.get(premise) {
                                    c
                                } else {
                                    return Err("missing predeclared pure axiom symbol".into());
                                };
                                let regs: Vec<_> = state.registers.keys().copied().collect();
                                for r in regs {
                                    if preserved.contains(&r)
                                        || result_regs.contains(&r)
                                        || *stack_pointer == Some(r)
                                    {
                                        continue;
                                    }
                                    let w = self.s.width(state.registers[&r]);
                                    let clobber = self.fresh_bv("clobber", w);
                                    state.registers.insert(r, clobber);
                                }
                                if let Some(&res_reg) = result_regs.first() {
                                    let dst_w = self
                                        .contract
                                        .registers
                                        .get(&res_reg)
                                        .map(|i| u32::from(i.width().bits()))
                                        .or_else(|| state.registers.get(&res_reg).map(|&t| self.s.width(t)))
                                        .unwrap_or_else(|| self.s.width(result_term));
                                    let src_w = self.s.width(result_term);
                                    let out = if src_w == dst_w {
                                        result_term
                                    } else if src_w < dst_w {
                                        let hi = self.fresh_bv("pure_hi", dst_w - src_w);
                                        self.s.concat(hi, result_term)
                                    } else {
                                        self.s.extract(result_term, dst_w - 1, 0)
                                    };
                                    state.registers.insert(res_reg, out);
                                }
                                if let Some(sp) = *stack_pointer
                                    && *stack_adjust != 0
                                    && let Some(&cur) = state.registers.get(&sp)
                                {
                                    let w = self.s.width(cur);
                                    let delta = self.s.bv_u64(*stack_adjust as u64, w);
                                    let next = self.s.bvadd(cur, delta);
                                    state.registers.insert(sp, next);
                                }
                                let work = paths.edge(&mut self.s, function, from, depths, state, continuation);
                                self.spend(work)?;
                                continue;
                            }
                            SiteAxiom::Entropy {
                                premise,
                                result_reg,
                                preserved,
                                stack_pointer,
                                stack_adjust,
                                ..
                            } => {
                                let Axiom::Entropy(source) = &axiom_plan.premises[premise] else {
                                    unreachable!("validated entropy premise")
                                };
                                let stream = Stream::new(self.run_id, source.id, source.coupling);
                                let ord = state.entropy_ordinals.entry(stream).or_default();
                                let draw_idx = *ord;
                                *ord += 1;
                                let value = if let Some(&existing) = self.entropy_draws.get(&(stream, draw_idx)) {
                                    existing
                                } else {
                                    let fresh = self.fresh_bv("entropy", u32::from(source.width.bits()));
                                    self.entropy_draws.insert((stream, draw_idx), fresh);
                                    fresh
                                };
                                let regs: Vec<_> = state.registers.keys().copied().collect();
                                for r in regs {
                                    if preserved.contains(&r)
                                        || r == *result_reg
                                        || *stack_pointer == Some(r)
                                    {
                                        continue;
                                    }
                                    let w = self.s.width(state.registers[&r]);
                                    let clobber = self.fresh_bv("clobber", w);
                                    state.registers.insert(r, clobber);
                                }
                                let dst_w = self
                                    .contract
                                    .registers
                                    .get(result_reg)
                                    .map(|i| u32::from(i.width().bits()))
                                    .or_else(|| state.registers.get(result_reg).map(|&t| self.s.width(t)))
                                    .unwrap_or_else(|| self.s.width(value));
                                let src_w = self.s.width(value);
                                let out = if src_w == dst_w {
                                    value
                                } else if src_w < dst_w {
                                    let hi = self.fresh_bv("entropy_hi", dst_w - src_w);
                                    self.s.concat(hi, value)
                                } else {
                                    self.s.extract(value, dst_w - 1, 0)
                                };
                                state.registers.insert(*result_reg, out);
                                if let Some(sp) = *stack_pointer
                                    && *stack_adjust != 0
                                    && let Some(&cur) = state.registers.get(&sp)
                                {
                                    let w = self.s.width(cur);
                                    let delta = self.s.bv_u64(*stack_adjust as u64, w);
                                    let next = self.s.bvadd(cur, delta);
                                    state.registers.insert(sp, next);
                                }
                                let work = paths.edge(&mut self.s, function, from, depths, state, continuation);
                                self.spend(work)?;
                                continue;
                            }
                            SiteAxiom::ConditionalDispatch {
                                resume,
                                targets,
                                stack_pointer,
                                stack_adjust,
                                ..
                            } => {
                                let ctx_term = state.operand(&mut self.s, context);
                                let target_term = state.operand(&mut self.s, target);
                                let saved = std::mem::take(&mut state.values);
                                let sp_info = stack_pointer.and_then(|sp| {
                                    state.registers.get(&sp).copied().map(|before| (sp, before, *stack_adjust))
                                });
                                let mut in_set = self.s.ff();
                                for (target_addr, target_body) in targets.iter() {
                                    let ctx_ok = equals_u64(&mut self.s, ctx_term, u64::from(target_addr.context.0));
                                    let pc_ok = equals_u64(&mut self.s, target_term, target_addr.pc);
                                    let matches = self.s.and2(ctx_ok, pc_ok);
                                    in_set = self.s.or2(in_set, matches);
                                    let path = self.s.and2(state.path, matches);
                                    if is_false(&self.s, path) {
                                        continue;
                                    }
                                    let mut child = self.fork(&state)?;
                                    child.path = path;
                                    child.dispatched.push(*target_addr);
                                    let cursor = child.cursor.child(BlockId(block as u32));
                                    let caller = std::mem::replace(&mut child.cursor, cursor);
                                    let mut child_depths = depths.clone();
                                    child_depths.step();
                                    let (nested, _) = self.explore_invocation_inner(
                                        target_body,
                                        0,
                                        child,
                                        entry,
                                        side,
                                        limits,
                                        &[],
                                        &Default::default(),
                                        None,
                                        Some((sp_info, *resume)),
                                        Some(*target_addr),
                                        child_depths,
                                        remaining,
                                    )?;
                                    paths.clipped = self.s.or2(paths.clipped, nested.clipped);
                                    result.unsupported = self.s.or2(result.unsupported, nested.unsupported);
                                    result.calls.extend(nested.calls);
                                    result.touched.extend(nested.touched);
                                    for (mut returned, depth) in nested.resumed {
                                        returned.cursor.clone_from(&caller);
                                        returned.values.clone_from(&saved);
                                        let work = paths.edge(&mut self.s, function, from, depth, returned, continuation);
                                        self.spend(work)?;
                                    }
                                }
                                let not_reached = self.s.not(state.path);
                                let guard = self.s.or2(not_reached, in_set);
                                self.dispatch_guards.push(guard);
                                continue;
                            }
                        }
                    }
                    let Some(plan) = c.calls.as_deref().filter(|_| matches!(side, Side::Binary)) else {
                        self.telemetry.record_refusal("no_plan");
                        result.calls.push((owner, Site::Term(BlockId(block as u32)), state.path));
                        continue;
                    };
                    let at = invocation
                        .as_ref()
                        .map_or_else(|| plan.root(), |inv| inv.binding.program.entry());
                    let Some(binding) = plan.site(at, BlockId(block as u32)) else {
                        self.telemetry.record_site_refusal(at, BlockId(block as u32), "unbound_site");
                        result.calls.push((owner, Site::Term(BlockId(block as u32)), state.path));
                        continue;
                    };
                    let boundary = binding.invocation.boundary();
                    let sp = if let Some(machine) = binding.program.machine_body() {
                        use arch_common::call::ReturnStorage;
                        let before = *state.registers.get(&machine.sp).ok_or("missing call SP")?;
                        let resume = boundary.continuation.resume;
                        let convention = boundary.return_boundary.ok_or("missing machine boundary")?;
                        let valid = match convention.storage() {
                            ReturnStorage::Link { reg } => {
                                let pc = convention.target().pc(resume.context, resume.pc).map_err(|e| e.to_string())?;
                                let token = convention.encode_resume(pc).map_err(|e| e.to_string())?.raw();
                                let value = *state.registers.get(&reg).ok_or("missing link register")?;
                                let valid = equals_u64(&mut self.s, value, token);
                                if binding.program.machine() == crate::receipt::MachineKind::MipsO32N64 {
                                    let sp_ok = physical::represented(&mut self.s, before, super::AddressRule::MipsSignExtended32);
                                    let aligned = self.s.aligned(value, 4);
                                    self.s.and(&[valid, sp_ok, aligned])
                                } else { valid }
                            }
                            ReturnStorage::Stack { adjust:8, .. } if c.binary_bus == Bus::Flat => {
                                let home = u32::from(machine.home);
                                let room = crate::receipt::stack_range_valid(&mut self.s,before,home);
                                let mapped = self.stack_mapped(before,8 + home)?;
                                let slot = self.stack_token(&mut state.memory,before,resume.pc)?;
                                let raw = self.s.bv_u64(resume.pc, 64);
                                let canonical = physical::represented(&mut self.s, raw, super::AddressRule::X86Canonical48);
                                self.s.and(&[room,mapped,slot,canonical])
                            }
                            ReturnStorage::Stack { .. } =>
                                return Err("unsupported call boundary".into()),
                        };
                        let width = self.s.width(before);
                        let modulus = self.s.bv_u64(u64::from(machine.stack.modulus), width);
                        let residue = self.s.bvurem(before, modulus);
                        let aligned = equals_u64(&mut self.s, residue, u64::from(machine.stack.residue));
                        let matches = self.s.and2(valid, aligned);
                        self.require_boundary(&mut result, &mut state, matches);
                        Some((machine.sp, before))
                    } else {
                        None
                    };
                    if is_false(&self.s, state.path) { continue; }
                    let id = (at, BlockId(block as u32));
                    let reads_choices = c.symbolic_undefined_flags
                        && subtree_reads_undef(plan, binding.program.entry());
                    let child_cursor = reads_choices.then(|| state.cursor.child(id.1));
                    let empty = Default::default();
                    let demand = live.as_ref().map_or(&empty, |l| &l[continuation.block.0 as usize]);
                    let mut guarded = false;
                    if self.open {
                        self.telemetry.record_site_refusal(at, id.1, "open_watch");
                    } else if limits.force_original {
                        self.telemetry.record_site_refusal(at, id.1, "force_original");
                    } else if let Some(planning) = &self.planning {
                        if planning.rejected.contains(&id) {
                            self.telemetry.record_site_refusal(at, id.1, "rejected");
                            guarded = true;
                        } else {
                            let snapshot = crate::receipt::Snapshot { regs: &state.registers, ram: state.memory, path: state.path };
                            match plan.authorize(at, id.1, snapshot, demand, c) {
                                Err(reason) => self.telemetry.record_site_refusal(at, id.1, reason),
                                Ok(e) => {
                                    if let Some(projection) = self.project_call(e, id, &mut result)? {
                                        projection.commit(&mut self.s, &mut state);
                                        self.telemetry.projected_callee_activations += 1;
                                        self.telemetry.eliminated_callee_activations += 1;
                                        let work = paths.edge(&mut self.s, function, from, depths, state, continuation);
                                        self.spend(work)?;
                                        continue;
                                    }
                                    self.telemetry.record_site_refusal(at, id.1, "false_guard");
                                    guarded = true;
                                }
                            }
                        }
                    } else {
                        self.telemetry.record_site_refusal(at, id.1, "no_planner");
                    }
                    // Execute the unmodified callee from the identical post-setup state.
                    let saved = std::mem::take(&mut state.values);
                    let caller = child_cursor.map(|cursor| std::mem::replace(&mut state.cursor, cursor));
                    let inv = Invocation { binding, sp, live: demand };
                    let protect = matches!(boundary.return_boundary.map(|b| b.storage()),
                        Some(arch_common::call::ReturnStorage::Stack { .. }));
                    if protect { self.protected.push(sp.ok_or("missing call stack")?.1); }
                    let mut child_depths = depths;
                    child_depths.step();
                    let initial_budget = *remaining;
                    let (nested, _) = self.explore_invocation(
                        binding.program.original().function(), 0, state, entry, side, limits, &[],
                        &Default::default(), Some(inv), child_depths, remaining,
                    )?;
                    if protect { self.protected.pop(); }
                    if *remaining < initial_budget {
                        self.telemetry.record_site_original_activation(at, id.1);
                        self.telemetry.guarded_original_activations += u64::from(guarded);
                    }
                    paths.clipped = self.s.or2(paths.clipped, nested.clipped);
                    result.bad_plan = self.s.or2(result.bad_plan, nested.bad_plan);
                    result.unsupported = self.s.or2(result.unsupported, nested.unsupported);
                    result.calls.extend(nested.calls);
                    result.touched.extend(nested.touched);
                    for (mut returned, depth) in nested.resumed {
                        if let Some(cursor) = &caller { returned.cursor.clone_from(cursor); }
                        returned.values.clone_from(&saved);
                        let work = paths.edge(&mut self.s, function, from, depth, returned, continuation);
                        self.spend(work)?;
                    }
                }
            }
        }
        result.clipped = paths.clipped;
        result.looped = paths.looped;
        for (_, arrival) in &paths.arrivals {
            result.observe_pending(&mut self.s, arrival, None);
        }
        Ok((result, paths.arrivals))
    }

    // Boundary probes are not machine accesses: never emit stores or watch hits.
    fn stack_token(&mut self, memory: &mut Memory, sp: Term, token: u64) -> Result<Term, ExactError> {
        let slot = Access { width: ast::Width::B64, endian: Endian::Little, align: 1 };
        let probe = self.transfer(memory,Bus::Flat,slot,sp,None,false,false)?;
        let Some(value) = probe.read else { return Ok(self.s.ff()) };
        let valid = equals_u64(&mut self.s,value,token);
        Ok(self.s.and2(probe.valid,valid))
    }

    fn stack_mapped(&mut self, sp: Term, size: u32) -> Result<Term, ExactError> {
        self.spend(self.contract.regions.len() * size as usize)?;
        let sp = self.coordinates.index(&mut self.s, sp);
        let s = &mut self.s;
        let mut mapped = s.tt();
        for offset in 0..size {
            let delta = s.bv_u64(u64::from(offset),64);
            let at = s.bvadd(sp,delta);
            let mut covered = s.ff();
            for (region, window) in self.contract.regions.iter().zip(&self.windows) {
                if !matches!(region.kind, RegionKind::Ram | RegionKind::ObservedRam) { continue; }
                let base = window.index;
                let len = s.bv_u64(region.bytes.len() as u64,64);
                let index = s.bvsub(at,base);
                let in_range = s.bvult(index,len);
                covered = s.or2(covered,in_range);
            }
            mapped = s.and2(mapped,covered);
        }
        Ok(mapped)
    }

    fn require_boundary(&mut self, result: &mut Summary, state: &mut State, valid: Term) {
        if self.open {
            let invalid = self.s.not(valid);
            let lost = self.s.and2(state.path, invalid);
            self.cut(result, lost);
        }
        state.path = self.s.and2(state.path, valid);
    }

    /// Explicit sites are root-relative; an unrestricted watch covers the closure.
    fn watched(&self, owner: Option<Address>, site: (usize, usize)) -> bool {
        self.watch
            .as_ref()
            .is_some_and(|watch| watch.sites.as_ref().is_none_or(|sites| owner.is_none() && sites.contains(&site)))
    }

    /// Records the paths on which the access at `site`, if watched, touches a watched range.
    fn touch(&mut self, result: &mut Summary, owner: Option<Address>, site: (usize, usize), path: Term, transfer: &Transfer) {
        if self.watched(owner, site) {
            let touched = self.s.and2(path, transfer.touched);
            if !is_false(&self.s, touched) {
                result.touched.push((owner, Site::Inst(BlockId(site.0 as u32), site.1), touched));
            }
        }
    }

    fn fork(&mut self, state: &State) -> Result<State, ExactError> {
        self.spend(state.values.len() + state.registers.len() + 1 + state.stores.len())?;
        Ok(state.clone())
    }

    fn finish(
        &mut self,
        summary: &mut Summary,
        mut state: State,
        returns: &[Operand],
        entry: &Entry,
        side: Side,
    ) -> Result<(), ExactError> {
        if matches!(side, Side::Binary) {
            let frame = self.frame_holds(entry, state.memory);
            state.path = self.s.and2(state.path, frame);
        }
        if is_false(&self.s, state.path) {
            return Ok(());
        }
        if let Some(observer) = &mut self.observer {
            observer.exit(&mut self.s, entry.memory, &state);
        }
        let mut values = Vec::new();
        for (left, right) in &self.contract.outputs {
            let value = match match side {
                Side::Binary => left,
                Side::Spec => right,
            } {
                Output::Return(index) => match returns.get(*index) {
                    Some(operand) => state.operand(&mut self.s, operand),
                    None => return Ok(()),
                },
                Output::Register(id) => match state.registers.get(id) {
                    Some(&value) => value,
                    None => return Ok(()),
                },
                Output::Memory(word) => self.raw_word(&entry.registers, state.memory, *word)?,
            };
            values.push(value);
        }
        if let Some(predicate) = &self.contract.postcondition {
            use crate::receipt::{Moment, ValueSource};
            let value = match side {
                Side::Spec => self.s.bv_u64(1, 1),
                Side::Binary => {
                    let args = predicate
                        .arguments()
                        .iter()
                        .map(|arg| match arg {
                            ValueSource::Register {
                                when: Moment::Entry,
                                reg,
                            } => entry.registers.get(reg).copied(),
                            ValueSource::Register {
                                when: Moment::Exit,
                                reg,
                            } => state.registers.get(reg).copied(),
                            ValueSource::Constant(bits) => Some(word::constant(&mut self.s, bits)),
                            ValueSource::Parameter(_) | ValueSource::Bytes { .. } => None,
                        })
                        .collect::<Option<Vec<_>>>()
                        .ok_or("missing snapshot argument")?;
                    inductive::apply(&mut self.s, predicate.body().function(), &args)?[0]
                }
            };
            values.push(value);
        }
        let registers = match side {
            Side::Binary => &state.registers,
            Side::Spec if self.compare_mode => &state.registers,
            Side::Spec => &entry.registers,
        };
        for id in &self.contract.preserved {
            let Some(&value) = registers.get(id) else { return Ok(()) };
            values.push(value);
        }
        let bits = values.iter().map(|&v| self.s.width(v) as usize).sum::<usize>()
            + state
                .stores
                .iter()
                .map(|e| (self.s.width(e.address) + self.s.width(e.value)) as usize + 33)
                .sum::<usize>();
        self.spend(bits)?;
        if !state.undef_flags.is_empty() {
            summary.undef_paths.push((state.path, state.undef_flags));
        }
        for addr in state.dispatched {
            summary.dispatched.push((state.path, addr));
        }
        summary.finish(&mut self.s, state.path, values, state.stores);
        Ok(())
    }
}

#[derive(Clone, Copy)]
enum Side {
    Binary,
    Spec,
}

fn operation_factor(s: &Terms, op: &Op, args: &[Term]) -> usize {
    match op {
        Op::Binary(Binary::Mul | Binary::UDiv | Binary::SDiv | Binary::URem | Binary::SRem) => {
            s.width(args[0]) as usize
        }
        Op::LaneMap {
            lane,
            op: Binary::Mul | Binary::UDiv | Binary::SDiv | Binary::URem | Binary::SRem,
        } => usize::from(lane.bits()),
        Op::ByteSelect => 256.min(s.width(args[0]) as usize / 8),
        Op::Const(_)
        | Op::Unary(_)
        | Op::Binary(_)
        | Op::Adc
        | Op::Sbb
        | Op::Select
        | Op::Extract { .. }
        | Op::Concat
        | Op::ZExt(_)
        | Op::SExt(_)
        | Op::Trunc(_)
        | Op::LaneMap { .. }
        | Op::Fp(_)
        | Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Havoc(_) | Op::Observe(_)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => 1,
    }
}

struct Slot {
    present: Term,
    address: Term,
    access: Term,
    value: Term,
}

struct Invocation<'a> {
    binding: &'a crate::receipt::SiteBinding,
    sp: Option<(RegId, Term)>,
    live: &'a std::collections::BTreeSet<RegId>,
}

type Choices = Vec<(ChoiceKey, Term)>;

fn decode_choices(s: &Terms, model: &Model, choices: &Choices) -> Vec<(ChoiceKey, u16)> {
    choices.iter().map(|(k, t)| (k.clone(), model.eval_bv(s, *t).map_or(0, |v| v.low_u64() as u16))).collect()
}

struct Summary {
    bad_plan: Term,
    resumed: Vec<(State, Depths)>,
    success: Term,
    clipped: Term,
    /// Paths that took an uncut cycle edge (inductive mode).
    looped: Term,
    /// None denotes the root; child coordinates name the original program.
    calls: Vec<(Option<Address>, Site, Term)>,
    touched: Vec<(Option<Address>, Site, Term)>,
    /// Paths cut at an input, device, trap or barrier operation.
    unsupported: Term,
    values: Vec<Term>,
    stores: Vec<Slot>,
    undef_paths: Vec<(Term, Choices)>,
    dispatched: Vec<(Term, Address)>,
}

impl Summary {
    fn choices(&self, s: &Terms, model: &Model) -> Vec<(ChoiceKey, u16)> {
        self.undef_paths.iter().find(|(path, _)| model.eval_bool(s, *path) == Some(true))
            .map(|(_, v)| decode_choices(s, model, v)).unwrap_or_default()
    }

    fn new(s: &mut Terms) -> Self {
        let none = s.ff();
        Self {
            resumed: Vec::new(),
            bad_plan: none,
            success: none,
            clipped: none,
            looped: none,
            calls: Vec::new(),
            touched: Vec::new(),
            unsupported: none,
            values: Vec::new(),
            stores: Vec::new(),
            undef_paths: Vec::new(),
            dispatched: Vec::new(),
        }
    }

    fn finish(&mut self, s: &mut Terms, path: Term, values: Vec<Term>, stores: Vec<Event>) {
        if is_false(s, self.success) {
            self.values = values;
        } else {
            for (out, value) in self.values.iter_mut().zip(values) {
                merge(s, path, out, value);
            }
        }
        self.success = s.or2(self.success, path);
        for (i, event) in stores.into_iter().enumerate() {
            let tag = u64::from(event.access.width.bits())
                | (u64::from(event.access.align) << 16)
                | (u64::from(event.access.endian == Endian::Big) << 32);
            let access = s.bv_u64(tag, 33);
            if let Some(slot) = self.stores.get_mut(i) {
                slot.present = s.or2(slot.present, path);
                merge(s, path, &mut slot.address, event.address);
                merge(s, path, &mut slot.access, access);
                merge(s, path, &mut slot.value, event.value);
            } else {
                self.stores.push(Slot {
                    present: path,
                    address: event.address,
                    access,
                    value: event.value,
                });
            }
        }
    }

    fn different(&self, s: &mut Terms, other: &Self) -> Term {
        let mut different = Vec::new();
        for (&a, &b) in self.values.iter().zip(&other.values) {
            different.push(unequal_unsigned(s, a, b));
        }
        for (a, b) in self.stores.iter().zip(&other.stores) {
            let presence = s.xor(a.present, b.present);
            let address = unequal_unsigned(s, a.address, b.address);
            let access = unequal_unsigned(s, a.access, b.access);
            let value = unequal_unsigned(s, a.value, b.value);
            let changed = s.or(&[address, access, value]);
            let changed = s.and2(a.present, changed);
            different.push(s.or2(presence, changed));
        }
        let (long, short) = if self.stores.len() >= other.stores.len() {
            (&self.stores, &other.stores)
        } else {
            (&other.stores, &self.stores)
        };
        if let Some(extra) = long.get(short.len()) {
            different.push(extra.present);
        }
        s.or(&different)
    }
}

/// Zero-extends the narrower of two words to the wider width.
fn widen(s: &mut Terms, a: Term, b: Term) -> (Term, Term) {
    let (wa, wb) = (s.width(a), s.width(b));
    let width = wa.max(wb);
    (s.zext(a, width - wa), s.zext(b, width - wb))
}

fn merge(s: &mut Terms, path: Term, out: &mut Term, value: Term) {
    if *out != value {
        let (value, old) = widen(s, value, *out);
        *out = s.ite(path, value, old);
    }
}

fn unequal_unsigned(s: &mut Terms, a: Term, b: Term) -> Term {
    let (a, b) = widen(s, a, b);
    let equal = s.eq(a, b);
    s.not(equal)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn either_replay_side_can_exhaust_the_exact_budget() -> Result<(), String> {
        use crate::receipt::Refusal;
        let short = ir_core::text::parse("fn @short() -> bv8 { entry: ret 1:bv8 }")?;
        let long = ir_core::text::parse("fn @long() -> bv8 { entry: jump done\n done: ret 1:bv8 }")?;
        let case = Case { registers: BTreeMap::new(), memory: Vec::new() };
        let c = Contract {
            outputs: vec![(Output::Return(0), Output::Return(0))],
            ..Default::default()
        };
        for (binary, spec) in [(&long, &short), (&short, &long)] {
            let error = replay_with_undef_flags_recorded(binary, spec, &c, &case, 1, &[])
                .expect_err("second block requires another unit of fuel");
            assert_eq!(Refusal::from(ExactError::from(error)), Refusal::Budget("exact solver"));
        }
        let trap = ir_core::text::parse("fn @trap() -> bv8 { entry: trap_exit[7] }")?;
        let error = replay_with_undef_flags_recorded(&trap, &short, &c, &case, 1, &[])
            .expect_err("trap is not a resource refusal");
        assert!(matches!(Refusal::from(ExactError::from(error)), Refusal::Invalid(_)));
        Ok(())
    }

    #[test]
    fn receipt_refusals_preserve_exact_limits_and_invalid_solver_diagnostics() -> Result<(), String> {
        use crate::{receipt::Refusal, spec::Output};
        let f = ir_core::text::parse("fn @f() -> bv8 { entry: ret 42:bv8 }")?;
        let contract = Contract {
            outputs: vec![(Output::Return(0), Output::Return(0))],
            ..Default::default()
        };
        let limits = ExactLimits { max_blocks: 0, ..Default::default() };
        let error = exact_checked(&f, &f, &contract, limits, &mut Vec::new(), None)
            .expect_err("no block budget for the entry");
        assert_eq!(Refusal::from(error), Refusal::Budget("exact solver"));
        for reason in [Reason::GateLimit, Reason::TickLimit, Reason::TermLimit, Reason::RefinementLimit] {
            assert_eq!(Refusal::from(inconclusive(reason)), Refusal::Budget("exact solver"));
        }
        for reason in [Reason::Incomplete("limit".into()), Reason::Internal("budget".into())] {
            assert!(matches!(Refusal::from(inconclusive(reason)), Refusal::Invalid(_)));
        }
        Ok(())
    }

    /// Review regression: only a binary-only query records the paths an unmodeled
    /// operation (here a register outside the contract) cuts; a proof never reads that
    /// disjunction, so it builds no term for it.
    #[test]
    fn cut_paths_are_recorded_only_for_binary_only_queries() {
        let binary =
            ir_core::text::parse("fn @g() -> () { entry:\n %u: bv32 = read_reg[5, bv32]\n ret }").expect("parses");
        let contract = Contract::default();
        for open in [false, true] {
            let mut engine = Engine::new(Solver::new(), &contract, None, open);
            let (entry, _) = engine.entry().expect("an empty contract has an entry state");
            let summary = engine
                .run(&binary, &entry, Side::Binary, ExactLimits::default())
                .expect("runs");
            assert_eq!(!is_false(&engine.s, summary.unsupported), open, "open={open}");
        }
    }
}
