//! Reachability and assertion checks at a block terminator, over the bounded path
//! projection (see [`crate::path`]). UNSAT over the projection is a proof for every
//! normal execution from entry within the block bound; a SAT model is reported as a
//! witness only where the projection is exact. Limits never imply either answer.
use std::collections::BTreeMap;

use ir_analysis::{frame::Frame, value::ValueAnalysis, view::PreparedFunction};
use ir_core::{ast::{BlockId, Bits, Function, Op, Operand, RegId, Width}, provenance::Site};
use crate::receipt::PathPlan;
use ir_passes::ReadOnlyImage;
use ir_eval::Executable;
pub use num_bigint::BigInt;
use sat_smt::{Model, Term};

pub use crate::path::{Budget, Cause, Loss, Unknown};
use crate::path::{
    self, Encode, Limits, Projection,
    query::{Answer, Queries},
};

pub(crate) mod replay;

/// Guard decisions are observations of the bound invocation snapshot. They
/// never authorize a rewrite or provide a concrete execution witness.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GuardDischarge {
    Original,
    Proved,
    ResidualRequired,
    Unknown,
}

impl GuardDischarge {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Original => "original",
            Self::Proved => "proved",
            Self::ResidualRequired => "residual_required",
            Self::Unknown => "unknown",
        }
    }
}

pub struct CallGuard {
    pub discharge: GuardDischarge,
    pub constants: Vec<Option<Bits>>,
    pub zero_possible: Vec<Option<bool>>,
}
pub fn call_guard(scope: &Scope<'_, '_>, block: BlockId) -> Result<CallGuard,String> {
    let binding = scope.calls.and_then(|p| p.site(block)).ok_or("no checked call at site")?;
    let mut result = CallGuard { discharge: GuardDischarge::Original, constants: vec![], zero_possible: vec![] };
    if binding.relation().is_none() { return Ok(result); }
    let regs = binding.guards().iter().map(|(r,w,..)| (*r,*w)).collect::<Vec<_>>();
    let Encode::Projected(p) = path::encode_observation(scope,Site::Term(block),&[],&regs,false,None)? else {
        result.discharge = GuardDischarge::Unknown;
        return Ok(result);
    };
    let mut q = Queries::from_budget(p.solver,p.query_budget);
    let pre = binding.guard(q.terms(),p.outputs.iter().copied());
    let no = q.terms().not(pre);
    result.discharge = match q.solve(&[p.guard,no])? {
        Answer::Unsat => GuardDischarge::Proved,
        Answer::Unknown(_) => GuardDischarge::Unknown,
        Answer::Sat(_) => GuardDischarge::ResidualRequired,
    };
    for (&word,&(_,width)) in p.outputs.iter().zip(&regs) {
        result.constants.push(match q.terms().bv_value(word) {
            Some(v) => Some(crate::word::bits_of(v)?),
            None => None,
        });
        let z = q.terms().bv_u64(0,width.bits().into());
        let equal = q.terms().eq(word,z);
        result.zero_possible.push(match q.solve(&[p.guard,equal])? {
            Answer::Unsat => Some(false), Answer::Sat(_) => Some(true), Answer::Unknown(_) => None,
        });
    }
    Ok(result)
}

pub(crate) mod induction;
pub use induction::LoopProof;
mod tactic;
pub use tactic::{GoalKind, Step as TacticStep, Synthesis, TacticKind, TacticOutcome};

/// A comparison of two words of one width: equality, unsigned, or signed (two's
/// complement at that width).
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Cmp {
    Eq,
    Ne,
    Ult,
    Ule,
    Ugt,
    Uge,
    Slt,
    Sle,
    Sgt,
    Sge,
}

impl Cmp {
    /// The operator as `custom-ir check --assert` writes it.
    pub fn symbol(self) -> &'static str {
        match self {
            Self::Eq => "==",
            Self::Ne => "!=",
            Self::Ult => "<",
            Self::Ule => "<=",
            Self::Ugt => ">",
            Self::Uge => ">=",
            Self::Slt => "s<",
            Self::Sle => "s<=",
            Self::Sgt => "s>",
            Self::Sge => "s>=",
        }
    }

    /// The least and greatest integer a constant compared at `width` bits may be:
    /// `0..2^width` for an unsigned comparison, `-2^(width-1)..2^(width-1)` for a signed
    /// one, and their union for equality (a negative constant is its two's complement).
    fn constants(self, width: u16) -> (BigInt, BigInt) {
        let one = BigInt::from(1u8);
        let unsigned = (&one << width) - &one;
        let half = &one << (width - 1);
        match self {
            Self::Ult | Self::Ule | Self::Ugt | Self::Uge => (BigInt::from(0u8), unsigned),
            Self::Slt | Self::Sle | Self::Sgt | Self::Sge => (-&half, half - one),
            Self::Eq | Self::Ne => (-half, unsigned),
        }
    }

    /// Validate a literal against the comparison's signedness and operand width.
    pub fn validate_constant(self, width: Width, value: &BigInt) -> Result<(), String> {
        let (lo, hi) = self.constants(width.bits());
        if *value < lo || *value > hi {
            return Err(format!("constant {value} does not fit the {}-bit operand of {}: {lo}..={hi}", width.bits(), self.symbol()));
        }
        Ok(())
    }

    /// `a cmp b` over terms of one width.
    fn holds(self, t: &mut sat_smt::Terms, a: Term, b: Term) -> Term {
        match self {
            Self::Eq => t.eq(a, b),
            Self::Ne => {
                let eq = t.eq(a, b);
                t.not(eq)
            }
            Self::Ult => t.bvult(a, b),
            Self::Ule => t.bvule(a, b),
            Self::Ugt => t.bvugt(a, b),
            Self::Uge => t.bvuge(a, b),
            Self::Slt => t.bvslt(a, b),
            Self::Sle => t.bvsle(a, b),
            Self::Sgt => t.bvsgt(a, b),
            Self::Sge => t.bvsge(a, b),
        }
    }
}

/// Successful validation against the original execution. Exposing a mutable
/// candidate consumes the certificate, so it cannot accompany modified data.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReplayedWitness(Witness);
impl std::ops::Deref for ReplayedWitness {
    type Target = Witness;
    fn deref(&self) -> &Witness { &self.0 }
}
impl ReplayedWitness {
    pub fn candidate(&self) -> &Witness { &self.0 }
    pub fn into_candidate(self) -> Witness { self.0 }
}
/// The right-hand side of an assertion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Rhs<'a> {
    /// An integer, which must be a value of the comparison at the operand's width.
    Constant(BigInt),
    /// Another value in scope at the block's terminator, of the operand's width.
    Value(&'a Operand),
}

impl Rhs<'_> {
    pub fn constant(value: impl Into<BigInt>) -> Self {
        Self::Constant(value.into())
    }
}

/// Candidate entry values and expected observations, not proof of execution.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Witness {
    pub params: Vec<Bits>,
    pub registers: BTreeMap<RegId, Bits>,
    /// The checked operands' values, for assertions (the operand, then a compared value).
    pub values: Vec<Bits>,
    /// Ordered dynamic input stream. Missing, mismatched and surplus replies fail replay.
    pub inputs: Vec<InputReply>,
    /// Initial mutable RAM bytes recorded for replay.
    pub memory: BTreeMap<u64, u8>,
}

/// The reply an input read (`read_input[source, width]` at `site`) gets in a witness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct InputReply {
    pub invocation: crate::receipt::InvocationPath,
    pub site: (BlockId, usize),
    pub source: u32,
    pub value: Bits,
}

/// Exact subject and projection contract of a detached pruning plan.
pub(crate) struct SubjectIdentity<'i> {
    body: Function,
    readonly: Vec<(u64, &'i [u8])>,
    frame: Option<Frame>,
    ordinary_ram: bool,
}

impl<'i> SubjectIdentity<'i> {
    fn new(prepared: &PreparedFunction<'_, 'i>) -> Self {
        Self { body: prepared.function().clone(), readonly: prepared.readonly().ranges().to_vec(),
            frame: prepared.frame().cloned(), ordinary_ram: prepared.ordinary_ram() }
    }

    pub(crate) fn check(&self, body: &Function, readonly: &ReadOnlyImage<'_>, ordinary_ram: bool) -> Result<(), String> {
        if self.body != *body { return Err("proof subject does not match the function body".into()); }
        let ranges = readonly.ranges();
        if self.ordinary_ram != ordinary_ram || self.readonly.len() != ranges.len()
            || self.readonly.iter().zip(ranges).any(|(&(a, x), &(b, y))| a != b || (!std::ptr::eq(x, y) && x != y))
        {
            return Err("proof subject does not match the memory contract".into());
        }
        Ok(())
    }

    pub(crate) fn check_frame(&self, frame: Option<&Frame>) -> Result<(), String> {
        if self.frame.as_ref() != frame { return Err("proof subject does not match the frame contract".into()); }
        Ok(())
    }
}

/// A prepared function and a separate per-query budget. No independently
/// supplied analysis or memory contract can certify another function.
///
/// ```compile_fail
/// # fn mismatch(live: &ir_core::ast::Function, dead: &ir_analysis::value::ValueAnalysis,
/// #             image: &ir_passes::ReadOnlyImage<'_>) {
/// # use ir_sat::{check::Scope, path::Limits};
/// let _ = Scope { function: live, facts: dead, readonly: image, frame: None,
///                 ordinary_ram: false, limits: Limits::default() };
/// # }
/// ```
#[derive(Clone, Copy)]
pub struct Scope<'a, 'i> {
    prepared: &'a PreparedFunction<'a, 'i>,
    limits: Limits,
    pub(crate) budget: Option<&'a path::SolverBudget>,
    pub(crate) model_ram_values: bool,
    pub(crate) calls: Option<&'a PathPlan>,
    pub(crate) replay_steps: Option<usize>,
    synthesis: Option<&'a Synthesis>,
    smt_witness_only: bool,
    pub(crate) entry_ranges: &'a [(RegId, ir_analysis::value::AbsVal)],
    pub(crate) continuation_ranges: &'a [(BlockId,RegId,ir_analysis::value::AbsVal)],
}

impl<'a, 'i> Scope<'a, 'i> {
    pub fn new(prepared: &'a PreparedFunction<'a, 'i>, limits: Limits) -> Self {
        Self { prepared, limits, budget: None, model_ram_values: prepared.ordinary_ram(), calls: None,
             replay_steps: None, synthesis: None, smt_witness_only: false, entry_ranges: &[], continuation_ranges:&[] }
    }

    /// Conditional, not proved, entry premises. Include even lanes outside the
    /// slice so a concrete SAT witness always records a satisfying assignment.
    pub fn with_entry_ranges(mut self, ranges: &'a [(RegId, ir_analysis::value::AbsVal)]) -> Result<Self, String> {
        if ranges.iter().any(|(_,v)| v.width().bits() > 64) || !ranges.is_sorted_by(|a,b| a.0 < b.0) {
            return Err("invalid entry range order or width".into());
        }
        self.entry_ranges = ranges;
        Ok(self)
    }

    /// Try goal-directed induction on residual loop queries. The trace is output only.
    pub fn with_synthesis(mut self, trace: &'a Synthesis) -> Self {
        self.synthesis = Some(trace);
        self
    }

    pub fn with_calls(mut self, calls: &'a PathPlan) -> Result<Self, String> {
        calls.validate(self.prepared).map_err(|e| e.to_string())?;
        self.calls = Some(calls);
        Ok(self)
    }

    pub(crate) fn identity(&self) -> SubjectIdentity<'i> { SubjectIdentity::new(self.prepared) }

    pub(crate) fn has_private_frame(&self) -> bool { self.prepared.frame().is_some() }

    /// Keep a private frame but decline ordinary-RAM value modeling outside it.
    /// The two-run dependence contract is independent of single-run projection.
    pub fn without_ram_values(mut self) -> Self {
        self.model_ram_values = false;
        self
    }

    /// Also cap the concrete execution steps in each replay or witness sample.
    pub fn with_replay_steps(mut self, steps: usize) -> Self {
        self.replay_steps = Some(steps);
        self
    }

    /// Do not label a concrete-only sampling fallback as an SMT model.
    pub fn with_smt_witness_only(mut self) -> Self {
        self.smt_witness_only = true;
        self
    }

    /// Replay a detached reach witness under this scope's entry premises.
    /// No missing register, input or RAM byte may be completed here.
    pub fn replay_reach(&self, site: Site, witness: &Witness) -> Result<(), String> {
        replay::recorded_reach(self, site, witness)
    }

    /// Share a request allowance with discovery and other observations.
    pub fn with_solver_budget(mut self, budget: &'a path::SolverBudget) -> Self {
        self.budget = Some(budget);
        self
    }

    pub fn function(&self) -> &'a Function { self.prepared.function() }
    pub fn facts(&self) -> &'a ValueAnalysis { self.prepared.facts() }
    pub fn readonly(&self) -> &'a ReadOnlyImage<'i> { self.prepared.readonly() }
    pub fn frame(&self) -> Option<&'a Frame> { self.prepared.frame() }
    pub fn limits(&self) -> Limits { self.limits }
    /// Only dependence queries couple ordinary initial RAM between two runs.
    pub(crate) fn ordinary_ram(&self) -> bool { self.prepared.ordinary_ram() }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Verdict {
    /// Some normal execution from entry reaches the terminator (or violates the assertion).
    Witnessed(ReplayedWitness),
    /// No execution within the projection bound reaches the terminator (or violates it).
    Proved,
    /// The slice, the solver or a budget prevented an answer.
    Unknown(Unknown),
}

/// Concrete knowledge about site execution, independent of the property verdict.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SiteReachability {
    Witnessed,
    Unreachable,
    Undetermined,
}

impl SiteReachability {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Witnessed => "witnessed",
            Self::Unreachable => "unreachable",
            Self::Undetermined => "undetermined",
        }
    }
}

#[derive(Clone, Copy, Debug, Default)]
pub struct CheckOptions {
    /// Spend query budget to resolve reachability if the property check did not.
    pub require_reachable: bool,
}

#[derive(Debug)]
pub struct CheckReport {
    pub verdict: Verdict,
    pub site_reachability: SiteReachability,
    /// A replayed reaching run other than a witness carried by `verdict`.
    pub reachability_witness: Option<ReplayedWitness>,
    /// Why an explicitly requested reachability check could not decide.
    pub reachability_unknown: Option<Unknown>,
    pub loop_proof: Option<LoopProof>,
}

#[derive(Default)]
struct Evidence {
    unreachable: bool,
    witness: Option<ReplayedWitness>,
    proof: Option<LoopProof>,
}

impl Evidence {
    fn report(self, verdict: Verdict) -> CheckReport {
        let site_reachability = if matches!(verdict, Verdict::Witnessed(_)) || self.witness.is_some() {
            SiteReachability::Witnessed
        } else if self.unreachable {
            SiteReachability::Unreachable
        } else {
            SiteReachability::Undetermined
        };
        CheckReport { verdict, site_reachability, reachability_witness: self.witness,
            reachability_unknown: None, loop_proof: self.proof }
    }
}

/// Whether the terminator of `at` is reachable from entry.
pub fn reach(scope: &Scope<'_, '_>, at: BlockId) -> Result<Verdict, String> {
    Ok(reach_report(scope, at)?.0)
}

/// Includes the cutpoint certificate when unreachable was proved by induction.
pub fn reach_report(scope: &Scope<'_, '_>, at: BlockId) -> Result<(Verdict, Option<LoopProof>), String> {
    reach_site(scope, Site::Term(at))
}

/// Whether execution reaches a retained instruction or a block terminator.
pub fn reach_site(scope: &Scope<'_, '_>, site: Site) -> Result<(Verdict, Option<LoopProof>), String> {
    let report = reach_site_report(scope, site)?;
    Ok((report.verdict, report.loop_proof))
}

/// Reachability as a two-dimensional report, including any loop certificate.
pub fn reach_site_report(scope: &Scope<'_, '_>, site: Site) -> Result<CheckReport, String> {
    reach_site_with_options(scope, site, CheckOptions::default())
}

/// When execution evidence is required, an imprecise memory path may
/// additionally be witnessed on a concrete host, never refuted by that host.
pub fn reach_site_with_options(scope: &Scope<'_, '_>, site: Site, options: CheckOptions) -> Result<CheckReport, String> {
    let at = match site { Site::Inst(at, _) | Site::Term(at) => at };
    let Some(block) = scope.function().blocks.get(at.0 as usize) else {
        return Err(format!("block {} does not exist", at.0));
    };
    if matches!(site, Site::Inst(_, i) if i >= block.insts.len()) {
        return Err(format!("instruction site {site:?} does not exist"));
    }
    if matches!(site, Site::Term(_)) && !scope.facts().reachable(at) {
        return Ok(Evidence { unreachable: true, ..Default::default() }.report(Verdict::Proved));
    }
    let limits = scope.limits();
    let local = path::SolverBudget::new(limits.max_calls, limits.max_ticks);
    let scope = &scope.with_solver_budget(scope.budget.unwrap_or(&local));
    let params: Vec<Operand> = scope.function().params.iter().map(|p| Operand::Value(p.id)).collect();
    let outputs: Vec<&Operand> = params.iter().collect();
    let mut evidence = Evidence::default();
    let point = observation_point(site);
    let mut verdict = search(scope, point, replay::Outputs { operands: &outputs, registers: &[] }, 0, &[], &mut evidence, |_, _| None)?;
    if options.require_reachable && !scope.model_ram_values
        && matches!(verdict, Verdict::Unknown(Unknown::Imprecise(Some(Loss { cause: Cause::Load | Cause::RamAccess, .. }))))
        && let Some(hint) = first_visit_witness(scope, point, &outputs)?
    {
        verdict = hint;
    }
    evidence.unreachable = matches!(verdict, Verdict::Proved);
    Ok(evidence.report(verdict))
}

fn first_visit_witness(scope: &Scope<'_, '_>, point: replay::Point, params: &[&Operand]) -> Result<Option<Verdict>, String> {
    let site = point.site();
    let encoded = path::first_visit(scope, site, params)?;
    let Encode::Projected(p) = encoded else {
        return Ok(encoded.unknown().map(Verdict::Unknown));
    };
    // This model is only an entry hint. Even a lossy projection can supply
    // a usable hint, but only the original execution can win.
    let mut query = Queries::from_budget(p.solver, p.query_budget);
    let model = match query.solve(&[p.guard])? {
        Answer::Sat(model) => model,
        Answer::Unknown(why) => return Ok(Some(Verdict::Unknown(why))),
        Answer::Unsat => return Ok(None), // no first-visit hint, not an absence proof
    };
    let executable = Executable::new(scope.function())?;
    let observation = replay::Observation { scope, executable: &executable, site, operands: &[],
        entry: &p.entry, inputs: &p.inputs, memory: &p.entry_memory, ram_reads: &p.ram_reads,
        params: &p.outputs, words: &[] };
    Ok(Some(match observation.validate_point(&query, &model, point, &[]) {
        Ok(witness) => Verdict::Witnessed(ReplayedWitness(witness)),
        Err(why) => Verdict::Unknown(why),
    }))
}

/// Whether `operand cmp rhs` holds at the terminator of `at` on every execution
/// reaching it. `Witnessed` is a counterexample with both compared values. The
/// comparison is checked against the declared widths even where `at` is unreachable.
pub fn assert(scope: &Scope<'_, '_>, at: BlockId, operand: &Operand, cmp: Cmp, rhs: Rhs<'_>) -> Result<Verdict, String> {
    Ok(assert_formula(scope, at, &[vec![(operand, cmp, rhs)]])?.0)
}

/// Whether `operand cmp rhs` holds immediately before instruction `site` on every
/// execution reaching it. `Witnessed` carries a replay-verified concrete execution
/// reaching `site` where the comparison fails.
pub fn assert_before(scope: &Scope<'_, '_>, site: Site, operand: &Operand, cmp: Cmp, rhs: Rhs<'_>) -> Result<Verdict, String> {
    let f = scope.function();
    let (at, inst_idx) = match site {
        Site::Inst(block, index) => {
            let body = f.blocks.get(block.0 as usize).ok_or_else(|| format!("block {} does not exist", block.0))?;
            if index >= body.insts.len() {
                return Err(format!("instruction {index} does not exist in bb{}", block.0));
            }
            (block, index)
        }
        Site::Term(block) => return assert(scope, block, operand, cmp, rhs),
    };
    let width = ir_core::verify::width_at_inst(f, operand, at, inst_idx)?.ok_or_else(|| match operand {
        Operand::Value(id) => format!("%{} is not in scope before bb{}:{inst_idx}", id.0, at.0),
        Operand::Imm(_) => "an immediate has no scope".into(),
    })?;
    let params: Vec<_> = f.params.iter().map(|p| Operand::Value(p.id)).collect();
    let mut outputs: Vec<_> = params.iter().collect();
    outputs.push(operand);
    match &rhs {
        Rhs::Constant(value) => cmp.validate_constant(width, value)?,
        Rhs::Value(other) => {
            let other_width = ir_core::verify::width_at_inst(f, other, at, inst_idx)?
                .ok_or_else(|| format!("compared operand is not in scope before bb{}:{inst_idx}", at.0))?;
            if other_width != width {
                return Err(format!("compared values have different widths: {} and {} bits", width.bits(), other_width.bits()));
            }
            outputs.push(other);
        }
    }
    if !scope.facts().reachable(at) { return Ok(Verdict::Proved); }
    let checked = outputs.len() - params.len();
    let outputs = replay::Outputs { operands: &outputs, registers: &[] };
    let mut evidence = Evidence::default();
    search(scope, observation_point(site), outputs, checked, &[], &mut evidence, |t, words| {
        let right = match &rhs { Rhs::Constant(n) => constant(t, n, width), Rhs::Value(_) => words[1] };
        let holds = cmp.holds(t, words[0], right);
        Some(t.not(holds))
    })
}

/// Disjunction of conjunctions. Operand observations in a counterexample
/// follow source order, excluding literal right-hand sides.
pub type Atom<'a> = (&'a Operand, Cmp, Rhs<'a>);
pub fn assert_formula(scope: &Scope<'_, '_>, at: BlockId, clauses: &[Vec<Atom<'_>>]) -> Result<(Verdict, Option<LoopProof>), String> {
    let report = assert_formula_report(scope, at, clauses, CheckOptions::default())?;
    Ok((report.verdict, report.loop_proof))
}

/// Check the assertion and report separately whether any execution reaches it.
/// The default uses no solver queries beyond those used to decide the assertion.
pub fn assert_formula_report(
    scope: &Scope<'_, '_>, at: BlockId, clauses: &[Vec<Atom<'_>>], options: CheckOptions,
) -> Result<CheckReport, String> {
    let budget;
    let scope = if options.require_reachable && scope.budget.is_none() {
        let limits = scope.limits();
        budget = path::SolverBudget::new(limits.max_calls, limits.max_ticks);
        scope.with_solver_budget(&budget)
    } else { *scope };
    let scope = &scope;
    let f = scope.function();
    if f.blocks.get(at.0 as usize).is_none() {
        return Err(format!("block {} does not exist", at.0));
    }
    if clauses.is_empty() || clauses.iter().any(Vec::is_empty) { return Err("empty assertion clause".into()); }
    let params: Vec<_> = f.params.iter().map(|p| Operand::Value(p.id)).collect();
    let mut outputs: Vec<_> = params.iter().collect();
    let mut formula = Vec::new();
    for clause in clauses {
      let mut atoms = Vec::new();
      for (operand, cmp, rhs) in clause {
        let left = outputs.len() - params.len();
        outputs.push(*operand);
    let width = width_at(f, operand, at)?;
    match rhs {
        Rhs::Constant(value) => cmp.validate_constant(width, value)?,
        Rhs::Value(other) => {
            let other_width = width_at(f, other, at)?;
            if other_width != width {
                return Err(format!("compared values have different widths: {} and {} bits", width.bits(), other_width.bits()));
            }
            outputs.push(*other);
        }
    }
        atoms.push((left, *cmp, rhs, width));
      }
      formula.push(atoms);
    }
    let mut evidence = Evidence { unreachable: !scope.facts().reachable(at), ..Default::default() };
    if evidence.unreachable { return Ok(evidence.report(Verdict::Proved)); }
    let site = Site::Term(at);
    let outputs = replay::Outputs { operands: &outputs, registers: &[] };
    let verdict = search(scope, observation_point(site), outputs, outputs.operands.len() - params.len(), clauses, &mut evidence, |t, words| {
        let mut holds = t.ff();
        for clause in &formula {
            let mut arm = t.tt();
            for &(left, cmp, rhs, width) in clause {
                let right = match rhs { Rhs::Constant(n) => constant(t, n, width), Rhs::Value(_) => words[left + 1] };
                let test = cmp.holds(t, words[left], right);
                arm = t.and2(arm, test);
            }
            holds = t.or2(holds, arm);
        }
        Some(t.not(holds))
    })?;
    assertion_reachability(scope, observation_point(site), options, evidence.report(verdict))
}

/// One comparison against the live register bank at a pre-effect site.
pub struct RegisterAtom {
    pub register: RegId,
    pub width: Width,
    pub cmp: Cmp,
    pub constant: BigInt,
}

/// Check a conjunction of live register comparisons immediately before `site`.
/// Model values are checked by reading the same register bank during concrete replay.
pub fn assert_registers_before(
    scope: &Scope<'_, '_>, site: Site, atoms: &[RegisterAtom], options: CheckOptions,
) -> Result<CheckReport, String> {
    if atoms.is_empty() { return Err("empty register assertion".into()); }
    let budget;
    let scope = if options.require_reachable && scope.budget.is_none() {
        let limits = scope.limits();
        budget = path::SolverBudget::new(limits.max_calls, limits.max_ticks);
        scope.with_solver_budget(&budget)
    } else { *scope };
    let mut registers = Vec::new();
    let mut indices = BTreeMap::new();
    let mut formula = Vec::with_capacity(atoms.len());
    for atom in atoms {
        let RegisterAtom { register, width, cmp, constant } = atom;
        cmp.validate_constant(*width, constant)?;
        let idx = *indices.entry(*register).or_insert_with(|| {
            let idx = registers.len();
            registers.push((*register, *width));
            idx
        });
        if registers[idx].1 != *width { return Err("inconsistent register width".into()); }
        formula.push((idx, atom));
    }
    let params: Vec<_> = scope.function().params.iter().map(|p| Operand::Value(p.id)).collect();
    let operands: Vec<_> = params.iter().collect();
    let outputs = replay::Outputs { operands: &operands, registers: &registers };
    let point = replay::Point::Before(site);
    let mut evidence = Evidence::default();
    let verdict = search(&scope, point, outputs, registers.len(), &[], &mut evidence, |t, words| {
        let mut holds = t.tt();
        for &(idx, atom) in &formula {
            let rhs = constant(t, &atom.constant, atom.width);
            let test = atom.cmp.holds(t, words[idx], rhs);
            holds = t.and2(holds, test);
        }
        Some(t.not(holds))
    })?;
    assertion_reachability(&scope, point, options, evidence.report(verdict))
}

fn observation_point(site: Site) -> replay::Point {
    match site { Site::Inst(..) => replay::Point::Before(site), Site::Term(_) => replay::Point::Observe(site) }
}

fn assertion_reachability(
    scope: &Scope<'_, '_>, point: replay::Point, options: CheckOptions, mut report: CheckReport,
) -> Result<CheckReport, String> {
    let f = scope.function();
    if report.site_reachability == SiteReachability::Undetermined && matches!(report.verdict, Verdict::Proved) {
        // A cheap concrete attempt satisfying the entry premises can witness execution.
        let executable = Executable::new(f)?;
        if let Some(witness) = replay::sample(scope, &executable, point, replay::Outputs::default(), 0, 0) {
            report.site_reachability = SiteReachability::Witnessed;
            report.reachability_witness = Some(ReplayedWitness(witness));
        }
    }
    if options.require_reachable && report.site_reachability == SiteReachability::Undetermined {
        let reach = reach_site_with_options(scope, point.site(), options)?;
        report.site_reachability = reach.site_reachability;
        match reach.verdict {
            Verdict::Witnessed(witness) => report.reachability_witness = Some(witness),
            Verdict::Unknown(why) => report.reachability_unknown = Some(why),
            Verdict::Proved => {}
        }
    }
    Ok(report)
}

/// The width of `operand` at the terminator of `at`, where it must be in scope (whether
/// or not `at` is reachable).
fn width_at(f: &Function, operand: &Operand, at: BlockId) -> Result<Width, String> {
    ir_core::verify::width_at_terminator(f, operand, at)?.ok_or_else(|| match operand {
        Operand::Value(id) => format!("%{} is not in scope at the terminator of bb{}", id.0, at.0),
        Operand::Imm(_) => "an immediate has no scope".into(),
    })
}

/// The value register `reg` holds at the terminator of `at`, as an operand of `f`: the
/// value of the last write of `reg`, else the result of a read of `reg` not overwritten
/// later, searching `at` and then, while the current block has a single predecessor
/// that is not a call (so it dominates `at` and its exit state reaches it unchanged),
/// that predecessor. Fails closed when no such access is found (the value at the
/// terminator is no operand of `f`) or when an explicit event after the access (a
/// device access, barrier or trap) may replace registers.
pub fn register_at_terminator(f: &Function, at: BlockId, reg: RegId) -> Result<Operand, String> {
    register_at_terminator_named(f, at, reg, None)
}

/// Resolve the same operand but use the active architecture's register name in errors.
pub fn register_at_terminator_named(f: &Function, at: BlockId, reg: RegId, name: Option<&str>) -> Result<Operand, String> {
    let name = || name.map_or_else(|| std::borrow::Cow::Owned(reg.0.to_string()), std::borrow::Cow::Borrowed);
    if f.blocks.get(at.0 as usize).is_none() {
        return Err(format!("block {} does not exist", at.0));
    }
    let mut predecessors: Vec<Vec<usize>> = vec![Vec::new(); f.blocks.len()];
    for (n, block) in f.blocks.iter().enumerate() {
        for edge in block.term.edges() {
            let from = &mut predecessors[edge.block.0 as usize];
            if !from.contains(&n) {
                from.push(n);
            }
        }
    }
    let mut current = at.0 as usize;
    let mut visited = vec![false; f.blocks.len()];
    while !std::mem::replace(&mut visited[current], true) {
        for inst in f.blocks[current].insts.iter().rev() {
            match &inst.op {
                Op::Observe(_) => return Err("SAT checks do not support replay observers".into()),
                Op::WriteReg(id, _) if *id == reg => return Ok(inst.args[0].clone()),
                Op::ReadReg(id, _) if *id == reg => return Ok(Operand::Value(inst.results[0].id)),
                Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_) => {
                    return Err(format!("an event in bb{current} after the last access of register {} may replace it", name()));
                }
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. } | Op::Concat
                | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_) | Op::ReadReg(..)
                | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) => {}
            }
        }
        match predecessors[current].as_slice() {
            &[only] if current != 0 && !matches!(f.blocks[only].term, ir_core::ast::Term::Call { .. }) => current = only,
            _ => break,
        }
    }
    Err(format!(
        "register {} is not read or written on the single-predecessor path ending at bb{}, so its value at the terminator is \
         no value of the function", name(), at.0
    ))
}

/// `value` as a `width`-bit two's-complement word.
fn constant_bits(value: &BigInt, width: Width) -> Bits {
    let modulus = BigInt::from(1u8) << width.bits();
    let bits = ((value % &modulus) + &modulus) % &modulus;
    let bits = bits.to_biguint().expect("a residue modulo 2^width is non-negative");
    Bits::from_biguint(width, bits)
}

fn constant(t: &mut sat_smt::Terms, value: &BigInt, width: Width) -> Term {
    crate::word::constant(t, &constant_bits(value, width))
}

/// Searches for an execution reaching `at` that satisfies `bad` (applied to the last
/// `checked` outputs), or for any execution if `bad` is `None`.
fn search(
    scope: &Scope<'_, '_>,
    point: replay::Point,
    outputs: replay::Outputs<'_>,
    checked: usize,
    clauses: &[Vec<Atom<'_>>],
    evidence: &mut Evidence,
    bad: impl Fn(&mut sat_smt::Terms, &[Term]) -> Option<Term>,
) -> Result<Verdict, String> {
    let site = point.site();
    let encoded = path::encode_observation(scope, site, outputs.operands, outputs.registers, false, None)?;
    let selected_count = checked - outputs.registers.len();
    let selected = &outputs.operands[outputs.operands.len() - selected_count..];
    let observed = replay::Outputs { operands: selected, registers: outputs.registers };
    let sample = |looping, evidence: &mut Evidence| {
        if scope.smt_witness_only || !scope.entry_ranges.is_empty() { return None; }
        const ZERO_RAM: &[(u64, u8)] = &[(0, 0), (1, 0), (u64::MAX, 0)];
        const NONZERO_RAM: &[(u64, u8)] = &[(1, 1), (u64::MAX, u8::MAX)];
        let extra = if looping { NONZERO_RAM } else { &[] };
        let executable = Executable::new(scope.function()).ok()?;
        let mut t = sat_smt::Terms::new();
        ZERO_RAM.iter().chain(extra).find_map(|&(seed, fill)| {
            let w = replay::sample(scope, &executable, point, observed, seed, fill)?;
            let values: Vec<_> = w.values.iter().map(|b| crate::word::constant(&mut t, b)).collect();
            let goal = bad(&mut t, &values);
            if goal.is_none_or(|x| t.bool_value(x) == Some(true)) {
                Some(w)
            } else {
                if evidence.witness.is_none() { evidence.witness = Some(ReplayedWitness(w)); }
                None
            }
        })
    };
    if matches!(encoded, Encode::Loop) {
        let kind = if checked == 0 { tactic::Kind::Reach } else { tactic::Kind::Assert(clauses) };
        let at = match site { Site::Inst(at, _) | Site::Term(at) => at };
        let goal = tactic::Goal { at, outputs: selected, kind };
        let before = tactic::Start::snapshot(scope);
        if let Some(w) = sample(true, evidence) {
            goal.record(scope, tactic::Tactic::Replay, before, TacticOutcome::Witnessed, true, vec![]);
            return Ok(Verdict::Witnessed(ReplayedWitness(w)));
        }
        let mut first_failure = None;
        if checked == 0 && let Some(hint) = first_visit_witness(scope, point, outputs.operands)? {
            match hint {
                Verdict::Witnessed(w) => {
                    goal.record(scope, tactic::Tactic::Replay, before, TacticOutcome::Witnessed, true, vec![]);
                    return Ok(Verdict::Witnessed(w));
                }
                Verdict::Unknown(why @ (Unknown::Budget(_) | Unknown::Replay(_))) => first_failure = Some(why),
                Verdict::Unknown(_) => {}
                Verdict::Proved => unreachable!("a first-visit hint cannot prove absence"),
            }
        }
        // Induction can sample an unrestricted entry state. Keep only the
        // constrained first-visit witness until induction supports premises.
        if !scope.entry_ranges.is_empty() { return Ok(Verdict::Unknown(first_failure.unwrap_or(Unknown::Loop))); }
        // The inductive block guard overapproximates every instruction
        // prefix. Replay must still visit the requested pre-effect site.
        if !outputs.registers.is_empty() || (matches!(site, Site::Inst(..)) && (checked != 0 || scope.synthesis.is_none())) {
            return Ok(Verdict::Unknown(first_failure.unwrap_or(Unknown::Loop)));
        }
        return match induction::prove(scope, goal, point, &bad)? {
            induction::Decision::Proved(report) => {
                evidence.unreachable = report.site_unreachable;
                evidence.proof = Some(report);
                Ok(Verdict::Proved)
            }
            induction::Decision::Unknown(why) => Ok(Verdict::Unknown(first_failure.unwrap_or(why))),
            induction::Decision::Witnessed(w) => Ok(Verdict::Witnessed(ReplayedWitness(w))),
        };
    }
    if let Some(why) = encoded.unknown() {
        return Ok(Verdict::Unknown(why));
    }
    let Encode::Projected(projection) = encoded else { unreachable!("an encoding without a reason is a projection") };
    let Projection { solver, query_budget, guard, outputs: words, exact, imprecise, capped, uncapped, entry, inputs, entry_memory, ram_reads, losses, .. } = *projection;
    let mut q = Queries::from_budget(solver, query_budget);
    evidence.unreachable = q.terms().bool_value(guard) == Some(false);
    let mut goal = vec![guard];
    let bad = bad(q.terms(), &words[words.len() - checked..]);
    let checks_guard = bad.is_none_or(|term| term == guard || q.terms().bool_value(term) == Some(true));
    goal.extend(bad);
    // Outside the imprecise part, models describe real executions.
    let precise = if exact { None } else { Some(q.terms().not(imprecise)) };
    let (params, values) = words.split_at(words.len() - checked);
    let mut tried = goal.clone();
    tried.extend(precise);
    match q.solve(&tried)? {
        Answer::Sat(model) => {
            let executable = Executable::new(scope.function())?;
            let observation = replay::Observation { scope, executable: &executable, site, operands: selected,
                entry: &entry, inputs: &inputs, memory: &entry_memory, ram_reads: &ram_reads, params, words: values };
            return Ok(match observation.validate_point(&q, &model, point, outputs.registers) {
                Ok(witness) => Verdict::Witnessed(ReplayedWitness(witness)),
                Err(why) => Verdict::Unknown(why),
            });
        }
        Answer::Unknown(why) => return Ok(Verdict::Unknown(why)),
        Answer::Unsat if precise.is_none() => {
            evidence.unreachable |= checks_guard;
            return Ok(Verdict::Proved);
        }
        Answer::Unsat => {}
    }
    // Every remaining model uses an unmodeled operation, address or byte.
    let model = match q.solve(&goal)? {
        Answer::Unsat => {
            evidence.unreachable |= checks_guard;
            return Ok(Verdict::Proved);
        }
        Answer::Sat(model) => model,
        Answer::Unknown(why) => return Ok(Verdict::Unknown(why)),
    };
    if (scope.model_ram_values || scope.calls.is_some()) && let Some(w) = sample(false, evidence) { return Ok(Verdict::Witnessed(ReplayedWitness(w))); }
    Ok(Verdict::Unknown(match imprecision(&mut q, &model, &goal, capped, uncapped, &losses)? {
        Imprecision::Independent(loss) => Unknown::Imprecise(loss),
        Imprecision::Capped => Unknown::Budget(Budget::TableBytes),
        Imprecision::Unknown(why) => why,
    }))
}

pub(crate) fn entry_witness(
    q: &Queries,
    model: &Model,
    entry: &[(RegId, Term)],
    inputs: &[path::InputTerm],
    memory: &BTreeMap<u64, Term>,
    params: &[Term],
    values: &[Term],
) -> Result<Witness, String> {
    Ok(Witness {
        params: params.iter().map(|&word| q.bits(model, word)).collect::<Result<_, _>>()?,
        registers: entry.iter().map(|&(reg, word)| Ok((reg, q.bits(model, word)?))).collect::<Result<_, String>>()?,
        values: values.iter().map(|&word| q.bits(model, word)).collect::<Result<_, _>>()?,
        inputs: inputs
            .iter()
            .filter(|(_, _, _, guard, _)| q.holds(model, *guard))
            .map(|&(site, source, word, _, ref invocation)| Ok(InputReply { invocation: invocation.clone(), site, source, value: q.bits(model, word)? }))
            .collect::<Result<_, String>>()?,
        memory: memory.iter().map(|(&address, &word)| (address, q.value(model, word) as u8)).collect(),
    })
}

/// Why the imprecise part satisfies `goal` (`model` satisfies it there).
pub(crate) enum Imprecision {
    /// Some such model leaves something unmodeled without any table read over the byte
    /// budget: a larger budget cannot remove it. The first loss on such a model's
    /// path, when one of `losses` is identified.
    Independent(Option<Loss>),
    /// Every such model reads a table over the byte budget: a larger budget may decide.
    Capped,
    Unknown(Unknown),
}

pub(crate) fn imprecision(
    q: &mut Queries, model: &Model, goal: &[Term], capped: Term, uncapped: Term, losses: &[(Term, Loss)],
) -> Result<Imprecision, String> {
    let t = q.terms();
    let (no_cap, no_other, all_capped) =
        (t.bool_value(capped) == Some(false), t.bool_value(uncapped) == Some(false), t.bool_value(capped) == Some(true));
    if no_cap || (q.holds(model, uncapped) && !q.holds(model, capped)) {
        return Ok(Imprecision::Independent(first_loss(q, model, losses)));
    }
    if no_other || all_capped {
        return Ok(Imprecision::Capped);
    }
    let mut independent = goal.to_vec();
    independent.push(uncapped);
    independent.push(q.terms().not(capped));
    Ok(match q.solve(&independent)? {
        Answer::Sat(model) => Imprecision::Independent(first_loss(q, &model, losses)),
        Answer::Unsat => Imprecision::Capped,
        Answer::Unknown(why) => Imprecision::Unknown(why),
    })
}

/// The first of `losses` (in encoding order) on `model`'s path.
fn first_loss(q: &Queries, model: &Model, losses: &[(Term, Loss)]) -> Option<Loss> {
    losses.iter().find(|&&(reach, _)| q.holds(model, reach)).map(|(_, loss)| loss.clone())
}

#[cfg(test)]
mod tests {
    use std::borrow::Cow;
    use super::*;
    use ir_analysis::value::AbsVal;
    use ir_core::text::parse;

    #[test]
    fn assertion_keeps_vacuity_separate_from_replayed_reachability() -> Result<(), String> {
        let f = parse("fn @subject(%x: bv8) -> bv8 {
            entry: br_if 0:bv1, dead, live
            dead: ret %x
            live: ret %x
        }")?;
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let scope = Scope::new(&prepared, Limits::default());
        let x = Operand::Value(f.params[0].id);
        for require_reachable in [false, true] {
            let options = CheckOptions { require_reachable };
            let dead = assert_formula_report(&scope, BlockId(1), &[vec![(&x, Cmp::Eq, Rhs::constant(5))]], options)?;
            assert_eq!(dead.verdict, Verdict::Proved);
            assert_eq!(dead.site_reachability, SiteReachability::Unreachable);
            let live = assert_formula_report(&scope, BlockId(2), &[vec![(&x, Cmp::Eq, Rhs::Value(&x))]], options)?;
            assert_eq!(live.verdict, Verdict::Proved);
            assert_eq!(live.site_reachability, SiteReachability::Witnessed);
            assert_eq!(live.reachability_witness.ok_or("no reaching input")?.params[0].low_u64(), 0);
        }
        Ok(())
    }

    #[test]
    fn assertion_reachability_respects_entry_premises() -> Result<(), String> {
        let f = parse("fn @subject() -> bv32 {
            entry: %x: bv32 = read_reg[0, bv32]
                   ret %x
        }")?;
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let reg = RegId(0);
        let byte = AbsVal::top(Width::B8);
        let ranges = [
            (reg, AbsVal::constant(Width::B32, 1)),
            (RegId(1), byte.restrict_unsigned(2, 6).ok_or("unsigned range")?),
            (RegId(2), byte.restrict_signed(-2, 2).ok_or("signed range")?),
            (RegId(3), byte.restrict_known_bits(0b01, 0b10).ok_or("known bits")?),
        ];
        let scope = Scope::new(&prepared, Limits::default()).with_entry_ranges(&ranges)?;
        let at = BlockId(0);
        let x = register_at_terminator(&f, at, reg)?;
        let clauses = [vec![(&x, Cmp::Eq, Rhs::constant(1))]];

        let report = assert_formula_report(&scope, at, &clauses, CheckOptions::default())?;
        assert_eq!(report.verdict, Verdict::Proved);
        assert_eq!(report.site_reachability, SiteReachability::Undetermined);
        assert!(report.reachability_witness.is_none());

        let report = assert_formula_report(&scope, at, &clauses, CheckOptions { require_reachable: true })?;
        assert_eq!(report.verdict, Verdict::Proved);
        assert_eq!(report.site_reachability, SiteReachability::Witnessed);
        let mut witness = report.reachability_witness.ok_or("no in-premise witness")?.into_candidate();
        assert_eq!(witness.registers.get(&reg), Some(&Bits::from_u64(Width::B32, 1)));
        scope.replay_reach(Site::Term(at), &witness)?;

        for (reg, width, value) in [
            (RegId(1), Width::B8, 7),
            (RegId(2), Width::B8, 0x80),
            (RegId(3), Width::B8, 3),
            (RegId(3), Width::B8, 0),
            (RegId(1), Width::B32, 4),
        ] {
            let saved = witness.registers.insert(reg, Bits::from_u64(width, value)).ok_or("missing premise register")?;
            assert!(scope.replay_reach(Site::Term(at), &witness).is_err(), "accepted r{} = {value} at {width:?}", reg.0);
            witness.registers.insert(reg, saved);
        }
        let saved = witness.registers.remove(&RegId(1)).ok_or("missing premise register")?;
        assert!(scope.replay_reach(Site::Term(at), &witness).is_err());
        witness.registers.insert(RegId(1), saved);

        witness.registers.insert(reg, Bits::from_u64(Width::B32, 0));
        assert!(scope.replay_reach(Site::Term(at), &witness).is_err());
        Scope::new(&prepared, Limits::default()).replay_reach(Site::Term(at), &witness)?;
        Ok(())
    }

    #[test]
    fn pre_effect_reachability_sample_uses_premise_width_before_later_read() -> Result<(), String> {
        let f = parse("fn @subject() -> bv64 {
            entry: %x: bv64 = read_reg[0, bv64]
                   ret %x
        }")?;
        let image = ReadOnlyImage::new(&[])?;
        let prepared = PreparedFunction::new(Cow::Borrowed(&f), &image, None, false)?;
        let reg = RegId(0);
        let ranges = [(reg, AbsVal::constant(Width::B32, 0))];
        let scope = Scope::new(&prepared, Limits::default()).with_entry_ranges(&ranges)?;
        let site = Site::Inst(BlockId(0), 0);
        let atoms = [RegisterAtom { register: reg, width: Width::B32, cmp: Cmp::Eq, constant: 0.into() }];
        let report = assert_registers_before(&scope, site, &atoms, CheckOptions::default())?;
        assert_eq!(report.verdict, Verdict::Proved);
        assert_eq!(report.site_reachability, SiteReachability::Witnessed);
        let witness = report.reachability_witness.ok_or("no sampled pre-effect witness")?;
        assert_eq!(witness.registers.get(&reg), Some(&Bits::from_u64(Width::B32, 0)));
        scope.replay_reach(site, &witness)
    }

    #[test]
    fn assert_before_finds_reachable_div_zero_and_proves_guarded_div_safe() -> Result<(), String> {
        let unsafe_div = parse("fn @div_open(%x: bv32, %d: bv32) -> bv32 {
            entry: %q: bv32 = udiv %x, %d
                   ret %q
        }")?;
        let image = ReadOnlyImage::new(&[])?;
        let prep = PreparedFunction::new(Cow::Borrowed(&unsafe_div), &image, None, false)?;
        let scope = Scope::new(&prep, Limits::default());
        let divisor = &unsafe_div.blocks[0].insts[0].args[1];
        let Verdict::Witnessed(w) = assert_before(&scope, Site::Inst(BlockId(0), 0), divisor, Cmp::Ne, Rhs::constant(0))?
            else { panic!("expected concrete div0 witness"); };
        assert_eq!(w.params[1].low_u64(), 0);

        let safe_div = parse("fn @div_guarded(%x: bv32, %d: bv32) -> bv32 {
            entry: %ok: bv1 = ne %d, 0:bv32
                   br_if %ok, body, zero
            body:  %q: bv32 = udiv %x, %d
                   ret %q
            zero:  ret 0:bv32
        }")?;
        let prep = PreparedFunction::new(Cow::Borrowed(&safe_div), &image, None, false)?;
        let scope = Scope::new(&prep, Limits::default());
        let divisor = &safe_div.blocks[1].insts[0].args[1];
        assert_eq!(assert_before(&scope, Site::Inst(BlockId(1), 0), divisor, Cmp::Ne, Rhs::constant(0))?, Verdict::Proved);
        Ok(())
    }
}
