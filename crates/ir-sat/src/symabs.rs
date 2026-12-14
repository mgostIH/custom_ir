//! Bounded symbolic abstraction of a scalar at a block terminator.
use ir_analysis::value::AbsVal;
use ir_core::{ast::{BlockId, Operand}, provenance::Site};
use ir_eval::Executable;
use sat_smt::{Model, Term, Terms};

use crate::{
    check::{Scope, induction, replay::Observation},
    path::{self, Encode, Projection, Unknown, query::{Answer, Queries}},
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Status {
    /// Value analysis or an UNSAT projection proves the terminator unreachable.
    Unreachable,
    /// No projection was built (unsupported slice/width or an encoding budget).
    NotProjected,
    /// The search stopped before certifying completion; proved outer bounds are retained.
    Partial,
    /// The bounds and known bits are optimal for the completed projection.
    Complete,
    /// Bounds certified by a cutpoint overapproximation, not concrete optimality.
    /// A solver limit may have stopped further refinement; no witnesses are supplied.
    OuterOnly,
}

/// How the base facts were supplemented by a symbolic projection.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ProjectionOrigin {
    None,
    BoundedPath,
    CutpointInduction,
}

/// What excluded every path to the observation. The projection origin
/// distinguishes bounded-path proofs from inductive proofs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Unreachability {
    ValueAnalysis,
    StructuralContradiction,
    Unsat,
}

/// The two sides of a single abstraction query, with its proof status.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Report {
    /// Always a sound refinement of the input facts; `None` only for proved unreachability.
    pub outer: Option<AbsVal>,
    /// Distinct reachable values, encoded as unsigned bit patterns of the operand width.
    /// Empty if no concrete model has been replayed. Not an exhaustive enumeration.
    pub witnesses: Vec<u64>,
    pub status: Status,
    /// Solver calls charged to this query family.
    pub calls: usize,
    /// Whether an exact projection was built. Inexact SAT models are never reported as witnesses.
    pub projection_exact: bool,
    pub projection_origin: ProjectionOrigin,
    /// Word-level reasoning tightened the baseline without an UNSAT probe.
    pub structural_refinement: bool,
    /// An UNSAT probe contributed to the reported bounds or known bits.
    pub unsat_refinement: bool,
    pub unreachability: Option<Unreachability>,
    /// Why the projection or its refinement stopped, if limited.
    pub stopped: Option<Unknown>,
}

/// Prove known bits and inclusive unsigned and signed bounds for `target` at
/// the terminator of `at` under the prepared subject's memory contracts.
/// `target` must be in scope at the terminator. Widths above 64 retain their
/// input facts without building a projection.
///
/// SAT supplies witnesses; UNSAT rules out bit values and intervals. An
/// inexact projection can still prove outer bounds and unreachability, but its
/// models need not describe concrete executions. Limits never imply UNSAT.
pub fn tighten(
    scope: &Scope<'_, '_>,
    at: BlockId,
    target: &Operand,
) -> Result<Report, String> {
    let (f, facts, limits) = (scope.function(), scope.facts(), scope.limits());
    if f.blocks.get(at.0 as usize).is_none() {
        return Err("symbolic abstraction block does not exist".into());
    }
    let mut report = Report {
        outer: None,
        witnesses: Vec::new(),
        status: Status::Unreachable,
        calls: 0,
        projection_exact: false,
        projection_origin: ProjectionOrigin::None,
        structural_refinement: false,
        unsat_refinement: false,
        unreachability: None,
        stopped: None,
    };
    if !facts.reachable(at) {
        report.unreachability = Some(Unreachability::ValueAnalysis);
        return Ok(report);
    }
    let baseline = facts
        .operand(at, target)
        .ok_or("symbolic abstraction operand is out of scope")?;
    report.outer = Some(baseline);
    report.status = Status::NotProjected;
    let width = baseline.width().bits();
    if width > 64 {
        report.stopped = Some(Unknown::Unsupported);
        return Ok(report);
    }
    let site = Site::Term(at);
    let params: Vec<_> = f.params.iter().map(|p| Operand::Value(p.id)).collect();
    let operands = [target];
    let outputs: Vec<_> = params.iter().chain(operands).collect();
    let encoded = path::encode_site(scope, site, &outputs, false, None)?;
    if matches!(encoded, Encode::Loop) {
        if !scope.entry_ranges.is_empty() {
            report.stopped = Some(Unknown::Loop);
            return Ok(report);
        }
        // A caller without a request ledger still gets exact induction costs.
        let local = path::SolverBudget::new(limits.max_calls, limits.max_ticks);
        let scope = &scope.with_solver_budget(scope.budget.unwrap_or(&local));
        let induction::ScalarProjection { mut query, guard, word } = match induction::project_scalar(scope, at, target, baseline.width())? {
            Ok(projection) => projection,
            Err((why, calls)) => {
                report.calls = calls;
                report.stopped = Some(why);
                return Ok(report);
            }
        };
        // The loop abstraction may admit states excluded by independent value
        // analysis. Intersect the two sound overapproximations before probing.
        let input_facts = domain_test(query.terms(), word, baseline);
        let guard = query.terms().and2(guard, input_facts);
        report.status = Status::OuterOnly;
        report.projection_origin = ProjectionOrigin::CutpointInduction;
        return refine(report, query, guard, word, None);
    }
    report.stopped = encoded.unknown();
    let Encode::Projected(projection) = encoded else {
        return Ok(report);
    };
    let Projection { solver, query_budget, guard, outputs, exact, entry, inputs, entry_memory, ram_reads, .. } = *projection;
    let (params, words) = outputs.split_at(params.len());
    let &[word] = words else {
        return Err("symbolic abstraction projection must have one observation".into());
    };
    report.projection_exact = exact;
    report.projection_origin = ProjectionOrigin::BoundedPath;
    let executable = (exact && limits.max_calls != 0 && limits.max_ticks != 0
        && solver.bool_value(guard) != Some(false)).then(|| Executable::new(f)).transpose()?;
    let observation = executable.as_ref().map(|executable| Observation { scope, executable, site, operands: &operands,
        entry: &entry, inputs: &inputs, memory: &entry_memory, ram_reads: &ram_reads, params, words });
    report.status = Status::Partial;
    refine(report, Queries::from_budget(solver, query_budget), guard, word, observation)
}

fn domain_test(t: &mut Terms, word: Term, domain: AbsVal) -> Term {
    let width = u32::from(domain.width().bits());
    let mask = u64::MAX >> (64 - width);
    let sign = 1u64 << (width - 1);
    let (ulo, uhi) = domain.unsigned().expect("bounded width");
    let (slo, shi) = domain.signed().expect("bounded width");
    let (zero, one) = domain.known_bits().expect("bounded width");
    let mut guard = t.tt();
    for (cmp, lhs, bound, needed) in [
        (Terms::bvule as fn(&mut Terms, Term, Term) -> Term, true, ulo, ulo != 0),
        (Terms::bvule, false, uhi, uhi != mask),
        (Terms::bvsle, true, slo as u64, slo as u64 & mask != sign),
        (Terms::bvsle, false, shi as u64, shi as u64 != sign - 1),
    ] {
        if needed {
            let bound = t.bv_u64(bound & mask, width);
            let test = if lhs { cmp(t, bound, word) } else { cmp(t, word, bound) };
            guard = t.and2(guard, test);
        }
    }
    if zero | one != 0 {
        let fixed = t.bv_u64(zero | one, width);
        let wanted = t.bv_u64(one, width);
        let actual = t.bvand(word, fixed);
        let test = t.eq(actual, wanted);
        guard = t.and2(guard, test);
    }
    guard
}

fn refine(
    mut report: Report, mut query: Queries, guard: Term, word: Term, observation: Option<Observation<'_, '_, '_>>,
) -> Result<Report, String> {
    report.calls = query.calls();
    let baseline = report.outer.expect("refinement has input facts");
    let width = baseline.width().bits();
    if query.terms().width(word) != u32::from(width) {
        return Err("symbolic abstraction projection has the wrong width".into());
    }
    if query.terms().bool_value(guard) == Some(false) {
        report.outer = None;
        report.status = Status::Unreachable;
        report.unreachability = Some(Unreachability::StructuralContradiction);
        return Ok(report);
    }

    // Statically known bits of the term are proofs even without a SAT call.
    let mask = u64::MAX >> (64 - width);
    let (zero, one) = query.terms().domain(word).map_or((0, 0), |d| (d.zeros & mask, d.ones & mask));
    let outer = if (zero | one) == 0 {
        baseline
    } else if let Some(outer) = baseline.restrict_known_bits(zero, one) {
        report.structural_refinement = outer != baseline;
        outer
    } else {
        report.outer = None;
        report.status = Status::Unreachable;
        report.unreachability = Some(Unreachability::StructuralContradiction);
        return Ok(report);
    };
    report.outer = Some(outer);
    query.begin_family(guard);
    let seed = match query.solve(&[])? {
        Answer::Sat(model) => model,
        Answer::Unsat => {
            report.outer = None;
            report.status = Status::Unreachable;
            report.unreachability = Some(Unreachability::Unsat);
            report.calls = query.calls();
            return Ok(report);
        }
        Answer::Unknown(why) => {
            report.calls = query.calls();
            report.stopped = Some(why);
            return Ok(report);
        }
    };
    let value = match projected_value(observation.as_ref(), &query, &seed, word) {
        Ok(value) => value,
        Err(why) => {
            report.stopped = Some(why);
            report.projection_exact = false;
            report.calls = query.calls();
            return Ok(report);
        }
    };
    if !outer.contains(value) {
        return Err("symbolic abstraction model contradicts input facts".into());
    }
    if observation.is_some() {
        report.witnesses.push(value);
    }
    let mut search = Search {
        word,
        outer,
        inner: AbsVal::constant(baseline.width(), value),
        observation,
        witnesses: &mut report.witnesses,
        mask,
        sign: 1 << (width - 1),
        unsat_refinement: false,
        stopped: None,
    };

    // Interleave objectives so no single endpoint consumes the remaining budget.
    'search: while search.outer != search.inner {
        if !search.probe_bit(&mut query)? {
            break;
        }
        for (signed, maximum) in [(false, false), (false, true), (true, false), (true, true)] {
            if !search.probe_bound(&mut query, signed, maximum)? {
                break 'search;
            }
        }
    }
    if report.status == Status::Partial && search.stopped.is_none() && search.outer == search.inner {
        report.status = Status::Complete;
    }
    report.stopped = search.stopped.take();
    if matches!(report.stopped, Some(Unknown::Replay(_))) {
        report.projection_exact = false;
    }
    report.outer = Some(search.outer);
    report.unsat_refinement = search.unsat_refinement;
    report.calls = query.calls();
    Ok(report)
}

struct Search<'a, 'f, 'i> {
    word: Term,
    outer: AbsVal,
    // The abstract hull of all observed models, not a set of reachable values.
    inner: AbsVal,
    observation: Option<Observation<'a, 'f, 'i>>,
    witnesses: &'a mut Vec<u64>,
    mask: u64,
    sign: u64,
    unsat_refinement: bool,
    /// Why the search stopped before the bounds met.
    stopped: Option<Unknown>,
}

fn projected_value(observation: Option<&Observation<'_, '_, '_>>, query: &Queries, model: &Model, word: Term) -> Result<u64, Unknown> {
    match observation {
        Some(observation) => Ok(observation.validate(query, model)?.values[0].low_u64()),
        None => Ok(query.value(model, word)),
    }
}

impl Search<'_, '_, '_> {
    fn observe(&mut self, query: &Queries, model: &Model) -> Result<bool, String> {
        let value = match projected_value(self.observation.as_ref(), query, model, self.word) {
            Ok(value) => value,
            Err(why) => {
                self.stopped = Some(why);
                return Ok(false);
            }
        };
        if !self.outer.contains(value) {
            return Err("symbolic abstraction model contradicts proved bounds".into());
        }
        if self.observation.is_some() {
            // Each SAT probe requests a bit or endpoint not yet witnessed.
            self.witnesses.push(value);
        }
        self.inner = self.inner.join(AbsVal::constant(self.outer.width(), value));
        Ok(true)
    }

    fn probe_bit(&mut self, query: &mut Queries) -> Result<bool, String> {
        let (outer_zero, outer_one) = self.outer.known_bits().ok_or("missing outer known bits")?;
        let (inner_zero, inner_one) = self.inner.known_bits().ok_or("missing inner known bits")?;
        let not_witnessed = (inner_zero | inner_one) & !(outer_zero | outer_one);
        if not_witnessed == 0 {
            return Ok(true);
        }
        let idx = not_witnessed.trailing_zeros();
        let bit = 1 << idx;
        let try_one = inner_zero & bit != 0;
        let t = query.terms();
        let value = t.extract(self.word, idx, idx);
        let wanted = t.bv_u64(u64::from(try_one), 1);
        let lit = t.eq(value, wanted);
        match query.solve(&[lit])? {
            Answer::Sat(model) => return self.observe(query, &model),
            Answer::Unsat => {
                let (zero, one) = if try_one { (bit, 0) } else { (0, bit) };
                self.outer = self
                    .outer
                    .restrict_known_bits(zero, one)
                    .ok_or("known-bit proof contradicted a SAT witness")?;
                self.unsat_refinement = true;
            }
            Answer::Unknown(why) => {
                self.stopped = Some(why);
                return Ok(false);
            }
        }
        Ok(true)
    }

    fn probe_bound(
        &mut self,
        query: &mut Queries,
        signed: bool,
        maximum: bool,
    ) -> Result<bool, String> {
        // XOR with the sign bit maps signed to unsigned order; complement for
        // maximization so the search below always works toward the smaller key.
        let flip = (if signed { self.sign } else { 0 }) ^ (if maximum { self.mask } else { 0 });
        let outer = endpoint(self.outer, signed, maximum, self.mask)? ^ flip;
        let inner = endpoint(self.inner, signed, maximum, self.mask)? ^ flip;
        if outer == inner {
            return Ok(true);
        }
        let split = 63 - (outer ^ inner).leading_zeros();
        // Above `split` both keys share a prefix. Try the better half of this
        // prefix: outer's bit at `split` is zero, inner's is one. Everything
        // outside the prefix on the better side was already ruled out by outer.
        let width = self.mask.count_ones();
        let pattern = outer ^ flip;
        let t = query.terms();
        let prefix = t.extract(self.word, width - 1, split);
        let wanted = t.bv_u64(pattern >> split, width - split);
        let lit = t.eq(prefix, wanted);
        match query.solve(&[lit])? {
            Answer::Sat(model) => return self.observe(query, &model),
            Answer::Unsat => {
                // The worse half starts at inner's prefix followed by zeros.
                let bound = ((inner >> split) << split) ^ flip;
                self.outer = if signed {
                    let shift = 64 - width;
                    let bound = ((bound << shift) as i64) >> shift;
                    if maximum {
                        self.outer.restrict_signed(i64::MIN, bound)
                    } else {
                        self.outer.restrict_signed(bound, i64::MAX)
                    }
                } else if maximum {
                    self.outer.restrict_unsigned(0, bound)
                } else {
                    self.outer.restrict_unsigned(bound, u64::MAX)
                }
                .ok_or("endpoint proof contradicted a SAT witness")?;
                self.unsat_refinement = true;
            }
            Answer::Unknown(why) => {
                self.stopped = Some(why);
                return Ok(false);
            }
        }
        Ok(true)
    }
}

fn endpoint(value: AbsVal, signed: bool, maximum: bool, mask: u64) -> Result<u64, &'static str> {
    if signed {
        let (lo, hi) = value.signed().ok_or("missing signed interval")?;
        Ok((if maximum { hi } else { lo }) as u64 & mask)
    } else {
        let (lo, hi) = value.unsigned().ok_or("missing unsigned interval")?;
        Ok(if maximum { hi } else { lo })
    }
}
