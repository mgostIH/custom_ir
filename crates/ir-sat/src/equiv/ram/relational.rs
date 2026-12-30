//! RAM adapter for `crate::proof`. The executor owns the live machine state,
//! response tape and observations. The kernel checks the factored product,
//! segment coverage, preservation and non-vacuity. Candidate discovery and
//! replay are not proof rules.
use std::collections::HashSet;

use super::*;
use crate::compare::{CompareStats, Contract, Divergence, Observe, ProjectionPart, Proof, SEGMENT_WORK, Verdict, first_difference};
use crate::proof::{self, Cut, Discharge, Goal, Product, Segment};

mod align;
pub(crate) mod differential;
pub(crate) mod io;
mod predicates;
mod stream;
pub use stream::{StreamSchedule, compare_stream};
pub(super) use stream::StreamFrontier;
mod strides;

use align::{Alignment, ScheduleCtx, align_entries};
use predicates::{Pred, apply_subst, candidates, find_root, union_cut};
use strides::{Distance, Pair};

/// Keep small sums independent of the grouping chosen by an unroller.
/// Integer addition is associative modulo the word width. Bound flattening
/// even for shared DAGs such as `x+x`, and leave larger sums to the solver.
pub(super) fn add(s: &mut Terms, a: Term, b: Term) -> Term {
    use sat_smt::Kind;
    if (s.kind(a) != Kind::BvAdd && s.kind(b) != Kind::BvAdd)
        || s.bv_value(a).is_some() || s.bv_value(b).is_some()
    {
        return s.bvadd(a, b);
    }
    let mut args = [a; 8];
    args[1] = b;
    let (mut n, mut i) = (2, 0);
    while i < n {
        if s.kind(args[i]) == Kind::BvAdd {
            let terms = s.args(args[i]);
            if n + terms.len() - 1 > args.len() { return s.bvadd(a, b); }
            args[i] = terms[0];
            args[n..n + terms.len() - 1].copy_from_slice(&terms[1..]);
            n += terms.len() - 1;
        } else {
            i += 1;
        }
    }
    let args = &mut args[..n];
    args.sort_unstable_by_key(|&t| (s.bv_value(t).is_some(), t));
    args[1..].iter().fold(args[0], |sum, &t| s.bvadd(sum, t))
}

pub(crate) fn header(f: &Function) -> Result<Option<usize>, ()> {
    let ranks = rpo_ranks(f);
    let mut cut = None;
    for (from, block) in f.blocks.iter().enumerate() {
        if ranks[from] == f.blocks.len() { continue; }
        for edge in block.term.edges() {
            let to = edge.block.0 as usize;
            if back_edge(&ranks, from, to) && cut.replace(to).is_some_and(|prior| prior != to) { return Err(()); }
        }
    }
    Ok(cut)
}

/// Joint entry bank for both shared-property and direct comparison.
pub fn register_widths(fs: [&Function; 2]) -> Result<BTreeMap<RegId, Width>, String> {
    let mut bank = BTreeMap::new();
    for f in fs { registers(f, &mut bank).map_err(|e| format!("contract: {e}"))?; }
    Ok(bank)
}

/// Register planning is shared across schedules; no solver terms or models are.
struct EnginePlan<'a> {
    fs: [&'a Function; 2],
    contract: &'a Contract<'a>,
    bank: BTreeMap<RegId, Width>,
    config: Config,
    stats: &'a mut CompareStats,
}

/// Concrete witnesses and symbolic comparisons must bind the same owners and
/// ABI register widths before either accepts an entry state.
fn comparison_bank(fs: [&Function; 2], c: &Contract) -> Result<BTreeMap<RegId, Width>, String> {
    let mut bank = register_widths(fs)?;
    plan_registers(fs, c.calls, c.sides.each_ref().map(|side| receipt::RamHost::Comparison(c, side)), &mut bank)?;
    for (&id, &width) in &c.entry_widths {
        if bank.insert(id, width).is_some_and(|w| w != width) {
            return Err(format!("contract: reg{} disagrees with ABI width", id.0));
        }
    }
    if let Some(domain) = c.disjoint_io { io::plan(fs, c, domain, &mut bank)?; }
    if let Some(id) = c.registers.iter().find(|id| !bank.contains_key(id)) {
        return Err(format!("contract: reg{} has no declared width", id.0));
    }
    if let Some(stack) = c.private_stack
        && (!bank.contains_key(&stack.sp) || !stack.alignment.is_power_of_two() || c.entry_stack_residue >= stack.alignment)
    {
        return Err("contract: expected a declared SP, power-of-two alignment, and residue < alignment".into());
    }
    Ok(bank)
}

impl<'a> EnginePlan<'a> {
    fn new(fs: [&'a Function; 2], c: &'a Contract<'a>, stats: &'a mut CompareStats) -> Result<Self, String> {
        let bank = comparison_bank(fs, c)?;
        Ok(Self { fs, contract: c, bank, config: Config::default(), stats })
    }

    /// Only term declarations precede accounting. Private-stack admission
    /// already runs a SAT query and can exhaust a retry before `run` starts.
    fn with_engine<E: From<RamError>>(
        &mut self, remaining: &mut RamLimits, tick_cap: Option<u64>,
        run: impl FnOnce(&mut Engine<'a>, RamLimits) -> Result<Verdict, E>,
    ) -> Result<Verdict, E> {
        let c = self.contract;
        let mut limits = *remaining;
        if let Some(cap) = tick_cap { limits.max_ticks = limits.max_ticks.min(cap); }
        let config = Config { tick_limit: Some(limits.max_ticks), gate_limit: limits.max_gates, ..self.config.clone() };
        let mut e = Engine::new_with_residue(
            Solver::with_config(config), self.fs[0], &self.bank, c.private_stack, c.entry_stack_residue,
        ).map_err(|why| RamFailure::Contract.error(why))?;
        let result = admit_domain(&mut e, c).map_err(E::from).and_then(|()| run(&mut e, limits));
        let gates = debit_solver(remaining, &e.s);
        self.stats.record(&e.roms, gates);
        let part = if matches!(result, Ok(Verdict::Equivalent(_) | Verdict::Divergent(_))) {
            ProjectionPart::All
        } else {
            ProjectionPart::Attempts
        };
        self.stats.projection_telemetry.merge(&e.projections, part);
        result
    }
}

fn admit_domain(e: &mut Engine<'_>, c: &Contract) -> Result<(), RamError> {
    // Visibility only: even an arbitrary computed address can alias a frame slot.
    e.deps = None;
    e.canonical_48 = c.canonical_48;
    e.force_original = c.force_original;
    if let Some(domain) = c.disjoint_io { return io::admit(e, c, domain); }
    for (&id, &bits) in &c.zero_extend {
        let Some(&word) = e.initial.get(&id) else { return Err(RamFailure::Contract.error(format!("contract: unknown reg{}", id.0))); };
        let width = e.s.width(word);
        if bits == 0 || u32::from(bits) >= width {
            return Err(RamFailure::Contract.error(format!("contract: zero-extension source must be narrower than reg{} ({width} bits)", id.0)));
        }
        let high = e.s.extract(word, width - 1, bits.into());
        let zero = e.s.bv_zero(width - u32::from(bits));
        let extended = e.s.eq(high, zero);
        e.domain = e.s.and2(e.domain, extended);
    }
    if let Some((lo, _, sp)) = e.window {
        let s = &mut e.s;
        let sp = low(s, sp, 64);
        let last = s.bv_u64(u64::MAX - 7, 64);
        let room = s.bvuge(last, sp);
        e.domain = s.and2(e.domain, room);
        let seven = s.bv_u64(7, 64);
        let top = s.bvadd(sp, seven);
        if c.canonical_48 || c.canonical_stack {
            let canonical = canonical_interval(s, lo, top);
            e.domain = s.and2(e.domain, canonical);
        }
        // Reserve the entire disjointness scan before building any span
        // constraints. A truncated conjunction would weaken the stack contract.
        if c.sides.iter().map(Side::span_count).sum::<usize>() > SEGMENT_WORK {
            return Err(RamFailure::DomainBudget.error("stack disjointness work budget exhausted"));
        }
        for (start, end) in c.sides.iter().flat_map(Side::ranges) {
            let start = s.bv_u64(start, 64);
            let end = s.bv_u64(end, 64);
            let below = s.bvult(top, start);
            let above = s.bvult(end, lo);
            let outside = s.or2(below, above);
            e.domain = s.and2(e.domain, outside);
            if s.over_limit() { return Err(RamFailure::SolverBudget.error(SOLVER_TERM_BUDGET)); }
        }
        if solve(s, &[e.domain])?.is_none() { return Err(RamFailure::Contract.error("contract: empty stack domain")); }
    }
    Ok(())
}

fn solver_error(reason: sat_smt::Reason) -> RamError {
    if reason == sat_smt::Reason::TermLimit {
        return RamFailure::SolverBudget.error(SOLVER_TERM_BUDGET);
    }
    RamFailure::solver(&reason).error(format!("solver inconclusive: {reason}"))
}

pub(crate) fn solve(s: &mut Solver, assumptions: &[Term]) -> Result<Option<Model>, RamError> {
    proof::query(s, assumptions).map_err(solver_error)
}

impl<'a> Engine<'a> {
    /// Count work even on an early error. The caller keeps decisions with
    /// the candidate that produced them, not with the shared solver.
    fn stage_projections<T>(&mut self, run: impl FnOnce(&mut Self) -> T) -> (T, ProjectionTelemetry) {
        let parent = std::mem::take(&mut self.projections);
        let result = run(self);
        let staged = std::mem::replace(&mut self.projections, parent);
        self.projections.merge(&staged, ProjectionPart::Attempts);
        (result, staged)
    }

    fn run_one(
        &mut self,
        f: &Function,
        c: &'a Contract<'a>,
        limits: RamLimits,
        cut: Option<(usize, usize)>,
        start: Option<State>,
        side_index: usize,
    ) -> Result<Summary, RamError> {
        self.run_id = side_index;
        let segment = self.segment(f, limits, cut, start, Some(&c.sides[side_index]), c.calls[side_index]);
        // A path may fail before the executor's next work check. Never
        // propagate that as a state-local failure with a full term store.
        if self.s.over_limit() { return Err(RamFailure::SolverBudget.error(SOLVER_TERM_BUDGET)); }
        let mut out = segment?;
        if let Some(pair) = self.io {
            io::project(self, pair[side_index], &mut out);
            return Ok(out);
        }
        out.registers = self.initial.keys().zip(&out.registers)
            .filter_map(|(id, &t)| c.registers.contains(id).then_some(t)).collect();
        if c.observe != Observe::Ram { out.memory = self.memory; }
        if c.observe == Observe::Return {
            let hidden = self.s.bv_zero(64);
            for (present, event) in &mut out.events {
                let notified = unequal(&mut self.s, event.notification, hidden);
                *present = self.s.and2(*present, notified);
                event.tag = event.notification;
                event.values.clear();
                event.ram = self.memory;
            }
        }
        Ok(out)
    }

    fn pair(
        &mut self,
        fs: [&Function; 2],
        c: &'a Contract<'a>,
        limits: RamLimits,
        cuts: Option<[(usize, usize); 2]>,
        starts: [Option<State>; 2],
    ) -> Result<[Summary; 2], RamError> {
        let [a, b] = starts;
        Ok([
            self.run_one(fs[0], c, limits, cuts.map(|h| h[0]), a, 0)?,
            self.run_one(fs[1], c, limits, cuts.map(|h| h[1]), b, 1)?,
        ])
    }

    fn require_domain(&mut self, extra: &[Term]) -> Result<(), RamError> {
        if !self.canonical_48 { return Ok(()); }
        let mut conj = Vec::with_capacity(2 + extra.len());
        conj.push(self.domain);
        conj.extend(self.outside_image);
        conj.extend_from_slice(extra);
        if solve(&mut self.s, &conj)?.is_none() {
            return Err(RamFailure::Contract.error("contract: no joint canonical execution"));
        }
        Ok(())
    }

    fn obligations(
        &mut self, domain: Term, sides: &[Summary; 2], c: &Contract, diff: fn(&mut Terms, Term, Term) -> Term,
    ) -> Segment {
        let s = &mut self.s;
        let [l, r] = sides;
        let different = engine_difference(s, l, r, self.window, diff);
        let frontiers = sides.each_ref().map(|side| proof::Frontier {
            exit: side.covered, clipped: side.clipped, cut: side.cut.as_ref().map(|x| x.path),
        });
        let mut segment = Segment::product(s, domain, frontiers, different);
        if let (Some(a), Some(b)) = (&l.cut, &r.cut) {
            // Even when requests are hidden, the next response ordinal must align.
            if a.events.len() != b.events.len() { segment.reject(Goal::Alignment, a.path); }
            for (i, (x, y)) in a.events.iter().zip(&b.events).enumerate() {
                let event = if c.observe == Observe::Return {
                    unequal(s, x.notification, y.notification)
                } else {
                    let tag = unequal(s, x.tag, y.tag);
                    let args = x.values_differ(s, y);
                    let ram = visible_difference(s, x.ram, y.ram, self.window, &format!("cut_ram{i}"));
                    s.or(&[tag, args, ram])
                };
                segment.reject(Goal::Alignment, s.and2(a.path, event));
            }
        }
        segment
    }

    fn entry_model(&mut self, sides: &[Summary; 2], c: &Contract) -> Result<Option<Model>, RamError> {
        self.obligations(self.domain, sides, c, unequal).entry_model(&mut self.s).map_err(solver_error)
    }
}

// The comparison host supplies flat byte RAM and non-mutating input reads.
// Do not license fault-free loads or assume any register values. Only take
// a finite expansion: a widened loop still needs the ordinary path bound.
fn expand(f: &Function, sp: Option<RegId>, limits: RamLimits) -> Result<Option<Function>, String> {
    use ir_passes::specialize::{Budget, Closed};
    if matches!(header(f), Ok(None)) { return Ok(None); }
    let mut budget = Budget::default();
    budget.max_blocks = budget.max_blocks.min(limits.max_states);
    budget.max_visits_per_block = budget.max_visits_per_block.min(limits.max_blocks);
    let residual = ir_passes::specialize(ir_passes::SpecializationInput { function: f, source: &Default::default(), bindings: &BTreeMap::new(), image: &ir_passes::ReadOnlyImage::new(&[])?, budget, calls: Some((Closed { stack_pointer: sp, ..Closed::default() }, &mut |_, _| None)) }, &ir_passes::ObservationContract::canonical(ir_passes::MemoryContract::PreciseFaults, ir_passes::HostBus::GenericBus))?;
    Ok((!residual.stats.budget_hit && matches!(header(&residual.function), Ok(None))).then_some(residual.function))
}

pub(crate) fn complete(
    fs: [&Function; 2], c: &Contract, mut limits: RamLimits, loops: bool, stats: &mut CompareStats,
) -> Result<Verdict, RamError> {
    let mut plan = EnginePlan::new(fs, c, stats).map_err(|why| RamFailure::Contract.error(why))?;
    plan.with_engine(&mut limits, None, |e, limits| {
        // Keep the original joint entry bank and replay both original functions,
        // even if specialization removes a register read or a branch.
        let sp = c.private_stack.map(|p| p.sp).filter(|r| e.s.width(e.initial[r]) == 64);
        // Specialization would renumber the original call sites and break ownership.
        let expanded = if loops && c.calls.iter().all(Option::is_none) {
            [expand(fs[0], sp, limits)?, expand(fs[1], sp, limits)?]
        } else { [None, None] };
        let bodies = std::array::from_fn(|i| expanded[i].as_ref().unwrap_or(fs[i]));
        let sides = e.pair(bodies, c, limits, None, [None, None])?;
        let [l, r] = &sides;
        let segment = e.obligations(e.domain, &sides, c, unequal);
        let Some(mut model) = segment.entry_model(&mut e.s).map_err(solver_error)? else {
            e.require_domain(&[l.covered, r.covered])?;
            let proof = if expanded.iter().any(Option::is_some) {
                Proof::Specialized { residual_blocks: expanded.each_ref().map(|f| f.as_ref().map(|f| f.blocks.len())) }
            } else { Proof::Complete };
            return Ok(Verdict::Equivalent(proof));
        };
        if [l.covered, r.covered].iter().any(|&t| model.eval_bool(&e.s, t) != Some(true)) {
            // A clipped path is not a counterexample. Look for an actual mismatch on
            // the paths both sides finished, never infer equivalence from this query.
            let bad = segment.violation(&mut e.s);
            model = solve(&mut e.s, &[e.domain, bad, l.covered, r.covered])?
                .ok_or_else(|| {
                    if c.disjoint_io.is_some() && [l.clipped, r.clipped].iter().all(|&x| is_false(&e.s, x)) {
                        RamFailure::Contract.error("disjoint I/O: not every path is a safe, restored ABI return")
                    } else {
                        RamFailure::SegmentBudget.error("block or state budget exhausted")
                    }
                })?;
        }
        replay(e, &model, fs, c, limits)
    })
}

fn replay(e: &Engine<'_>, model: &Model, fs: [&Function; 2], c: &Contract, limits: RamLimits) -> Result<Verdict, RamError> {
    let (replay, faults) = e.witness(model, fs, c.calls, limits, Some(c))?;
    Ok(match first_difference(c, &replay, &faults) {
        Some(first) => Verdict::Divergent(Box::new(Divergence { first, faults, replay })),
        None => Verdict::Unknown { kind: "replay", reason: "no observed difference in concrete executions".into() },
    })
}

/// Without stores or calls, an identical immutable image is one possible
/// initial byte array. Prove the stronger statement for *all* shared arrays.
/// Require a canonical-domain witness to avoid the omitted bytes. Replay
/// any proposed counterexample against the original images.
fn generalize_reads(e: &mut Engine<'_>, fs: [&Function; 2], c: &Contract) {
    let spans = c.sides[0].image.0;
    if !spans.is_empty() && spans.len() <= SEGMENT_WORK
        && c.sides.iter().all(|side| side.table.is_none())
        && c.calls.iter().all(Option::is_none)
        && c.private_stack.is_none()
        && fs.iter().flat_map(|f| &f.blocks).flat_map(|b| &b.insts).all(|i| !matches!(i.op, Op::WriteMem(_)))
        && spans.iter().try_fold(crate::compare::MAX_ROM_BYTES, |left, (_, bytes)| left.checked_sub(bytes.len())).is_some()
        && c.sides[0].image == c.sides[1].image
    {
        e.outside_image = Some(e.s.tt());
    }
}

/// Charge the same units as sat-smt. A wide operation can overshoot a
/// solver limit, but cannot spend another schedule's reserved allowance.
fn debit_solver(remaining: &mut RamLimits, s: &Solver) -> u64 {
    let gates = s.stats().gates;
    remaining.max_ticks = remaining.max_ticks.saturating_sub(proof::QueryBudget::spent(s));
    remaining.max_gates = remaining.max_gates.saturating_sub(gates);
    gates
}

/// A failed induction step is not a witness. Try the short completed paths
/// from entry (zero, one or two scalar iterations) before the full fallback.
fn short_replay(
    plan: &mut EnginePlan<'_>, remaining: &mut RamLimits, cuts: [(usize, usize); 2],
) -> Result<Verdict, RamError> {
    let (fs, c) = (plan.fs, plan.contract);
    plan.with_engine(remaining, Some(20_000_000), |e, limits| {
        generalize_reads(e, fs, c);
        let [l, r] = e.pair(fs, c, limits, Some(cuts), [None, None])?;
        if solve(&mut e.s, &[e.domain, l.covered, r.covered])?.is_none() {
            return Err("no completed short execution".into());
        }
        let diff = engine_difference(&mut e.s, &l, &r, e.window, unequal);
        let model = solve(&mut e.s, &[e.domain, l.covered, r.covered, diff])?
            .ok_or("no short counterexample")?;
        replay(e, &model, fs, c, limits)
    })
}

/// On a pointer step, first require the exits to select identical terms.
/// This stronger goal compares the control paths, not the bits of a sum or
/// CRC under unrelated guards. A mismatch cannot certify a counterexample.
fn selected_difference(s: &mut Terms, a: Term, b: Term) -> Term {
    fn visit(s: &mut Terms, a: Term, b: Term, budget: &mut usize) -> Term {
        if a == b { return s.ff(); }
        if *budget == 0 { return unequal(s, a, b); }
        for (x, y) in [(a, b), (b, a)] {
            if matches!(s.kind(x), sat_smt::Kind::Ite) {
                let [guard, yes, no] = *s.args(x) else { unreachable!("ite arity") };
                *budget -= 1;
                let yes = visit(s, yes, y, budget);
                let no = visit(s, no, y, budget);
                return s.ite(guard, yes, no);
            }
        }
        // A flag-producing arithmetic instruction may produce a differently
        // grouped sum from an equivalent pure `add`.
        let normalize = |s: &mut Terms, x| {
            if s.kind(x) == sat_smt::Kind::BvAdd && let &[a, b] = s.args(x) { add(s, a, b) } else { x }
        };
        let same = normalize(s, a) == normalize(s, b);
        if same { s.ff() } else { s.tt() }
    }
    visit(s, a, b, &mut 64)
}

fn fresh(s: &mut Terms, seed: &State, side: usize, memory: Term) -> State {
    let mut new = |name: String, term| {
        let width = s.width(term);
        s.declare_bv(&format!("cut{side}_{name}"), width)
    };
    let mut keys: Vec<_> = seed.values.keys().copied().collect();
    keys.sort_unstable();
    let values = keys.into_iter().map(|id| (id, new(format!("v{}", id.0), seed.values[&id]))).collect();
    let registers = seed.registers.iter().map(|(&id, &t)| (id, new(format!("r{}", id.0), t))).collect();
    State { path: s.tt(), registers, values, memory, sp_branched: false, events: Vec::new(), frame: None, draws: 0 }
}

type PairedCut = Cut<[State; 2], 2>;

struct StepCache {
    projections: ProjectionTelemetry,
    segment: Segment,
    again: Term,
    pre: PairedCut,
    post: Option<PairedCut>,
}

/// How far a failed execution invalidates alternatives. Work for a segment,
/// table scan or host snapshot is local to that execution, not a solver cap.
#[derive(Clone, Copy, PartialEq, Eq)]
enum FailureScope {
    State,
    Engine,
    Domain,
    Solver,
    Internal,
}

impl FailureScope {
    fn of(failure: RamFailure) -> Self {
        match failure {
            RamFailure::SegmentBudget | RamFailure::Unsupported | RamFailure::OpenControl | RamFailure::Replay => Self::State,
            RamFailure::RetainedRom => Self::Engine,
            RamFailure::Contract | RamFailure::DomainBudget => Self::Domain,
            RamFailure::SolverBudget | RamFailure::SolverIncomplete => Self::Solver,
            RamFailure::SolverInternal => Self::Internal,
        }
    }

    fn permits_fresh_execution(self) -> bool {
        matches!(self, Self::State | Self::Engine)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Retry {
    None,
    /// A fallback-local uncoupled 1:1 step-construction error.
    Phased,
    /// The core cut admitted an unsupported path or failed the step miter.
    Sampled,
}

struct AlignFailure {
    failure: RamFailure,
    reason: String,
    scope: FailureScope,
    retry: Retry,
}

impl From<RamError> for AlignFailure {
    fn from(error: RamError) -> Self {
        Self {
            failure: error.failure,
            scope: FailureScope::of(error.failure),
            reason: error.reason,
            retry: Retry::None,
        }
    }
}

impl From<&str> for AlignFailure {
    fn from(reason: &str) -> Self {
        Self::from(RamError::from(reason))
    }
}

impl AlignFailure {
    /// Stronger coupling can exclude a path the weaker cut admitted.
    fn step(error: RamError, retry: Retry) -> Self {
        let mut failure = Self::from(error);
        if failure.scope.permits_fresh_execution() { failure.retry = retry; }
        failure
    }
}

fn induct_schedule<'a>(e: &mut Engine<'a>, ctx: &ScheduleCtx<'a>) -> Result<Verdict, AlignFailure> {
    let ScheduleCtx { fs, headers, contract: c, limits, .. } = *ctx;
    let product = Product::new(fs, headers, ctx.strides)
        .map_err(|why| RamFailure::Unsupported.error(format!("invalid cut product: {why:?}")))?;
    if ctx.pointers.is_some() { generalize_reads(e, fs, c); }
    let mut entry = e.pair(fs, c, limits, Some(product.entry()), [None, None])?;
    let alignments = if let Some(pair) = ctx.pointers {
        align::advance_entry(e, ctx, &mut entry, pair.scalar.side, true, None)?;
        if let Some(model) = e.entry_model(&entry, c)? {
            // A completed short exit (e.g. a missing one-byte tail) is
            // already an entry countermodel. Do not solve it a second time.
            if entry.iter().all(|side| model.eval_bool(&e.s, side.covered) == Some(true))
                && let Ok(v @ Verdict::Divergent(_)) = replay(e, &model, fs, c, limits)
            {
                return Ok(v);
            }
            return Err("entry segments did not align".into());
        }
        vec![Alignment::direct(e.domain, entry)]
    } else {
        align_entries(e, ctx, entry)?
    };
    let mut last_err = None;
    for Alignment { domain, entry, projections } in alignments {
        e.domain = domain;
        e.responses.reset_cut();
        match induct_aligned(e, ctx, &product, domain, entry) {
            Ok(proof) => {
                e.projections.merge(&projections, ProjectionPart::Decisions);
                return Ok(Verdict::Equivalent(proof));
            }
            Err(err) => {
                // Other alignments share this solver and retained ROM.
                if err.scope != FailureScope::State { return Err(err); }
                if last_err.is_none() || err.retry == Retry::Sampled {
                    last_err = Some(err);
                }
            }
        }
    }
    Err(last_err.unwrap_or_else(|| "entry segments did not align".into()))
}

/// Missing slots cannot participate in a proof. Keep failures in predicate
/// order so a countermodel can prune the vector without a second index.
fn failure_terms(s: &mut Terms, facts: &mut Vec<Pred>, states: &[State; 2]) -> Vec<Term> {
    let mut failures = Vec::with_capacity(facts.len());
    facts.retain(|p| {
        let Some(t) = p.fails(s, states) else { return false };
        failures.push(t);
        true
    });
    failures
}

fn refine(s: &Terms, facts: &mut Vec<Pred>, failures: Vec<Term>, model: &Model) -> bool {
    let before = facts.len();
    let mut failures = failures.into_iter();
    let mut eval = model.evaluator(s);
    facts.retain(|_| eval.eval_bool(failures.next().expect("one failure per predicate")) == Some(false));
    facts.len() < before
}

/// Build both strides and any scalar tail as one speculative execution.
fn step_segments<'a>(
    e: &mut Engine<'a>, ctx: &ScheduleCtx<'a>, product: &Product<2>, paths: [Term; 2], cut: &PairedCut, retry: Retry,
) -> Result<[Summary; 2], AlignFailure> {
    let ScheduleCtx { fs, strides, contract, limits, pointers, .. } = *ctx;
    let pre = &cut.live;
    let mut step = e.pair(fs, contract, limits, Some(product.resume(cut)), pre.clone().map(Some))
        .map_err(|why| AlignFailure::step(why, retry))?;
    if strides == [1, 1] { return Ok(step); }
    let two = usize::from(strides[0] == 1);
    let one = 1 - two;
    if let Some(base_cut) = step[two].cut.clone()
        && !is_false(&e.s, step[one].covered)
    {
        let adv_path = e.s.and2(base_cut.path, step[one].covered);
        if !is_false(&e.s, adv_path)
            && (pointers.is_some() || solve(&mut e.s, &[e.domain, paths[0], paths[1], adv_path])?.is_some())
        {
            // Finish the scalar tail on the same step response tape.
            let not_exit = e.s.not(step[one].covered);
            let stay_path = e.s.and2(base_cut.path, not_exit);
            step[two].cut = (!is_false(&e.s, stay_path)).then(|| {
                let mut stay = base_cut.clone();
                stay.path = stay_path;
                stay
            });
            let mut adv = base_cut;
            adv.path = adv_path;
            // Substitute the peer endpoint only after proving equality on
            // this entire path, independently of residual facts.
            if let Some(pair) = pointers
                && let Some(cur) = adv.values.get_mut(&pair.scalar.cur)
                && let Some(&end) = pre[one].values.get(&pair.unrolled.end)
                && e.s.width(*cur) == e.s.width(end)
            {
                let different = unequal(&mut e.s, *cur, end);
                if solve(&mut e.s, &[e.domain, paths[0], paths[1], adv_path, different])?.is_none() {
                    *cur = end;
                }
            }
            ctx.finish_tail(e, &mut step[two], adv, two)
                .map_err(|why| AlignFailure::step(why, retry))?;
        }
    }
    Ok(step)
}

fn induct_aligned<'a>(
    e: &mut Engine<'a>,
    ctx: &ScheduleCtx<'a>,
    product: &Product<2>,
    base_domain: Term,
    aligned: [Summary; 2],
) -> Result<Proof, AlignFailure> {
    let ScheduleCtx { fs, headers, strides, contract: c, pointers, .. } = *ctx;
    let sample = match aligned.each_ref().map(|x| x.cut.as_ref()) {
        [Some(a), Some(b)] => {
            let cut_both = e.s.and2(a.path, b.path);
            solve(&mut e.s, &[base_domain, cut_both])?
        }
        _ => None,
    };
    let Some(sample) = sample else {
        e.require_domain(&[aligned[0].covered, aligned[1].covered])?;
        return Ok(Proof::Complete);
    };
    let [Some(a), Some(b)] = aligned.map(|x| x.cut) else {
        return Err("missing paired cut".into());
    };
    let seeds = [a, b];
    let [a, b] = &seeds;
    let entry_domain = e.s.and2(base_domain, a.path);
    let entry_domain = e.s.and2(entry_domain, b.path);
    // At a cut we need public equality, not identical spill slots. One arbitrary
    // array plus arbitrary right-hand frame bytes represents every such pair.
    // Re-establish the same relation at each backedge, including aliasing stores.
    let hide = e.window.filter(|&(_, size, _)| size <= 256 && size != 0
        && fs.into_iter().chain(c.calls.into_iter().flatten().flat_map(RamPlan::functions))
            .any(|f| f.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op, Op::WriteMem(_)))));
    // An arbitrary shared array would forget the root's original return
    // token. Use the existing stronger per-side preservation obligation
    // for stack-return machines, including any preheader CALL stores.
    let coupled = if c.calls.iter().flatten().any(|plan| plan.root_stack().is_some()) {
        false
    } else if a.memory == b.memory {
        true
    } else if hide.is_some() || strides != [1, 1] {
        let diff = visible_difference(&mut e.s, a.memory, b.memory, hide, "entry_ram");
        solve(&mut e.s, &[entry_domain, diff])?.is_none()
    } else {
        false
    };
    let memory = if coupled {
        let s = &mut e.s;
        let shared = s.declare_array("cut_memory", 64, 8);
        let mut right = shared;
        if let Some((lo, size, _)) = hide {
            reserve_byte_stores(s, size)?;
            for i in 0..size {
                let offset = s.bv_u64(i, 64);
                let address = s.bvadd(lo, offset);
                let byte = s.declare_bv(&format!("frame{i}"), 8);
                right = s.store(right, address, byte);
            }
        }
        [shared, right]
    } else {
        // Distinct entry images may instead be preserved in full.
        [a.memory, b.memory]
    };
    let (mut facts, can_sample) = candidates(&mut e.s, &seeds, &sample, ctx);
    // Prove every candidate predicate on all aligned entry-cut executions first.
    let mut base_proved = false;
    for _ in 0..64 {
        let base_fails = failure_terms(&mut e.s, &mut facts, &seeds);
        let any_fail = e.s.or(&base_fails);
        let Some(model) = solve(&mut e.s, &[entry_domain, any_fail])? else {
            base_proved = true;
            break;
        };
        if !refine(&e.s, &mut facts, base_fails, &model) {
            return Err("entry candidate refinement stalled".into());
        }
    }
    if !base_proved {
        return Err("entry candidate refinement budget exhausted".into());
    }

    let pre = [fresh(&mut e.s, a, 0, memory[0]), fresh(&mut e.s, b, 1, memory[1])];
    let mut cut_terms = HashSet::new();
    for state in &pre {
        cut_terms.extend(state.registers.values().copied());
        cut_terms.extend(state.values.values().copied());
    }
    let weak_cut = if can_sample { Retry::Sampled } else { Retry::None };
    let mut prev_subst: Option<Vec<(Term, Term)>> = None;
    let mut pair_runs = 0usize;
    let mut uncoupled = false;
    let mut uncoupled_iters = 0usize;
    let mut cached: Option<StepCache> = None;
    let entry_outside = e.outside_image;
    // Houdini with sound equality coupling: surviving same-width `Eq`/`Const`
    // predicates share one canonical `Term` across both sides so GF(2)-linear
    // recurrences cancel directly, while every equality stays in `fails` and
    // broken equalities are dropped and uncoupled on the next iteration.
    // For 1:1 schedules, once 16 coupled rebuilds are exhausted, fall back to
    // one uncoupled step run with up to 32 Houdini rounds (pre-81B semantics).
    for _ in 0..64 {
        let mut parent = HashMap::<Term, Term>::new();
        let mut residual = Vec::<Pred>::new();
        let mut subst = Vec::<(Term, Term)>::new();
        if uncoupled {
            residual.clone_from(&facts);
        } else {
            for &pred in &facts {
                if let Some((ta, tb)) = pred.coupling_pair(&e.s, &pre) {
                    if !union_cut(&mut parent, &cut_terms, ta, tb) {
                        residual.push(pred);
                    }
                } else {
                    residual.push(pred);
                }
            }
            subst = cut_terms.iter().copied()
                .filter_map(|t| {
                    let r = find_root(&mut parent, t);
                    (r != t).then_some((t, r))
                })
                .collect();
            subst.sort_unstable();
        }
        if !uncoupled && prev_subst.as_ref() != Some(&subst) && pair_runs >= 16 {
            if strides == [1, 1] {
                uncoupled = true;
                parent.clear();
                residual.clone_from(&facts);
                subst.clear();
            } else {
                return Err("induction coupling budget exhausted".into());
            }
        }
        if uncoupled {
            uncoupled_iters += 1;
            if uncoupled_iters > 32 {
                return Err("induction refinement budget exhausted".into());
            }
        }
        if prev_subst.as_ref() != Some(&subst) {
            if !uncoupled {
                pair_runs += 1;
            }
            let pre_coupled = product.cut([apply_subst(&pre[0], &mut parent), apply_subst(&pre[1], &mut parent)]);
            // Reset domain and cut responses before each step build so earlier
            // dropped equalities cannot constrain a wider later step domain.
            e.domain = base_domain;
            e.outside_image = entry_outside;
            e.responses.reset_cut();
            let retry = if uncoupled { Retry::Phased } else { weak_cut };
            let (step, projections) = e.stage_projections(|e| step_segments(e, ctx, product, [a.path, b.path], &pre_coupled, retry));
            let step = step?;
            let step_domain = e.s.and2(e.domain, a.path);
            let step_domain = e.s.and2(step_domain, b.path);
            let mut segment = e.obligations(step_domain, &step, c, if pointers.is_some() { selected_difference } else { unequal });
            let mut again = e.s.ff();
            let post_cuts = if let [Some(l), Some(r)] = step.map(|x| x.cut) {
                again = e.s.and2(l.path, r.path);
                let changed = if coupled {
                    visible_difference(&mut e.s, l.memory, r.memory, hide, "next_ram")
                } else {
                    let left = visible_difference(&mut e.s, a.memory, l.memory, None, "next_left");
                    let right = visible_difference(&mut e.s, b.memory, r.memory, None, "next_right");
                    e.s.or2(left, right)
                };
                segment.reject(Goal::Frame, e.s.and2(again, changed));
                Some(product.cut([l, r]))
            } else {
                None
            };
            prev_subst = Some(subst);
            cached = Some(StepCache { projections, segment, again, pre: pre_coupled, post: post_cuts });
        }
        let StepCache { projections, segment, again, pre: pre_coupled, post: post_cuts } =
            cached.as_ref().expect("step built");
        let before = facts.len();
        let fail_terms = post_cuts.as_ref().map_or_else(Vec::new, |post| failure_terms(&mut e.s, &mut facts, &post.live));
        // A missing post slot may invalidate a substitution used for this step.
        if facts.len() != before { continue; }
        let hyp_terms: Vec<Term> = residual.iter()
            .filter_map(|p| p.holds(&mut e.s, &pre_coupled.live))
            .collect();
        let hypothesis = e.s.and(&hyp_terms);
        if let Some(model) = segment.preservation(&mut e.s, hypothesis, *again, &fail_terms).map_err(solver_error)? {
            if !refine(&e.s, &mut facts, fail_terms, &model) {
                return Err("induction refinement stalled".into());
            }
            continue;
        }
        // Positive quotas establish matched progress, not termination or
        // multi-iteration canonical-trace existence from entry.
        let witness = e.outside_image.filter(|_| e.canonical_48).unwrap_or_else(|| e.s.tt());
        match segment.discharge(&mut e.s, hypothesis, witness, proof::QueryBudget::default()).map_err(solver_error)? {
            Discharge::Empty => return Err(RamFailure::Contract.error("contract: empty paired step domain").into()),
            Discharge::Refuted => return Err(AlignFailure::step("paired cut, memory or exit relation not inductive".into(), weak_cut)),
            Discharge::Established => {
                let proof = if strides == [1, 1] {
                    Proof::Lockstep { headers, equalities: facts.len() }
                } else {
                    Proof::PhasedLockstep { headers, strides, equalities: facts.len() }
                };
                e.projections.merge(projections, ProjectionPart::Decisions);
                return Ok(proof);
            }
        }
    }
    Err("induction refinement budget exhausted".into())
}

/// A hint, any fresh sampled pass, and a short replay own one allowance.
/// Return only unspent gates and ticks, even on an early admission failure.
fn try_schedule(
    plan: &mut EnginePlan<'_>, headers: [usize; 2], strides: [usize; 2], pointers: Option<Pair>, remaining: &mut RamLimits,
) -> Result<Verdict, AlignFailure> {
    let mut allowance = *remaining;
    if pointers.is_some() {
        // A single wide operation may overshoot this local allowance. Never
        // let that consume the half reserved for the 1:1 schedule.
        allowance.max_ticks /= 2;
        allowance.max_gates /= 2;
    }
    let mut budget = allowance;
    let (fs, contract) = (plan.fs, plan.contract);
    let mut attempt = |budget: &mut RamLimits, sampled| {
        plan.with_engine(budget, None, |e, limits| {
            let ctx = ScheduleCtx { fs, headers, strides, contract, limits, pointers, sampled };
            induct_schedule(e, &ctx)
        })
    };
    let mut result = attempt(&mut budget, false);
    if result.as_ref().is_err_and(|err| err.retry == Retry::Sampled)
        && budget.max_ticks > 0 && budget.max_gates > 0
    {
        result = attempt(&mut budget, true);
    }
    // A shorter execution can avoid a costly backedge. Its fresh engine
    // still belongs to the same allowance, not a new solver budget.
    if pointers.is_some() && result.as_ref().is_err_and(|err| err.scope.permits_fresh_execution())
        && budget.max_ticks > 0 && budget.max_gates > 0
    {
        let cuts = std::array::from_fn(|i| (headers[i], strides[i] + 1));
        match short_replay(plan, &mut budget, cuts) {
            Ok(v @ Verdict::Divergent(_)) => result = Ok(v),
            Err(err) if err.failure == RamFailure::SolverInternal => {
                result = Err(AlignFailure::from(err));
            }
            _ => {}
        }
    }
    remaining.max_ticks -= allowance.max_ticks - budget.max_ticks;
    remaining.max_gates -= allowance.max_gates - budget.max_gates;
    result
}

/// Try the schedule suggested by the loop increments before the generic
/// lockstep and phased search. `sat-smt` enforces `max_ticks` per `check_sat`
/// call and `max_gates` over each solver's lifetime. Debit cumulative CDCL
/// ticks, linear work, four per gate and one per exhaustive point up to the
/// schedule's allowance, returning unused budget to later schedules. Ticks
/// are not a hard aggregate cap across queries within one schedule.
pub(crate) fn induct_phased(
    fs: [&Function; 2],
    headers: [usize; 2],
    c: &Contract,
    limits: RamLimits,
    stats: &mut CompareStats,
) -> Result<Verdict, RamError> {
    let mut plan = EnginePlan::new(fs, c, stats)?;
    let mut remaining = limits;
    let mut first_err: Option<(RamFailure, String)> = None;
    let mut extra_errs = Vec::new();
    let hint = Pair::discover(fs, headers).map(|p| (p.schedule(), Some(p)));
    for (strides, pointers) in hint.into_iter().chain([[1, 1], [2, 1], [1, 2]].map(|s| (s, None))) {
        if pointers.is_some() && (remaining.max_ticks < 2 || remaining.max_gates < 2) { continue; }
        match try_schedule(&mut plan, headers, strides, pointers, &mut remaining) {
            Ok(verdict) => return Ok(verdict),
            Err(AlignFailure { failure, reason, scope, retry }) => {
                if strides == [1, 1] && scope != FailureScope::State && retry != Retry::Phased {
                    return Err(RamError { failure, reason });
                }
                // The hint cannot spend the reserved 1:1 solver budget.
                // A genuine internal error is never a schedule-local limit.
                if scope == FailureScope::Internal || (scope == FailureScope::Solver && pointers.is_none()) {
                    let message = match first_err {
                        Some((_, first)) => format!("{first} ({}:{}: {reason})", strides[0], strides[1]),
                        None => reason,
                    };
                    return Err(RamError { failure, reason: message });
                }
                if first_err.is_none() {
                    first_err = Some((failure, reason));
                } else {
                    extra_errs.push(format!("{}:{}: {reason}", strides[0], strides[1]));
                }
                if (limits.max_ticks > 0 && remaining.max_ticks == 0)
                    || (limits.max_gates > 0 && remaining.max_gates == 0)
                {
                    break;
                }
            }
        }
    }
    let (failure, base) = first_err.expect("at least one schedule");
    let reason = if extra_errs.is_empty() {
        base
    } else {
        format!("{base} ({})", extra_errs.join("; "))
    };
    Err(RamError { failure, reason })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn debit_solver_charges_linear_work_before_the_next_schedule() {
        let mut s = Solver::new();
        let x = s.declare_bv("x", 32);
        let factor = s.bv_u64(13, 32);
        let product = s.bvmul(x, factor);
        let target = s.bv_u64(0xabcdef01, 32);
        let goal = s.eq(product, target);
        assert!(matches!(s.check_sat_assuming(&[goal]), SolveResult::Sat(_)));
        let stats = s.stats();
        assert!(stats.linear_work > 0);
        assert_eq!((stats.cdcl_ticks, stats.gates), (0, 0));

        let mut remaining = RamLimits { max_ticks: stats.linear_work + 1, ..RamLimits::default() };
        assert_eq!(debit_solver(&mut remaining, &s), 0);
        assert_eq!(remaining.max_ticks, 1);
    }

    #[test]
    fn debit_solver_charges_exhaustive_points_before_the_next_schedule() {
        let mut s = Solver::new();
        let x = s.declare_bv("x", 8);
        let square = s.bvmul(x, x);
        let three = s.bv_u64(3, 8);
        let goal = s.eq(square, three);
        // No square is 3 modulo 4. The nonlinear query exhausts the small domain.
        assert!(matches!(s.check_sat_assuming(&[goal]), SolveResult::Unsat(_)));
        let stats = s.stats();
        let points = u64::try_from(stats.exhaustive_points).expect("8-bit domain");
        assert!(points > 0);
        assert_eq!((stats.cdcl_ticks, stats.gates), (0, 0));

        let mut remaining = RamLimits { max_ticks: stats.linear_work + points + 1, ..RamLimits::default() };
        assert_eq!(debit_solver(&mut remaining, &s), 0);
        assert_eq!(remaining.max_ticks, 1);
    }

    #[test]
    fn speculative_retry_depends_on_typed_failure_not_diagnostic_text() {
        for (cause, retry) in [
            (RamFailure::SegmentBudget, Retry::Sampled),
            (RamFailure::RetainedRom, Retry::Sampled),
            (RamFailure::DomainBudget, Retry::None),
            (RamFailure::Contract, Retry::None),
            (RamFailure::SolverBudget, Retry::None),
            (RamFailure::solver(&sat_smt::Reason::Internal("segment work budget exhausted".into())), Retry::None),
        ] {
            let failure = AlignFailure::step(cause.error("contract: solver inconclusive: internal error"), Retry::Sampled);
            assert!(failure.retry == retry, "{cause:?}");
        }
    }

    #[test]
    fn projection_guards_use_both_host_assumptions_and_pay_even_on_error() -> Result<(), String> {
        let f = ir_core::text::parse("fn @empty() -> () { entry: ret }")?;
        let c = Contract::default();
        // Difference-logic guard: B1 discharges `x < y && y < z => x < z` in 0 SAT gates.
        for implied in [true, false] {
            let mut stats = CompareStats::default();
            let mut plan = EnginePlan::new([&f; 2], &c, &mut stats)?;
            plan.config.prop_steps = 0;
            plan.config.exhaustive_limit = 0;
            let mut remaining = RamLimits { max_gates: 20_000, ..Default::default() };
            let initial_ticks = remaining.max_ticks;
            plan.with_engine(&mut remaining, None, |e, _| {
                let s = &mut e.s;
                let x = s.declare_bv("x", 64);
                let y = s.declare_bv("y", 64);
                let z = s.declare_bv("z", 64);
                let guard = s.bvult(x, z);
                let host = ProjectionHost {
                    domain: s.bvult(x, y), path: if implied { s.bvult(y, z) } else { s.tt() },
                    canonical_48: true, window: None, has_overlay: false,
                };
                assert_eq!(host.discharges(s, guard)?, implied);
                // In particular a refusal must leave the complement feasible.
                let invalid = s.not(guard);
                assert_eq!(solve(s, &[host.domain, host.path, invalid])?.is_none(), implied);
                Ok::<_, RamError>(Verdict::Equivalent(Proof::Complete))
            })?;
            if implied {
                assert_eq!(stats.gates, 0);
            } else {
                assert!(stats.gates > 0);
            }
            assert_eq!(remaining.max_gates, 20_000u64.saturating_sub(stats.gates));
            assert!(remaining.max_ticks < initial_ticks);
        }
        // Nonlinear guard `(x & z == x) && (x != z) => x < z` stays outside B1/B2/B3,
        // verifying gate-limit enforcement and fee deduction on both ok and error paths.
        for cap in [20_000, 16] {
            let mut stats = CompareStats::default();
            let mut plan = EnginePlan::new([&f; 2], &c, &mut stats)?;
            plan.config.prop_steps = 0;
            plan.config.exhaustive_limit = 0;
            let mut remaining = RamLimits { max_gates: cap, ..Default::default() };
            let initial_ticks = remaining.max_ticks;
            let result: Result<_, String> = plan.with_engine(&mut remaining, None, |e, _| {
                let s = &mut e.s;
                let x = s.declare_bv("x", 64);
                let z = s.declare_bv("z", 64);
                let masked = s.bvand(x, z);
                let eq = s.eq(x, z);
                let host = ProjectionHost {
                    domain: s.eq(masked, x), path: s.not(eq),
                    canonical_48: true, window: None, has_overlay: false,
                };
                let guard = s.bvult(x, z);
                assert!(host.discharges(s, guard)?);
                let invalid = s.not(guard);
                assert!(solve(s, &[host.domain, host.path, invalid])?.is_none());
                Ok(Verdict::Equivalent(Proof::Complete))
            });
            if cap == 16 {
                assert!(result.is_err_and(|e| e.contains("gate limit")));
                assert_eq!(remaining.max_gates, 0);
            } else {
                result?;
            }
            assert!(stats.gates > 0);
            assert_eq!(remaining.max_gates, cap.saturating_sub(stats.gates));
            assert!(remaining.max_ticks < initial_ticks);
        }
        Ok(())
    }

    #[test]
    fn io_replay_exhaustion_is_a_segment_budget_failure() -> Result<(), String> {
        let f = ir_core::text::parse("fn @entry() -> () { entry: ret }")?;
        let fs = [&f; 2];
        let c = Contract {
            disjoint_io: Some(crate::compare::DisjointIoDomain::new(0, Some(0))?),
            ..Contract::default()
        };
        let bank = comparison_bank(fs, &c)?;
        let mut engine = Engine::new(Solver::new(), &f, &bank, None)?;
        admit_domain(&mut engine, &c)?;
        let model = solve(&mut engine.s, &[engine.domain])?.ok_or("empty domain")?;
        let limits = RamLimits { max_blocks: 0, ..RamLimits::default() };
        let error = engine.witness(&model, fs, c.calls, limits, Some(&c))
            .err().ok_or("zero-block replay unexpectedly completed")?;
        assert_eq!(error.failure, RamFailure::SegmentBudget, "{error:?}");
        Ok(())
    }

    #[test]
    fn solver_exhaustion_does_not_start_a_short_replay() -> Result<(), String> {
        // The first complete pair already disagrees. A later backedge
        // consumes terms and then gates, neither of which are state caps.
        let scalar = ir_core::text::parse("fn @scalar(%p:bv3, %end:bv3, %x:bv512, %y:bv512) -> bv3 {
            entry: jump head(%p)
            head(%cur:bv3):
              %next:bv3 = add %cur, 1:bv3
              %more:bv1 = ne %next, %end
              br_if %more, head(%next), exit
            exit: ret 0:bv3
        }")?;
        let pair = ir_core::text::parse("fn @pair(%p:bv3, %end:bv3, %x:bv512, %y:bv512) -> bv3 {
            entry: jump head(%p, 0:bv1)
            head(%cur:bv3, %later:bv1):
              %next:bv3 = add %cur, 2:bv3
              %more:bv1 = ne %next, %end
              br_if %more, guard, exit
            guard: br_if %later, costly, flush
            costly:
              %wide:bv4096 = read_mem[bv4096, le, align=1] 0:bv64
              %lt:bv1 = ult %x, %y
              br_if %lt, bailout, flush
            bailout: trap_exit[unimplemented]
            flush: jump head(%next, 1:bv1)
            exit: ret 1:bv3
        }")?;
        let fs = [&scalar, &pair];
        let headers = [1, 1];
        let pointers = Pair::discover(fs, headers).ok_or("missing pointer schedule")?;
        let c = Contract::default();
        let mut stats = CompareStats::default();
        let mut plan = EnginePlan::new(fs, &c, &mut stats)?;
        plan.config.prop_steps = 0;
        plan.config.exhaustive_limit = 0;
        for (terms, gates, expected) in [(256, 20_000, SOLVER_TERM_BUDGET), (20_000, 256, "gate limit")] {
            plan.config.term_limit = terms;
            let mut limits = RamLimits { max_blocks: 8, max_gates: gates, ..RamLimits::default() };
            // A replay would succeed on this input even under the same cap.
            let mut probe = RamLimits { max_gates: gates / 2, ..limits };
            assert!(matches!(short_replay(&mut plan, &mut probe, [(1, 3), (1, 2)])?, Verdict::Divergent(_)));
            let err = try_schedule(&mut plan, headers, pointers.schedule(), Some(pointers), &mut limits)
                .err().ok_or("exhausted solver must not start a fresh replay")?;
            assert!(err.reason.contains(expected), "expected {expected}: {}", err.reason);
            assert!(limits.max_gates >= gates / 2);
        }
        Ok(())
    }

    #[test]
    fn failed_sampled_stack_admission_cannot_lend_spent_gates_to_lockstep() -> Result<(), String> {
        // The odd-distance case exits only on the scalar side: the core
        // miter is satisfiable and requests a fresh, stronger pass.
        let walk = |step| ir_core::text::parse(&format!("fn @walk(%p:bv3, %end:bv3) -> bv3 {{
            entry:
              %sp:bv64 = read_reg[4, bv64]
              jump head(%p)
            head(%cur:bv3):
              %next:bv3 = add %cur, {step}:bv3
              %more:bv1 = ne %next, %end
              br_if %more, head(%next), exit
            exit: ret %next
        }}"));
        let (left, right) = (walk(1)?, walk(2)?);
        let fs = [&left, &right];
        let headers = [1, 1];
        let pointers = Pair::discover(fs, headers).ok_or("missing pointer schedule")?;
        let strides = pointers.schedule();
        let spans = [(0x1000, &[1u8][..]), (0x1234_5678, &[2u8][..])];
        let image = ir_passes::ReadOnlyImage::new(&spans)?;
        let c = Contract {
            private_stack: Some(PrivateStack { sp: RegId(4), frame: 8, alignment: 8 }),
            sides: [Side { image: (&image).into(), ..Side::default() }, Side::default()],
            ..Contract::default()
        };
        let mut stats = CompareStats::default();
        let mut plan = EnginePlan::new(fs, &c, &mut stats)?;
        // Force actual lowering, not a zero-gate propagation witness.
        plan.config.prop_steps = 0;
        plan.config.exhaustive_limit = 0;

        // Measure the actual costs rather than depending on a particular
        // bit-blast encoding. Leave only half an admission for the retry.
        let limits = RamLimits::default();
        let mut measured = limits;
        let mut admission = 0;
        let core = plan.with_engine(&mut measured, None, |e, limits| {
            admission = e.s.stats().gates;
            let ctx = ScheduleCtx { fs, headers, strides, contract: &c, limits, pointers: Some(pointers), sampled: false };
            induct_schedule(e, &ctx)
        });
        assert!(core.is_err_and(|err| err.retry == Retry::Sampled));
        let spare = admission / 2;
        assert!(spare > 0, "stack admitted with {admission} gates, core budget left: {measured:?}");
        let allowance = (limits.max_gates - measured.max_gates) + spare;
        let mut remaining = RamLimits { max_gates: 2 * allowance, ..limits };
        let err = try_schedule(&mut plan, headers, strides, Some(pointers), &mut remaining)
            .err().ok_or("expected sampled admission failure")?;
        assert!(err.reason.contains("gate limit"), "{}", err.reason);
        assert_eq!(remaining.max_gates, allowance, "only the 1:1 reserve should remain");
        assert!(remaining.max_ticks < measured.max_ticks, "retry admission must also cost ticks");

        // A short replay also starts from the original stack domain.
        let mut replay = RamLimits { max_gates: spare, ..limits };
        let err = short_replay(&mut plan, &mut replay, [(1, 3), (1, 2)])
            .expect_err("short replay cannot afford stack admission");
        assert_eq!(err.failure, RamFailure::SolverBudget);
        assert_eq!(replay.max_gates, 0);
        Ok(())
    }
}
