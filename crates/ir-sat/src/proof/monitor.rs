//! A deterministic transducer run alongside the original CFG. The checker,
//! not the script, owns the two ghost initializers and every outgoing update.
//! Unannotated blocks stutter; a consume applies on all arms of its block.

use super::{
    AttemptBudget, DeclId, Error, ExprId, Kind, MachineBindings, MachineSlot, Peaks, Procedure,
    RawExprArena, RawKind, RawOp, RawSort, Slice, Solver, Term, Terms, Universal, Work,
    lemma::{bind, clean, reserve, scoped_order},
    segment::boolean,
};
use arch_common::{registers::x86, target::Isa};
use ir_core::{
    ast::{BlockId, RegId, Term as Exit},
    provenance::Site,
};
use std::{
    collections::{BTreeSet, HashMap},
    num::NonZeroU16,
};

const CURSOR: &str = "@proof/stream/cursor";
const STATE: &str = "@proof/stream/state";

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StreamInput {
    pub snapshot: DeclId,
    pub base: ExprId,
    pub length: ExprId,
    pub element_width: u16,
}

/// The arena interns constants and applications by their complete structure.
/// Declaration identities (including the ordered lambda formals) are nominal;
/// names alone never identify a stream. Share this immutable definition across
/// independent machine proofs, not a purportedly equivalent display label.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StreamSpec {
    state_sort: RawSort,
    initial: ExprId,
    state: DeclId,
    byte: DeclId,
    step: ExprId,
    observe: ExprId,
    input: StreamInput,
}

impl StreamSpec {
    /// `initial`, base and length are expressions of the mapped entry inputs.
    /// `step(state, byte)` and `observe(state)` are closed over their formals.
    pub fn new(
        raw: &RawExprArena,
        input: StreamInput,
        initial: ExprId,
        state: DeclId,
        byte: DeclId,
        step: ExprId,
        observe: ExprId,
    ) -> Result<Self, Error> {
        let state_sort = raw.sort(state.expr())?;
        let address = raw.sort(input.base)?;
        if input.element_width != 8
            || !matches!(raw.sort(input.snapshot.expr())?, RawSort::Array { index, value }
                if index.get() == 64 && value.get() == 8)
            || !matches!(address, RawSort::Bv(w) if matches!(w.get(), 32 | 64))
            || raw.sort(input.length)? != address
            || state == byte
            || state == input.snapshot
            || raw.sort(byte.expr())? != RawSort::bv(8)?
            || raw.sort(initial)? != state_sort
            || raw.sort(step)? != state_sort
            || !matches!(raw.sort(observe)?, RawSort::Bv(_))
        {
            return Err(Error::InvalidTerm);
        }
        let mut scope = BTreeSet::from([state.expr()]);
        scoped_order(raw, &[observe], Some(&scope))?;
        scope.insert(byte.expr());
        scoped_order(raw, &[step], Some(&scope))?;
        let entry = scoped_order(raw, &[input.base, input.length, initial], None)?;
        if entry.iter().any(|id| scope.contains(id)) {
            return Err(Error::InvalidContext);
        }
        Ok(Self {
            state_sort,
            initial,
            state,
            byte,
            step,
            observe,
            input,
        })
    }

    pub fn state_sort(&self) -> RawSort {
        self.state_sort
    }
    pub fn initial(&self) -> ExprId {
        self.initial
    }
    pub fn step(&self) -> (DeclId, DeclId, ExprId) {
        (self.state, self.byte, self.step)
    }
    pub fn observe(&self) -> (DeclId, ExprId) {
        (self.state, self.observe)
    }
    pub fn input(&self) -> StreamInput {
        self.input
    }
}

/// Both executions start with identical RAM, register bank and mapped
/// parameters. Every function parameter and the entry snapshot must be bound.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct StreamDomain {
    pub bindings: MachineBindings,
    pub requested: ExprId,
}

/// A single specified result. All policies preserve RAM and check the stack
/// pop and resume PC on an ordinary lifted near return.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObservationPolicy {
    /// Preserve all registers.
    Return,
    /// Preserve all registers other than the result.
    Register(RegId),
    /// Preserve the verified target ABI's nonvolatile registers (even if
    /// selected as the result), and PC/SP on a plain IR return. On x86-64
    /// require DF clear on entry and return, and preserve MXCSR[15:6].
    AbiRegister(RegId),
}

/// One nonempty phase action. Lanes are raw `select(snapshot, address)`
/// expressions in consumption order, *before* any solver simplification.
#[derive(Clone, Debug)]
pub struct Consume {
    amount: NonZeroU16,
    bytes: Box<[ExprId]>,
}

impl Consume {
    pub fn new(bytes: impl Into<Box<[ExprId]>>) -> Result<Self, Error> {
        let bytes = bytes.into();
        let amount = u16::try_from(bytes.len())
            .ok()
            .and_then(NonZeroU16::new)
            .ok_or(Error::InvalidTerm)?;
        Ok(Self { amount, bytes })
    }
    pub fn amount(&self) -> NonZeroU16 {
        self.amount
    }
    pub fn bytes(&self) -> &[ExprId] {
        &self.bytes
    }
}

/// At a cut this is an inductive relation, elsewhere an assertion on all
/// incoming paths. Local slots augment (never shadow) the immutable inputs.
#[derive(Clone, Debug)]
pub struct StreamPoint {
    pub block: BlockId,
    pub bindings: MachineBindings,
    pub cursor: ExprId,
    pub state: ExprId,
    pub consume: Option<Consume>,
}

#[derive(Clone, Debug)]
pub struct StreamMonitor {
    pub reference: StreamSpec,
    pub domain: StreamDomain,
    pub observation: ObservationPolicy,
    pub points: Vec<StreamPoint>,
}

struct Run<'a> {
    spec: &'a StreamSpec,
    bindings: Vec<(DeclId, Term)>,
    input: Slice,
    state: Term,
    step: Vec<ExprId>,
    observe: Term,
}

impl StreamMonitor {
    /// Called only on an owned procedure. No mutable handle to the annotated
    /// plan survives between installation and the checked native induction.
    pub(super) fn install(
        &self,
        raw: &RawExprArena,
        s: &mut Solver,
        plan: &mut Procedure<'_>,
        attempt: &mut AttemptBudget,
    ) -> Result<Term, Error> {
        let spec = &self.reference;
        // Reserve before allocating even the lane-address list. Each lane
        // builds an offset, physical address, order check, conjunction, read
        // and one instantiation of the byte-step DAG.
        let lanes = self
            .points
            .iter()
            .filter_map(|p| p.consume.as_ref())
            .map(|c| u64::from(c.amount().get()))
            .sum::<u64>();
        let step = if lanes == 0 {
            Vec::new()
        } else {
            raw.topological(&[spec.step])?
        };
        // Charge the seven lane operations up front. Rewrites can intern
        // more than one term per operation; annotate reserves their peaks
        // separately and check_with_budget charges any extra arena growth.
        let lane_nodes = lanes.saturating_mul(7 + step.len() as u64);
        // Both ghosts need a fresh exit declaration and one declaration
        // per existing point. The cursor initializer may also intern zero.
        let ghost_nodes = plan.points.len() + 1;
        attempt.reserve(
            Work {
                checker_work: lanes,
                expression_nodes: lane_nodes,
                ..Work::default()
            },
            Peaks {
                live_nodes: (s.len() as u64)
                    .saturating_add(1 + 2 * ghost_nodes as u64)
                    .saturating_add(lane_nodes),
                ..Peaks::default()
            },
        )?;
        let input = spec.input;
        let domain = &self.domain;
        if domain.bindings.get(&MachineSlot::Ram) != Some(&input.snapshot)
            || plan
                .entry()
                .values()
                .keys()
                .any(|&v| !domain.bindings.contains_key(&MachineSlot::Value(v)))
            || raw.sort(domain.requested)? != RawSort::Bool
        {
            return Err(Error::InvalidContext);
        }
        // `ghost` checks the procedure's arena before any live slot is read,
        // and rejects pre-existing slots (including attempted user updates).
        let width = u32::from(plan.target().profile().pointer_layout().register_bits);
        let zero = s.bv_zero(width);
        plan.ghost(s, CURSOR, zero)?;
        let bindings = bind(plan.entry(), &domain.bindings)?;
        let scope = domain.bindings.values().map(|d| d.expr()).collect();
        let roots = [domain.requested, input.base, input.length, spec.initial];
        let order = scoped_order(raw, &roots, Some(&scope))?;
        let mut entry = HashMap::with_capacity(order.len());
        attempt.reserve(
            Work {
                expression_nodes: order.len() as u64,
                ..Work::default()
            },
            Peaks {
                live_nodes: s.len() as u64,
                ..Peaks::default()
            },
        )?;
        lower_bounded_raw(raw, s, &order, &bindings, &mut entry, attempt)?;
        let base = entry.get(&input.base).copied().ok_or(Error::InvalidTerm)?;
        let length = entry
            .get(&input.length)
            .copied()
            .ok_or(Error::InvalidTerm)?;
        // Prevent recursive Concat splitting inside `Slice::new`'s `eq(len, zero)`
        // and reserve its bounded shallow node count before interning.
        attempt.reserve_nodes(s.len().saturating_add(18), 0)?;
        let input = {
            struct Restore<'a>(&'a mut Solver, u64);
            impl Drop for Restore<'_> {
                fn drop(&mut self) {
                    self.0.set_term_limit(Some(self.1));
                }
            }
            let guard = Restore(s, s.config().term_limit);
            guard.0.set_term_limit(Some(0));
            Slice::new(guard.0, plan.target(), plan.entry().ram(), base, length)?
        };
        boolean(s, plan.requires)?;
        plan.requires = s.and2(plan.requires, input.valid());
        let initial = entry
            .get(&spec.initial)
            .copied()
            .ok_or(Error::InvalidTerm)?;
        // Entry lowering and layout construction may have grown the arena.
        attempt.reserve_nodes(s.len() + ghost_nodes, 0)?;
        plan.ghost(s, STATE, initial)?;
        // Lower the step only with its actual state and byte. Building an
        // open solver lambda first could already split a shared concat into
        // a different equality for every occurrence.
        let order = raw.topological(&[spec.state.expr(), spec.observe])?;
        attempt.reserve(
            Work {
                expression_nodes: (order.len() + 1) as u64,
                ..Work::default()
            },
            Peaks {
                live_nodes: s.len().saturating_add(1) as u64,
                ..Peaks::default()
            },
        )?;
        let state_term = s.declare("state", super::witness::sort(spec.state_sort));
        let mut lambda = HashMap::with_capacity(order.len());
        lambda.insert(spec.state.expr(), state_term);
        lower_bounded_raw(
            raw,
            s,
            &order,
            &[(spec.state, state_term)],
            &mut lambda,
            attempt,
        )?;
        let run = Run {
            spec,
            bindings,
            input,
            state: state_term,
            step,
            observe: lambda
                .get(&spec.observe)
                .copied()
                .ok_or(Error::InvalidTerm)?,
        };
        let mut seen = BTreeSet::new();
        for point in &self.points {
            if !seen.insert(point.block) {
                return Err(Error::InvalidCut(point.block.0 as usize));
            }
            run.annotate(raw, s, plan, point, attempt)?;
        }
        run.finish(s, plan, self.observation, attempt)?;
        entry
            .get(&domain.requested)
            .copied()
            .ok_or(Error::InvalidTerm)
    }
}

impl Run<'_> {
    fn annotate(
        &self,
        raw: &RawExprArena,
        s: &mut Solver,
        plan: &mut Procedure<'_>,
        at: &StreamPoint,
        attempt: &mut AttemptBudget,
    ) -> Result<(), Error> {
        reserve(s, attempt, 0)?;
        let spec = self.spec;
        let block = plan
            .program()
            .original()
            .function()
            .blocks
            .get(at.block.0 as usize)
            .ok_or(Error::InvalidCut(at.block.0 as usize))?;
        let arms = block.term.edges().count().max(1);
        let point = plan.point(s, at.block)?;
        let mut pairs = bind(point.state(), &at.bindings)?;
        pairs.extend_from_slice(&self.bindings);
        let scope = pairs.iter().map(|(d, _)| d.expr()).collect();
        if raw.sort(at.cursor)? != raw.sort(spec.input.length)?
            || raw.sort(at.state)? != spec.state_sort
        {
            return Err(Error::InvalidTerm);
        }
        let mut roots = vec![at.cursor, at.state];
        if let Some(action) = &at.consume {
            for &byte in action.bytes() {
                let node = raw.node(byte)?;
                if node.kind != RawKind::Apply(RawOp::Select)
                    || node.args()[0] != spec.input.snapshot.expr()
                {
                    return Err(Error::InvalidTransition);
                }
                roots.push(node.args()[1]);
            }
        }
        let order = scoped_order(raw, &roots, Some(&scope))?;
        attempt.reserve(
            Work {
                expression_nodes: order.len() as u64,
                ..Work::default()
            },
            Peaks {
                live_nodes: s.len() as u64,
                ..Peaks::default()
            },
        )?;
        let mut local = HashMap::with_capacity(order.len());
        lower_bounded_raw(raw, s, &order, &pairs, &mut local, attempt)?;
        let cursor = point.state().ghost(CURSOR)?;
        let state = point.state().ghost(STATE)?;
        let length = self.input.length();
        let machine_cursor = local.get(&at.cursor).copied().ok_or(Error::InvalidTerm)?;
        let machine_state = local.get(&at.state).copied().ok_or(Error::InvalidTerm)?;
        attempt.reserve_nodes(s.len().saturating_add(8), 0)?;
        let position = s.eq(cursor, machine_cursor);
        let related = s.eq(state, machine_state);
        let inside = s.bvule(cursor, length);
        point
            .clauses
            .assert("stream relation", s.and(&[position, related, inside]));
        let Some(action) = &at.consume else {
            return Ok(());
        };

        // The fit check precedes mathematical addition: neither cursor nor
        // remaining length can wrap. Slice validity covers base + offset.
        let width = s.width(length);
        let count = s.bv_u64(u64::from(action.amount.get()), width);
        let remaining = s.bvsub(length, cursor);
        let mut valid = s.bvule(count, remaining);
        let mut next = state;
        let mut values = HashMap::with_capacity(self.step.len());
        // Associate the target-width additions like a native wide load so
        // congruent snapshot reads share a select even before array solving.
        // The fresh cursor is a variable, so this first add cannot regroup.
        attempt.reserve_nodes(s.len().saturating_add(1), 0)?;
        let start = s.bvadd(self.input.base(), cursor);
        // Lane literal, possible regrouped constant and add, then the
        // optional concat (cursor setup interned the 32-bit zero prefix).
        let address_nodes = 1 + 2 + usize::from(width == 32);
        for (i, &address) in roots[2..].iter().enumerate() {
            clean(s)?;
            attempt.reserve_nodes(s.len().saturating_add(address_nodes), 0)?;
            let lane = s.bv_u64(i as u64, width);
            let addr = s.bvadd(start, lane);
            let physical = s.zext(addr, 64 - width);
            let actual = local.get(&address).copied().ok_or(Error::InvalidTerm)?;

            // A literal can split into two halves, two comparisons and
            // a peeled offset; a pair of slots needs two equalities and
            // their conjunction. Don't recursively split an arbitrary
            // high limb against zero: two unsigned comparisons suffice.
            attempt.reserve_nodes(s.len().saturating_add(5), 0)?;
            let ordered = if s.kind(actual) == Kind::Concat
                && s.args(actual).iter().any(|&limb| !s.is_var(limb))
            {
                let below = s.bvult(actual, physical);
                let above = s.bvult(physical, actual);
                let different = s.or2(below, above);
                s.not(different)
            } else {
                s.eq(actual, physical)
            };

            // One conjunction and one select on the original RAM variable.
            attempt.reserve_nodes(s.len().saturating_add(2), 0)?;
            valid = s.and2(valid, ordered);
            let byte = s.select(self.input.ram(), physical);
            next = self.fold(raw, s, next, byte, &mut values, attempt)?;
        }
        point.clauses.assert("stream input and progress", valid);
        attempt.reserve_nodes(s.len() + 1, 0)?;
        let after = s.bvadd(cursor, count);
        for ordinal in 0..arms {
            point.update(ordinal, CURSOR, after)?;
            point.update(ordinal, STATE, next)?;
        }
        Ok(())
    }

    /// Lower one closed step in child-first order. `set_term_limit` is a
    /// rewrite cutoff, not an allocation guard: use it to disable recursive
    /// operand rebuilding, then reserve each primitive's shallow expansion.
    fn fold(
        &self,
        raw: &RawExprArena,
        s: &mut Solver,
        state: Term,
        byte: Term,
        values: &mut HashMap<ExprId, Term>,
        attempt: &mut AttemptBudget,
    ) -> Result<Term, Error> {
        values.insert(self.spec.state.expr(), state);
        values.insert(self.spec.byte.expr(), byte);
        lower_bounded_raw(raw, s, &self.step, &[], values, attempt)?;
        Ok(values[&self.spec.step])
    }

    fn finish(
        &self,
        s: &mut Terms,
        plan: &mut Procedure<'_>,
        policy: ObservationPolicy,
        attempt: &mut AttemptBudget,
    ) -> Result<(), Error> {
        let return_regs = if plan.exit().transfer().is_some() {
            let program = plan.program();
            let machine = program.machine_body().ok_or(Error::AbiMismatch)?;
            for &block in program.original().reverse_postorder() {
                if matches!(
                    program.original().function().blocks[block.0 as usize].term,
                    Exit::IndirectJump { .. }
                ) && !machine.ordinary_ret(Site::Term(block))
                {
                    return Err(Error::AbiMismatch);
                }
            }
            // The lifter writes the physical PC as well as emitting an
            // indirect transfer. Bind both to the intact entry token; the
            // stack rule also checks context, ABI reservation and post-SP.
            let pc = plan.target().bank().pc;
            let (relation, token) =
                super::native::stack_return(s, program, plan.entry(), plan.exit())?;
            let resumed = s.eq(plan.exit().reg(pc)?, token);
            let returned = s.and2(relation, resumed);
            let regs = (machine.sp, pc);
            plan.ensures.assert("stream stack return", returned);
            Some(regs)
        } else {
            None
        };
        let x86_abi = matches!(policy, ObservationPolicy::AbiRegister(_))
            && plan.target().profile().isa() == Isa::X86_64;
        if x86_abi {
            // SysV and Win64 require forward direction at call boundaries.
            // Domain coverage must prove this, not silently exclude callers.
            attempt.reserve_nodes(s.len().saturating_add(3), 0)?;
            let zero = s.bv_zero(1);
            let forward = s.eq(plan.entry().reg(x86::DF)?, zero);
            plan.requires = s.and2(plan.requires, forward);
        }
        let exit = plan.exit();
        let output = match (policy, exit.returns()) {
            (ObservationPolicy::Return, [value]) => *value,
            (ObservationPolicy::Register(reg) | ObservationPolicy::AbiRegister(reg), []) => {
                exit.reg(reg)?
            }
            _ => return Err(Error::AbiMismatch),
        };
        if s.sort(output) != s.sort(self.observe) {
            return Err(Error::AbiMismatch);
        }
        let cursor = exit.ghost(CURSOR)?;
        let state = exit.ghost(STATE)?;
        let result = s.substitute_pairs(&[self.observe], &[(self.state, state)])[0];
        attempt.reserve_nodes(s.len().saturating_add(2), 0)?;
        let complete = s.eq(cursor, self.input.length());
        let observed = s.eq(output, result);
        let mut effects = s.tt();
        let mut preserve = |reg| -> Result<(), Error> {
            let before = plan.entry().reg(reg)?;
            let after = exit.reg(reg)?;
            if before != after && !return_regs.is_some_and(|(sp, pc)| reg == sp || reg == pc) {
                attempt.reserve_nodes(s.len().saturating_add(2), 0)?;
                let preserved = s.eq(before, after);
                effects = s.and2(effects, preserved);
            }
            Ok(())
        };
        if let ObservationPolicy::AbiRegister(_) = policy {
            // Procedure::new checked the original's ABI digest and register bank.
            let abi = plan.target().abi();
            if abi.callee_saved.is_empty() {
                return Err(Error::AbiMismatch);
            }
            for &reg in abi.callee_saved {
                preserve(reg)?;
            }
            if return_regs.is_none() {
                for reg in [plan.target().bank().pc, abi.stack_pointer] {
                    if !abi.callee_saved.contains(&reg) {
                        preserve(reg)?;
                    }
                }
            }
            if x86_abi {
                preserve(x86::DF)?;
                let before = plan.entry().reg(x86::MXCSR)?;
                let after = exit.reg(x86::MXCSR)?;
                if before != after {
                    // Exception status [5:0] is volatile; controls [15:6]
                    // include DAZ, the exception masks, rounding and FTZ.
                    attempt.reserve_nodes(s.len().saturating_add(5), 0)?;
                    let mask = s.bv_u64(0xffc0, 32);
                    let before = s.bvand(before, mask);
                    let after = s.bvand(after, mask);
                    let controls = s.eq(before, after);
                    effects = s.and2(effects, controls);
                }
            }
        } else {
            for &reg in plan.entry().registers().keys() {
                if policy != ObservationPolicy::Register(reg) {
                    preserve(reg)?;
                }
            }
        }
        let (before, after) = (plan.entry().ram(), exit.ram());
        if before != after {
            plan.ensures
                .for_all(Universal::physical(s, "stream RAM", |s, i| {
                    let a = s.select(before, i);
                    let b = s.select(after, i);
                    Ok(s.eq(a, b))
                })?);
        }
        plan.ensures.assert("stream terminal cursor", complete);
        plan.ensures.assert("stream observation", observed);
        plan.ensures.assert("stream residual effects", effects);
        Ok(())
    }
}

fn lower_bounded_raw(
    raw: &RawExprArena,
    s: &mut Solver,
    order: &[ExprId],
    pairs: &[(DeclId, Term)],
    values: &mut HashMap<ExprId, Term>,
    attempt: &mut AttemptBudget,
) -> Result<(), Error> {
    use RawOp::*;
    struct Restore<'a>(&'a mut Solver, u64);
    impl Drop for Restore<'_> {
        fn drop(&mut self) {
            self.0.set_term_limit(Some(self.1));
        }
    }

    clean(s)?;
    let limit = s.config().term_limit;
    let guard = Restore(s, limit);
    let s = &mut *guard.0;
    s.set_term_limit(Some(0));
    macro_rules! build {
        ($nodes:expr, $term:expr) => {{
            let peak = s.len().saturating_add($nodes);
            attempt.reserve_nodes(peak, 0)?;
            if peak as u64 > limit {
                return Err(sat_smt::Reason::TermLimit.into());
            }
            $term
        }};
    }
    fn reserve_step(
        s: &Solver,
        attempt: &mut AttemptBudget,
        limit: u64,
        nodes: usize,
    ) -> Result<(), Error> {
        let peak = s.len().saturating_add(nodes);
        attempt.reserve_nodes(peak, 0)?;
        if peak as u64 > limit {
            return Err(sat_smt::Reason::TermLimit.into());
        }
        Ok(())
    }
    fn concat_eq_small(
        s: &mut Solver,
        root: Term,
        want_one: bool,
        memo: &mut HashMap<(Term, bool), Term>,
        attempt: &mut AttemptBudget,
        limit: u64,
    ) -> Result<Term, Error> {
        let mut stack = vec![(root, want_one, false)];
        while let Some((term, one, expanded)) = stack.pop() {
            if memo.contains_key(&(term, one)) {
                continue;
            }
            if s.kind(term) == Kind::Concat {
                let (hi, lo) = (s.arg(term, 0), s.arg(term, 1));
                if !expanded {
                    stack.push((term, one, true));
                    stack.push((lo, one, false));
                    stack.push((hi, false, false));
                } else {
                    let hi_eq = memo[&(hi, false)];
                    let lo_eq = memo[&(lo, one)];
                    reserve_step(s, attempt, limit, 1)?;
                    memo.insert((term, one), s.and2(hi_eq, lo_eq));
                }
            } else {
                let w = s.width(term);
                reserve_step(s, attempt, limit, 1)?;
                let c = if one { s.bv_u64(1, w) } else { s.bv_zero(w) };
                reserve_step(s, attempt, limit, 1)?;
                memo.insert((term, one), s.eq(term, c));
            }
        }
        Ok(memo[&(root, want_one)])
    }

    // Match `RawExprArena::lower_bound` binding checks before lowering any node:
    // validate arena membership, exact sort equality, and duplicate declarations.
    let mut bound = HashMap::with_capacity(pairs.len());
    for &(decl, term) in pairs {
        if term.index() >= s.len()
            || super::witness::sort(raw.sort(decl.expr())?) != s.sort(term)
            || bound.insert(decl.expr(), term).is_some()
        {
            return Err(Error::InvalidTerm);
        }
    }

    // Even without recursive rewrites, concat and add can regroup an
    // adjacent constant. A logical shift can extract and zero-extend;
    // signed division by 2^k shifts both signs and selects by sign.
    const CONCAT: usize = 1 + 1;
    const EXTEND: usize = 1 + CONCAT;
    const SHIFT: usize = 1 + EXTEND;
    const SIGNED_DIV: usize = 2 + 1 + SHIFT + 1 + SHIFT + 1;
    let mut small_memo = HashMap::new();
    for &id in order {
        let node = raw.node(id)?;
        let value = match &node.kind {
            RawKind::Declaration(_) => {
                if values.contains_key(&id) {
                    continue;
                }
                if let Some(&term) = bound.get(&id) {
                    term
                } else {
                    continue;
                }
            }
            RawKind::Bound(_) => return Err(Error::InvalidContext),
            RawKind::Bool(_) | RawKind::Bv(_) if values.contains_key(&id) => continue,
            RawKind::Bool(b) => build!(1, s.bool_val(*b)),
            RawKind::Bv(v) => build!(1, s.bv(v.clone())),
            RawKind::Apply(op) => {
                let arg = |i: usize| values[&node.args()[i]];
                let a = arg(0);
                match *op {
                    Not => build!(1, s.not(a)),
                    And => build!(1, s.and2(a, arg(1))),
                    Or => build!(1, s.or2(a, arg(1))),
                    Xor => build!(2, s.xor(a, arg(1))),
                    Implies => build!(2, s.implies(a, arg(1))),
                    Eq => {
                        let b = arg(1);
                        if s.sort(a).is_bv() {
                            let small = |t| {
                                s.bv_value(t)
                                    .and_then(|v| (v.is_zero() || v.is_one()).then_some(v.is_one()))
                            };
                            if s.kind(a) == Kind::Concat
                                && let Some(want_one) = small(b)
                            {
                                concat_eq_small(s, a, want_one, &mut small_memo, attempt, limit)?
                            } else if s.kind(b) == Kind::Concat
                                && let Some(want_one) = small(a)
                            {
                                concat_eq_small(s, b, want_one, &mut small_memo, attempt, limit)?
                            } else {
                                // Unsigned trichotomy avoids Terms::eq splitting a
                                // repeated concat into one equality per limb later
                                // during native ghost substitution.
                                let below = build!(3, s.bvult(a, b));
                                let above = build!(3, s.bvult(b, a));
                                let different = build!(1, s.or2(below, above));
                                build!(1, s.not(different))
                            }
                        } else {
                            build!(if s.sort(a).is_bool() { 3 } else { 1 }, s.eq(a, b))
                        }
                    }
                    Ite => build!(2, s.ite(a, arg(1), arg(2))),
                    BvNot => build!(1, s.bvnot(a)),
                    BvNeg => build!(1, s.bvneg(a)),
                    BvAnd => build!(1, s.bvand(a, arg(1))),
                    BvOr => build!(1, s.bvor(a, arg(1))),
                    BvXor => build!(1, s.bvxor(a, arg(1))),
                    Add => build!(2, s.bvadd(a, arg(1))),
                    Sub => {
                        // Avoid bvsub's separate conditional-offset walk.
                        let neg = build!(1, s.bvneg(arg(1)));
                        build!(2, s.bvadd(a, neg))
                    }
                    Mul => build!(SHIFT, s.bvmul(a, arg(1))),
                    UDiv => build!(5, s.bvudiv(a, arg(1))),
                    SDiv => build!(SIGNED_DIV, s.bvsdiv(a, arg(1))),
                    URem => build!(SHIFT, s.bvurem(a, arg(1))),
                    SRem => build!(SIGNED_DIV, s.bvsrem(a, arg(1))),
                    Shl => build!(SHIFT, s.bvshl(a, arg(1))),
                    LShr => build!(SHIFT, s.bvlshr(a, arg(1))),
                    AShr => build!(SHIFT, s.bvashr(a, arg(1))),
                    Rol => build!(2 + CONCAT, s.bvrol(a, arg(1))),
                    Ror => build!(2 + CONCAT, s.bvror(a, arg(1))),
                    Ult => build!(3, s.bvult(a, arg(1))),
                    Ule => build!(4, s.bvule(a, arg(1))),
                    Slt => build!(1, s.bvslt(a, arg(1))),
                    Sle => build!(2, s.bvsle(a, arg(1))),
                    Concat => build!(CONCAT, s.concat(a, arg(1))),
                    Extract { hi, lo } => build!(1, s.extract(a, hi.into(), lo.into())),
                    Zext(n) => build!(EXTEND, s.zext(a, n.into())),
                    Sext(n) => build!(EXTEND, s.sext(a, n.into())),
                    Select => build!(1, s.select(a, arg(1))),
                    Store => build!(1, s.store(a, arg(1), arg(2))),
                    ConstArray(w) => build!(1, s.const_array(w.get().into(), a)),
                }
            }
        };
        values.insert(id, value);
    }
    Ok(())
}
