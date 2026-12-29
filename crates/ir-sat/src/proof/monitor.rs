//! A deterministic transducer run alongside the original CFG. The checker,
//! not the script, owns the two ghost initializers and every outgoing update.
//! Unannotated blocks stutter; a consume applies on all arms of its block.

use super::{
    DeclId, Error, ExprId, MachineBindings, MachineSlot, Procedure, RawExprArena, RawKind, RawOp,
    RawSort, Slice, Term, Terms, Universal,
    lemma::{bind, scoped_order},
    segment::boolean,
};
use ir_core::ast::{BlockId, RegId};
use std::{collections::BTreeSet, num::NonZeroU16};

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

/// A single specified machine result. All other registers and the entire
/// memory must be preserved; no other return or transfer may go unaccounted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObservationPolicy {
    Return,
    Register(RegId),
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

struct Run {
    input: Slice,
    state: Term,
    byte: Term,
    step: Term,
    observe: Term,
}

impl StreamMonitor {
    /// Called only on an owned procedure. No mutable handle to the annotated
    /// plan survives between installation and the checked native induction.
    pub(super) fn install(
        &self,
        raw: &RawExprArena,
        s: &mut Terms,
        plan: &mut Procedure<'_>,
    ) -> Result<Term, Error> {
        let spec = &self.reference;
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
        let entry = raw.lower_bound(s, order, &bindings)?;
        let base = entry.term(s, input.base)?;
        let length = entry.term(s, input.length)?;
        let input = Slice::new(s, plan.target(), plan.entry().ram(), base, length)?;
        boolean(s, plan.requires)?;
        plan.requires = s.and2(plan.requires, input.valid());
        plan.ghost(s, STATE, entry.term(s, spec.initial)?)?;
        let lambda = raw.lower(
            s,
            &[spec.state.expr(), spec.byte.expr(), spec.step, spec.observe],
        )?;
        let run = Run {
            input,
            state: lambda.term(s, spec.state.expr())?,
            byte: lambda.term(s, spec.byte.expr())?,
            step: lambda.term(s, spec.step)?,
            observe: lambda.term(s, spec.observe)?,
        };
        let mut seen = BTreeSet::new();
        for point in &self.points {
            if !seen.insert(point.block) {
                return Err(Error::InvalidCut(point.block.0 as usize));
            }
            run.annotate(raw, s, plan, spec, &bindings, point)?;
        }
        run.finish(s, plan, self.observation)?;
        entry.term(s, domain.requested)
    }
}

impl Run {
    fn annotate(
        &self,
        raw: &RawExprArena,
        s: &mut Terms,
        plan: &mut Procedure<'_>,
        spec: &StreamSpec,
        entry: &[(DeclId, Term)],
        at: &StreamPoint,
    ) -> Result<(), Error> {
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
        pairs.extend_from_slice(entry);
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
        let local = raw.lower_bound(s, order, &pairs)?;
        let cursor = point.state().ghost(CURSOR)?;
        let state = point.state().ghost(STATE)?;
        let length = self.input.length();
        let position = s.eq(cursor, local.term(s, at.cursor)?);
        let related = s.eq(state, local.term(s, at.state)?);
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
        for (i, &address) in roots[2..].iter().enumerate() {
            let lane = s.bv_u64(i as u64, width);
            let offset = s.bvadd(cursor, lane);
            let addr = s.bvadd(self.input.base(), offset);
            let physical = s.zext(addr, 64 - width);
            let ordered = s.eq(local.term(s, address)?, physical);
            valid = s.and2(valid, ordered);
            let byte = s.select(self.input.ram(), physical);
            next = s.substitute_pairs(&[self.step], &[(self.state, next), (self.byte, byte)])[0];
        }
        point.clauses.assert("stream input and progress", valid);
        let after = s.bvadd(cursor, count);
        for ordinal in 0..arms {
            point.update(ordinal, CURSOR, after)?;
            point.update(ordinal, STATE, next)?;
        }
        Ok(())
    }

    fn finish(
        &self,
        s: &mut Terms,
        plan: &mut Procedure<'_>,
        policy: ObservationPolicy,
    ) -> Result<(), Error> {
        let exit = plan.exit();
        let output = match (policy, exit.returns()) {
            (ObservationPolicy::Return, [value]) => *value,
            (ObservationPolicy::Register(reg), []) => exit.reg(reg)?,
            _ => return Err(Error::AbiMismatch),
        };
        if exit.transfer().is_some() || s.sort(output) != s.sort(self.observe) {
            return Err(Error::AbiMismatch);
        }
        let cursor = exit.ghost(CURSOR)?;
        let state = exit.ghost(STATE)?;
        let result = s.substitute_pairs(&[self.observe], &[(self.state, state)])[0];
        let complete = s.eq(cursor, self.input.length());
        let observed = s.eq(output, result);
        let mut effects = s.tt();
        for (&reg, &before) in plan.entry().registers() {
            let after = exit.reg(reg)?;
            if policy != ObservationPolicy::Register(reg) && before != after {
                let preserved = s.eq(before, after);
                effects = s.and2(effects, preserved);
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
