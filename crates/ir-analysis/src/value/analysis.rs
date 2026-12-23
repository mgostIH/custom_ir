//! Sparse state, terminator queries, and instruction transfer.

use super::branches::{Guard, NO_FACTS, Refinements, overridden, singleton};
use super::driver::Budget;
use super::inputs::{Assumptions, CallFacts};
use super::relations::{Phi, Relations, Work as RelationWork};
use super::{AbsVal, Relation, RemainderClaim, RemainderUse, transfer_into};
use crate::fx::FxHashMap;
use ir_core::MemoryContract;
use ir_core::ast::{Binding, Bits, Block, BlockId, Function, Inst, Op, Operand, RegId, Term, ValueId, Width};
use ir_core::memory::RegisterEffect;
use std::ops::Range;

pub(super) type Env = FxHashMap<ValueId, AbsVal>;
type RegisterEnv = FxHashMap<RegId, RegisterValue>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(super) struct RegisterValue {
    pub(super) value: AbsVal,
    // Branch facts can refine the current version while this alias dominates.
    pub(super) alias: Option<ValueId>,
    // The pre-call divisor SSA value of a scoped strict unsigned upper bound.
    // The result register gets an SSA name only when read in the continuation.
    pub(super) below: Option<ValueId>,
}

#[derive(Clone, Debug, Default)]
pub(super) struct State {
    pub(super) values: Env,
    pub(super) registers: RegisterEnv,
    pub(super) relations: Relations,
    pub(super) preserves_entry_sp: bool,
    /// Full scalar load/store source whose bytes are still current under `cell`.
    pub(super) current_cell: Option<ValueId>,
}

#[derive(Clone, Copy, Debug)]
pub(super) enum Site {
    Function,
    Parameter(usize, usize),
    Instruction(usize, usize),
}

impl Site {
    pub(super) fn block(self) -> Option<usize> {
        match self {
            Self::Function => None,
            Self::Parameter(block, _) | Self::Instruction(block, _) => Some(block),
        }
    }
}

/// The total pure instructions reading each value, as `(block, instruction)`
/// sites in program order: `sites[start..start + len]` for `index[id]`.
#[derive(Debug, Default)]
pub(super) struct Users {
    index: FxHashMap<ValueId, (usize, usize)>,
    sites: Vec<(usize, usize)>,
}

impl Users {
    pub(super) fn new(f: &Function, budget: &mut Budget) -> Result<Self, super::ValueError> {
        let reads = || f.blocks.iter().enumerate().flat_map(|(block, b)| {
            b.insts.iter().enumerate().filter(|(_, i)| i.op.is_total_pure()).flat_map(move |(index, i)| {
                i.args.iter().filter_map(move |arg| match arg {
                    Operand::Value(id) => Some((*id, (block, index))),
                    Operand::Imm(_) => None,
                })
            })
        });
        let mut index = FxHashMap::<ValueId, (usize, usize)>::default();
        for (id, _) in reads() {
            index.entry(id).or_default().1 += 1;
        }
        budget.spend(index.len())?;
        let mut start = 0;
        for (first, len) in index.values_mut() {
            *first = start;
            start += std::mem::take(len);
        }
        budget.spend(start)?;
        let mut sites = vec![(0, 0); start];
        for (id, site) in reads() {
            let (first, len) = index.get_mut(&id).expect("counted above");
            sites[*first + *len] = site;
            *len += 1;
        }
        Ok(Self { index, sites })
    }

    pub(super) fn of(&self, id: ValueId) -> &[(usize, usize)] {
        self.index.get(&id).map_or(&[], |&(first, len)| &self.sites[first..first + len])
    }
}

#[derive(Debug)]
pub struct ValueAnalysis {
    pub(super) definitions: FxHashMap<ValueId, (Width, Site)>,
    pub(super) dominance: std::sync::Arc<[Range<usize>]>,
    pub(super) edges: Vec<[super::branches::Arm; 2]>,
    pub(super) casts: FxHashMap<ValueId, ValueId>,
    pub(super) guards: Vec<super::branches::LocalGuard>,
    pub(super) order: Vec<usize>,
    pub(super) exits: Vec<Option<State>>,
    /// Call blocks whose callee never comes back: their continuation edge
    /// is not taken from them.
    pub(super) ended: Vec<bool>,
    /// Full scalar copies only: the store dominates the reload, the bytes are
    /// private and aligned, and neither representation nor endianness changes.
    pub(crate) spill_copies: FxHashMap<ValueId, ValueId>,
    pub(super) remainder_uses: Vec<RemainderUse>,
    pub(super) users: Users,
}

impl ValueAnalysis {
    /// Terminator snapshots in CFG order. `None` is unreachable; a missing
    /// in-scope binding in a reachable snapshot is Top. Snapshot bindings
    /// have no iteration-order guarantee.
    pub fn snapshots(&self) -> impl ExactSizeIterator<Item = Option<impl Iterator<Item = (ValueId, AbsVal)> + '_>> {
        self.exits.iter().map(|state| {
            state.as_ref().map(|state| state.values.iter().map(|(&id, &value)| (id, value)))
        })
    }

    /// False for an unknown block or a block proven unreachable.
    pub fn reachable(&self, block: BlockId) -> bool {
        self.exits.get(block.0 as usize).is_some_and(Option::is_some)
    }

    /// Arm index is in this body's original edge order, even for parallel edges.
    pub fn reachable_edge(&self, from: BlockId, index: usize) -> bool {
        self.edges.get(from.0 as usize).and_then(|row| row.get(index)).is_some_and(|edge| edge.feasible)
    }

    /// Whether `block` calls code that never comes back, so that its
    /// continuation is not taken from it.
    pub(crate) fn ends(&self, block: BlockId) -> bool {
        self.ended.get(block.0 as usize).is_some_and(|&ended| ended)
    }

    /// The register's value at the block terminator, before any transfer effect.
    /// `None` if the block is unreachable or the register version is untracked.
    pub fn register(&self, block: BlockId, reg: RegId) -> Option<AbsVal> {
        let state = self.exits.get(block.0 as usize)?.as_ref()?;
        Some(self.register_value(&state.values, *state.registers.get(&reg)?, &NO_FACTS))
    }

    /// Tracked registers at a reachable block terminator, in no particular order.
    pub fn registers(&self, block: BlockId) -> impl Iterator<Item = (RegId, AbsVal)> + '_ {
        self.exits.get(block.0 as usize).and_then(Option::as_ref).into_iter().flat_map(move |state| {
            state.registers.iter().map(|(&reg, &value)| (reg, self.register_value(&state.values, value, &NO_FACTS)))
        })
    }

    /// Full scalar value at this exact point, before a call clobbers registers.
    pub(crate) fn register_constant(&self, block: BlockId, reg: RegId) -> Option<(Width, u64)> {
        let state = self.exits.get(block.0 as usize)?.as_ref()?;
        let value = self.register_value(&state.values, *state.registers.get(&reg)?, &NO_FACTS);
        Some((value.width(), singleton(value)?))
    }

    pub(super) fn register_value(&self, env: &Env, reg: RegisterValue, facts: &Refinements) -> AbsVal {
        reg.alias
            .and_then(|id| overridden(id, facts).or_else(|| env.get(&id).copied()))
            .and_then(|known| reg.value.intersect(known))
            .unwrap_or(reg.value)
    }

    /// Call edges on which the value, width and link-mode obligations held.
    /// This does not claim that the result register was subsequently read.
    pub fn remainder_uses(&self) -> &[RemainderUse] {
        &self.remainder_uses
    }

    pub(super) fn remainder_at_call(&self, state: &State, claim: &RemainderClaim) -> Option<(AbsVal, Option<ValueId>)> {
        let width = claim.scoped.width()?;
        let &held = state.registers.get(&RegId(claim.divisor))?;
        if held.value.width() != width {
            return None;
        }
        let divisor = self.register_value(&state.values, held, &NO_FACTS);
        let min = match claim.scoped.obligations {
            super::RemainderObligations::NonzeroEntryDivisor => 1,
            super::RemainderObligations::EntryDivisorAtLeast { min } => min,
        };
        if min == 1 {
            if divisor.contains(0)
                && !held.alias.is_some_and(|id| state.relations.differs_from(id, |other| {
                    state.values.get(&other).is_some_and(|&value| singleton(value) == Some(0))
                }))
            {
                return None;
            }
        } else if divisor.unsigned()?.0 < min {
            return None;
        }
        let high = divisor.unsigned()?.1.checked_sub(1)?;
        Some((AbsVal::top(width).restrict_unsigned(0, high)?, held.alias))
    }

    /// True if this ordering is guaranteed at a reachable block terminator.
    /// Unreachable blocks and out-of-scope operands never report guarantees.
    pub fn relation(&self, block: BlockId, lhs: ValueId, rhs: ValueId, rel: Relation) -> bool {
        let block = block.0 as usize;
        let Some(state) = self.exits.get(block).and_then(Option::as_ref) else {
            return false;
        };
        if lhs == rhs
            && !self.definitions.get(&lhs).is_some_and(|&(_, site)| {
                site.block().is_none_or(|from| self.dominates(from, block))
            })
        {
            return false;
        }
        state.relations.contains((lhs, rhs, rel))
    }

    /// The strongest known upper bound per ordering and target, with strict
    /// bounds first, then targets ordered by SSA ID within each relation.
    pub fn upper_bounds(
        &self,
        block: BlockId,
        id: ValueId,
    ) -> impl Iterator<Item = (Relation, ValueId)> + '_ {
        self.exits
            .get(block.0 as usize)
            .and_then(Option::as_ref)
            .into_iter()
            .flat_map(move |state| state.relations.upper_bounds(id))
    }

    /// Nontrivial guaranteed comparisons as `(lhs, rhs, relation)`. Weaker
    /// implications of each comparison are available via [`Self::relation`].
    pub fn relations(
        &self,
        block: BlockId,
    ) -> impl Iterator<Item = (ValueId, ValueId, Relation)> + '_ {
        self.exits
            .get(block.0 as usize)
            .and_then(Option::as_ref)
            .into_iter()
            .flat_map(|state| state.relations.iter())
    }

    /// Abstract value at the block terminator. Unreachable blocks and operands that
    /// are not in scope have no value; unconstrained in-scope operands yield top.
    pub fn operand(&self, block: BlockId, arg: &Operand) -> Option<AbsVal> {
        let block = block.0 as usize;
        let env = &self.exits.get(block)?.as_ref()?.values;
        match arg {
            Operand::Imm(bits) => Some(immediate(bits)),
            Operand::Value(id) => {
                let &(width, site) = self.definitions.get(id)?;
                site.block()
                    .is_none_or(|from| self.dominates(from, block))
                    .then(|| lookup(env, *id, width))
            }
        }
    }

    pub fn dominates(&self, from: usize, to: usize) -> bool {
        self.dominance[from].contains(&self.dominance[to].start)
    }

    pub fn rpo(&self) -> &[usize] {
        &self.order
    }

    fn live_in(&self, id: ValueId, to: usize) -> bool {
        self.definitions[&id]
            .1
            .block()
            .is_none_or(|from| from != to && self.dominates(from, to))
    }

    pub(super) fn value(&self, env: &Env, arg: &Operand) -> AbsVal {
        match arg {
            Operand::Imm(bits) => immediate(bits),
            Operand::Value(id) => env
                .get(id)
                .copied()
                .unwrap_or_else(|| AbsVal::top(self.definitions[id].0)),
        }
    }

    pub(super) fn refined(&self, env: &Env, arg: &Operand, facts: &Refinements) -> AbsVal {
        if let Operand::Value(id) = arg
            && let Some(value) = overridden(*id, facts)
        {
            return value;
        }
        self.value(env, arg)
    }

    pub(super) fn instruction<'a>(&self, f: &'a Function, arg: &Operand) -> Option<&'a Inst> {
        let Operand::Value(id) = arg else {
            return None;
        };
        let Site::Instruction(block, inst) = self.definitions[id].1 else {
            return None;
        };
        Some(&f.blocks[block].insts[inst])
    }

    pub(super) fn evaluate(
        &self,
        body: &Block,
        state: &mut State,
        scratch: &mut Scratch,
        budget: &mut Budget,
        assumptions: Assumptions<'_, '_>,
    ) -> Result<(), super::ValueError> {
        budget.spend(1)?;
        let State { values, registers, relations, preserves_entry_sp, current_cell } = state;
        let mut track = !scratch.relations.exhausted();
        let mut dirty = false;
        for inst in &body.insts {
            budget.spend(1 + inst.args.len() + inst.results.len())?;
            if let Some(cell) = assumptions.cell {
                match (&inst.op, inst.args.first()) {
                    (Op::ReadMem(access), Some(address)) if cell.matches(address, *access) => {
                        let previous = current_cell.replace(inst.results[0].id);
                        if let Some(value) = previous.and_then(|id| values.get(&id)).copied() {
                            values.insert(inst.results[0].id, value);
                            continue;
                        }
                    }
                    (Op::WriteMem(access), Some(address)) if cell.matches(address, *access) => {
                        *current_cell = match inst.args[1] { Operand::Value(id) => Some(id), Operand::Imm(_) => None };
                    }
                    (Op::WriteMem(access), Some(address)) if !cell.clear_of(address, access.width) => *current_cell = None,
                    (Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Trap(_) | Op::Barrier(_) | Op::ReadInput(..), _) => *current_cell = None,
                    _ => {}
                }
            }
            if assumptions.call_registers.is_some() {
                if let Op::ReadReg(reg, width) = inst.op {
                    let id = inst.results[0].id;
                    let known = registers.get(&reg).copied().filter(|v| v.value.width() == width);
                    let mut value = known.map_or_else(|| AbsVal::top(width), |held| self.register_value(values, held, &NO_FACTS));
                    if let Some(&known) = assumptions.stack_reads.and_then(|reads| reads.get(&id)) {
                        value = value.intersect(known).unwrap_or(known);
                    }
                    if !is_top(value) {
                        values.insert(id, value);
                    }
                    let below = known.and_then(|held| held.below);
                    if track && let Some(bound) = below {
                        if let Some(added) = relations.assert((id, bound, Relation::Ult)) {
                            dirty |= added;
                        } else {
                            track = false;
                        }
                    }
                    registers.insert(reg, RegisterValue { value, alias: Some(id), below });
                    continue;
                }
                if let Op::WriteReg(reg, _) = inst.op {
                    let arg = &inst.args[0];
                    let value = self.value(values, arg);
                    let alias = match arg {
                        Operand::Value(id) => Some(*id),
                        Operand::Imm(_) => None,
                    };
                    registers.insert(reg, RegisterValue { value, alias, below: None });
                    continue;
                }
                if matches!(inst.op, Op::Observe(ir_core::ast::ObservationOp::WriteStatus(_))) {
                    // Without the replay layout here, we do not know which bound
                    // carrier WriteStatus overwrites; drop cached register reads.
                    registers.clear();
                    continue;
                }
                if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                    registers.clear();
                }
            }
            if let Some(reads) = assumptions.stack_reads
                && matches!(inst.op, Op::ReadReg(..))
                && let Some(&known) = reads.get(&inst.results[0].id)
            {
                values.insert(inst.results[0].id, known);
                continue;
            }
            if let Some(loads) = assumptions.stack_loads
                && matches!(inst.op, Op::ReadMem(_))
                && let Some(&known) = loads.get(&inst.results[0].id)
            {
                values.insert(inst.results[0].id, known);
                continue;
            }
            if *preserves_entry_sp && let Some(sp) = assumptions.entry_sp {
                if inst.op == Op::ReadReg(sp.reg, sp.value.width()) {
                    values.insert(inst.results[0].id, sp.value);
                    continue;
                }
                if matches!(inst.op, Op::WriteReg(reg, _) if reg == sp.reg)
                    || MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber
                {
                    *preserves_entry_sp = false;
                }
            }
            scratch.args.clear();
            scratch
                .args
                .extend(inst.args.iter().map(|arg| self.value(values, arg)));
            if track {
                if let Some(added) = relations.arithmetic(inst, &scratch.args) {
                    dirty |= added;
                } else {
                    track = false;
                }
            }
            if let Some(image) = assumptions.image
                && let Op::ReadMem(access) = inst.op
                && access.width.bits() <= 64
                && let Some((_, bits)) = crate::literal::exact_read(image, scratch.args[0], access)
            {
                values.insert(inst.results[0].id, AbsVal::constant(access.width, bits.low_u64()));
                continue;
            }
            transfer_into(&inst.op, &scratch.args, &inst.results, &mut scratch.results);
            for (result, &value) in inst.results.iter().zip(&scratch.results) {
                if !is_top(value) {
                    values.insert(result.id, value);
                }
            }
        }
        // The continuation may observe registers changed by the callee.
        if matches!(body.term, Term::Call { .. }) {
            *preserves_entry_sp = false;
            if !assumptions.cell.is_some_and(|c| crate::extract::destination(&body.term)
                .is_some_and(|target| c.preserving_calls.contains(&target))) { *current_cell = None; }
        }
        if !track {
            relations.clear();
        } else if dirty {
            relations.close(&mut scratch.relations);
        }
        Ok(())
    }

    pub(super) fn merge(
        &self,
        to: usize,
        entry: &mut Option<State>,
        incoming: Incoming<'_>,
        work: &mut RelationWork,
        budget: &mut Budget,
    ) -> Result<Changed, super::ValueError> {
        let Incoming {
            state,
            guard,
            args,
            params,
            widen,
            after_call,
        } = incoming;
        let State { values: env, registers, relations, preserves_entry_sp, current_cell } = state;
        // A loop's previous execution of an SSA definition is not the next
        // execution's value. Only a source dominating the destination survives.
        let cell = current_cell.filter(|&src| self.live_in(src, to));
        let facts = &guard.values;
        // Only a proved unchanged register version crosses a call, including SP.
        // A register the callee may write instead takes the value proved at
        // every return of that callee, when it exports one.
        let returned = after_call.and_then(|(term, policy)| policy.returns?.at(term));
        let preserved = |reg| after_call
            .is_none_or(|(term, policy)| policy.preserves.is_some_and(|proof| proof(term, reg)));
        // The carried divisor must still denote the same dynamic SSA value.
        // On a backedge it survives only if live-in or bound by a destination phi.
        let project_bound = |id| {
            self.live_in(id, to).then_some(id).or_else(|| {
                args.iter().zip(params).find_map(|(arg, param)| (*arg == Operand::Value(id)).then_some(param.id))
            })
        };
        let edge_reg = |reg: RegId| {
            let body_bound = returned.and_then(|values| self.remainder_at_call(state, values.remainder_claim(reg)?));
            let mut exported = returned.and_then(|values| values.get(reg));
            let mut below = None;
            let mut bound_width = None;
            if let Some((range, alias)) = body_bound
                && exported.is_none_or(|value| value.width() == range.width()) {
                exported = Some(exported.map_or(range, |value| value.intersect(range).unwrap_or(value)));
                below = alias.and_then(project_bound);
                bound_width = Some(range.width());
            }
            if !preserved(reg) {
                let value = exported?;
                return Some(RegisterValue { value, alias: None, below });
            }
            let mut current = registers.get(&reg).map(|&current| RegisterValue {
                value: self.register_value(env, current, facts),
                alias: current.alias.filter(|&id| self.live_in(id, to)),
                below: current.below.and_then(project_bound),
            });
            // A register the callee keeps is still what it was, and is also what
            // the callee proves at its returns: both hold on this edge.
            if let Some(exported) = exported {
                match &mut current {
                    Some(kept) if kept.value.width() == exported.width() => {
                        kept.value = kept.value.intersect(exported).unwrap_or(kept.value);
                        if bound_width == Some(kept.value.width()) {
                            kept.below = below.or(kept.below);
                        }
                    }
                    Some(_) => {}
                    None => {
                        current = Some(RegisterValue { value: exported, alias: None, below });
                    }
                }
            }
            current.filter(|current| !is_top(current.value) || current.alias.is_some() || current.below.is_some())
        };
        let next_relations = |work: &mut RelationWork| {
            relations.on_edge(
                guard.relation,
                Phi { args, params, guarded: guard.tested },
                |id| self.live_in(id, to),
                |arg| self.refined(env, arg, facts),
                work,
            )
        };
        if let Some(old) = entry {
            let cell_changed = old.current_cell.is_some() && old.current_cell != cell;
            if cell_changed { old.current_cell = None; }
            // Every incoming path (including reentry) must preserve the initial SP.
            let sp_changed = old.preserves_entry_sp && !*preserves_entry_sp;
            if sp_changed {
                old.preserves_entry_sp = false;
            }
            // Top is absorbing for join, so only existing non-top facts can change.
            budget.spend(old.values.capacity())?;
            budget.spend(old.registers.len())?;
            let mut values_changed = false;
            old.registers.retain(|&reg, previous| {
                // Register widths are verified per function, not across a call.
                let Some(next) = edge_reg(reg).filter(|next| next.value.width() == previous.value.width()) else {
                    values_changed = true;
                    return false;
                };
                let value = previous.value.join(next.value);
                let value = if widen && previous.value != value { previous.value.widen(value) } else { value };
                let alias = previous.alias.filter(|_| previous.alias == next.alias);
                let below = previous.below.filter(|_| previous.below == next.below);
                let joined = RegisterValue { value, alias, below };
                values_changed |= *previous != joined;
                *previous = joined;
                !is_top(value) || alias.is_some() || below.is_some()
            });
            old.values.retain(|&id, previous| {
                let (width, site) = self.definitions[&id];
                let next = if let Site::Parameter(block, index) = site
                    && block == to
                {
                    self.refined(env, &args[index], facts)
                } else {
                    overridden(id, facts).unwrap_or_else(|| lookup(env, id, width))
                };
                let joined = previous.join(next);
                if *previous == joined {
                    return true;
                }
                let joined = if widen {
                    previous.widen(joined)
                } else {
                    joined
                };
                values_changed = true;
                *previous = joined;
                !is_top(joined)
            });
            // The order already has finite height: intersect with this
            // predecessor even when the independent scalar bounds widen.
            let relations_changed = if work.exhausted() {
                old.relations.clear()
            } else if old.relations.is_empty() {
                false
            } else {
                let next = next_relations(work);
                old.relations.join(&next, work)
            };
            Ok(Changed {
                values: values_changed || sp_changed || cell_changed,
                relations: relations_changed,
            })
        } else {
            budget.spend(env.capacity() + params.len())?;
            budget.spend(registers.len())?;
            let mut first = Env::default();
            for (&id, &value) in env {
                if self.live_in(id, to) {
                    first.insert(id, value);
                }
            }
            for &(id, value) in facts.iter().flatten() {
                if self.live_in(id, to) && !is_top(value) {
                    first.insert(id, value);
                }
            }
            // Kill destination-local definitions and evaluate all phi arguments in
            // the source environment before binding any of the new parameters.
            for (param, arg) in params.iter().zip(args) {
                let value = self.refined(env, arg, facts);
                if !is_top(value) {
                    first.insert(param.id, value);
                }
            }
            *entry = Some(State {
                current_cell: cell,
                values: first,
                registers: registers.keys().copied()
                    .chain(returned.into_iter().flat_map(|values| values.iter().map(|(reg, _)| reg)))
                    .chain(returned.into_iter().flat_map(|values| values.remainder_claims().map(|claim| RegId(claim.register))))
                    .filter_map(|reg| Some((reg, edge_reg(reg)?))).collect(),
                relations: next_relations(work),
                preserves_entry_sp: *preserves_entry_sp,
            });
            Ok(Changed {
                values: true,
                relations: true,
            })
        }
    }
}

#[derive(Default)]
pub(super) struct Scratch {
    args: Vec<AbsVal>,
    results: Vec<AbsVal>,
    pub(super) relations: RelationWork,
}

pub(super) struct Changed {
    pub(super) values: bool,
    pub(super) relations: bool,
}

pub(super) struct Incoming<'a> {
    pub(super) state: &'a State,
    pub(super) guard: &'a Guard,
    pub(super) args: &'a [Operand],
    pub(super) params: &'a [Binding],
    pub(super) widen: bool,
    pub(super) after_call: Option<(&'a Term, CallFacts<'a>)>,
}

fn lookup(env: &Env, id: ValueId, width: Width) -> AbsVal {
    env.get(&id).copied().unwrap_or_else(|| AbsVal::top(width))
}

pub(super) fn is_top(value: AbsVal) -> bool {
    value == AbsVal::top(value.width())
}

pub(super) fn immediate(bits: &Bits) -> AbsVal {
    if bits.width().bits() <= 64 {
        AbsVal::constant(bits.width(), bits.low_u64())
    } else {
        AbsVal::top(bits.width())
    }
}

/// An informative scalar fact small enough to transport across a memory boundary.
pub(crate) fn stored_value(value: AbsVal) -> Option<AbsVal> {
    (value.width().bits() <= 64 && !is_top(value)).then_some(value)
}
