//! Sparse abstract values at block terminators of a verified SSA CFG.
mod claims;
mod domain;
mod facts;
mod relations;
pub use facts::{
    SaturationCounts, compare_saturation, optimize_with_fact_sources, optimize_with_facts,
    optimize_with_rule_packs,
};
pub(crate) use facts::clean_with_fact_sources;

pub(crate) use domain::transfer_into;
pub use domain::{AbsVal, transfer};
pub use claims::{
    RemainderBasis, RemainderClaim, RemainderEvidence, RemainderExit, RemainderObligations,
    RemainderScope, RemainderTransport, RemainderTrust, RemainderUse, ScopedRemainder,
};
pub use relations::Relation;

use arch_common::Abi;
use ir_core::{MemoryContract, ast::*, memory::RegisterEffect, verify::verify};
use ir_passes::ReadOnlyImage;
use relations::{Comparison, Phi, Relations, Work as RelationWork};
use crate::fx::FxHashMap;
use std::{cmp::Reverse, collections::BinaryHeap, ops::Range};

const MIN_WORK: usize = 2_000_000;
const MAX_WORK: usize = 32_000_000;
const WIDEN_AFTER: u8 = 2;
const NARROW_PASSES: usize = 2;
type Env = FxHashMap<ValueId, AbsVal>;
type RegisterEnv = FxHashMap<RegId, RegisterValue>;

#[derive(Clone, Copy, PartialEq, Eq, Debug)]
struct RegisterValue {
    value: AbsVal,
    // Branch facts can refine the current version while this alias dominates.
    alias: Option<ValueId>,
    // The pre-call divisor SSA value of a scoped strict unsigned upper bound.
    // The result register gets an SSA name only when read in the continuation.
    below: Option<ValueId>,
}
/// Edge facts: the tested condition, both compared operands, a widened flag
/// test, then the facts [`ValueAnalysis::derive`] infers from them.
type Refinements = [Option<(ValueId, AbsVal)>; FACT_SLOTS];
const FACT_SLOTS: usize = 16;
const NO_FACTS: Refinements = [None; FACT_SLOTS];
/// Recomputed definitions per edge, for its facts' users and for its arguments.
const DERIVE_STEPS: usize = 32;
/// Definitions recomputed below an edge argument.
const PULL_DEPTH: usize = 6;
/// A projection's source operand, the known-zero and known-one bits the
/// projected value fixes in it, and the unsigned bounds it gives it.
type Projection<'a> = (&'a Operand, u64, u64, Option<(u64, u64)>);

#[derive(Clone, Debug, Default)]
struct State {
    values: Env,
    registers: RegisterEnv,
    relations: Relations,
    preserves_entry_sp: bool,
    /// Full scalar load/store source whose bytes are still current under `cell`.
    current_cell: Option<ValueId>,
}

/// This bitvector is available only while the register still holds its entry value.
struct EntryStackPointer {
    reg: RegId,
    value: AbsVal,
}

/// Whether the callee of a call keeps a register. For the stack pointer under
/// an ABI whose return pops (`call_return_stack_adjust != 0`), frame recovery
/// reads a proof as: the callee's returns advance it by exactly that
/// adjustment; the value analysis reads every proof as an unchanged version,
/// so no proof it receives claims such a stack pointer.
pub(crate) type Preserves<'a> = dyn Fn(&Term, RegId) -> bool + 'a;
/// Callee return summaries by direct call site.
pub(crate) trait Returns {
    /// The callee's [`ReturnValues`] that hold at this call's continuation, if any.
    fn at(&self, term: &Term) -> Option<&ReturnValues>;
}

/// Proved callee facts a direct call's continuation may use. Without either,
/// no register version crosses a call.
#[derive(Clone, Copy, Default)]
pub(crate) struct CallFacts<'a> {
    pub preserves: Option<&'a Preserves<'a>>,
    pub returns: Option<&'a dyn Returns>,
}

/// Register values at every modeled return of one function to its caller, for
/// any entry state. An absent register is unconstrained. These are facts of the
/// value and frame analyses that produced them, under the same contracts; they
/// say nothing about executions that leave through a trap or never return.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ReturnValues {
    /// Set when some return is an exit only for this incoming link-mode bit:
    /// the values then hold only at a call site that establishes it.
    mode: Option<bool>,
    /// Sorted by register; never Top.
    values: Vec<(RegId, AbsVal)>,
    /// Validated scoped claims, sorted by result register.
    remainders: Vec<RemainderClaim>,
    /// No path leaves the function: it has no reachable return, trap exit or
    /// unresolved transfer, and no unmodeled instruction. A caller's
    /// continuation after a call to it is unreachable.
    never: bool,
}

impl ReturnValues {
    pub fn is_empty(&self) -> bool {
        self.values.is_empty() && self.remainders.is_empty() && !self.never
    }

    /// Whether no call of the function ever comes back (see the field).
    pub fn never(&self) -> bool {
        self.never
    }

    pub fn mode(&self) -> Option<bool> {
        self.mode
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = (RegId, AbsVal)> + '_ {
        self.values.iter().copied()
    }

    pub fn get(&self, reg: RegId) -> Option<AbsVal> {
        let at = self.values.binary_search_by_key(&reg, |&(r, _)| r).ok()?;
        Some(self.values[at].1)
    }

    pub fn remainder_claims(&self) -> impl ExactSizeIterator<Item = &RemainderClaim> {
        self.remainders.iter()
    }

    fn remainder_claim(&self, reg: RegId) -> Option<&RemainderClaim> {
        let at = self.remainders.binary_search_by_key(&reg.0, |claim| claim.register).ok()?;
        Some(&self.remainders[at])
    }

    /// Whether the summary holds at a call whose link write establishes `token`.
    pub fn applies(&self, token: Option<bool>) -> bool {
        self.mode.is_none_or(|bit| token == Some(bit))
    }

    /// A summary from its parts, as another image's index exports it: the
    /// values sorted by register, and no Top among them.
    pub(crate) fn from_parts(mode: Option<bool>, mut values: Vec<(RegId, AbsVal)>, remainders: Vec<RemainderClaim>, never: bool) -> Self {
        values.retain(|&(_, value)| value != AbsVal::top(value.width()));
        values.sort_unstable_by_key(|&(reg, _)| reg);
        values.dedup_by_key(|&mut (reg, _)| reg);
        Self { mode, values, remainders, never }
    }
}

#[derive(Clone, Copy, Default)]
struct Assumptions<'a, 'image> {
    image: Option<&'a ReadOnlyImage<'image>>,
    entry_sp: Option<&'a EntryStackPointer>,
    stack_reads: Option<&'a Env>,
    stack_loads: Option<&'a Env>,
    call_registers: Option<CallFacts<'a>>,
    entry_arg: Option<(RegId, AbsVal)>,
    cell: Option<&'a PlainRamCell<'a>>,
}

impl<'a> Assumptions<'a, '_> {
    fn entry(self) -> State {
        let mut state = State { preserves_entry_sp: self.entry_sp.is_some(), ..State::default() };
        if let Some((reg, value)) = self.entry_arg {
            state.registers.insert(reg, RegisterValue { value, alias: None, below: None });
        }
        state
    }

    fn after_call(self, f: &Function, block: usize) -> Option<(&Term, CallFacts<'a>)> {
        let term = &f.blocks[block].term;
        if !matches!(term, Term::Call { .. }) { return None; }
        Some((term, self.call_registers?))
    }

    fn returned_at(self, f: &Function, block: usize) -> Option<&'a ReturnValues> {
        let (term, facts) = self.after_call(f, block)?;
        facts.returns?.at(term)
    }
}

#[derive(Default)]
struct Guard {
    values: Refinements,
    relation: Option<Comparison>,
    tested: [Option<ValueId>; 4],
}

struct Budget(usize);

impl Budget {
    fn spend(&mut self, work: usize) -> Result<(), String> {
        self.0 = self
            .0
            .checked_sub(work)
            .ok_or("value analysis exceeds work budget")?;
        Ok(())
    }
}

#[derive(Clone, Copy, Debug)]
enum Site {
    Function,
    Parameter(usize, usize),
    Instruction(usize, usize),
}

impl Site {
    fn block(self) -> Option<usize> {
        match self {
            Self::Function => None,
            Self::Parameter(block, _) | Self::Instruction(block, _) => Some(block),
        }
    }
}

/// The total pure instructions reading each value, as `(block, instruction)`
/// sites in program order: `sites[start..start + len]` for `index[id]`.
#[derive(Debug, Default)]
struct Users {
    index: FxHashMap<ValueId, (usize, usize)>,
    sites: Vec<(usize, usize)>,
}

impl Users {
    fn new(f: &Function, budget: &mut Budget) -> Result<Self, String> {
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

    fn of(&self, id: ValueId) -> &[(usize, usize)] {
        self.index.get(&id).map_or(&[], |&(first, len)| &self.sites[first..first + len])
    }
}

/// Record `value` for `id` on an edge, replacing an earlier fact for it. A
/// fact with no free slot left is dropped, which only loses precision.
fn set_fact(facts: &mut Refinements, id: ValueId, value: AbsVal) {
    if let Some(slot) = facts.iter_mut().flatten().find(|(key, _)| *key == id) {
        slot.1 = value;
    } else if let Some(slot) = facts.iter_mut().find(|slot| slot.is_none()) {
        *slot = Some((id, value));
    }
}

/// Bits `0..width` set (all for a width of 64 bits or more).
fn width_mask(width: Width) -> u64 {
    match width.bits() {
        64.. => u64::MAX,
        bits => (1 << bits) - 1,
    }
}

#[derive(Debug)]
pub struct ValueAnalysis {
    definitions: FxHashMap<ValueId, (Width, Site)>,
    dominance: Vec<Range<usize>>,
    order: Vec<usize>,
    exits: Vec<Option<State>>,
    /// Call blocks whose callee never comes back: their continuation edge
    /// is not taken from them.
    ended: Vec<bool>,
    /// Full scalar copies only: the store dominates the reload, the bytes are
    /// private and aligned, and neither representation nor endianness changes.
    pub(crate) spill_copies: FxHashMap<ValueId, ValueId>,
    remainder_uses: Vec<RemainderUse>,
    users: Users,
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

    pub fn reachable_edge(&self, f: &Function, from: BlockId, index: usize) -> bool {
        let block = from.0 as usize;
        !self.ended[block] && self.exits[block].as_ref().is_some_and(|env| {
            self.outgoing(f, block, env).nth(index).is_some_and(|(_, guard)| guard.is_some())
        })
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

    fn register_value(&self, env: &Env, reg: RegisterValue, facts: &Refinements) -> AbsVal {
        reg.alias
            .and_then(|id| overridden(id, facts).or_else(|| env.get(&id).copied()))
            .and_then(|known| reg.value.intersect(known))
            .unwrap_or(reg.value)
    }

    /// Call edges on which the nonzero, width and link-mode obligations held.
    /// This does not claim that the result register was subsequently read.
    pub fn remainder_uses(&self) -> &[RemainderUse] {
        &self.remainder_uses
    }

    fn remainder_at_call(&self, state: &State, claim: &RemainderClaim) -> Option<(AbsVal, Option<ValueId>)> {
        let width = claim.scoped.width()?;
        let &held = state.registers.get(&RegId(claim.divisor))?;
        if held.value.width() != width {
            return None;
        }
        let divisor = self.register_value(&state.values, held, &NO_FACTS);
        if divisor.contains(0)
            && !held.alias.is_some_and(|id| state.relations.differs_from(id, |other| {
                state.values.get(&other).is_some_and(|&value| singleton(value) == Some(0))
            }))
        {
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

    fn value(&self, env: &Env, arg: &Operand) -> AbsVal {
        match arg {
            Operand::Imm(bits) => immediate(bits),
            Operand::Value(id) => env
                .get(id)
                .copied()
                .unwrap_or_else(|| AbsVal::top(self.definitions[id].0)),
        }
    }

    fn refined(&self, env: &Env, arg: &Operand, facts: &Refinements) -> AbsVal {
        if let Operand::Value(id) = arg
            && let Some(value) = overridden(*id, facts)
        {
            return value;
        }
        self.value(env, arg)
    }

    fn instruction<'a>(&self, f: &'a Function, arg: &Operand) -> Option<&'a Inst> {
        let Operand::Value(id) = arg else {
            return None;
        };
        let Site::Instruction(block, inst) = self.definitions[id].1 else {
            return None;
        };
        Some(&f.blocks[block].insts[inst])
    }

    /// An exact machine-flag idiom: `eq/ne (zext bv1), 0/1`.
    fn widened_test<'a>(
        &self,
        f: &'a Function,
        test: &'a Inst,
        truth: bool,
    ) -> Option<(&'a Operand, &'a Operand, bool)> {
        let Op::Binary(op @ (Binary::Eq | Binary::Ne)) = test.op else {
            return None;
        };
        let (widened, bits) = match test.args.as_slice() {
            [widened @ Operand::Value(_), Operand::Imm(bits)]
            | [Operand::Imm(bits), widened @ Operand::Value(_)] => (widened, bits),
            _ => return None,
        };
        let literal = bits.low_u64();
        if literal > 1 || bits.as_biguint().is_some_and(|wide| wide.bits() > 1) {
            return None;
        }
        let ext = self.instruction(f, widened)?;
        let [flag @ Operand::Value(id)] = ext.args.as_slice() else {
            return None;
        };
        if !matches!(ext.op, Op::ZExt(_)) || self.definitions[id].0 != Width::B1 {
            return None;
        }
        let equal = (op == Binary::Eq) == truth;
        Some((widened, flag, equal == (literal == 1)))
    }

    /// What the branch out of `from` establishes on the edge where `cond`
    /// is `truth` (passing `args`), and what follows from it; `None` if the
    /// edge is infeasible.
    fn branch(&self, f: &Function, from: usize, env: &State, cond: &Operand, truth: bool, args: &[Operand]) -> Option<Guard> {
        let mut guard = self.tested(f, env, cond, truth)?;
        if guard.values.iter().any(Option::is_some) {
            self.derive(f, from, &env.values, &mut guard.values, args)?;
        }
        Some(guard)
    }

    /// Facts implied by an edge's tested facts. A masked, extended or
    /// truncated operand's known bits and bounds go back to its source; the
    /// total pure definitions available where `from` ends (in a block that
    /// dominates it) are recomputed from refined operands; and each edge
    /// argument computed before the branch (a `cmov`) is recomputed from its
    /// operands, a few definitions deep. Each fact is a sound value on the
    /// edge, so an empty intersection with the source state proves the edge
    /// infeasible: `None`. Facts are visited once in order; a later
    /// tightening of a visited one is kept but not propagated again.
    fn derive(&self, f: &Function, from: usize, env: &Env, facts: &mut Refinements, edge: &[Operand]) -> Option<()> {
        let current = |facts: &Refinements, arg: &Operand| self.refined(env, arg, facts);
        // Tested facts can leave holes; new facts fill the first free slot, after every visited one.
        facts.sort_unstable_by_key(Option::is_none);
        // Slots are few: the sources of tested operands first, then the edge's
        // own arguments, then whatever else the users of those facts compute.
        let mut next = 0;
        while next < FACT_SLOTS {
            let Some((id, value)) = facts[next] else { break };
            next += 1;
            if let Some(inst) = self.instruction(f, &Operand::Value(id))
                && let Some((source, zero, one, bounds)) = self.projected(inst, value, |arg| singleton(current(facts, arg)))
            {
                let prior = current(facts, source);
                let mut refined = prior.restrict_known_bits(zero, one)?;
                if let Some((low, high)) = bounds {
                    refined = refined.restrict_unsigned(low, high)?;
                }
                if refined != prior && let Operand::Value(source) = source {
                    set_fact(facts, *source, refined);
                }
            }
        }
        let mut steps = DERIVE_STEPS;
        let mut results = Vec::new();
        for arg in edge {
            if let Operand::Value(id) = arg
                && overridden(*id, facts).is_none()
            {
                let prior = current(facts, arg);
                let pulled = self.pulled(f, from, env, facts, arg, PULL_DEPTH, &mut steps, &mut results)?;
                if pulled != prior {
                    set_fact(facts, *id, pulled);
                }
            }
        }
        let mut steps = DERIVE_STEPS;
        let mut args = Vec::new();
        let mut next = 0;
        'facts: while next < FACT_SLOTS {
            let Some((id, _)) = facts[next] else { break };
            next += 1;
            for &(block, index) in self.users.of(id) {
                if steps == 0 {
                    break 'facts;
                }
                if !self.dominates(block, from) {
                    continue;
                }
                steps -= 1;
                let inst = &f.blocks[block].insts[index];
                args.clear();
                args.extend(inst.args.iter().map(|arg| current(facts, arg)));
                transfer_into(&inst.op, &args, &inst.results, &mut results);
                for (result, &computed) in inst.results.iter().zip(&results) {
                    let prior = current(facts, &Operand::Value(result.id));
                    let refined = prior.intersect(computed)?;
                    if refined != prior {
                        set_fact(facts, result.id, refined);
                    }
                }
            }
        }
        Some(())
    }

    /// `arg` on an edge out of `from` under `facts`: a total pure definition
    /// in a block dominating `from` is recomputed from its operands, `depth`
    /// definitions deep, and intersected with its value there. `None` if the
    /// two are disjoint (the edge is infeasible).
    #[expect(clippy::too_many_arguments, reason = "one recursive evaluation and its shared budget and buffer")]
    fn pulled(
        &self, f: &Function, from: usize, env: &Env, facts: &Refinements, arg: &Operand, depth: usize,
        steps: &mut usize, results: &mut Vec<AbsVal>,
    ) -> Option<AbsVal> {
        let prior = self.refined(env, arg, facts);
        let Operand::Value(id) = arg else { return Some(prior) };
        let Site::Instruction(block, index) = self.definitions[id].1 else { return Some(prior) };
        let inst = &f.blocks[block].insts[index];
        if depth == 0 || *steps == 0 || overridden(*id, facts).is_some() || !inst.op.is_total_pure()
            || inst.args.len() > 3 || !self.dominates(block, from)
        {
            return Some(prior);
        }
        *steps -= 1;
        let mut args = [prior; 3];
        for (slot, arg) in args.iter_mut().zip(&inst.args) {
            *slot = self.pulled(f, from, env, facts, arg, depth - 1, steps, results)?;
        }
        transfer_into(&inst.op, &args[..inst.args.len()], &inst.results, results);
        let output = inst.results.iter().position(|r| r.id == *id).expect("the defining instruction binds the value");
        prior.intersect(results[output])
    }

    /// For a result `value` of an `and` with a mask known on the edge
    /// (`constant`), a zero extension, or a bit-field projection (`extract` at
    /// any offset, `trunc`) of a value of at most 64 bits: the source operand,
    /// the known-zero and known-one bits that value fixes in it, and unsigned bounds.
    fn projected<'a>(&self, inst: &'a Inst, value: AbsVal, constant: impl Fn(&Operand) -> Option<u64>) -> Option<Projection<'a>> {
        let (zero, one) = value.known_bits()?;
        let width = |arg: &Operand| match arg {
            Operand::Value(id) => self.definitions[id].0,
            Operand::Imm(bits) => bits.width(),
        };
        match (&inst.op, inst.args.as_slice()) {
            (Op::Binary(Binary::And), [a, b]) if width(a).bits() <= 64 => {
                let (source, mask) = match (constant(a), constant(b)) {
                    (_, Some(mask)) if matches!(a, Operand::Value(_)) => (a, mask),
                    (Some(mask), _) if matches!(b, Operand::Value(_)) => (b, mask),
                    _ => return None,
                };
                Some((source, zero & mask, one & mask, None))
            }
            (Op::ZExt(_), [source @ Operand::Value(id)]) => {
                let (low, high) = value.unsigned()?;
                let wide = width_mask(self.definitions[id].0);
                Some((source, zero & wide, one & wide, Some((low, high.min(wide)))))
            }
            (Op::Trunc(_) | Op::Extract { .. }, [source @ Operand::Value(_)]) if width(source).bits() <= 64 => {
                let lo = if let Op::Extract { lo, .. } = inst.op { u32::from(lo) } else { 0 };
                let field = width_mask(value.width());
                Some((source, (zero & field) << lo, (one & field) << lo, None))
            }
            _ => None,
        }
    }

    fn tested(&self, f: &Function, env: &State, cond: &Operand, truth: bool) -> Option<Guard> {
        let State { values, relations, .. } = env;
        let id = |operand: &Operand| match operand {
            Operand::Value(id) => Some(*id),
            Operand::Imm(_) => None,
        };
        let bit = u64::from(truth);
        let prior = self.value(values, cond);
        let value = prior.restrict_unsigned(bit, bit)?;
        let mut guard = Guard { relation: None, tested: [None, None, id(cond), None], ..Guard::default() };
        guard.values[0] = fact(cond, prior, value);
        let Some(test) = self.instruction(f, cond) else {
            return Some(guard);
        };
        let (test, truth) = if let Some((widened, flag, set)) = self.widened_test(f, test, truth) {
            let prior = self.value(values, widened);
            let bit = u64::from(set);
            guard.values[3] = fact(widened, prior, prior.restrict_unsigned(bit, bit)?);
            guard.tested[3] = id(widened);
            (self.instruction(f, flag), set)
        } else {
            (Some(test), truth)
        };
        if let Some(test) = test
            && let Op::Binary(op) = test.op
            && let Some(rel) = relations::comparison(op)
        {
            let [lhs, rhs] = test.args.as_slice() else {
                unreachable!("verified binary comparison");
            };
            let (lhs, rhs, rel) = if truth {
                (lhs, rhs, rel)
            } else {
                relations::negate((lhs, rhs, rel))
            };
            if lhs == rhs {
                return match rel {
                    Relation::Eq | Relation::Ule | Relation::Sle => Some(guard),
                    Relation::Ne | Relation::Ult | Relation::Slt => None,
                };
            }
            guard.tested[0] = id(lhs);
            guard.tested[1] = id(rhs);
            if let (Operand::Value(a), Operand::Value(b)) = (lhs, rhs) {
                guard.relation = Some((*a, *b, rel));
            }
            if guard
                .relation
                .is_some_and(|fact| relations.contains(relations::negate(fact)))
            {
                return None;
            }
            let (left, right) = (self.value(values, lhs), self.value(values, rhs));
            let (new_left, new_right) = match rel {
                Relation::Eq | Relation::Ne => {
                    let equal = rel == Relation::Eq;
                    if let (Operand::Imm(a), Operand::Imm(b)) = (lhs, rhs) {
                        return ((a == b) == equal).then_some(guard);
                    }
                    equality(left, right, equal)?
                }
                Relation::Ult => ordered(left, right, false, true)?,
                Relation::Ule => ordered(left, right, false, false)?,
                Relation::Slt => ordered(left, right, true, true)?,
                Relation::Sle => ordered(left, right, true, false)?,
            };
            guard.values[1] = fact(lhs, left, new_left);
            guard.values[2] = fact(rhs, right, new_right);
        }
        Some(guard)
    }

    fn outgoing<'a>(
        &'a self,
        f: &'a Function,
        block: usize,
        env: &'a State,
    ) -> impl Iterator<Item = (&'a Edge, Option<Guard>)> {
        let body = &f.blocks[block];
        body.term.edges().enumerate().map(move |(index, edge)| {
            let facts = match &body.term {
                Term::BranchIf { cond, .. } => self.branch(f, block, env, cond, index == 0, &edge.args),
                Term::Jump(_) | Term::Call { .. } => Some(Guard::default()),
                Term::Return(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => {
                    unreachable!("terminal exit has no CFG successors")
                }
            };
            (edge, facts)
        })
    }

    fn evaluate(
        &self,
        body: &Block,
        state: &mut State,
        scratch: &mut Scratch,
        budget: &mut Budget,
        assumptions: Assumptions<'_, '_>,
    ) -> Result<(), String> {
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

    fn merge(
        &self,
        to: usize,
        entry: &mut Option<State>,
        incoming: Incoming<'_>,
        work: &mut RelationWork,
        budget: &mut Budget,
    ) -> Result<Changed, String> {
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
        let returned = after_call.and_then(|(term, policy)| policy.returns.and_then(|values| values.at(term)));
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
            let remainder = returned.and_then(|values| self.remainder_at_call(state, values.remainder_claim(reg)?));
            let below = remainder.and_then(|(_, alias)| alias.and_then(project_bound));
            let value = returned.and_then(|values| values.get(reg));
            let exported = match (value, remainder) {
                (Some(value), Some((range, _))) if value.width() == range.width() => value.intersect(range).or(Some(value)),
                (value, _) if value.is_some() => value,
                (_, remainder) => remainder.map(|(range, _)| range),
            };
            if !preserved(reg) {
                let value = exported?;
                let below = below.filter(|_| remainder.is_some_and(|(range, _)| range.width() == value.width()));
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
                        if remainder.is_some_and(|(range, _)| range.width() == kept.value.width()) {
                            kept.below = below.or(kept.below);
                        }
                    }
                    Some(_) => {}
                    None => {
                        let below = below.filter(|_| remainder.is_some_and(|(range, _)| range.width() == exported.width()));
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
struct Scratch {
    args: Vec<AbsVal>,
    results: Vec<AbsVal>,
    relations: RelationWork,
}

struct Changed {
    values: bool,
    relations: bool,
}

struct Incoming<'a> {
    state: &'a State,
    guard: &'a Guard,
    args: &'a [Operand],
    params: &'a [Binding],
    widen: bool,
    after_call: Option<(&'a Term, CallFacts<'a>)>,
}

fn lookup(env: &Env, id: ValueId, width: Width) -> AbsVal {
    env.get(&id).copied().unwrap_or_else(|| AbsVal::top(width))
}

fn is_top(value: AbsVal) -> bool {
    value == AbsVal::top(value.width())
}

fn immediate(bits: &Bits) -> AbsVal {
    if bits.width().bits() <= 64 {
        AbsVal::constant(bits.width(), bits.low_u64())
    } else {
        AbsVal::top(bits.width())
    }
}

fn fact(arg: &Operand, prior: AbsVal, value: AbsVal) -> Option<(ValueId, AbsVal)> {
    if let Operand::Value(id) = arg
        && prior != value
    {
        Some((*id, value))
    } else {
        None
    }
}

fn overridden(id: ValueId, facts: &Refinements) -> Option<AbsVal> {
    facts
        .iter()
        .flatten()
        .find_map(|&(key, value)| (key == id).then_some(value))
}

// The caller rewrites the false arm by swapping the operands and toggling strictness.
fn ordered(lhs: AbsVal, rhs: AbsVal, signed: bool, strict: bool) -> Option<(AbsVal, AbsVal)> {
    if signed {
        if let (Some((a, b)), Some((c, d))) = (lhs.signed(), rhs.signed()) {
            let delta = i64::from(strict);
            return Some((
                lhs.restrict_signed(a, b.min(d.checked_sub(delta)?))?,
                rhs.restrict_signed(c.max(a.checked_add(delta)?), d)?,
            ));
        }
    } else if let (Some((a, b)), Some((c, d))) = (lhs.unsigned(), rhs.unsigned()) {
        let delta = u64::from(strict);
        return Some((
            lhs.restrict_unsigned(a, b.min(d.checked_sub(delta)?))?,
            rhs.restrict_unsigned(c.max(a.checked_add(delta)?), d)?,
        ));
    }
    Some((lhs, rhs))
}

fn singleton(value: AbsVal) -> Option<u64> {
    let (a, b) = value.unsigned()?;
    (a == b).then_some(a)
}

fn exclude(value: AbsVal, point: u64) -> Option<AbsVal> {
    let Some((lo, hi)) = value.unsigned() else {
        return Some(value);
    };
    if point == lo {
        return value.restrict_unsigned(lo.checked_add(1)?, hi);
    }
    if point == hi {
        return value.restrict_unsigned(lo, hi.checked_sub(1)?);
    }
    if let Some((lo, hi)) = value.signed() {
        let shift = 64 - value.width().bits();
        let point = ((point << shift) as i64) >> shift;
        if point == lo {
            return value.restrict_signed(lo.checked_add(1)?, hi);
        }
        if point == hi {
            return value.restrict_signed(lo, hi.checked_sub(1)?);
        }
    }
    // An interior hole in both intervals is not representable here.
    Some(value)
}

fn equality(lhs: AbsVal, rhs: AbsVal, equal: bool) -> Option<(AbsVal, AbsVal)> {
    if equal {
        let both = lhs.intersect(rhs)?;
        Some((both, both))
    } else {
        let left = if let Some(point) = singleton(rhs) {
            exclude(lhs, point)?
        } else {
            lhs
        };
        let right = if let Some(point) = singleton(lhs) {
            exclude(rhs, point)?
        } else {
            rhs
        };
        Some((left, right))
    }
}

struct Cfg {
    order: Vec<usize>,
    rank: Vec<usize>,
    dominance: Vec<Range<usize>>,
}

fn cfg(f: &Function, budget: &mut Budget) -> Result<Cfg, String> {
    let n = f.blocks.len();
    budget.spend(n)?;
    let mut order = Vec::with_capacity(n);
    let mut seen = vec![false; n];
    let mut heads = vec![None; n];
    let mut incoming = Vec::with_capacity(n - 1);
    let mut stack = vec![(0, f.blocks[0].term.edges())];
    seen[0] = true;
    while let Some((from, successors)) = stack.last_mut() {
        if let Some(edge) = successors.next() {
            let to = edge.block.0 as usize;
            incoming.push((*from, heads[to]));
            heads[to] = Some(incoming.len() - 1);
            if !seen[to] {
                seen[to] = true;
                stack.push((to, f.blocks[to].term.edges()));
            }
        } else {
            order.push(*from);
            stack.pop();
        }
    }
    order.reverse();
    let mut rank = vec![0; n];
    for (index, &block) in order.iter().enumerate() {
        rank[block] = index;
    }

    // Immediate dominators, indexed by reverse postorder rank. Every parent has
    // a lower rank, so predecessor-chain intersections converge by walking up.
    let mut idom = vec![n; n];
    idom[0] = 0;
    loop {
        let mut changed = false;
        budget.spend(n - 1)?;
        for (index, &block) in order.iter().enumerate().skip(1) {
            let mut parent = n;
            let mut pred = heads[block];
            while let Some(i) = pred {
                budget.spend(1)?;
                let (from, next) = incoming[i];
                pred = next;
                let mut from = rank[from];
                if idom[from] == n {
                    continue;
                }
                if parent == n {
                    parent = from;
                    continue;
                }
                while parent != from {
                    budget.spend(1)?;
                    if parent > from {
                        parent = idom[parent];
                    } else {
                        from = idom[from];
                    }
                }
            }
            changed |= parent != idom[index];
            idom[index] = parent;
        }
        if !changed {
            break;
        }
    }

    let mut links = vec![[n; 2]; n]; // first child, next sibling
    for (child, &parent) in idom.iter().enumerate().skip(1) {
        links[child][1] = links[parent][0];
        links[parent][0] = child;
    }
    let mut dominance = vec![0..0; n];
    let (mut current, mut next_index) = (0, 0);
    'walk: loop {
        dominance[order[current]].start = next_index;
        next_index += 1;
        let child = links[current][0];
        if child != n {
            current = child;
            continue;
        }
        loop {
            dominance[order[current]].end = next_index;
            if current == 0 {
                break 'walk;
            }
            let sibling = links[current][1];
            if sibling != n {
                current = sibling;
                break;
            }
            current = idom[current];
        }
    }
    Ok(Cfg {
        order,
        rank,
        dominance,
    })
}

/// Propagate abstract values through the CFG, widening repeated backedge updates
/// and then recovering facts in bounded descending passes.
/// A budget failure reports an error, not a partially converged result.
pub fn analyze(f: &Function) -> Result<ValueAnalysis, String> {
    verify(f)?;
    analyze_verified(f)
}

/// An explicit conditional premise: one naturally aligned, live cell in
/// ordinary byte-addressed RAM, without mirrors, concurrent writes or
/// side-effecting reads. The address is constant or a function entry parameter.
/// A listed direct call preserves both the bytes and this storage lifetime
/// on every normal return. A may-write summary alone does not establish that.
pub struct PlainRamCell<'a> {
    pub address: &'a Operand,
    pub pointer: Width,
    pub access: Access,
    pub preserving_calls: &'a std::collections::BTreeSet<ir_core::provenance::Address>,
}

impl PlainRamCell<'_> {
    fn matches(&self, address: &Operand, access: Access) -> bool {
        address == self.address && access.width == self.access.width && access.endian == self.access.endian
            && access.align <= self.access.align
    }

    fn clear_of(&self, address: &Operand, width: Width) -> bool {
        let (Operand::Imm(a), Operand::Imm(b)) = (self.address, address) else { return false };
        a.width() == b.width() && crate::effects::clear_of_field(self.pointer, a.low_u64() as i64,
            self.access.width, b.low_u64() as i64, width)
    }
}

/// Numeric facts conditional on `cell`; never exported as unconditional return
/// or memory effects. A fresh reload has its previous value only until a kill.
pub fn analyze_with_plain_ram_cell(f: &Function, cell: &PlainRamCell<'_>) -> Result<ValueAnalysis, String> {
    verify(f)?;
    let bits = cell.access.width.bits();
    let natural = bits / 8;
    if bits > 64 || !bits.is_multiple_of(8) || !natural.is_power_of_two()
        || !cell.access.align.is_power_of_two() || cell.access.align < natural || cell.pointer.bits() > 64 {
        return Err("invalid plain RAM cell width or alignment".into());
    }
    let valid = match cell.address {
        Operand::Imm(a) => a.width() == cell.pointer && a.low_u64().is_multiple_of(u64::from(cell.access.align)),
        Operand::Value(id) => f.params.iter().any(|v| v.id == *id && v.width == cell.pointer),
    };
    if !valid { return Err("cell address is not an aligned constant or entry parameter of pointer width".into()); }
    analyze_verified_with(f, Assumptions { cell: Some(cell), ..Default::default() })
}

/// Analyze with the explicit assumption that the ABI's architectural stack
/// pointer is aligned at external function entry. This assumption does not
/// constrain function parameters, replacement register values, or calls.
/// Results, including definition known bits, are conditional on this contract.
pub fn analyze_with_entry_stack_alignment(f: &Function, abi: &Abi<'_>) -> Result<ValueAnalysis, String> {
    verify(f)?;
    if abi.pointer_width.bits() > 64 {
        return Err("stack pointer width exceeds 64 bits".into());
    }
    if !abi.stack_alignment.is_power_of_two() {
        return Err("entry stack alignment must be a power of two".into());
    }
    let entry_sp = (abi.stack_alignment > 1).then(|| EntryStackPointer {
        reg: abi.stack_pointer,
        value: AbsVal::top(abi.pointer_width)
            .restrict_known_bits(u64::from(abi.stack_alignment - 1), 0)
            .expect("an aligned pointer always has a witness"),
    });
    analyze_verified_with(f, Assumptions { entry_sp: entry_sp.as_ref(), ..Assumptions::default() })
}

/// Analyze a function already checked by the IR verifier.
pub(crate) fn analyze_verified(f: &Function) -> Result<ValueAnalysis, String> {
    analyze_verified_with_image(f, None)
}

pub(crate) fn analyze_verified_with_image(
    f: &Function,
    image: Option<&ReadOnlyImage<'_>>,
) -> Result<ValueAnalysis, String> {
    analyze_verified_with(f, Assumptions { image, ..Assumptions::default() })
}

pub(crate) fn analyze_registers(
    f: &Function,
    image: Option<&ReadOnlyImage<'_>>,
    entry_arg: Option<(RegId, AbsVal)>,
    calls: CallFacts<'_>,
) -> Result<ValueAnalysis, String> {
    analyze_verified_with(f, Assumptions { image, call_registers: Some(calls), entry_arg, ..Assumptions::default() })
}

/// An informative scalar fact small enough to transport across a memory boundary.
pub(crate) fn stored_value(value: AbsVal) -> Option<AbsVal> {
    (value.width().bits() <= 64 && !is_top(value)).then_some(value)
}

/// Summarize what every modeled return of `f` to its caller leaves in the
/// registers. `mode` is the link bit a mode-fixed exit requires, if the function's
/// returning paths are closed only under it. Nothing is exported while a reachable
/// transfer is neither a proved return nor proved dead: such an exit could still
/// reach the caller's continuation with any register state. The stack pointer
/// and program counter are never exported (a return may adjust them).
pub(crate) fn return_values(
    f: &Function,
    ranges: &ValueAnalysis,
    frame: &crate::frame::Frame,
    abi: &Abi<'_>,
    mode: Option<bool>,
    basis: RemainderBasis,
    dead: impl Fn(BlockId) -> bool,
) -> ReturnValues {
    let mut joined: Option<std::collections::BTreeMap<RegId, AbsVal>> = None;
    let mut remainders: Option<Vec<(RegId, RegId, Width)>> = None;
    let mut trapped = false;
    // A call whose continuation is taken may come back, or leave through a
    // transfer of the callee's own that is not a return. One to a callee
    // that never comes back takes no continuation.
    let mut called = false;
    let divisors = remainder_divisors(f);
    for (n, body) in f.blocks.iter().enumerate() {
        let block = BlockId(n as u32);
        let Some(state) = ranges.exits[n].as_ref() else { continue };
        // The machine continues past an instruction the lifter did not model.
        if matches!(body.term, Term::TrapExit(TrapReason::Unimplemented))
            || body.insts.iter().any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented)))
        {
            return ReturnValues::default();
        }
        match body.term {
            Term::Return(_) => {}
            Term::IndirectJump { .. } => {
                let fixed = frame.fixed_returns.get(&block);
                if !frame.machine_returns.contains_key(&block) && !fixed.is_some_and(|&bit| mode == Some(bit)) {
                    if fixed.is_some() || !dead(block) {
                        return ReturnValues::default();
                    }
                    continue;
                }
            }
            Term::TrapExit(_) => {
                trapped = true;
                continue;
            }
            Term::Call { .. } => {
                called |= ranges.reachable_edge(f, block, 0);
                continue;
            }
            Term::Jump(_) | Term::BranchIf { .. } => continue,
        }
        // Every return must agree; once two disagree, nothing is left to find.
        if remainders.as_ref().is_none_or(|prior| !prior.is_empty()) {
            let found = remainders_at(&divisors, abi, state);
            remainders = Some(match remainders {
                Some(prior) => prior.into_iter().filter(|pair| found.contains(pair)).collect(),
                None => found,
            });
        }
        let at_exit = |value: RegisterValue| ranges.register_value(&state.values, value, &NO_FACTS);
        if let Some(prior) = &mut joined {
            prior.retain(|reg, value| {
                let Some(next) = state.registers.get(reg).map(|&next| at_exit(next))
                    .filter(|next| next.width() == value.width()) else { return false };
                *value = value.join(next);
                !is_top(*value)
            });
        } else {
            joined = Some(state.registers.iter()
                .filter(|&(&reg, _)| reg != abi.stack_pointer && Some(reg) != abi.program_counter)
                .map(|(&reg, &value)| (reg, at_exit(value)))
                .filter(|&(_, value)| !is_top(value) && value.width().bits() <= 64)
                .collect());
        }
    }
    // No reachable return proves nothing about a continuation: export no
    // value. With no trap exit either, and no call that may come back,
    // nothing comes back at all.
    let never = joined.is_none() && !trapped && !called;
    let remainders = remainders.unwrap_or_default().into_iter()
        .map(|(register, divisor, width)| RemainderClaim {
            register: register.0, divisor: divisor.0, scoped: ScopedRemainder::new(width, mode, basis.clone()),
        }).collect();
    ReturnValues { mode, values: joined.unwrap_or_default().into_iter().collect(), remainders, never }
}

/// The unsigned remainders `f` computes by the entry value of a register:
/// each `urem` result, with the register whose entry value is its divisor.
/// An entry value is a read in the entry block (which nothing re-enters)
/// before anything there writes or clobbers that register.
fn remainder_divisors(f: &Function) -> FxHashMap<ValueId, RegId> {
    let mut divisors = FxHashMap::default();
    let mut urems = f.blocks.iter().flat_map(|b| &b.insts).filter(|inst| inst.op == Op::Binary(Binary::URem)).peekable();
    // The entry block runs once, before anything else: nothing transfers back to it.
    let reentered = || f.blocks.iter().any(|b| match &b.term {
        Term::Jump(target) => target.block == BlockId(0),
        Term::BranchIf { yes, no, .. } => yes.block == BlockId(0) || no.block == BlockId(0),
        Term::Call { continuation, .. } => continuation.block == BlockId(0),
        Term::Return(_) | Term::IndirectJump { .. } | Term::TrapExit(_) => false,
    });
    if urems.peek().is_none() || reentered() {
        return divisors;
    }
    let mut entry_reads = FxHashMap::default();
    let mut written = std::collections::BTreeSet::new();
    for inst in &f.blocks[0].insts {
        if let Op::ReadReg(reg, _) = inst.op {
            if !written.contains(&reg) { entry_reads.insert(inst.results[0].id, reg); }
        } else if let Op::WriteReg(reg, _) = inst.op {
            written.insert(reg);
        } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
            break;
        }
    }
    for inst in urems {
        if let (Some(result), Operand::Value(divisor)) = (inst.results.first(), &inst.args[1])
            && let Some(&reg) = entry_reads.get(divisor)
        {
            divisors.insert(result.id, reg);
        }
    }
    divisors
}

/// The registers that hold, where `state` leaves a block, one of the
/// remainders `divisors` describes, sorted by result register.
fn remainders_at(divisors: &FxHashMap<ValueId, RegId>, abi: &Abi<'_>, state: &State) -> Vec<(RegId, RegId, Width)> {
    if divisors.is_empty() {
        return Vec::new();
    }
    let mut found: Vec<_> = state.registers.iter()
        .filter(|&(&reg, held)| reg != abi.stack_pointer && Some(reg) != abi.program_counter && held.value.width().bits() <= 64)
        .filter_map(|(&reg, value)| Some((reg, *divisors.get(&value.alias?)?, value.value.width())))
        .collect();
    found.sort_unstable();
    found
}

/// Scalar origins are witnesses under frame isolation; using private bytes
/// to constrain control-flow decisions is a separate, opt-in guard contract.
#[derive(Clone, Copy, PartialEq, Eq)]
pub(crate) enum SpillFacts { Origins, GuardValues }

/// A non-escaping local written once and read back: a spill slot.
fn private_spill(frame: &crate::frame::Frame, web: &crate::frame::ScopedSlot) -> bool {
    use crate::frame::{SlotKind, SlotLifetime};
    let slot = &frame.slots[&(web.offset, web.width)];
    slot.kind == SlotKind::Local && slot.lifetime == SlotLifetime::NonEscaping
        && !web.has_entry && web.writes.len() == 1 && !web.reads.is_empty()
}

/// Whether [`analyze_frame_registers`] has a spill to follow in `f`: without
/// one it is the plain register analysis. Frame addresses can be held in SP
/// or in an ABI-saved register across calls; a proof-only guard cannot assume
/// those frame coordinates survived a call that does not prove it keeps them.
pub(crate) fn has_private_spills(f: &Function, abi: &Abi<'_>, frame: &crate::frame::Frame, preserves: Option<&Preserves<'_>>) -> bool {
    frame.contract() == crate::frame::FrameContract::AbiPrivateLocals
        && frame.scoped.iter().any(|web| private_spill(frame, web))
        && !f.blocks.iter().any(|b| matches!(b.term, Term::Call { .. })
            && (abi.call_return_stack_adjust != 0 || abi.callee_saved.iter().copied().chain([abi.stack_pointer])
                .any(|reg| !preserves.is_some_and(|proof| proof(&b.term, reg)))))
}

/// The loads [`analyze_frame_registers`] may give the value stored in a spill
/// slot of `f`; none where it has no spill to follow.
pub(crate) fn private_reloads(
    f: &Function, abi: &Abi<'_>, frame: &crate::frame::Frame, preserves: Option<&Preserves<'_>>,
) -> std::collections::BTreeSet<ir_core::provenance::Site> {
    if !has_private_spills(f, abi, frame, preserves) {
        return Default::default();
    }
    frame.scoped.iter().filter(|web| private_spill(frame, web)).flat_map(|web| web.reads.iter().copied()).collect()
}

pub(crate) fn analyze_frame_registers(
    f: &Function,
    image: Option<&ReadOnlyImage<'_>>,
    abi: &Abi<'_>,
    entry_arg: Option<(RegId, AbsVal)>,
    frame: &crate::frame::Frame,
    calls: CallFacts<'_>,
    spills: SpillFacts,
) -> Result<ValueAnalysis, String> {
    use ir_core::provenance::Site;
    let assumptions = Assumptions { image, call_registers: Some(calls), entry_arg, ..Assumptions::default() };
    if !has_private_spills(f, abi, frame, calls.preserves) {
        return analyze_verified_with(f, assumptions);
    }
    let webs = frame.scoped.iter().filter(|web| private_spill(frame, web));
    let stack_reads = (spills == SpillFacts::GuardValues).then(|| stack_read_facts(f, abi)).transpose()?;
    let assumptions = Assumptions { stack_reads: stack_reads.as_ref(), ..assumptions };
    let base = analyze_verified_with(f, assumptions)?;
    let mut stack_loads = Env::default();
    let mut spill_copies = FxHashMap::default();
    for web in webs {
        let Site::Inst(block, idx) = web.writes[0] else { continue };
        let write = &f.blocks[block.0 as usize].insts[idx];
        let Op::WriteMem(stored) = write.op else { continue };
        let bytes = stored.width.bits() / 8;
        if !stored.width.bits().is_multiple_of(8) || !bytes.is_power_of_two()
            || web.offset > -i64::from(bytes)
        {
            continue;
        }
        let aligned = |align: u16| {
            let required = bytes.max(align);
            abi.stack_alignment >= required && web.offset.rem_euclid(i64::from(required)) == 0
        };
        if !aligned(stored.align) { continue; }
        let value = if spills == SpillFacts::GuardValues {
            base.operand(block, &write.args[1]).filter(|v| *v != AbsVal::top(stored.width))
        } else { None };
        for &read in &web.reads {
            let Site::Inst(read_block, read_idx) = read else { continue };
            if !base.dominates(block.0 as usize, read_block.0 as usize)
                || block == read_block && idx >= read_idx
            {
                continue;
            }
            let inst = &f.blocks[read_block.0 as usize].insts[read_idx];
            if let Op::ReadMem(access) = inst.op
                && access.width == stored.width && access.endian == stored.endian && aligned(access.align)
            {
                let loaded = inst.results[0].id;
                if let Some(value) = value {
                    stack_loads.insert(loaded, value);
                }
                if let Operand::Value(source) = write.args[1] {
                    spill_copies.insert(loaded, source);
                }
            }
        }
    }
    let mut analyzed = if stack_loads.is_empty() {
        base
    } else {
        drop(base);
        analyze_verified_with(f, Assumptions { stack_loads: Some(&stack_loads), ..assumptions })?
    };
    analyzed.spill_copies = spill_copies;
    Ok(analyzed)
}

/// Verified ABI-private input only: unlike entry-only alignment, the affine frame
/// facts rely on ABI-preserved calls. They constrain the SSA result at the specific
/// SP read, not the register itself at other sites or the values passed to a call.
fn analyze_verified_with_abi_stack(f: &Function, abi: &Abi<'_>) -> Result<ValueAnalysis, String> {
    let stack_reads = stack_read_facts(f, abi)?;
    analyze_verified_with(f, Assumptions { stack_reads: Some(&stack_reads), ..Assumptions::default() })
}

fn stack_read_facts(f: &Function, abi: &Abi<'_>) -> Result<Env, String> {
    let (mask, reads) = crate::frame::stack_read_residues(f, abi)?;
    if mask == 0 { return Ok(Env::default()); }
    let top = AbsVal::top(abi.pointer_width);
    Ok(reads
        .map(|(id, low)| {
            let known = top.restrict_known_bits(mask ^ low, low).expect("a residue always fits its pointer");
            (id, known)
        })
        .collect())
}

fn analyze_verified_with(
    f: &Function,
    assumptions: Assumptions<'_, '_>,
) -> Result<ValueAnalysis, String> {
    // A snapshot may contain every dominating definition. A fixed allowance
    // for the whole graph used to reject ordinary, branch-heavy functions
    // just for copying/joining their environments. Allow several complete
    // sweeps proportional to the input, with an absolute denial-of-work cap.
    let size = f.blocks.iter().fold(f.params.len(), |n, b| {
        n.saturating_add(b.params.len()).saturating_add(b.insts.len())
    });
    let work = f.blocks.len().saturating_mul(size).saturating_mul(12).clamp(MIN_WORK, MAX_WORK);
    analyze_with_budget(f, Budget(work), assumptions)
}

fn analyze_with_budget(
    f: &Function,
    mut budget: Budget,
    assumptions: Assumptions<'_, '_>,
) -> Result<ValueAnalysis, String> {
    let Cfg {
        order,
        rank,
        dominance,
    } = cfg(f, &mut budget)?;
    let mut definitions = FxHashMap::default();
    budget.spend(f.params.len())?;
    for param in &f.params {
        definitions.insert(param.id, (param.width, Site::Function));
    }
    for (block, body) in f.blocks.iter().enumerate() {
        budget.spend(body.params.len() + body.insts.len())?;
        for (index, param) in body.params.iter().enumerate() {
            definitions.insert(param.id, (param.width, Site::Parameter(block, index)));
        }
        for (index, inst) in body.insts.iter().enumerate() {
            budget.spend(inst.results.len())?;
            for result in &inst.results {
                definitions.insert(result.id, (result.width, Site::Instruction(block, index)));
            }
        }
    }

    let n = f.blocks.len();
    let mut remainder_calls = Vec::new();
    let ended = (0..n).map(|block| {
        let Some(summary) = assumptions.returned_at(f, block) else { return false };
        if !summary.remainders.is_empty() {
            remainder_calls.push((block, summary));
        }
        summary.never()
    }).collect();
    let mut analysis = ValueAnalysis {
        definitions,
        dominance,
        order: Vec::new(),
        exits: vec![None; n],
        ended,
        spill_copies: FxHashMap::default(),
        remainder_uses: Vec::new(),
        users: Users::new(f, &mut budget)?,
    };
    let mut entries = vec![None; n];
    entries[0] = Some(assumptions.entry());
    let mut pending = BinaryHeap::from([Reverse(0)]);
    let mut queued = vec![false; n];
    let mut backedge_updates = vec![0; n];
    let mut scratch = Scratch::default();
    let mut widened = false;
    while let Some(Reverse(priority)) = pending.pop() {
        let block = order[priority];
        queued[block] = false;
        let entry = entries[block]
            .as_ref()
            .expect("only reached blocks are queued");
        budget.spend(entry.values.capacity() + entry.registers.len())?;
        let mut env = entry.clone();
        let body = &f.blocks[block];
        analysis.evaluate(body, &mut env, &mut scratch, &mut budget, assumptions)?;

        for (edge, guard) in analysis.outgoing(f, block, &env) {
            budget.spend(1)?;
            let Some(guard) = guard else { continue };
            if analysis.ended[block] { continue; }
            let to = edge.block.0 as usize;
            // Removing edges backwards in DFS reverse postorder leaves an
            // acyclic graph. Give each target a few changing backedge joins
            // before widening, so small loops can converge without it.
            let backedge = rank[to] <= priority;
            let updates = &mut backedge_updates[to];
            let widen = backedge && *updates == WIDEN_AFTER;
            let incoming = Incoming {
                state: &env,
                guard: &guard,
                args: &edge.args,
                params: &f.blocks[to].params,
                widen,
                after_call: assumptions.after_call(f, block),
            };
            let changed = analysis.merge(
                to,
                &mut entries[to],
                incoming,
                &mut scratch.relations,
                &mut budget,
            )?;
            if changed.values || changed.relations {
                widened |= widen && changed.values;
                if backedge && changed.values && *updates < WIDEN_AFTER {
                    *updates += 1;
                }
                if !queued[to] {
                    queued[to] = true;
                    pending.push(Reverse(rank[to]));
                }
            }
        }
        analysis.exits[block] = Some(env);
    }
    if widened {
        for _ in 0..NARROW_PASSES {
            narrow(
                f,
                &mut analysis,
                &order,
                &mut entries,
                &mut scratch,
                &mut budget,
                assumptions,
            )?;
        }
    }
    // Exhausting the relation budget never publishes partial relational
    // results, and it does not discard the independently sound scalar facts.
    if scratch.relations.exhausted() {
        for state in analysis.exits.iter_mut().flatten() {
            state.relations.clear();
        }
    }
    for (block, summary) in remainder_calls {
        if analysis.ended[block] { continue; }
        let Some(state) = analysis.exits[block].as_ref() else { continue };
        for claim in summary.remainder_claims() {
            if let Some((_, divisor_value)) = analysis.remainder_at_call(state, claim) {
                analysis.remainder_uses.push(RemainderUse { block: BlockId(block as u32), divisor_value, claim: claim.clone() });
            }
        }
    }
    analysis.order = order;
    Ok(analysis)
}

fn narrow(
    f: &Function,
    analysis: &mut ValueAnalysis,
    order: &[usize],
    entries: &mut [Option<State>],
    scratch: &mut Scratch,
    budget: &mut Budget,
    assumptions: Assumptions<'_, '_>,
) -> Result<(), String> {
    // Collect every predecessor using the same snapshot. In particular, a later
    // backedge must not be missing when we replace a loop header's old facts.
    budget.spend(entries.len() + order.len())?;
    entries.fill_with(|| None);
    entries[0] = Some(assumptions.entry());
    for &block in order {
        let Some(env) = &analysis.exits[block] else {
            continue;
        };
        for (edge, guard) in analysis.outgoing(f, block, env) {
            budget.spend(1)?;
            let Some(guard) = guard else { continue };
            if analysis.ended[block] { continue; }
            let to = edge.block.0 as usize;
            analysis.merge(
                to,
                &mut entries[to],
                Incoming {
                    state: env,
                    guard: &guard,
                    args: &edge.args,
                    params: &f.blocks[to].params,
                    widen: false,
                    after_call: assumptions.after_call(f, block),
                },
                &mut scratch.relations,
                budget,
            )?;
        }
    }

    // The old exits cover every reachable concrete terminator. Therefore the
    // rebuilt entries cover every concrete arrival (including function entry),
    // and transfer covers every concrete exit again. Intersecting these two
    // overapproximations is descending even for a nonmonotone approximation.
    budget.spend(order.len())?;
    for &block in order {
        let Some(old) = &analysis.exits[block] else {
            continue;
        };
        let Some(mut env) = entries[block].take() else {
            analysis.exits[block] = None;
            continue;
        };
        analysis.evaluate(&f.blocks[block], &mut env, scratch, budget, assumptions)?;
        budget.spend(old.values.capacity())?;
        analysis.exits[block] = meet_exit(env, old, &mut scratch.relations);
    }
    Ok(())
}

fn meet_exit(mut env: State, old: &State, work: &mut RelationWork) -> Option<State> {
    for (&id, &value) in &old.values {
        match env.values.entry(id) {
            std::collections::hash_map::Entry::Occupied(mut entry) => {
                *entry.get_mut() = value.intersect(*entry.get())?;
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(value);
            }
        }
    }
    for (&reg, &prior) in &old.registers {
        match env.registers.entry(reg) {
            std::collections::hash_map::Entry::Occupied(mut entry) => {
                let next = entry.get_mut();
                next.value = next.value.intersect(prior.value)?;
            }
            std::collections::hash_map::Entry::Vacant(entry) => {
                entry.insert(prior);
            }
        }
    }
    env.relations.meet(&old.relations, work);
    env.preserves_entry_sp |= old.preserves_entry_sp;
    Some(env)
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SatStatus {
    /// A sound proof of no reachable observation, not a missing or timed-out result.
    Unreachable,
    /// No solver projection was built; the baseline is not strengthened.
    NotProjected,
    /// Only some proof objectives were completed; the outer facts remain sound.
    Partial,
    /// The reported facts are optimal for the completed projection, which need not
    /// be exact for the real executions.
    Complete,
}

/// Caller-supplied SAT evidence for a scalar at a terminator. Witnesses are distinct
/// reachable bit patterns from exact projections; they do not enumerate all values.
#[derive(Clone, Debug)]
pub struct SatSample {
    pub function: ir_core::provenance::Address,
    pub block: BlockId,
    pub operand: Operand,
    pub baseline: Option<AbsVal>,
    pub outer: Option<AbsVal>,
    pub status: SatStatus,
    /// Why an incomplete projection or bounds search stopped. Not a proof claim.
    pub stopped: Option<String>,
    pub calls: usize,
    pub projection_exact: bool,
    pub witnesses: Vec<u64>,
}

#[cfg(test)]
mod tests {
    use super::*;
    use ir_core::text::parse;
    use ir_eval::{Event, Executable, Exit, MachineEnv, Step};

    fn at(values: &ValueAnalysis, block: u32, id: ValueId) -> AbsVal {
        values
            .operand(BlockId(block), &Operand::Value(id))
            .expect("reachable operand")
    }

    #[test]
    fn ordered_comparisons_refine_both_arms_against_ranges() -> Result<(), String> {
        // The known operand ranges over [8, 15] unsigned, or [-8, -1] signed.
        for (op, signed, reversed, yes, no) in [
            ("ult", false, false, (0, 14), (8, 255)),
            ("ult", false, true, (9, 255), (0, 15)),
            ("ule", false, false, (0, 15), (9, 255)),
            ("ule", false, true, (8, 255), (0, 14)),
            ("slt", true, false, (-128, -2), (-8, 127)),
            ("slt", true, true, (-7, 127), (-128, -1)),
            ("sle", true, false, (-128, -1), (-7, 127)),
            ("sle", true, true, (-8, 127), (-128, -2)),
        ] {
            let mask = if signed { 248 } else { 8 };
            let args = if reversed { "%known, %x" } else { "%x, %known" };
            let f = parse(&format!(
                "fn @range(%x: bv8, %raw: bv8) -> () {{
                entry:
                    %lo: bv8 = and %raw, 7:bv8
                    %known: bv8 = or %lo, {mask}:bv8
                    %cond: bv1 = {op} {args}
                    br_if %cond, yes, no
                yes:
                    ret
                no:
                    ret
                }}"
            ))?;
            let values = analyze(&f)?;
            let cond = f.blocks[0].insts[2].results[0].id;
            for (block, truth, want) in [(1, 1, yes), (2, 0, no)] {
                let value = at(&values, block, f.params[0].id);
                let got = if signed {
                    value.signed()
                } else {
                    value.unsigned().map(|(lo, hi)| (lo as i64, hi as i64))
                };
                assert_eq!(got, Some(want), "{op} (reversed={reversed}, arm={truth})");
                assert_eq!(at(&values, block, cond).unsigned(), Some((truth, truth)));
            }
        }
        Ok(())
    }

    #[test]
    fn zero_extended_flags_refine_the_original_comparison() -> Result<(), String> {
        for (test, yes, no) in [
            ("eq %word, 0:bv64", (3, 255), (0, 2)),
            ("ne 0:bv64, %word", (0, 2), (3, 255)),
            ("eq %word, 1:bv64", (0, 2), (3, 255)),
            ("ne 1:bv64, %word", (3, 255), (0, 2)),
        ] {
            let f = parse(&format!(
                "fn @guard(%x: bv8) -> () {{
                entry:
                    %flag: bv1 = ult %x, 3:bv8
                    %word: bv64 = zext[bv64] %flag
                    %cond: bv1 = {test}
                    br_if %cond, yes, no
                yes:
                    ret
                no:
                    ret
                }}"
            ))?;
            let values = analyze(&f)?;
            assert_eq!(at(&values, 1, f.params[0].id).unsigned(), Some(yes), "{test}");
            assert_eq!(at(&values, 2, f.params[0].id).unsigned(), Some(no), "{test}");
        }

        // The inverse of `zext arbitrary-byte != 0` is not that the byte is 1,
        // only that it is not zero.
        let f = parse(
            "fn @not_a_flag(%x: bv8) -> () {
            entry:
                %word: bv64 = zext[bv64] %x
                %cond: bv1 = ne %word, 0:bv64
                br_if %cond, yes, no
            yes:
                ret
            no:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        assert_eq!(
            at(&values, 1, f.params[0].id).unsigned(),
            Some((1, 255))
        );
        Ok(())
    }

    /// `(x & 0xfe00) == 0x4000` fixes bits 9..16 of `x` on the equal edge,
    /// and a value computed from `x` before the branch follows.
    #[test]
    fn a_masked_equality_fixes_the_source_bits_and_its_earlier_users() -> Result<(), String> {
        let f = parse(
            "fn @flag(%x: bv32) -> () {
            entry:
                %wide: bv64 = zext[bv64] %x
                %small: bv1 = ult %x, 0x10000:bv32
                br_if %small, test, out
            test:
                %high: bv32 = and %x, 0xfe00:bv32
                %other: bv1 = ne %high, 0x4000:bv32
                br_if %other, out, inside
            inside:
                %off: bv64 = add %wide, 0xffffffffffffc000:bv64
                ret
            out:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        assert_eq!(at(&values, 2, f.params[0].id).unsigned(), Some((0x4000, 0x41ff)));
        let off = f.blocks[2].insts[0].results[0].id;
        assert_eq!(at(&values, 2, off).unsigned(), Some((0, 0x1ff)));
        Ok(())
    }

    /// A `cmov` lifts as a branch whose edge argument was computed before it:
    /// the argument is recomputed under the edge's bound.
    #[test]
    fn an_edge_argument_computed_before_the_branch_takes_its_bound() -> Result<(), String> {
        let f = parse(
            "fn @select(%x: bv32) -> () {
            entry:
                %w: bv64 = zext[bv64] %x
                %twice: bv64 = shl %w, 1:bv64
                %three: bv64 = add %w, %twice
                %scaled: bv64 = shl %three, 3:bv64
                %address: bv64 = add %scaled, 0x200468:bv64
                %inside: bv1 = ult %x, 16:bv32
                br_if %inside, join(%address), join(0:bv64)
            join(%p: bv64):
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let p = f.blocks[1].params[0].id;
        assert_eq!(at(&values, 1, p).unsigned(), Some((0, 0x200468 + 15 * 24)));
        // Unrefined, the argument spans the whole 32-bit index.
        let address = f.blocks[0].insts[4].results[0].id;
        assert_eq!(at(&values, 0, address).unsigned(), Some((0x200468, 0x200468 + 0xffff_ffff * 24)));
        Ok(())
    }

    /// Facts that contradict a value computed before the branch prove the edge infeasible.
    #[test]
    fn derived_facts_that_contradict_the_source_close_the_edge() -> Result<(), String> {
        let f = parse(
            "fn @dead(%x: bv8) -> () {
            entry:
                %low: bv1 = ult %x, 0x10:bv8
                br_if %low, test, out
            test:
                %high: bv8 = and %x, 0xf0:bv8
                %set: bv1 = eq %high, 0x30:bv8
                br_if %set, never, out
            never:
                ret
            out:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        assert!(!values.reachable(BlockId(2)));
        assert!(values.reachable(BlockId(3)));
        Ok(())
    }

    /// A tested bit field fixes those bits of its source at their offset, and
    /// a mask the edge knows as one constant counts as a constant mask.
    #[test]
    fn bit_fields_and_computed_masks_fix_their_source_bits() -> Result<(), String> {
        let f = parse(
            "fn @fields(%x: bv16, %y: bv8) -> () {
            entry:
                %high: bv8 = extract[8, bv8] %x
                %is: bv1 = eq %high, 0x12:bv8
                br_if %is, field, out
            field:
                %mask: bv8 = shl 0x0f:bv8, 4:bv8
                %masked: bv8 = and %y, %mask
                %three: bv1 = eq %masked, 0x30:bv8
                br_if %three, both, out
            both:
                ret
            out:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        assert_eq!(at(&values, 1, f.params[0].id).unsigned(), Some((0x1200, 0x12ff)));
        assert_eq!(at(&values, 2, f.params[1].id).known_bits().map(|(zero, one)| (zero & 0xf0, one & 0xf0)), Some((0xc0, 0x30)));
        Ok(())
    }

    #[test]
    fn a_join_merges_arm_arguments_and_dominating_facts() -> Result<(), String> {
        let f = parse(
            "fn @join(%x: bv8) -> () {
            entry:
                %valid: bv1 = ult %x, 20:bv8
                br_if %valid, split, reject
            split:
                %small: bv1 = ult %x, 6:bv8
                br_if %small, merge(%x), merge(%x)
            reject:
                ret
            merge(%phi: bv8):
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let x = f.params[0].id;
        let valid = f.blocks[0].insts[0].results[0].id;
        let small = f.blocks[1].insts[0].results[0].id;
        let phi = f.blocks[3].params[0].id;
        assert_eq!(at(&values, 2, x).unsigned(), Some((20, 255)));
        assert_eq!(at(&values, 3, x).unsigned(), Some((0, 19)));
        assert_eq!(at(&values, 3, phi).unsigned(), Some((0, 19)));
        assert_eq!(at(&values, 3, valid).unsigned(), Some((1, 1)));
        assert_eq!(at(&values, 3, small), AbsVal::top(Width::B1));
        assert!(
            !values.exits[3]
                .as_ref()
                .expect("reachable join")
                .values
                .contains_key(&small)
        );
        Ok(())
    }

    #[test]
    fn a_loop_recovers_the_widened_header_and_exit_bounds() -> Result<(), String> {
        let f = parse(
            "fn @loop() -> () {
            entry:
                jump header(0:bv64)
            header(%index: bv64):
                %more: bv1 = ult %index, 10:bv64
                br_if %more, body, done
            body:
                %next: bv64 = add %index, 1:bv64
                jump header(%next)
            done:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let index = f.blocks[1].params[0].id;
        let more = f.blocks[1].insts[0].results[0].id;
        let next = f.blocks[2].insts[0].results[0].id;
        assert_eq!(at(&values, 1, index).unsigned(), Some((0, 10)));
        assert_eq!(at(&values, 2, index).unsigned(), Some((0, 9)));
        assert_eq!(at(&values, 2, next).unsigned(), Some((1, 10)));
        assert_eq!(at(&values, 2, more).unsigned(), Some((1, 1)));
        assert_eq!(at(&values, 3, index).unsigned(), Some((10, 10)));
        assert_eq!(at(&values, 3, more).unsigned(), Some((0, 0)));
        assert_eq!(values.operand(BlockId(1), &Operand::Value(next)), None);
        assert!(
            !values.exits[1]
                .as_ref()
                .expect("reachable header")
                .values
                .contains_key(&next)
        );
        Ok(())
    }

    struct NoEvents;

    impl MachineEnv for NoEvents {
        fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
            Err(format!("unexpected event in integer loop: {event:?}"))
        }
    }

    #[test]
    fn narrowed_loop_covers_concrete_wrap_borrow_and_overflow_paths() -> Result<(), String> {
        let f = parse(
            "fn @wrap(%seed: bv4) -> bv4 {
            entry:
                jump header(0:bv4, %seed)
            header(%i: bv4, %x: bv4):
                %more: bv1 = ult %i, 6:bv4
                br_if %more, body, done
            body:
                %next: bv4 = add %i, 1:bv4
                %added: bv4, %carry: bv1, %overflow: bv1 = adc %x, 1:bv4, 0:bv1
                %back: bv4, %borrow: bv1, %underflow: bv1 = sbb %added, 3:bv4, 0:bv1
                br_if %carry, wrap, check_signed
            wrap:
                jump header(%next, %back)
            check_signed:
                br_if %overflow, overflow, check_borrow
            overflow:
                jump header(%next, %back)
            check_borrow:
                br_if %borrow, borrow, ordinary
            borrow:
                jump header(%next, %back)
            ordinary:
                jump header(%next, %back)
            done:
                ret %x
            }",
        )?;
        let values = analyze(&f)?;
        assert_eq!(
            at(&values, 9, f.blocks[1].params[0].id).unsigned(),
            Some((6, 6))
        );
        let executable = Executable::new(&f)?;
        let mut visited = vec![false; f.blocks.len()];
        for seed in 0..16 {
            let mut machine = executable.start(&[Bits::from_u64(f.params[0].width, seed)])?;
            let mut returned = false;
            for _ in 0..80 {
                if let Some(ir_core::provenance::Site::Term(block)) = machine.site() {
                    visited[block.0 as usize] = true;
                    assert!(values.reachable(block), "seed {seed}, block {block:?}");
                    for &id in values.definitions.keys() {
                        if let Some(range) = values.operand(block, &Operand::Value(id)) {
                            let actual = machine.value(id).expect("in-scope value").low_u64();
                            assert!(
                                range.contains(actual),
                                "seed {seed}, block {block:?}, value {id:?}: {range:?} misses {actual}"
                            );
                        }
                    }
                }
                if let Step::Exit(Exit::Return(_)) = machine.step(&mut NoEvents)? {
                    returned = true;
                    break;
                }
            }
            assert!(returned, "seed {seed} should terminate");
        }
        assert!(visited.into_iter().all(|block| block));
        Ok(())
    }

    #[test]
    fn thumb_rotated_halfword_table_index_does_not_assume_a_valid_id() -> Result<(), String> {
        use arch_common::{Lifter, Window};
        use arch_gba::{Gba, THUMB};
        use ir_core::provenance::Address;
        use std::collections::BTreeMap;

        // LDRH r0,[r0]; LSLS r0,r0,#3; ADD r0,r10; LDRH r1,[r0,#4].
        let bytes = [0x00, 0x88, 0xc0, 0x00, 0x50, 0x44, 0x81, 0x88];
        let entry = Address {
            context: THUMB,
            pc: 0x0815_2f02,
        };
        let mut units = BTreeMap::new();
        for (index, bytes) in bytes.as_chunks::<2>().0.iter().enumerate() {
            let address = Address {
                pc: entry.pc + 2 * index as u64,
                ..entry
            };
            units.insert(address, Gba.lift(Window { address, bytes })?);
        }
        let f = ir_passes::canonicalize(&ir_passes::cfg::link(entry, &units)?)?;
        let values = analyze(&f)?;
        let insts = &f.blocks[0].insts;
        let rotations: Vec<_> = insts
            .iter()
            .filter(|inst| inst.op == Op::Binary(Binary::Ror))
            .collect();
        let [id, _len] = rotations.as_slice() else {
            return Err("expected two rotated Thumb halfword reads".into());
        };
        let id = id.results[0].id;
        let scaled = insts
            .iter()
            .find(|inst| inst.op == Op::Binary(Binary::Shl) && inst.args[0] == Operand::Value(id))
            .expect("halfword ID scaled by eight")
            .results[0]
            .id;
        let raw = at(&values, 0, id);
        assert_eq!(raw.unsigned(), Some((0, 0xff00_00ff)));
        assert_eq!(raw.known_bits(), Some((0x00ff_0000, 0)));
        let scaled = at(&values, 0, scaled);
        // 0xffff on an odd address attains the upper raw bound. On an even
        // address it can still exceed the bounds of a fourteen-entry table.
        assert!(scaled.contains(0xff00_00ffu32.wrapping_shl(3).into()));
        assert!(scaled.contains(0xffff << 3));
        Ok(())
    }

    #[test]
    fn small_loop_converges_before_widening() -> Result<(), String> {
        let f = parse(
            "fn @small_loop() -> () {
            entry:
                jump header(0:bv64)
            header(%index: bv64):
                %more: bv1 = ult %index, 2:bv64
                br_if %more, body, done
            body:
                %next: bv64 = add %index, 1:bv64
                jump header(%next)
            done:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let index = f.blocks[1].params[0].id;
        assert_eq!(at(&values, 3, index).unsigned(), Some((2, 2)));
        Ok(())
    }

    #[test]
    fn a_self_edge_swaps_parameters_simultaneously() -> Result<(), String> {
        let f = parse(
            "fn @swap() -> () {
            entry:
                jump header(1:bv8, 2:bv8)
            header(%a: bv8, %b: bv8):
                %more: bv1 = ult %a, 2:bv8
                br_if %more, header(%b, %a), done
            done:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let b = f.blocks[1].params[1].id;
        let (lo, hi) = at(&values, 2, b).unsigned().expect("bv8 bounds");
        assert!(lo <= 1 && hi >= 1, "the concrete loop exits with %b == 1");
        Ok(())
    }

    #[test]
    fn equality_refines_ranges_and_bits_and_excludes_endpoint_constants() -> Result<(), String> {
        let f = parse(
            "fn @equals(%x: bv8, %raw: bv8) -> () {
            entry:
                %even: bv8 = and %raw, 14:bv8
                %same: bv1 = eq %x, %even
                jump branch
            branch:
                br_if %same, same, other
            same:
                %nonzero: bv1 = ne %x, 0:bv8
                br_if %nonzero, nonzero, zero
            other:
                ret
            nonzero:
                %odd: bv8 = or %raw, 1:bv8
                %impossible: bv1 = eq %x, %odd
                br_if %impossible, unreachable, exit
            zero:
                ret
            unreachable:
                ret
            exit:
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let x = f.params[0].id;
        assert_eq!(at(&values, 2, x).unsigned(), Some((0, 14)));
        assert_eq!(at(&values, 2, x).known_bits(), Some((241, 0)));
        assert_eq!(at(&values, 3, x), AbsVal::top(Width::B8));
        assert_eq!(at(&values, 4, x).unsigned(), Some((2, 14)));
        assert_eq!(at(&values, 5, x).unsigned(), Some((0, 0)));
        assert_eq!(values.operand(BlockId(6), &Operand::Value(x)), None);
        assert_eq!(at(&values, 7, x).unsigned(), Some((2, 14)));
        Ok(())
    }

    #[test]
    fn comparisons_at_word_limits_prune_the_impossible_arm() -> Result<(), String> {
        for (cmp, args, truth) in [
            ("ult", "%x, 0:bv64", false),
            ("ult", "18446744073709551615:bv64, %x", false),
            ("ule", "%x, 18446744073709551615:bv64", true),
            ("slt", "%x, 9223372036854775808:bv64", false),
            ("slt", "9223372036854775807:bv64, %x", false),
            ("sle", "%x, 9223372036854775807:bv64", true),
            ("ne", "%x, %x", false),
        ] {
            let f = parse(&format!(
                "fn @limits(%x: bv64) -> () {{
                entry:
                    %cond: bv1 = {cmp} {args}
                    br_if %cond, yes, no
                yes:
                    ret
                no:
                    ret
                }}"
            ))?;
            let values = analyze(&f)?;
            let x = Operand::Value(f.params[0].id);
            assert_eq!(
                values.operand(BlockId(1), &x).is_some(),
                truth,
                "{cmp} {args}"
            );
            assert_eq!(
                values.operand(BlockId(2), &x).is_some(),
                !truth,
                "{cmp} {args}"
            );
        }
        Ok(())
    }

    #[test]
    fn infeasible_arms_do_not_contribute_values_to_a_join() -> Result<(), String> {
        let f = parse(
            "fn @one_arm(%x: bv8) -> () {
            entry:
                %cond: bv1 = ne %x, %x
                br_if %cond, join(1:bv8), join(3:bv8)
            join(%arg: bv8):
                ret
            }",
        )?;
        let values = analyze(&f)?;
        let arg = f.blocks[1].params[0].id;
        assert_eq!(at(&values, 1, arg).unsigned(), Some((3, 3)));
        Ok(())
    }

    #[test]
    fn exhaustion_returns_an_error_instead_of_partial_facts() -> Result<(), String> {
        let f = parse(
            "fn @budget(%x: bv8) -> (bv8) {
            entry:
                %more: bv8 = add %x, 1:bv8
                ret %more
            }",
        )?;
        verify(&f)?;
        assert_eq!(
            analyze_with_budget(&f, Budget(5), Assumptions::default()).expect_err("insufficient work budget"),
            "value analysis exceeds work budget",
        );
        Ok(())
    }

    #[test]
    fn narrowing_uses_the_same_work_budget() -> Result<(), String> {
        let f = parse(
            "fn @budget() -> () {
            entry:
                jump done
            done:
                ret
            }",
        )?;
        let mut values = analyze(&f)?;
        let order = values.order.clone();
        let mut entries = vec![None; f.blocks.len()];
        assert_eq!(
            narrow(
                &f,
                &mut values,
                &order,
                &mut entries,
                &mut Scratch::default(),
                &mut Budget(2 * f.blocks.len()),
                Assumptions::default(),
            )
            .expect_err("no budget remains for narrowing the edge"),
            "value analysis exceeds work budget",
        );
        Ok(())
    }
}
