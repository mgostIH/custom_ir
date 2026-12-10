//! Intraprocedural origin propagation through SSA, registers, and out-writes.

use super::address::{MemoryRegion, RegionBase};
use super::origin::{Location, Origins, fresh_origin, mask, note_loss};
use super::out_writes::{self, Fields};
use super::summarize::{Budget, Work};
use super::summary::{CauseSet, Effects, UnknownCause};
use arch_common::{Abi, PointerDisplacement};
use crate::Analysis;
use crate::fx::FxHashMap;
use crate::stride::AddressArithmetic;
use crate::value::{AbsVal, ValueAnalysis, transfer_into};
use ir_core::ast::{
    Access, Binary, Binding, Bits, BlockId, Endian, Function, Inst, Op, Operand, RegId, Term,
    TrapReason, ValueId, Width,
};
use ir_core::memory::{MemoryContract, RegisterEffect};
use super::FreshSite;
use crate::project::contracts::Allocation;
use ir_core::provenance::Address;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Default)]
pub(super) struct State {
    pub(super) regs: FxHashMap<RegId, Origins>,
    // Only the exceptional missing origins with a specific explanation.
    losses: FxHashMap<RegId, CauseSet>,
    // Registers definitely overwritten locally before this point. Calls preserve this
    // property, but a callee's *may*-writes cannot establish it.
    pub(super) overwritten: BTreeSet<RegId>,
    pub(super) fields: Fields,
    pub(super) fresh: BTreeSet<FreshSite>,
}

impl State {
    fn copy_from(&mut self, other: &Self) {
        self.regs.clone_from(&other.regs);
        self.losses.clone_from(&other.losses);
        self.overwritten.clone_from(&other.overwritten);
        self.fields.copy_from(&other.fields);
        self.fresh.clone_from(&other.fresh);
    }

    pub(super) fn apply(&mut self, inst: &Inst, values: &Values) {
        if let Op::WriteReg(reg, _) = inst.op {
            self.overwritten.insert(reg);
            if let Some(loc) = operand(values, &inst.args[0]) {
                self.regs.insert(reg, loc);
                self.losses.remove(&reg);
            } else {
                self.regs.remove(&reg);
                let loss = operand_loss(values, &inst.args[0]);
                if loss.is_empty() { self.losses.remove(&reg); } else { self.losses.insert(reg, loss); }
            }
        } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
            self.losses.clear();
            if matches!(inst.op, Op::Trap(TrapReason::Unimplemented)) {
                let mut loss = CauseSet::default();
                loss.insert(UnknownCause::UnmodeledInstruction);
                self.losses.extend(self.regs.keys().map(|&reg| (reg, loss)));
            }
            self.regs.clear();
            self.fields.clear();
            self.fresh.clear();
        }
    }

    /// Where a callee's return origins lie for a call made in this state:
    /// each of them, at each place the register it moves with may hold.
    pub(super) fn returned(&self, origins: &[MemoryRegion]) -> Option<Origins> {
        let mut result: Option<Origins> = None;
        let mut add = |loc: Location| {
            result = Some(match result {
                Some(set) => set.with(loc, false).ok()?,
                None => loc.into(),
            });
            Some(())
        };
        for &origin in origins {
            match origin.base {
                RegionBase::Stack | RegionBase::Parameter(_) | RegionBase::Fresh(_) => return None,
                RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) => {}
            }
            match origin.base.register() {
                Some(reg) => {
                    for loc in self.regs.get(&reg)?.iter() {
                        add(Location::of(origin.at(loc)?))?;
                    }
                }
                // The callee's activation, and so each of its loads, is part of the caller's.
                None => add(Location::of(origin))?,
            }
        }
        result
    }

    fn after_call(&mut self, analysis: &Analysis, caller: Address, block: BlockId, callee: Option<Address>) {
        // These are facts about the actual returning state; an ABI stack
        // adjustment is not an extra write on that state.
        if let Some(writes) = callee.and_then(|a| analysis.returning_writes_at(caller, block, a)) {
            self.regs.retain(|r, _| !writes.contains(r));
            self.losses.retain(|r, _| !writes.contains(r));
        } else if let Some(kept) = callee.and_then(|a| analysis.returning_preserved.get(&a)) {
            self.regs.retain(|r, _| kept.contains(r));
            self.losses.retain(|r, _| kept.contains(r));
        } else {
            self.regs.clear();
            self.losses.clear();
        }
    }
    fn retire(&mut self, callee: Option<&Effects>, block: BlockId, ranges: &ValueAnalysis) {
        if self.fresh.is_empty() { return; }
        let port = match callee.map(|e| (e.allocator, e.may_retire)) {
            Some((Some(Allocation::Release { pointer, null_noop }), _)) => Some((RegId(pointer), null_noop)),
            Some((Some(Allocation::Resize { old, .. }), _)) => Some((RegId(old), false)),
            Some((_, false)) => return,
            Some((_, true)) | None => None,
        };
        if let Some((reg, null_noop)) = port {
            let origin = self.regs.get(&reg).copied().and_then(|set| narrowed(set, || ranges.register(block, reg)));
            if null_noop && origin.and_then(Origins::constant) == Some(0) { return; }
            if let Some((at, _)) = origin.and_then(fresh_origin) && at.offset == 0
                && let RegionBase::Fresh(site) = at.base && self.fresh.contains(&site)
            {
                // Other results of the same call may designate this allocation.
                self.fresh.retain(|other| other.block != site.block);
                self.fields.retain_live(&self.fresh);
                return;
            }
        }
        self.fresh.clear();
        self.fields.retain_live(&self.fresh);
    }
}

/// Changes one block parameter or register may go through at one block entry
/// before its origin is given up. The members of a set are few, and a
/// progression's step only ever shrinks to a proper divisor, so the joins end
/// on their own; this keeps the revisits of a block few whatever the
/// constants are.
const MAX_REFINEMENTS: u8 = 6;

pub(super) struct Entry {
    pub(super) state: State,
    params: Vec<(Option<Origins>, CauseSet)>,
    /// Joins that changed each parameter, and each register, so far.
    refined: (Vec<u8>, FxHashMap<RegId, u8>),
    /// The fields after all instructions of a normal-return block.
    pub(super) returned_fields: Fields,
    pub(super) returned_fresh: Vec<super::out_writes::FreshExit>,
}

impl Entry {
    fn new(state: State, params: Vec<(Option<Origins>, CauseSet)>) -> Self {
        Self { refined: (vec![0; params.len()], FxHashMap::default()), state, params,
            returned_fields: Fields::default(), returned_fresh: Vec::new() }
    }

    /// `widen` on an edge back into a loop: there the places one progression
    /// has become that progression at once, as a loop needs to end. On any
    /// other edge they stay apart while there is room for them.
    fn merge(&mut self, state: &State, params: impl Iterator<Item = (Option<Origins>, CauseSet)>, widen: bool) -> bool {
        // An origin is a proof only if it holds on every incoming edge: the
        // value is at one of its places, each an exact displacement or a
        // progression, whichever edge it came by. Do not recover it from an
        // arbitrary reaching definition or a reversed type-sketch edge.
        let mut changed = self.state.fields.join(&state.fields, widen);
        let live = self.state.fresh.len();
        self.state.fresh.retain(|site| state.fresh.contains(site));
        changed |= self.state.fresh.len() != live;
        if self.state.fresh.len() != live { self.state.fields.retain_live(&self.state.fresh); }
        let (param_counts, register_counts) = &mut self.refined;
        for (&reg, &loss) in &state.losses {
            self.state.losses.entry(reg).or_default().union(loss);
        }
        self.state.regs.retain(|reg, set| {
            let mut loss = CauseSet::default();
            let joined = state.regs.get(reg).and_then(|&next| note_loss(set.join(next, widen), &mut loss));
            if joined == Some(*set) {
                return true;
            }
            changed = true;
            let count = register_counts.entry(*reg).or_default();
            *count += 1;
            match joined.filter(|_| *count <= MAX_REFINEMENTS) {
                Some(wider) => {
                    *set = wider;
                    true
                }
                None => {
                    if *count > MAX_REFINEMENTS && joined.is_some() { loss.insert(UnknownCause::OriginSetLimit); }
                    if !loss.is_empty() { self.state.losses.entry(*reg).or_default().union(loss); }
                    false
                }
            }
        });
        let overwritten = self.state.overwritten.len();
        self.state
            .overwritten
            .retain(|reg| state.overwritten.contains(reg));
        changed |= overwritten != self.state.overwritten.len();
        for (((prior, loss), count), (next, incoming_loss)) in self.params.iter_mut().zip(param_counts).zip(params) {
            let Some(current) = *prior else {
                loss.union(incoming_loss);
                continue;
            };
            let joined = next.and_then(|next| note_loss(current.join(next, widen), loss));
            if joined != Some(current) {
                *count += 1;
                *prior = joined.filter(|_| *count <= MAX_REFINEMENTS);
                if *count > MAX_REFINEMENTS && joined.is_some() { loss.insert(UnknownCause::OriginSetLimit); }
                loss.union(incoming_loss);
                changed = true;
            }
        }
        changed
    }
}

#[derive(Default)]
pub(super) struct Definition {
    block: Option<usize>,
    /// The defining instruction's index in `block`, for an instruction result.
    inst: Option<usize>,
    pub(super) exact_constant: Option<Location>,
    pub(super) current: Option<Origins>,
    stack_value: Option<AbsVal>,
    pub(super) out_reload: bool,
    loss: CauseSet,
    users: Vec<usize>,
}

type Values = FxHashMap<ValueId, Definition>;

fn literal(bits: &Bits) -> Option<Location> {
    (bits.width().bits() <= 64)
        .then(|| Location::new(RegionBase::Global(bits.low_u64()), bits.width()))
}

pub(super) fn operand(values: &Values, arg: &Operand) -> Option<Origins> {
    match arg {
        Operand::Imm(bits) => literal(bits).map(Origins::from),
        Operand::Value(id) => values.get(id)?.current,
    }
}

pub(super) fn stack_operand(values: &Values, arg: &Operand) -> Option<AbsVal> {
    let Operand::Value(id) = arg else { return None };
    values.get(id)?.stack_value
}

pub(super) fn operand_loss(values: &Values, arg: &Operand) -> CauseSet {
    match arg {
        Operand::Imm(_) => CauseSet::default(),
        Operand::Value(id) => values.get(id).map_or_else(CauseSet::default, |def| def.loss),
    }
}

pub(super) fn singleton(value: crate::value::AbsVal) -> Option<Location> {
    let (lo, hi) = value.unsigned()?;
    (lo == hi).then(|| Location::new(RegionBase::Global(lo), value.width()))
}

pub(super) fn at_block(ranges: &ValueAnalysis, block: BlockId, arg: &Operand) -> Option<Location> {
    singleton(ranges.operand(block, arg)?)
}

/// `origins` without the constant places that a bound on the same value
/// rules out, where the value has several places: a null pointer, past the
/// test for it. The bound is looked up only for such a set.
pub(super) fn narrowed(origins: Origins, value: impl FnOnce() -> Option<AbsVal>) -> Option<Origins> {
    if origins.len == 1 || origins.iter().all(|loc| loc.constant().is_none()) {
        return Some(origins);
    }
    match value() {
        Some(value) => origins.within(value),
        None => Some(origins),
    }
}

/// `known` bounds an operand, or the result, at the end of the block the
/// instruction is in: what a branch on the way there left of it.
fn result(
    inst: &Inst,
    width: Width,
    values: &Values,
    state: &State,
    known: &dyn Fn(&Operand) -> Option<AbsVal>,
    scratch: &mut Vec<AbsVal>,
    loss: &mut CauseSet,
) -> Option<Origins> {
    if width.bits() > 64 {
        return None;
    }
    let arg = |i: usize| narrowed(operand(values, &inst.args[i])?, || known(&inst.args[i]));
    let sum = |lhs: Location, rhs: Location, subtract: bool, carry: i64| {
        if let Some(delta) = rhs.constant() {
            let amount = (delta as i64).wrapping_add(carry);
            Some(lhs.shift(if subtract {
                amount.wrapping_neg()
            } else {
                amount
            }))
        } else if let Some(amount) = lhs.constant().filter(|_| !subtract) {
            Some(rhs.shift((amount as i64).wrapping_add(carry)))
        } else if subtract {
            // Only a progression from a constant has a negation of its own form.
            let RegionBase::Global(address) = rhs.base else { return None };
            if rhs.arithmetic != AddressArithmetic::Native {
                return None;
            }
            // `-(a + s*k)` for `k` in `low..=high` counts up from `-(a + s*high)`.
            let (top, bounds) = match rhs.bounds {
                Some((low, high)) => (address.wrapping_add(rhs.step.wrapping_mul(high)), Some((0, high.checked_sub(low)?))),
                None => (address, None),
            };
            let negated = Location { base: RegionBase::Global(top.wrapping_neg() & mask(rhs.width)), bounds, ..rhs };
            Some(lhs.sum(negated)?.shift(carry.wrapping_neg()))
        } else {
            Some(lhs.sum(rhs)?.shift(carry))
        }
    };
    // An operand with no address form, bounded where it is used, added to
    // one with a form. A borrow subtracts.
    let arithmetic = |subtract, carry: i64, loss: &mut CauseSet| match (arg(0), arg(1)) {
        (Some(lhs), Some(rhs)) => note_loss(lhs.pairs(rhs, |lhs, rhs| sum(lhs, rhs, subtract, carry)), loss),
        (Some(lhs), None) => lhs.map(|loc| {
            Some(loc.plus_range(known(&inst.args[1])?, subtract)?.shift(if subtract { carry.wrapping_neg() } else { carry }))
        }).ok(),
        (None, Some(rhs)) if !subtract => rhs.map(|loc| loc.plus_range(known(&inst.args[0])?, false)?.shift(carry).into()).ok(),
        (None, Some(_)) | (None, None) => None,
    };
    // What a product with a constant can be, whatever the other operand is.
    let product = |index: usize, factor: u64, loss: &mut CauseSet| {
        let scaled = arg(index).and_then(|set| note_loss(set.map(|loc| loc.scale(factor)), loss));
        if scaled.is_some_and(|set| set.iter().all(|loc| loc.step == 0 || loc.bounds.is_some())) {
            return scaled;
        }
        // A mask or narrowing load may bound the index without giving it
        // an address origin. Scale its numeric range before falling back to
        // unconstrained multiples, so an address sum can still use the bound.
        let bounded = || {
            let loc = Location::new(RegionBase::Global(0), width)
                .plus_range(known(&inst.args[index])?, false)?
                .scale(factor)?;
            let (start, span) = loc.bounded_span()?;
            loc.bounded_shift(start, span, loc.step).map(Origins::from)
        };
        bounded().or(scaled).or_else(|| Location::multiples(width, factor).map(Origins::from))
    };
    let constant = |i: usize| arg(i).and_then(Origins::constant);
    match &inst.op {
        Op::Const(bits) => literal(bits).map(Origins::from),
        Op::ReadReg(reg, _) => {
            let held = state.regs.get(reg).copied().filter(|set| set.width() == width)?;
            narrowed(held, || known(&Operand::Value(inst.results[0].id)))
        }
        Op::Binary(Binary::Add) => arithmetic(false, 0, loss),
        Op::Binary(Binary::Sub) => arithmetic(true, 0, loss),
        Op::Adc => arithmetic(false, constant(2)? as i64, loss),
        Op::Sbb => arithmetic(true, constant(2)? as i64, loss),
        // A word load rotated by a multiple of its width is the loaded word.
        Op::Binary(Binary::Rol | Binary::Ror)
            if arg(0).is_some_and(|set| set.width() == width && set.iter().all(|loc| loc.constant().is_none()))
                && constant(1).is_some_and(|n| n.is_multiple_of(u64::from(width.bits()))) =>
        {
            arg(0)
        }
        Op::Binary(Binary::Shl) if constant(0).is_none() && constant(1).is_some() => {
            // L1 shifts yield zero at counts of the width and above.
            let count = constant(1)?;
            product(0, if count < u64::from(width.bits()) { 1 << count } else { 0 }, loss)
        }
        Op::Binary(Binary::Mul) if constant(0).is_none() && constant(1).is_some() => product(0, constant(1)?, loss),
        Op::Binary(Binary::Mul) if constant(1).is_none() && constant(0).is_some() => product(1, constant(0)?, loss),
        // A shift right divides the multiples of a power of two exactly.
        Op::Binary(Binary::LShr | Binary::AShr) if constant(0).is_none() && constant(1).is_some() => {
            let (loc, count) = (arg(0)?.single()?, constant(1)?);
            let twos = u64::from(loc.step.trailing_zeros());
            let multiples = loc.base == RegionBase::Global(0) && loc.arithmetic == AddressArithmetic::Native
                && loc.width == width && loc.step != 0 && count <= twos;
            multiples.then(|| Location::multiples(width, 1 << (twos - count))).flatten().map(Origins::from)
        }
        Op::Binary(_) => {
            let fact = |i| {
                let loc = arg(i)?.single()?;
                Some(AbsVal::constant(loc.width, loc.constant()?))
            };
            // Reuse the numeric transfer for constants newly grounded through registers,
            // including the mask and shift that compute a lifted word-load rotation.
            transfer_into(&inst.op, &[fact(0)?, fact(1)?], &inst.results, scratch);
            singleton(scratch[0]).map(Origins::from)
        }
        Op::Select => {
            if let Some(cond) = constant(0) {
                let i = if cond == 0 { 2 } else { 1 };
                let selected = arg(i);
                if selected.is_none() { loss.union(operand_loss(values, &inst.args[i])); }
                selected
            } else {
                let merged = arg(1).and_then(|a| note_loss(a.join(arg(2)?, false), loss));
                if merged.is_none() {
                    for arg in &inst.args[1..] { loss.union(operand_loss(values, arg)); }
                }
                merged
            }
        }
        Op::Trunc(_) | Op::Extract { lo: 0, .. } => note_loss(arg(0)?.map(|loc| loc.truncate(width)), loss),
        Op::SExt(_) => note_loss(arg(0)?.map(|loc| loc.sign_extend(width)), loss),
        Op::ZExt(_) => note_loss(arg(0)?.map(|loc| {
            if loc.width == width {
                Some(loc)
            } else {
                Some(Location::new(RegionBase::Global(loc.constant()?), width))
            }
        }), loss),
        Op::Unary(_) | Op::Extract { .. } | Op::Concat | Op::LaneMap { .. } | Op::ByteSelect
        | Op::Fp(_) | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_)
        | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => None,
    }
}

/// A pointer-sized word read from memory is the root of its own
/// displacements, wherever a [`RegionBase`] can say the cell is: at a
/// constant address, at a displacement from an entry register or from a
/// pointer read at a constant address, or among the cells of a sequence from
/// one of those. The fact is where the value came from, not what the cell
/// holds. A cell at one of several places gives one such root for each.
fn loaded(access: Access, width: Width, address: Option<Origins>, abi: &Abi<'_>, loss: &mut CauseSet) -> Option<Origins> {
    let word = match abi.pointer_displacement {
        PointerDisplacement::SignExtended(word) => word,
        PointerDisplacement::Native => abi.pointer_width,
    };
    if access.width != width || (width != abi.pointer_width && width != word) {
        return None;
    }
    note_loss(Origins::collect(address?.iter().map(|at| {
        if at.residue() || (at.constant().is_none() && at.width != abi.pointer_width) {
            return Err(UnknownCause::NonAffineAddress);
        }
        let cell = at.access(width);
        match RegionBase::loaded_at(cell) {
            Some(base) => Ok(Location::new(base, width)),
            None if RegionBase::past_depth(cell) => Err(UnknownCause::LoadDepthLimit),
            None => Err(UnknownCause::NonAffineAddress),
        }
    })), loss)
}

/// The word `rotation` rotates, if that is the rotation an ARMv4 word load
/// applies to what it read: right by eight times the low two bits of the
/// load's own address, as the lifter spells a load that may be unaligned.
/// Its parts may be defined in dominating blocks (cleanup shares them).
fn rotated_load<'f>(f: &'f Function, values: &Values, rotation: &Inst) -> Option<ValueId> {
    if rotation.op != Op::Binary(Binary::Ror) {
        return None;
    }
    let defined = |operand: &Operand| -> Option<&'f Inst> {
        let Operand::Value(id) = operand else { return None };
        let definition = values.get(id)?;
        Some(&f.blocks[definition.block?].insts[definition.inst?])
    };
    let three = |operand: &Operand| matches!(operand, Operand::Imm(bits) if bits.width() == Width::B32 && bits.low_u64() == 3);
    let (load, shift) = (defined(&rotation.args[0])?, defined(&rotation.args[1])?);
    if load.op != Op::ReadMem(Access { width: Width::B32, endian: Endian::Little, align: 1 })
        || shift.op != Op::Binary(Binary::Shl) || !three(&shift.args[1])
    {
        return None;
    }
    let mask = defined(&shift.args[0])?;
    (mask.op == Op::Binary(Binary::And)
        && ((mask.args[0] == load.args[0] && three(&mask.args[1])) || (mask.args[1] == load.args[0] && three(&mask.args[0]))))
        .then(|| load.results[0].id)
}

/// Address arithmetic on its block's own parameters, and constants, alone.
fn merging(inst: &Inst, params: &[Binding]) -> bool {
    let own = |arg: &Operand| match arg {
        Operand::Value(id) => params.iter().any(|p| p.id == *id),
        Operand::Imm(_) => true,
    };
    matches!(inst.op, Op::Binary(Binary::Add | Binary::Sub) | Op::Adc | Op::Sbb)
        && inst.args.iter().all(own) && inst.args.iter().any(|arg| matches!(arg, Operand::Value(_)))
}

/// What a [`merging`] instruction of `block` gives on each way in, from what
/// that way passes and what its block bounds: every way's places, or none.
/// A way the value analysis rules out passes nothing.
fn per_way_in(
    f: &Function,
    (block, ways): (usize, &[usize]),
    inst: &Inst,
    width: Width,
    (values, state): (&Values, &State),
    ranges: &ValueAnalysis,
    scratch: &mut Vec<AbsVal>,
) -> Option<Origins> {
    if !merging(inst, &f.blocks[block].params) {
        return None;
    }
    let params = &f.blocks[block].params;
    let mut joined: Option<Origins> = None;
    for &from in ways {
        let at = BlockId(from as u32);
        if !ranges.reachable(at) {
            continue;
        }
        let known = |arg: &Operand| ranges.operand(at, arg);
        let feasible = f.blocks[from].term.edges().enumerate()
            .filter(|&(which, edge)| edge.block.0 as usize == block && ranges.reachable_edge(f, at, which));
        for (_, edge) in feasible {
            let mut taken = inst.clone();
            for arg in &mut taken.args {
                if let Operand::Value(id) = *arg
                    && let Some(index) = params.iter().position(|p| p.id == id)
                {
                    *arg = edge.args[index].clone();
                }
            }
            let one = result(&taken, width, values, state, &known, scratch, &mut CauseSet::default())?;
            joined = Some(match joined {
                Some(set) => set.join(one, false).ok()?,
                None => one,
            });
        }
    }
    joined
}

/// Values that may rest on an out-write reload: the reloads, and whatever is
/// computed from one, through block parameters, proved spill reloads and the
/// registers a block leaves its successors. A call is taken to keep what a
/// register held, so this holds whatever the callee writes.
pub(super) fn reload_dependents(f: &Function, values: &Values, ranges: &ValueAnalysis) -> BTreeSet<ValueId> {
    let mut dependent: BTreeSet<ValueId> = values.iter().filter(|(_, def)| def.out_reload).map(|(&id, _)| id).collect();
    if dependent.is_empty() {
        return dependent;
    }
    let rests = |arg: &Operand, dependent: &BTreeSet<ValueId>| matches!(arg, Operand::Value(id) if dependent.contains(id));
    let mut entry_regs = vec![BTreeSet::<RegId>::new(); f.blocks.len()];
    loop {
        let mut changed = false;
        for (load, source) in &ranges.spill_copies {
            if dependent.contains(source) {
                changed |= dependent.insert(*load);
            }
        }
        for (n, body) in f.blocks.iter().enumerate() {
            let mut regs = entry_regs[n].clone();
            for inst in &body.insts {
                let rests_on = if let Op::ReadReg(reg, _) = inst.op {
                    regs.contains(&reg)
                } else {
                    inst.args.iter().any(|arg| rests(arg, &dependent))
                };
                if let Op::WriteReg(reg, _) = inst.op {
                    if rests(&inst.args[0], &dependent) { regs.insert(reg); } else { regs.remove(&reg); }
                }
                if rests_on {
                    for result in &inst.results {
                        changed |= dependent.insert(result.id);
                    }
                }
            }
            for edge in body.term.edges() {
                let target = edge.block.0 as usize;
                for (param, arg) in f.blocks[target].params.iter().zip(&edge.args) {
                    if rests(arg, &dependent) {
                        changed |= dependent.insert(param.id);
                    }
                }
                for &reg in &regs {
                    changed |= entry_regs[target].insert(reg);
                }
            }
        }
        if !changed {
            return dependent;
        }
    }
}

fn define(values: &mut Values, id: ValueId, loc: Option<Origins>, loss: CauseSet, reload: Option<Option<AbsVal>>, work: &mut Work) {
    let def = values.get_mut(&id).expect("verified SSA definition");
    let next = def.exact_constant.map(Origins::from).or(loc);
    // Explanations ride the geometry's worklist; they never change its order
    // or budget, and a recovered origin needs no explanation.
    def.loss = if next.is_none() { loss } else { CauseSet::default() };
    let stack_value = reload.flatten();
    def.out_reload = reload.is_some();
    if def.current != next || def.stack_value != stack_value {
        def.current = next;
        def.stack_value = stack_value;
        for &user in &def.users {
            work.push(user);
        }
    }
}

// Track directional value origins across actual SSA and register versions. The value
// analysis supplies numeric constants, and what a branch rules out of several
// places; the other facts are displacements from a base, exact or stepped.
/// `returned` gives the return origins of the callee summarized for the call
/// ending a block, if it has a finished summary.
pub(super) struct OutPaths<'a, 'r> {
    pub(super) frame: &'a crate::frame::Frame,
    pub(super) closed: Option<Option<bool>>,
    pub(super) lend: bool,
    pub(super) callee: &'a dyn Fn(BlockId) -> Option<&'r Effects>,
    pub(super) dispatch: bool,
    pub(super) heap: bool,
}

impl OutPaths<'_, '_> {
    fn returning(&self, block: BlockId, term: &Term) -> bool {
        self.closed.is_some() && match term {
            Term::Return(_) => true,
            Term::IndirectJump { .. } => self.frame.machine_returns.contains_key(&block)
                || self.frame.fixed_returns.get(&block).is_some_and(|&bit| self.closed == Some(Some(bit))),
            Term::Jump(_) | Term::BranchIf { .. } | Term::Call { .. } | Term::TrapExit(_) => false,
        }
    }
}

/// Refuse site identities for calls that can execute twice in one activation.
fn repeated_calls(f: &Function) -> BTreeSet<BlockId> {
    let edges: Vec<Vec<_>> = f.blocks.iter().map(|b| b.term.edges().map(|e| e.block.0 as usize).collect()).collect();
    crate::module::components::callee_first(&edges).into_iter()
        .filter(|scc| scc.len() > 1 || edges[scc[0]].contains(&scc[0]))
        .flatten().filter(|&n| matches!(f.blocks[n].term, Term::Call { .. })).map(|n| BlockId(n as u32)).collect()
}

fn direct_birth(callee: &Effects, state: &State, ranges: &ValueAnalysis, id: BlockId, pointer: Width) -> Option<(RegId, u64, bool)> {
    let allocation @ Allocation::Allocate { bytes, count, result, nullable, .. } = callee.allocator? else { return None; };
    let bounds = |r: u16| {
        let reg = RegId(r);
        state.regs.get(&reg).and_then(|set| set.constant()).map(|n| (n, n))
            .or_else(|| ranges.register(id, reg)?.unsigned())
    };
    let (low, high) = bounds(bytes)?;
    let (first, last) = match count { Some(r) => bounds(r)?, None => (1, 1) };
    allocation.requested_extent(pointer, |r| Some(if r == bytes { high } else { last }))?;
    // Both factors are bounded above by the admitted request.
    let size = low * first;
    (size != 0).then_some((RegId(result), size, nullable))
}

#[allow(clippy::too_many_arguments)]
pub(super) fn origins<'a>(
    key: Address,
    f: &Function,
    analysis: &Analysis,
    ranges: &ValueAnalysis,
    abi: &Abi<'_>,
    returned: &dyn Fn(BlockId) -> Option<&'a BTreeMap<RegId, Vec<MemoryRegion>>>,
    out: OutPaths<'_, '_>,
    budget: &mut Budget,
    dispatch_loads: &mut BTreeMap<ValueId, (u64, bool)>,
) -> Result<(Values, Vec<Option<Entry>>), String> {
    let mut values = Values::default();
    for (index, p) in f.params.iter().enumerate() {
        values.insert(
            p.id,
            Definition {
                current: (p.width.bits() <= 64)
                    .then(|| Location::new(RegionBase::Parameter(index), p.width).into()),
                ..Definition::default()
            },
        );
    }
    for (block, body) in f.blocks.iter().enumerate() {
        let params = body.params.iter().map(|p| (None, p));
        let results = body.insts.iter().enumerate().flat_map(|(n, i)| i.results.iter().map(move |p| (Some(n), p)));
        for (inst, p) in params.chain(results) {
            let constant = analysis
                .values
                .get(&(key, p.id))
                .and_then(|n| analysis.facts.get(n))
                .and_then(|&v| singleton(v));
            values.insert(
                p.id,
                Definition {
                    block: Some(block),
                    inst,
                    exact_constant: constant,
                    current: constant.map(Origins::from),
                    stack_value: None,
                    out_reload: false,
                    loss: CauseSet::default(),
                    users: Vec::new(),
                },
            );
        }
        budget.spend(1 + body.insts.len())?;
    }
    for (block, body) in f.blocks.iter().enumerate() {
        // Uses in the same block are recomputed by the current visit. A dominating
        // definition may also change the facts in blocks reached through other edges.
        let mut watch = |arg: &Operand| {
            if let Operand::Value(id) = arg
                && let Some(def) = values.get_mut(id)
                && def.block.is_some_and(|definition| definition != block)
                && def.users.last() != Some(&block)
            {
                def.users.push(block);
            }
        };
        for inst in &body.insts {
            inst.args.iter().for_each(&mut watch);
            if matches!(inst.op, Op::ReadMem(_))
                && let Some(&source) = ranges.spill_copies.get(&inst.results[0].id)
            {
                watch(&Operand::Value(source));
            }
        }
        body.term.visit_operands(watch);
    }
    // A sum of a block's own parameters, where more than one other block
    // enters it, is also taken on each way in: a tail-merged address whose
    // parts are a pointer on one path and a number on another. Such a block
    // uses what each way in passes.
    let mut ways_in = vec![Vec::new(); f.blocks.len()];
    for (block, body) in f.blocks.iter().enumerate() {
        for edge in body.term.edges() {
            let into: &mut Vec<usize> = &mut ways_in[edge.block.0 as usize];
            if !into.contains(&block) {
                into.push(block);
            }
        }
    }
    // Not at a loop header: what a way back passes depends on the block's own
    // results, and taking it would feed the block's sums back into themselves.
    let merged: Vec<bool> = f.blocks.iter().enumerate().map(|(block, body)| {
        ways_in[block].len() > 1 && !ways_in[block].iter().any(|&from| ranges.dominates(block, from))
            && body.insts.iter().any(|inst| merging(inst, &body.params))
    }).collect();
    for dest in (0..f.blocks.len()).filter(|&dest| merged[dest]) {
        for &from in &ways_in[dest] {
            for edge in f.blocks[from].term.edges().filter(|edge| edge.block.0 as usize == dest) {
                for arg in &edge.args {
                    if let Operand::Value(id) = arg
                        && let Some(def) = values.get_mut(id)
                        && def.users.last() != Some(&dest)
                    {
                        def.users.push(dest);
                    }
                }
            }
        }
    }

    let mut work = Work::new(f.blocks.len());
    work.push(0);
    let mut entries: Vec<Option<Entry>> = f.blocks.iter().map(|_| None).collect();
    let width = abi.pointer_width;
    let mut state = State::default();
    state.regs.extend(
        analysis.signatures[&key].inputs.keys()
            .map(|&r| (r, Location::new(RegionBase::Register(r), width).into())),
    );
    state
        .regs
        .insert(abi.stack_pointer, Location::new(RegionBase::Stack, width).into());
    entries[0] = Some(Entry::new(state, Vec::new()));
    let mut state = State::default();
    let mut scratch = Vec::new();
    let repeated = out.heap.then(|| repeated_calls(f));
    while let Some(block) = work.pop() {
        let Some(entry) = &entries[block] else {
            continue;
        };
        let body = &f.blocks[block];
        let id = BlockId(block as u32);
        budget.spend(1 + entry.state.regs.len() + entry.state.overwritten.len()
            + entry.state.fields.len() + body.insts.len())?;
        state.copy_from(&entry.state);
        for (p, &(loc, loss)) in body.params.iter().zip(&entry.params) {
            let loc = loc.and_then(|set| narrowed(set, || ranges.operand(id, &Operand::Value(p.id))));
            define(&mut values, p.id, loc, loss, None, &mut work);
        }
        for inst in &body.insts {
            let known = |arg: &Operand| stack_operand(&values, arg).or_else(|| ranges.operand(id, arg));
            if let Op::WriteMem(access) = inst.op && (out.closed.is_some() || !state.fields.is_empty() || !state.fresh.is_empty()) {
                let address = &inst.args[0];
                let dst = known(address).and_then(singleton).map(Origins::from)
                    .or_else(|| narrowed(operand(&values, address)?, || known(address)));
                let source = &inst.args[1];
                state.fields.store(dst, access, known(source).and_then(crate::value::stored_value),
                    operand(&values, source), width, out.closed.is_some());
                if out.heap { state.fields.retain_live(&state.fresh); }
            }
            if let Some(p) = inst.results.first() {
                let mut loss = CauseSet::default();
                let loc = if let Op::ReadMem(access) = inst.op {
                    if out.dispatch && access.width == width {
                        let address = &inst.args[0];
                        if let Some(table) = state.fields.read_dispatch(operand(&values, address).and_then(|set| narrowed(set, || known(address))), access) {
                            dispatch_loads.insert(p.id, table);
                        } else if !dispatch_loads.is_empty() {
                            dispatch_loads.remove(&p.id);
                        }
                    }
                    if out.lend && !state.fields.is_empty() {
                        let address = operand(&values, &inst.args[0]);
                        let (value, origins) = state.fields.read(address, access, abi);
                        if value.is_some() || origins.is_some() {
                            let loc = value.and_then(singleton).map(Origins::from).or(origins);
                            define(&mut values, p.id, loc, loss, Some(value), &mut work);
                            continue;
                        }
                    }
                    ranges.spill_copies.get(&p.id).and_then(|source| values.get(source)?.current).or_else(|| {
                        let address = &inst.args[0];
                        let at = at_block(ranges, id, address).map(Origins::from)
                            .or_else(|| narrowed(operand(&values, address)?, || known(address)));
                        loaded(access, p.width, at, abi, &mut loss)
                    })
                } else {
                    // What a word load through a pointer leaves is the root,
                    // whichever way the ISA turned the word it read.
                    rotated_load(f, &values, inst).and_then(|load| values.get(&load)?.current)
                        .filter(|set| set.width() == p.width && set.iter().all(|loc| {
                            matches!(loc.base, RegionBase::LoadedFrom(_)) && loc.offset == 0 && loc.step == 0
                                && loc.arithmetic == AddressArithmetic::Native
                        }))
                        .or_else(|| result(inst, p.width, &values, &state, &known, &mut scratch, &mut loss))
                        .or_else(|| {
                            let ways = merged[block].then_some(&ways_in[block])?;
                            per_way_in(f, (block, ways), inst, p.width, (&values, &state), ranges, &mut scratch)
                        })
                };
                if loc.is_none() {
                    if inst.op != Op::Select {
                        for arg in &inst.args { loss.union(operand_loss(&values, arg)); }
                    }
                    if let Op::ReadReg(reg, _) = inst.op && let Some(&cause) = state.losses.get(&reg) { loss.union(cause); }
                    if let Some(&spill) = ranges.spill_copies.get(&p.id) { loss.union(operand_loss(&values, &Operand::Value(spill))); }
                }
                define(&mut values, p.id, loc, loss, None, &mut work);
            }
            state.apply(inst, &values);
        }
        if out.returning(id, &body.term) {
            entries[block].as_mut().expect("reachable return").returned_fields.copy_from(&state.fields);
            if out.heap {
                entries[block].as_mut().expect("reachable return").returned_fresh = abi.results.iter().map(|&reg| {
                    if ranges.register(id, reg).and_then(AbsVal::unsigned) == Some((0, 0)) {
                        return super::out_writes::FreshExit::Null;
                    }
                    let Some(set) = state.regs.get(&reg).copied() else { return super::out_writes::FreshExit::Unknown; };
                    super::out_writes::FreshExit::new(&state, reg, set)
                }).collect();
            }
        }
        let taken = match &body.term {
            Term::Call { .. } => {
                // Placed in the state the call is made in, before it is forgotten.
                let arrived: Vec<_> = returned(id).into_iter().flatten()
                    .filter_map(|(&reg, origins)| Some((reg, state.returned(origins)?))).collect();
                budget.spend(arrived.len())?;
                let call = analysis.calls.get(&(key, id));
                let callee = if out.closed.is_some() || out.lend || out.dispatch || out.heap {
                    call.and_then(|call| (out.callee)(id).filter(|e| e.out_write_safe(call.return_token_bit)))
                } else { None };
                state.retire(callee, id, ranges);
                let birth = if repeated.as_ref().is_some_and(|set| !set.contains(&id)) {
                    callee.and_then(|callee| direct_birth(callee, &state, ranges, id, width))
                } else { None };
                if !state.fields.is_empty() {
                    budget.spend(callee.map_or(1, |e| e.memory_writes.len()))?;
                    state.fields.killed_by(callee, &state.regs, abi.stack_pointer);
                }
                if let Some(callee) = callee.filter(|e| !e.out_writes.is_empty()) {
                    budget.spend(callee.out_writes.len())?;
                    if out.lend && !callee.linked && out.frame.out_loans.contains_key(&id) {
                        budget.spend(callee.memory_writes.len() * callee.out_writes.len())?;
                        let lent = out_writes::lend(out.frame, id, abi, &state, callee);
                        state.fields.extend(lent);
                    }
                    for field in &callee.out_writes {
                        if field.return_min_bytes.is_some() { continue; }
                        let Some(places) = state.regs.get(&field.register).and_then(|set| {
                            narrowed(*set, || ranges.register(id, field.register))
                        }) else { continue; };
                        let Some(loc) = places.single().or_else(|| fresh_origin(places).map(|(loc, _)| loc)) else { continue; };
                        if matches!(loc.base, RegionBase::Fresh(site) if !state.fresh.contains(&site)) { continue; }
                        if field.dispatch_table.is_some() {
                            if let Some(region) = Fields::dispatch_destination(loc, field, abi, out.frame, id) {
                                state.fields.forward_dispatch(region, field);
                            }
                        } else if (out.closed.is_some() || matches!(loc.base, RegionBase::Fresh(_))) && !callee.linked {
                            let origins = state.returned(&field.origins);
                            state.fields.forward(loc, field, origins, width);
                        }
                    }
                }
                let sp = if out.lend {
                    call.and_then(|call| call.return_stack_delta).and_then(|delta| {
                        state.regs.get(&abi.stack_pointer)?.map(|loc| Some(loc.shift(delta))).ok()
                    })
                } else { None };
                state.after_call(analysis, key, id, crate::extract::destination(&body.term));
                for (reg, _) in &arrived { state.losses.remove(reg); }
                state.regs.extend(arrived);
                if let Some(callee) = callee.filter(|_| repeated.as_ref().is_some_and(|set| !set.contains(&id))) {
                    for (reg, bytes, nullable) in birth.into_iter().chain(callee.fresh_results.iter().map(|(&reg, &bytes)| (reg, bytes, true))) {
                        if state.fresh.len() >= super::MAX_OUT_WRITES { break; }
                        let site = FreshSite { block: id.0, register: reg, min_bytes: bytes };
                        let loc = Location::new(RegionBase::Fresh(site), width);
                        let mut places = Origins::from(loc);
                        if nullable {
                            places = places.with(Location::new(RegionBase::Global(0), width), false).expect("two distinct pointer origins");
                        }
                        state.fresh.insert(site);
                        state.regs.insert(reg, places);
                        state.losses.remove(&reg);
                        for field in callee.out_writes.iter().filter(|f| f.register == reg && f.return_min_bytes.is_some()) {
                            if field.dispatch_table.is_some() {
                                if let Some(region) = Fields::dispatch_destination(loc, field, abi, out.frame, id) {
                                    state.fields.forward_dispatch(region, field);
                                }
                            } else if !callee.linked && field.origins.iter().all(|r| r.base.register().is_none()) {
                                let origins = state.returned(&field.origins);
                                state.fields.forward(loc, field, origins, width);
                            }
                        }
                    }
                }
                if let Some(sp) = sp { state.regs.insert(abi.stack_pointer, sp); }
                None
            }
            Term::BranchIf { cond, .. } => at_block(ranges, id, cond)
                .and_then(Location::constant)
                .map(|bit| usize::from(bit == 0)),
            Term::Jump(_) | Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => None,
        };
        for (which, edge) in body.term.edges().enumerate() {
            let dest = edge.block.0 as usize;
            if !ranges.reachable(edge.block) || ranges.ends(id) || taken.is_some_and(|taken| which != taken) {
                continue;
            }
            budget.spend(1 + state.regs.len() + state.overwritten.len() + state.fields.len() + edge.args.len())?;
            let params = edge.args.iter().map(|arg| (operand(&values, arg), operand_loss(&values, arg)));
            let changed = if let Some(next) = &mut entries[dest] {
                next.merge(&state, params, ranges.dominates(dest, block))
            } else {
                let mut next = Entry::new(State::default(), params.collect());
                next.state.copy_from(&state);
                entries[dest] = Some(next);
                true
            };
            if changed {
                work.push(dest);
            }
        }
    }
    Ok((values, entries))
}
