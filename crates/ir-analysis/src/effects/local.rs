//! Local memory effects and call-site evidence.

use super::address::{MemoryRegion, RegionBase, Stride};
use super::coalesce::insert_region;
use super::flow::{
    Entry, OutPaths, at_block, narrowed, operand, operand_loss, origins, reload_dependents,
    singleton, stack_operand,
};
use super::origin::{ADDRESS_SIZED, Element, Location, MAX_ORIGINS, Origins, mask};
use super::out_writes::{Fields, FreshExit};
use super::summarize::Budget;
use super::summary::{
    CauseSet, Effects, FixedReturnCoverage, LeafAccess, ParameterAccess, PlacedAccess, Transfers,
    UnknownCause,
};
use arch_common::{Abi, PointerDisplacement};
use crate::Analysis;
use crate::fx::FxHashMap;
use crate::specialization::Key;
use crate::stride::AddressArithmetic;
use crate::value::{AbsVal, ValueAnalysis};
use ir_core::ast::{BlockId, ContextId, FpKind, Function, Op, Operand, RegId, Term, TrapReason, ValueId, Width};
use ir_core::memory::{MemoryContract, RegisterEffect};
use ir_core::provenance::{Address, Provenance, Site};
use std::{collections::{BTreeMap, BTreeSet}, sync::Arc};

#[derive(Clone, Copy)]
pub(super) enum Callee<'a> {
    Resident(usize),
    /// A callee summarized in an earlier region, with the key whose entry
    /// precondition the call site proves, if any.
    Imported(Address, Option<Key>),
    Stateful(&'a Effects),
}

/// Immutable generic summaries held by a component and all of its callers.
pub type ImportedEffects = BTreeMap<Address, Arc<Effects>>;

/// Entry-conditioned effect summaries. A call site may use one only when
/// its proved register interval is a subset of the variant's key.
pub type Variants = BTreeMap<Address, Arc<BTreeMap<Key, Effects>>>;

/// The summaries a region imports: one per callee for any entry state, and
/// the [`Variants`] a call site may select instead.
#[derive(Clone, Copy)]
pub(super) struct Imports<'a> {
    pub(super) generic: &'a ImportedEffects,
    pub(super) variants: Option<&'a Variants>,
}

impl<'a> Imports<'a> {
    pub(super) fn get(self, callee: Address, key: Option<Key>) -> Option<&'a Effects> {
        key.and_then(|key| self.variants?.get(&callee)?.get(&key))
            .or_else(|| self.generic.get(&callee).map(Arc::as_ref))
    }

    /// The summary of an imported call; the call was built against these imports.
    pub(super) fn of(self, callee: Address, key: Option<Key>) -> &'a Effects {
        self.get(callee, key).expect("an imported call has a summary")
    }

    /// The variant this call site proves, unless it leaves open an effect the
    /// generic summary closes: both describe the call, so it takes the one
    /// that says more. (A variant is analyzed alone, and its own callees
    /// may then select less than the generic body's do.)
    fn proved(self, callee: Address, ranges: &ValueAnalysis, block: BlockId) -> Option<Key> {
        let key = proved_variant(self.variants?, callee, ranges, block)?;
        let open = |e: &Effects| e.fixed_return.and_then(|fixed| fixed.bounded)
            .unwrap_or((e.unresolved_indirect, e.unknown_memory_read, e.unknown_memory_write));
        let (variant, generic) = (open(self.get(callee, Some(key))?), self.generic.get(&callee).map(Arc::as_ref).map(open));
        let wider = generic.is_some_and(|generic| (variant.0 && !generic.0) || (variant.1 && !generic.1) || (variant.2 && !generic.2));
        (!wider).then_some(key)
    }

    pub(super) fn has_pruned_footprints(self) -> bool {
        self.generic.values().any(|e| e.normal_return_only)
            || self.variants.is_some_and(|variants| variants.values().any(|by_key| {
                by_key.values().any(|e| e.normal_return_only)
            }))
    }
}

/// A variant whose entry condition the call site proves. The register value
/// at the call terminator is the value at the callee's entry.
pub fn proved_variant(variants: &Variants, callee: Address, ranges: &ValueAnalysis, block: BlockId) -> Option<Key> {
    Key::select(variants.get(&callee)?.as_ref(), ranges, block)
}

pub(super) struct Call<'a> {
    pub(super) block: BlockId,
    pub(super) target: Address,
    pub(super) callee: Callee<'a>,
    /// Registers that hold one exact location at the call.
    pub(super) regs: FxHashMap<RegId, Location>,
    /// The caller's [`State::overwritten`] at the call.
    pub(super) overwritten: BTreeSet<RegId>,
    /// Argument registers without an exact location whose value is one
    /// element address of a strided sequence.
    pub(super) elements: FxHashMap<RegId, Element>,
    /// Argument registers that hold one of several places, each an exact
    /// location or a progression. Only memory effects are placed at these;
    /// the delegated witnesses follow a register with one location.
    pub(super) alternatives: FxHashMap<RegId, Origins>,
    pub(super) token: Option<bool>,
    pub(super) returning_writes: Option<&'a BTreeSet<RegId>>,
    /// The caller can omit declared sink paths from the footprint at this call.
    pub(super) returning_scope: bool,
    /// A declared sink path was pruned from the footprint, not from host observations.
    pub(super) observation_only: bool,
    /// For a trampoline call with proved targets, each target and its summary:
    /// imported in place of `callee`'s memory effects and flags.
    pub(super) through: Vec<(Address, Callee<'a>)>,
}

impl Call<'_> {
    pub(super) fn preserves(&self, effects: &Effects, reg: RegId) -> bool {
        self.returning_writes.map_or_else(|| effects.preserves(reg), |writes| !writes.contains(&reg))
    }
}

impl Call<'_> {
    /// A callee region based on one of its entry registers, at this call site.
    pub(super) fn place(&self, reg: RegId, effect: MemoryRegion) -> Option<MemoryRegion> {
        match self.regs.get(&reg) {
            Some(&loc) => effect.at(loc),
            None => effect.at_element(*self.elements.get(&reg)?),
        }
    }

    /// A callee's `effect` at this call site: `each` gets it once, or once
    /// for every place the register it moves with may hold, and `None` for a
    /// place that gives it no form.
    pub(super) fn rebase(&self, effect: MemoryRegion, stack: RegId, mut each: impl FnMut(Option<MemoryRegion>)) {
        let reg = match effect.base {
            RegionBase::Stack => stack,
            // A Term::Call carries a destination and continuation, not SSA arguments.
            RegionBase::Parameter(_) => return each(None),
            RegionBase::Fresh(_) => return,
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Loaded(_) | RegionBase::LoadedFrom(_) => {
                // The callee's activation, and so each of its loads, is part of the caller's.
                let Some(reg) = effect.base.register() else { return each(Some(effect)) };
                reg
            }
        };
        match self.alternatives.get(&reg) {
            Some(places) => places.iter().for_each(|loc| each(effect.at(loc))),
            None => each(self.place(reg, effect)),
        }
    }

    /// The callee's parameter access in the caller's own entry frame, if the
    /// argument is still relative to one of the caller's entry registers.
    pub(super) fn parameter(&self, access: ParameterAccess) -> Option<ParameterAccess> {
        let region = self.place(access.region.base.register()?, access.region)?;
        region.base.register().map(|_| ParameterAccess { region, ..access })
    }
}

#[derive(Default)]
struct Scope {
    sinks: Option<Vec<bool>>,
    returning: Option<Vec<bool>>,
    saw_sink: bool,
}

/// An opt-in sink has no normal continuation. Retain the pre-sink effects
/// when there is no modeled return, otherwise omit only inevitable sinks.
fn normal_scope(f: &Function, key: Address, analysis: &Analysis) -> Scope {
    let ranges = &analysis.ranges[&key];
    let frame = &analysis.frames[&key];
    let sink = |id, term: &Term| ranges.ends(id)
        && crate::extract::destination(term).is_some_and(|a| analysis.declared_noreturn.contains(&a));
    let returns = |id, term: &Term| matches!(term, Term::Return(_))
        || frame.machine_returns.contains_key(&id) || frame.fixed_returns.contains_key(&id);
    let mut saw_sink = false;
    let mut saw_return = false;
    let mut saw_call = false;
    for (n, block) in f.blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if !ranges.reachable(id) { continue; }
        saw_sink |= sink(id, &block.term);
        saw_return |= returns(id, &block.term);
        saw_call |= matches!(block.term, Term::Call { .. });
    }
    let edge = |id, i| ranges.reachable_edge(f, id, i);
    let exit = |id, b: &ir_core::ast::Block| {
        if !ranges.reachable(id) { Some(false) }
        else if sink(id, &b.term) { Some(true) }
        else { None }
    };
    let sinks = (saw_sink && saw_return).then(|| crate::extract::must_reach(f, exit, edge));
    // A pruned callee footprint suffices only when the caller can itself
    // project onto normal returns and their declared sink alternatives.
    let returning = (saw_return && saw_call).then(|| crate::extract::must_reach(f, |id, b| {
        exit(id, b).or_else(|| returns(id, &b.term).then_some(true))
    }, edge));
    Scope { sinks, returning, saw_sink }
}

fn observes_host(inst: &ir_core::ast::Inst, block: BlockId, ranges: &ValueAnalysis, memory: MemoryContract) -> bool {
    match inst.op {
        Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => true,
        // A synchronous FP exit can notify the host without an explicit trap.
        Op::Fp(fp) => inst.args.last().and_then(|mode| ranges.operand(block, mode))
            .and_then(AbsVal::unsigned).is_none_or(|(_, hi)| hi >= 4)
            || (fp.policy.trap_subnormal && !matches!(fp.kind, FpKind::FromInt { .. })),
        Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) => memory == MemoryContract::PreciseFaults,
        Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
        | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
        | Op::LaneMap { .. } | Op::ByteSelect | Op::ReadReg(..) | Op::WriteReg(..) | Op::Havoc(_) => false,
    }
}

fn observes_architecture(inst: &ir_core::ast::Inst, terminating: Option<TrapReason>, conservative: bool, observes: bool) -> bool {
    if conservative {
        return observes || matches!(inst.op, Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..));
    }
    matches!(inst.op, Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..))
        || matches!(inst.op, Op::Trap(reason) if Some(reason) != terminating)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn local<'a, 'r>(
    (key, f): (Address, &Function),
    analysis: &'a Analysis,
    abi: &Abi<'_>,
    indices: &BTreeMap<Address, usize>,
    imports: Option<Imports<'r>>,
    resident: &dyn Fn(Address) -> Option<&'r Effects>,
    sources: Option<&BTreeMap<Address, Provenance>>,
    budget: &mut Budget,
    transfers: &Transfers,
    memory: MemoryContract,
    may_project: bool,
) -> Result<(Effects, Vec<Call<'a>>), String> {
    let dead = &transfers.dead;
    let ranges = analysis
        .ranges
        .get(&key)
        .ok_or("missing value analysis for effect summary")?;
    let frame = analysis
        .frames
        .get(&key)
        .ok_or("missing frame analysis for effect summary")?;
    let returned = |block: BlockId| -> Option<&'r BTreeMap<RegId, Vec<MemoryRegion>>> {
        let target = crate::extract::destination(&f.blocks[block.0 as usize].term)?;
        // A callee in this region speaks for its returns once its own walk
        // is done: what it publishes holds whatever its callers do.
        if indices.contains_key(&target) {
            return Some(&resident(target)?.return_origins);
        }
        let imports = imports?;
        Some(&imports.get(target, imports.proved(target, ranges, block))?.return_origins)
    };
    let closed = if analysis.unmodeled.contains(&key) { None }
        else if analysis.closed_writes.contains_key(&key) { Some(None) }
        else { analysis.fixed_writes.get(&key).map(|&(bit, _)| Some(bit)) };
    let callee = |block: BlockId| -> Option<&'r Effects> {
        if transfers.trampolines.contains_key(&(key, block)) { return None; }
        let target = crate::extract::destination(&f.blocks[block.0 as usize].term)?;
        let summary = if indices.contains_key(&target) {
            // Resident effects have not reached their transitive fixed point.
            resident(target).filter(|e| e.direct_callees.is_empty())?
        } else {
            imports?.generic.get(&target)?
        };
        (!summary.guarded && !summary.proved_receipt).then_some(summary)
    };
    let lend = transfers.private_stack_values && !frame.out_loans.is_empty();
    let mut dispatch = false;
    let mut heap = false;
    for (n, b) in f.blocks.iter().enumerate() {
        if matches!(b.term, Term::Call { .. }) && let Some(e) = callee(BlockId(n as u32)) {
            dispatch |= e.out_writes.iter().any(|field| field.dispatch_table.is_some());
            heap |= e.allocator.is_some() || !e.fresh_results.is_empty();
        }
    }
    let out = OutPaths { frame, closed, lend, dispatch, heap, callee: &callee };
    let mut dispatch_loads = BTreeMap::new();
    let (values, entries) = origins(key, f, analysis, ranges, abi, &returned, out, budget, &mut dispatch_loads)?;
    let guarded_values = if lend { reload_dependents(f, &values, ranges) } else { BTreeSet::new() };
    let guarded_operand = |arg: &Operand| matches!(arg, Operand::Value(id) if guarded_values.contains(id));
    let stack: BTreeMap<_, _> = if abi.pointer_displacement == PointerDisplacement::Native {
        frame
            .slots
            .values()
            .flat_map(|slot| {
                slot.reads
                    .iter()
                    .chain(&slot.writes)
                    .map(|&site| (site, slot.offset))
            })
            .collect()
    } else {
        // Word-encoded frame offsets are logical ABI coordinates, not
        // necessarily native-width affine expressions in L1.
        BTreeMap::new()
    };
    // Only the frame proof for this particular machine access can exclude it
    // from a flat-memory may-set. An SP origin alone carries no bounds.
    let private_sites: BTreeSet<_> = frame.slots.values().chain(frame.realigned_slots.values())
        .filter(|slot| frame.contract() == crate::frame::FrameContract::AbiPrivateLocals && slot.is_private_local())
        .flat_map(|slot| slot.reads.iter().chain(&slot.writes).copied()).collect();
    let aligned_stack: BTreeMap<_, _> = frame.realigned_anchor().into_iter().flat_map(|anchor| {
        frame.realigned_slots.values().flat_map(move |slot| {
            let (low, high) = anchor.entry_offsets(slot.offset, abi.stack_alignment).expect("checked realigned slot");
            let step = i64::from(abi.stack_alignment);
            let starts = low.abs_diff(high) / u64::from(abi.stack_alignment);
            let region = MemoryRegion {
                base: RegionBase::Stack, offset: low, arithmetic: AddressArithmetic::Native,
                address_width: abi.pointer_width, width: slot.width,
                stride: Some(Stride { step, index_bounds: Some((0, starts)) }),
            };
            slot.reads.iter().chain(&slot.writes).map(move |&site| (site, region))
        })
    }).collect();
    let stride_sites = analysis
        .strided
        .range((key, Site::Inst(BlockId(0), 0))..=(key, Site::Term(BlockId(u32::MAX))));
    let bases: BTreeSet<_> = stride_sites
        .filter(|(_, a)| a.constant_base.is_none())
        .map(|(_, a)| a.base)
        .collect();
    let by_node: FxHashMap<_, Origins> = if bases.is_empty() {
        FxHashMap::default()
    } else {
        analysis
            .values
            .range((key, ValueId(0))..=(key, ValueId(u32::MAX)))
            .filter(|&(_, node)| bases.contains(node))
            .filter_map(|(&(_, id), &node)| Some((node, values.get(&id)?.current?)))
            .collect()
    };
    let scope = if may_project { normal_scope(f, key, analysis) } else { Scope::default() };
    let allocator = transfers.allocators.get(&key).copied();
    let declared_noreturn = analysis.declared_noreturn.contains(&key);
    let mut effects = Effects {
        returning_writes: analysis.closed_writes.get(&key).cloned(),
        returning_preserved: analysis.returning_preserved.get(&key).cloned().unwrap_or_default(),
        fixed_return: analysis.fixed_writes.get(&key)
            .map(|&(bit, _)| FixedReturnCoverage { bit, bounded: None }),
        dispatch_loads,
        declared: scope.saw_sink || declared_noreturn || allocator.is_some(),
        declared_noreturn,
        allocator,
        may_retire: matches!(allocator, Some(crate::project::contracts::Allocation::Release { .. } | crate::project::contracts::Allocation::Resize { .. })),
        normal_return_only: scope.sinks.is_some(),
        ..Effects::default()
    };
    effects.preserved_registers.clone_from(&frame.preserved_registers);
    let conservative_exit = memory == MemoryContract::PreciseFaults
        || frame.contract() == crate::frame::FrameContract::StrictFlatMemory;
    let unmodeled = analysis.unmodeled.contains(&key);
    // Keep unmodeled execution in the host union, but under the ABI-private
    // Normal contract it does not by itself establish an architectural callback.
    effects.arch_host_observer = conservative_exit && unmodeled;
    effects.host_observer = unmodeled
        || (transfers.incomplete.contains(&key) && !transfers.register_cfg_complete.contains(&key));
    if declared_noreturn { effects.preserved_registers.clear(); }
    // An unmodeled instruction below a call may come back with another stack
    // pointer: in the blocks past such a call, the offset frame recovery
    // recorded for a slot access places nothing.
    let mut adrift = vec![false; f.blocks.len()];
    let mut pending: Vec<_> = f.blocks.iter().enumerate()
        .filter(|&(n, _)| analysis.unmodeled_calls.contains(&(key, BlockId(n as u32)))).map(|(n, _)| n).collect();
    while let Some(n) = pending.pop() {
        for edge in f.blocks[n].term.edges() {
            let next = edge.block.0 as usize;
            if !std::mem::replace(&mut adrift[next], true) {
                pending.push(next);
            }
        }
    }
    let mut calls = Vec::new();
    // What the result registers hold at each modeled return: the join so far.
    let mut results: Option<Vec<Option<Origins>>> = None;
    // An indirect exit this frame does not recognize as a return. The proof
    // that closes the returning paths may recognize it under what the callees
    // keep; the join above did not see what it returns.
    let mut unjoined = false;
    let mut out_results: Option<Fields> = None;
    let mut out_unjoined = false;
    let mut fresh_results: Option<Vec<FreshExit>> = None;
    for (n, (body, entry)) in f.blocks.iter().zip(entries).enumerate() {
        let Some(Entry { mut state, returned_fields, returned_fresh, .. }) = entry else {
            continue;
        };
        let block = BlockId(n as u32);
        let summarized = |target: Address, through_trampoline: bool| if let Some(&callee) = indices.get(&target) {
            Some(Callee::Resident(callee))
        } else {
            imports.filter(|imports| imports.generic.contains_key(&target))
                .map(|imports| {
                    let key = imports.proved(target, ranges, block)
                        .filter(|key| !through_trampoline || Some(key.reg) != abi.program_counter);
                    Callee::Imported(target, key)
                })
        };
        // Every proved target of a trampoline call, or none. The trampoline
        // can change the PC before these callees enter.
        let through = || transfers.trampolines.get(&(key, block)).and_then(|targets| {
            targets.iter().map(|&target| Some((target, summarized(target, true)?))).collect::<Option<Vec<_>>>()
        }).unwrap_or_default();
        let terminal_reason = if let Term::TrapExit(reason) = body.term { Some(reason) } else { None };
        let terminating = |i| if i + 1 == body.insts.len() { terminal_reason } else { None };
        effects.arch_host_observer |= conservative_exit && terminal_reason.is_some();
        if scope.sinks.as_ref().is_some_and(|sinks| sinks[n]) {
            // The memory projection omits these effects; it cannot exclude a
            // host observation on the omitted execution.
            effects.host_observer = true;
            if !effects.arch_host_observer {
                effects.arch_host_observer = body.insts.iter().enumerate().any(|(i, inst)| {
                    observes_architecture(inst, terminating(i), conservative_exit, observes_host(inst, block, ranges, memory))
                });
            }
            if let Some(target) = crate::extract::destination(&body.term) {
                effects.direct_callees.insert(target);
                effects.linked |= imports.and_then(|m| m.generic.get(&target)).is_some_and(|e| e.linked);
                if matches!(body.term, Term::Call { .. })
                    && let Some(callee) = summarized(target, false).or_else(|| {
                        let record = analysis.calls.get(&(key, block))?.stateful.as_ref()?;
                        if record.callee != target { return None; }
                        record.effects().map(Callee::Stateful)
                    })
                {
                    calls.push(Call {
                        block, target, callee, regs: FxHashMap::default(), elements: FxHashMap::default(),
                        alternatives: FxHashMap::default(), overwritten: BTreeSet::new(),
                        token: None, returning_writes: None, returning_scope: false, observation_only: true, through: through(),
                    });
                }
            }
            continue;
        }
        if closed.is_some() && matches!(body.term, Term::Return(_) | Term::IndirectJump { .. }) {
            let fixed = frame.fixed_returns.get(&block);
            if matches!(body.term, Term::Return(_)) || frame.machine_returns.contains_key(&block)
                || fixed.is_some_and(|&bit| closed == Some(Some(bit)))
            {
                if heap {
                    if let Some(prior) = &mut fresh_results {
                        for (a, b) in prior.iter_mut().zip(returned_fresh) { a.join(b); }
                    } else {
                        fresh_results = Some(returned_fresh);
                    }
                }
                if let Some(prior) = &mut out_results {
                    prior.join(&returned_fields, false);
                } else {
                    out_results = Some(returned_fields);
                }
            } else {
                out_unjoined |= fixed.is_some() || !dead.contains(&(key, block));
            }
        }
        if lend && !effects.uses_out_write_values && body.insts.iter().any(|inst| {
            matches!(inst.op, Op::ReadMem(_)) && inst.results.first()
                .is_some_and(|r| values[&r.id].out_reload)
        }) {
            effects.guarded = true;
            effects.uses_out_write_values = true;
        }
        for (i, inst) in body.insts.iter().enumerate() {
            state.apply(inst, &values);
            effects.register_observer |= MemoryContract::Normal.register_effect(&inst.op) != RegisterEffect::Preserve;
            let observes = observes_host(inst, block, ranges, memory);
            let architectural = observes_architecture(inst, terminating(i), conservative_exit, observes);
            effects.arch_host_observer |= architectural;
            effects.host_observer |= observes || architectural;
            let site = Site::Inst(block, i);
            let (access, regions, unknown, causes) = match inst.op {
                Op::ReadReg(reg, _) => {
                    if !state.overwritten.contains(&reg) && !frame.save_reads.contains(&site) {
                        effects.register_inputs.insert(reg);
                    }
                    continue;
                }
                Op::WriteReg(reg, _) => {
                    if frame.restore_writes.contains(&site) {
                        effects.restored_outputs.insert(reg);
                    } else {
                        effects.register_outputs.insert(reg);
                    }
                    continue;
                }
                Op::ReadMem(_) if analysis.immutable_literals.contains_key(&(key, site)) => {
                    effects.immutable_reads.insert((key, site));
                    continue;
                }
                Op::ReadMem(access) => (
                    access,
                    &mut effects.memory_reads,
                    &mut effects.unknown_memory_read,
                    &mut effects.unknown_causes.read,
                ),
                Op::WriteMem(access) => (
                    access,
                    &mut effects.memory_writes,
                    &mut effects.unknown_memory_write,
                    &mut effects.unknown_causes.write,
                ),
                Op::ReadInput(..) => {
                    effects.read_input = true;
                    continue;
                }
                // A value the model leaves open: no input, memory or device is touched.
                Op::Havoc(_) => continue,
                Op::Trap(_) => {
                    effects.trap = true;
                    effects.trap_resumes |= i + 1 != body.insts.len() || !matches!(body.term, Term::TrapExit(_));
                    continue;
                }
                Op::Barrier(_) => {
                    effects.barrier = true;
                    continue;
                }
                Op::DeviceRead(..) => {
                    effects.device_read = true;
                    continue;
                }
                Op::DeviceWrite(..) => {
                    effects.device_write = true;
                    continue;
                }
                Op::Fp(_) => {
                    effects.trap |= observes;
                    continue;
                }
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                | Op::LaneMap { .. } | Op::ByteSelect => continue,
            };
            let arg = &inst.args[0];
            let input = stack_operand(&values, arg).or_else(|| ranges.operand(block, arg))
                .ok_or("missing operand in effect value analysis")?;
            // One exact address first; then the indexed form of the access,
            // which may bound its index; then any progression the address is
            // confined to, which bounds nothing. An address at one of several
            // places is an access at each of them, indexed where it is.
            let described = operand(&values, arg).and_then(|set| narrowed(set, || Some(input)));
            let one = described.and_then(Origins::single);
            let addr = singleton(input)
                .or_else(|| one.filter(|loc| loc.step == 0))
                .or_else(|| {
                    let offset = *stack.get(&site).filter(|_| !adrift[n])?;
                    (input.width() == abi.pointer_width).then(|| {
                        Location::new(RegionBase::Stack, input.width()).shift(offset)
                    })
                });
            let strided = analysis.strided.get(&(key, site));
            let bases = strided.and_then(|a| match a.constant_base {
                Some(pc) => Some(Location::new(RegionBase::Global(pc), input.width()).into()),
                None => by_node.get(&a.base).copied(),
            });
            let indexed = |base: Location| {
                let a = strided?;
                MemoryRegion {
                    base: base.base,
                    offset: a.offset,
                    arithmetic: a.arithmetic,
                    address_width: input.width(),
                    width: access.width,
                    stride: Some(Stride {
                        step: a.stride,
                        index_bounds: a.count_bound,
                    }),
                }
                .based(base)
            };
            let mut places = [None; MAX_ORIGINS];
            let mut count = 1;
            places[0] = aligned_stack.get(&site).copied().filter(|_| !adrift[n])
                .or_else(|| addr.map(|loc| loc.region(access.width, None)))
                .or_else(|| indexed(bases?.single()?))
                .or_else(|| confined(input, access.width))
                .or_else(|| one.filter(|loc| !loc.residue()).map(|loc| loc.access(access.width)));
            if places[0].is_none() {
                let from = bases.filter(|set| set.len > 1);
                if let Some(set) = from.or(described).filter(|set| set.len > 1) {
                    count = 0;
                    for loc in set.iter() {
                        places[count] = if from.is_some() {
                            indexed(loc)
                        } else {
                            (!loc.residue()).then(|| loc.access(access.width))
                        };
                        count += 1;
                    }
                }
            }
            for place in &mut places[..count] {
                if place.is_some_and(|r| matches!(r.base, RegionBase::Fresh(site)
                    if !state.fresh.contains(&site) || !r.within_fresh()))
                {
                    *place = None;
                }
            }
            let mut arose = CauseSet::default();
            for &region in &places[..count] {
                if region.is_none() {
                    let loss = operand_loss(&values, arg);
                    if !loss.is_empty() {
                        causes.union(loss);
                        arose.union(loss);
                        *unknown = true;
                        continue;
                    }
                    arose.insert(UnknownCause::NonAffineAddress);
                }
                insert_region(regions, unknown, causes, region, usize::MAX, UnknownCause::NonAffineAddress);
            }
            let write = matches!(inst.op, Op::WriteMem(_));
            effects.cause_sites.note(write, site, arose);
            if guarded_operand(arg) {
                effects.guarded_sites.insert(site);
            }
            if places[..count].iter().all(Option::is_some) {
                let mut listed = Vec::new();
                for region in places[..count].iter().flatten() {
                    if region.base == RegionBase::Stack && count == 1 && !adrift[n] && private_sites.contains(&site) {
                        continue;
                    }
                    effects.relative_places.count(region.base, write);
                    if count > 1 && region.stride.is_none() && matches!(region.base, RegionBase::Global(at) if at < ADDRESS_SIZED) {
                        // Suppressed as a display coordinate, not as a possible access.
                        super::summary::RelativePlaces::add(&mut effects.relative_places.other, write);
                    } else if matches!(region.base, RegionBase::Global(_) | RegionBase::Loaded(_)) {
                        listed.push(*region);
                    }
                }
                // One constant address is a direct observation of the site tables.
                let direct = count == 1 && listed.first().is_some_and(|r| matches!(r.base, RegionBase::Global(_)) && r.stride.is_none());
                if !listed.is_empty() && !direct {
                    effects.placed_accesses.push(PlacedAccess {
                        site, write, width: access.width, places: count as u8, regions: listed,
                    });
                }
            }
            let Some(sources) = sources else { continue };
            for &region in places[..count].iter().flatten() {
                if region.base.register().is_none() || region.address_width != abi.pointer_width {
                    continue;
                }
                let source = sources.get(&key).and_then(|p| p.get(&site)).and_then(|bundle| {
                    if let [inst] = bundle.as_ref() { Some(inst.address) } else { None }
                });
                // Bounded by the instructions already charged above: optional
                // evidence spends nothing more from the primary budget.
                effects.parameter_accesses.insert(ParameterAccess {
                    region,
                    terminal: None,
                    leaf: LeafAccess {
                        field: if let RegionBase::Register(reg) = region.base
                            && abi.is_arg_register(reg) && region.stride.is_none() {
                            region.arithmetic.object_offset(region.offset).map(|offset| (reg.0, offset))
                        } else { None },
                        function: key,
                        site: (block.0, u32::try_from(i).map_err(|_| "memory witness site exceeds u32")?),
                        source,
                        width: access.width,
                        write: matches!(inst.op, Op::WriteMem(_)),
                    },
                }, Box::default());
            }
        }
        let constant = |arg| {
            at_block(ranges, block, arg)
                .or_else(|| operand(&values, arg)?.single())
                .and_then(Location::constant)
        };
        let destination = |context, target| {
            Some(Address {
                context: ContextId(constant(context)? as u32),
                pc: constant(target)?,
            })
        };
        if matches!(body.term, Term::Return(_))
            || matches!(body.term, Term::IndirectJump { .. }) && frame.machine_returns.contains_key(&block)
        {
            // What a branch on the way to this return left of each result.
            let here = abi.results.iter().map(|&reg| narrowed(*state.regs.get(&reg)?, || ranges.register(block, reg)));
            results = Some(match results {
                Some(joined) => joined.into_iter().zip(here).map(|(joined, here)| joined?.join(here?, false).ok()).collect(),
                None => here.collect(),
            });
        }
        match &body.term {
            Term::Call {
                context, target, continuation,
            } => {
                if dispatch && let Some(summary) = callee(block)
                    && analysis.calls.get(&(key, block)).is_some_and(|call| summary.out_write_safe(call.return_token_bit))
                {
                    for field in &summary.out_writes {
                        if field.return_min_bytes.is_some() { continue; }
                        if let Some(table) = field.dispatch_table {
                            let placed = state.regs.get(&field.register).and_then(|set| set.single())
                                .is_some_and(|loc| Fields::dispatch_destination(loc, field, abi, frame, block).is_some());
                            effects.linked_initializers.push(super::LinkedInitializer {
                                block: block.0, register: field.register.0, offset: field.offset, table, placed,
                            });
                        }
                    }
                }
                let target = if imports.is_some() {
                    crate::extract::destination(&body.term)
                } else {
                    destination(context, target)
                };
                if let Some(target) = target {
                    effects.direct_callees.insert(target);
                }
                let mut missing = UnknownCause::UnknownCall;
                let through = through();
                for &(target, _) in &through {
                    effects.transitive_callees.insert(target);
                }
                let callee = target.and_then(|target| {
                    let callee = if let Some(callee) = summarized(target, false) {
                        callee
                    } else {
                        let record = analysis.calls.get(&(key, block))?.stateful.as_ref()?;
                        if record.callee != target { return None }
                        let Some(receipt) = record.effects() else {
                            missing = UnknownCause::StatefulReceipt;
                            return None;
                        };
                        Callee::Stateful(receipt)
                    };
                    Some((target, callee))
                });
                if let Some((target, callee)) = callee {
                    let inputs = &analysis.calls[&(key, block)].signature.inputs;
                    state.regs.retain(|reg, _| *reg == abi.stack_pointer || inputs.contains_key(reg));
                    let arguments = analysis.strided_arguments.get(&(key, block)).map_or(&[][..], Vec::as_slice);
                    budget.spend(arguments.len())?;
                    // What each register holds at the call, without a null a
                    // branch on the way ruled out.
                    let held = |reg: RegId| narrowed(*state.regs.get(&reg)?, || ranges.register(block, reg));
                    let mut elements: FxHashMap<RegId, Element> = arguments.iter().filter_map(|argument| {
                        if held(argument.register).and_then(Origins::single).is_some_and(|loc| loc.step == 0)
                            || !inputs.contains_key(&argument.register)
                        {
                            return None;
                        }
                        let base = match argument.constant_base {
                            Some(address) => Location::new(RegionBase::Global(address), abi.pointer_width),
                            None => operand(&values, &argument.base)?.single()?,
                        };
                        let element = MemoryRegion {
                            base: base.base,
                            offset: argument.offset,
                            arithmetic: argument.arithmetic,
                            address_width: abi.pointer_width,
                            width: Width::B8,
                            stride: Some(Stride { step: argument.stride, index_bounds: argument.count_bound }),
                        }.based(base)?;
                        Some((argument.register, Element {
                            base: element.base,
                            offset: element.offset,
                            arithmetic: element.arithmetic,
                            width: element.address_width,
                            stride: element.stride?,
                        }))
                    }).collect();
                    let mut regs = FxHashMap::default();
                    let mut alternatives = FxHashMap::default();
                    for &reg in state.regs.keys() {
                        let Some(places) = held(reg) else { continue };
                        match places.single() {
                            Some(loc) if loc.step == 0 => {
                                regs.insert(reg, loc);
                            }
                            // A register confined to a progression passes an element of
                            // an unbounded sequence, where no indexed form says more.
                            Some(loc) => {
                                if !loc.residue() {
                                    elements.entry(reg).or_insert_with(|| loc.element());
                                }
                            }
                            None => {
                                if !elements.contains_key(&reg) && places.iter().all(|loc| !loc.residue()) {
                                    alternatives.insert(reg, places);
                                }
                            }
                        }
                    }
                    calls.push(Call {
                        block, target, callee, regs, elements, alternatives,
                        overwritten: state.overwritten,
                        token: analysis.calls[&(key, block)].return_token_bit,
                        returning_writes: analysis.returning_writes_at(key, block, target),
                        // This call is the one whose footprint is being projected.
                        // Its return is conditional; later calls must not be crossed.
                        returning_scope: scope.returning.as_ref().is_some_and(|returning| {
                            !crate::extract::may_trap_before_term(body)
                                && (returning[n] || (ranges.reachable_edge(f, block, 0)
                                    && returning[continuation.block.0 as usize]))
                        }),
                        through,
                        observation_only: false,
                    });
                } else {
                    effects.unknown_call = true;
                    effects.host_observer = true;
                    effects.unknown_memory_read = true;
                    effects.unknown_memory_write = true;
                    effects.unknown_causes.both(missing);
                    effects.cause_sites.both(Site::Term(block), missing);
                }
            }
            Term::IndirectJump { .. } => {
                let unresolved = !frame.machine_returns.contains_key(&block)
                    && !dead.contains(&(key, block))
                    && !(effects.fixed_return.is_some() && frame.fixed_returns.contains_key(&block));
                effects.unresolved_indirect |= unresolved;
                unjoined |= !frame.machine_returns.contains_key(&block) && !dead.contains(&(key, block));
                if unresolved {
                    effects.host_observer = true;
                    // Resolving an address does not model its subsequent effects.
                    effects.unknown_memory_read = true;
                    effects.unknown_memory_write = true;
                    effects.unknown_causes.both(UnknownCause::UnresolvedTransfer);
                    effects.cause_sites.both(Site::Term(block), UnknownCause::UnresolvedTransfer);
                }
            }
            Term::TrapExit(_) => {
                effects.trap = true;
                effects.host_observer |= conservative_exit || terminal_reason == Some(TrapReason::Unimplemented);
            }
            Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) => {}
        }
    }
    // Closed returning paths: every way back to a caller is one of the returns joined above.
    if effects.returning_writes.is_some() && effects.fixed_return.is_none() && !unjoined
        && !analysis.unmodeled.contains(&key) && !effects.guarded
    {
        effects.return_origins = abi.results.iter().zip(results.unwrap_or_default())
            .filter_map(|(&reg, places)| {
                let places = places?;
                places.iter().all(|loc| !matches!(loc.base, RegionBase::Stack | RegionBase::Fresh(_)) && !loc.residue())
                    .then(|| (reg, places.iter().map(|loc| loc.access(Width::B8)).collect()))
            })
            .collect();
    }
    if !out_unjoined && effects.out_write_safe(closed.flatten()) {
        effects.out_writes = out_results.map_or_else(Vec::new, |fields| fields.exported());
        for (&reg, result) in abi.results.iter().zip(fresh_results.unwrap_or_default()) {
            if let FreshExit::Object(bytes, mut fields) = result {
                effects.fresh_results.insert(reg, bytes);
                fields.truncate(super::MAX_OUT_WRITES - effects.out_writes.len());
                effects.out_writes.extend(fields);
            }
        }
        effects.out_writes.sort_unstable_by_key(|field| (field.return_min_bytes.is_some(), field.register, field.offset, field.access.width));
    }
    effects.transitive_callees.extend(&effects.direct_callees);
    effects.exact_values = values
        .into_iter()
        .filter(|(_, def)| def.exact_constant.is_none())
        .filter_map(|(id, def)| Some((id, def.current?.constant()?)))
        .collect();
    Ok((effects, calls))
}

/// Low address bits a range-confined region may treat as one residue.
const MAX_RESIDUE_BITS: u32 = 16;

/// The region of an access whose address the value analysis confines to a
/// short unsigned range, with whatever low bits it knows: the members of that
/// range in their residue class, as elements from the first one. A proved
/// fact about the address, whatever computed it, so a signed or masked
/// selector into a table needs no index of its own. The range must be shorter
/// than its own start and than 1/256 of the address space, the size of an
/// object rather than a statement about high address bits.
fn confined(address: AbsVal, width: Width) -> Option<MemoryRegion> {
    let bits = address.width();
    let (lo, hi) = address.unsigned()?;
    let (zero, one) = address.known_bits()?;
    let known = (zero | one).trailing_ones().min(MAX_RESIDUE_BITS);
    if known >= u32::from(bits.bits()) {
        return None;
    }
    let step = 1u64 << known;
    let residue = one & (step - 1);
    // The first and last members of the class inside the range.
    let first = lo.checked_add(residue.wrapping_sub(lo) & (step - 1))?;
    let last = hi.checked_sub(hi.wrapping_sub(residue) & (step - 1))?;
    let span = last.checked_sub(first)?;
    if span >= first || span > mask(bits) >> 8 {
        return None;
    }
    // One member is one address.
    let stride = if span == 0 { None } else { Some(Stride { step: i64::try_from(step).ok()?, index_bounds: Some((0, span >> known)) }) };
    Some(MemoryRegion {
        base: RegionBase::Global(first),
        offset: 0,
        arithmetic: AddressArithmetic::Native,
        address_width: bits,
        width,
        stride,
    })
}
