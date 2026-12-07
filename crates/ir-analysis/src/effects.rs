//! Register and may-memory effects over verified L1. Regions describe addresses
//! touched by observed operations, not object bounds or alias classes.
pub mod registers;
use crate::{
    Analysis,
    globals::{self, CellGround, CellKey, Globals},
    module::components::callee_first,
    stride::AddressArithmetic,
    value::{AbsVal, ValueAnalysis, transfer_into},
};
use arch_common::{Abi, PointerDisplacement};
use ir_core::{
    ast::*,
    memory::{MemoryContract, RegisterEffect},
    provenance::{Address, Provenance, Site},
};
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque, hash_map};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum RegionBase {
    Global(u64),
    /// Value of an ABI argument register at function entry.
    Register(RegId),
    /// Index in the function's explicit SSA parameters (not an ABI register).
    Parameter(usize),
    /// Value of the ABI stack pointer at function entry.
    Stack,
    /// A word read from this exact pointer cell during the summarized
    /// activation, by this function or a callee; at an address width wider than
    /// the cell it is the sign-extended word. This names where a pointer was
    /// loaded, not which load, the cell's current contents, or a fixed address:
    /// the cell may be rewritten between loads, so two such regions are neither
    /// known equal nor known disjoint from each other or from any other region.
    Loaded(CellKey),
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Stride {
    pub step: i64,
    /// Inclusive index bounds, if known. This is not a loop trip count.
    pub index_bounds: Option<(u64, u64)>,
}

/// An access starting at the address given by `arithmetic`, modulo `address_width`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct MemoryRegion {
    pub base: RegionBase,
    pub offset: i64,
    pub arithmetic: AddressArithmetic,
    pub address_width: Width,
    pub width: Width,
    pub stride: Option<Stride>,
}

impl MemoryRegion {
    fn at(self, base: Location) -> Option<Self> {
        let location = match self.arithmetic {
            AddressArithmetic::Native => {
                let base = base.truncate(self.address_width)?;
                // A native index added to a sign-extended value is outside the
                // extension; moving it inside would change wrap at the sign boundary.
                if self.stride.is_some() && base.arithmetic != AddressArithmetic::Native {
                    return None;
                }
                base.shift(self.offset)
            }
            AddressArithmetic::SignExtended { word, outer_offset } => {
                let base = base.truncate(word)?.shift(self.offset);
                if self.stride.is_some() {
                    if base.arithmetic != AddressArithmetic::Native {
                        return None;
                    }
                    return Some(Self {
                        base: match base.base {
                            RegionBase::Global(_) => base.sign_extend(self.address_width)?.base,
                            root @ (RegionBase::Stack | RegionBase::Parameter(_) | RegionBase::Register(_)
                                | RegionBase::Loaded(_)) => root,
                        },
                        offset: base.offset,
                        ..self
                    });
                }
                base.sign_extend(self.address_width)?.shift(outer_offset)
            }
        };
        Some(location.region(self.width, self.stride))
    }

    /// This access relative to an argument whose value is the strided address
    /// `element`. Every case is an identity of modular arithmetic: truncation
    /// to a word commutes with the sum inside it, and a native displacement
    /// added to a sign-extended sum stays outside the extension.
    fn at_element(self, element: Element) -> Option<Self> {
        // Two index terms would need a relation between the indexes.
        if self.stride.is_some() || self.address_width != element.width {
            return None;
        }
        let wrap = |width: Width, value: i64| signed(width, value as u64);
        let (offset, arithmetic) = match (self.arithmetic, element.arithmetic) {
            (AddressArithmetic::Native, AddressArithmetic::Native) => {
                (wrap(element.width, element.offset.wrapping_add(self.offset)), AddressArithmetic::Native)
            }
            (AddressArithmetic::Native, AddressArithmetic::SignExtended { word, outer_offset }) => (
                element.offset,
                AddressArithmetic::SignExtended { word, outer_offset: wrap(element.width, outer_offset.wrapping_add(self.offset)) },
            ),
            (AddressArithmetic::SignExtended { word, .. }, AddressArithmetic::Native) => {
                (wrap(word, element.offset.wrapping_add(self.offset)), self.arithmetic)
            }
            (AddressArithmetic::SignExtended { word, .. }, AddressArithmetic::SignExtended { word: inner, outer_offset })
                if word == inner =>
            {
                (wrap(word, element.offset.wrapping_add(outer_offset).wrapping_add(self.offset)), self.arithmetic)
            }
            (AddressArithmetic::SignExtended { .. }, AddressArithmetic::SignExtended { .. }) => return None,
        };
        Some(Self { base: element.base, offset, arithmetic, stride: Some(element.stride), ..self }.folded())
    }

    /// Fold a strided global's inner displacement into its base constant, as
    /// [`Self::at`] does, so one address has one description.
    fn folded(self) -> Self {
        let RegionBase::Global(address) = self.base else { return self };
        let base = match self.arithmetic {
            AddressArithmetic::Native => address.wrapping_add(self.offset as u64),
            AddressArithmetic::SignExtended { word, .. } => {
                signed(word, address.wrapping_add(self.offset as u64)) as u64
            }
        };
        Self { base: RegionBase::Global(base & mask(self.address_width)), offset: 0, ..self }
    }

    /// The cell a pointee region was loaded from.
    pub fn cell(&self) -> Option<CellKey> {
        match self.base {
            RegionBase::Loaded(cell) => Some(cell),
            RegionBase::Global(_) | RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct LeafAccess {
    pub function: Address,
    pub site: (u32, u32),
    pub source: Option<Address>,
    pub width: Width,
    pub write: bool,
}

/// One access relative to the entry value of an argument register, with the
/// operation that performs it.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ParameterAccess {
    /// The accessed address: its base is always [`RegionBase::Register`].
    region: MemoryRegion,
    leaf: LeafAccess,
}

/// A callee's parameter-relative access placed at a direct call site of the
/// caller: the region's base is a global address or a loaded pointer cell.
/// It witnesses a call path to the leaf operation, not a local access.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct GroundedAccess {
    pub region: MemoryRegion,
    /// The constant address the caller passed (or the zero-index address of the
    /// strided sequence it passed an element of), when the region is based at
    /// a global: the object coordinate the callee's displacement is relative to.
    pub anchor: Option<u64>,
    pub block: BlockId,
    pub callee: Address,
    pub leaf: LeafAccess,
}

/// What discovery established about a region's local transfers.
#[derive(Default)]
pub struct Transfers {
    /// Functions with unresolved local transfers: no delegated walk starts there.
    pub incomplete: BTreeSet<Address>,
    /// Residual indirect terminators proved to have no feasible target
    /// ([`crate::discover::Discovery::dead_transfers`]); they are not unresolved.
    pub dead: BTreeSet<(Address, BlockId)>,
}

pub struct RegionEffects {
    pub effects: BTreeMap<Address, Effects>,
    pub globals: Globals,
    pub delegated: BTreeMap<Address, BTreeSet<GroundedAccess>>,
    /// Functions whose delegated evidence is a deterministic subset, and why.
    /// Their `delegated` witnesses and exported parameter accesses are affected.
    pub delegation_truncated: BTreeMap<Address, Truncation>,
    /// By caller and direct call block: the registers the callee may read
    /// whose value there has a known origin, sorted by register.
    pub arguments: BTreeMap<(Address, BlockId), Vec<(RegId, Place)>>,
}

/// Where a register's value at a call came from, as an address form: an exact
/// displacement from its base, or with `stride` one element of a strided
/// sequence. A fact about that call site, not about the callee.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Place {
    pub base: RegionBase,
    pub offset: i64,
    pub arithmetic: AddressArithmetic,
    pub width: Width,
    pub stride: Option<Stride>,
}

/// Why a function's delegated `via_call` evidence is incomplete.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Truncation {
    /// Cell grounding or this function's path walk exhausted the dedicated budget.
    Budget,
    /// An observed callee export was already incomplete: its own walk budget or
    /// the per-summary export cap ([`Effects::export_omits`]).
    Inherited,
}

/// Dedicated work for optional `via_call` evidence, independent of the primary
/// effect budget: call-cell grounding and the delegated path walks of one region.
/// Exhaustion truncates the evidence of the affected roots; it never fails a summary.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DelegationLimits {
    /// Work shared by grounding and every root walk in a region.
    pub region_work: usize,
    /// Work any single root walk may spend, so one branching root cannot starve its peers.
    pub root_work: usize,
}

impl Default for DelegationLimits {
    fn default() -> Self {
        Self { region_work: MAX_WORK, root_work: MAX_WORK / 8 }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FixedReturnCoverage {
    bit: bool,
    /// Unresolved indirect, unknown reads, unknown writes before publishing the open head.
    bounded: Option<(bool, bool, bool)>,
}

#[derive(Debug, Default, PartialEq, Eq)]
pub struct Effects {
    /// Explicit non-bookkeeping reads that may observe the entry value, including through known calls.
    pub register_inputs: BTreeSet<RegId>,
    /// Registers overwritten before any entry-value read on all normal returns.
    /// Empty when no normal return is reachable or a reachable effect is opaque.
    pub must_write_regs: BTreeSet<RegId>,
    /// Explicit may-writes other than proved entry-value restorations.
    pub register_outputs: BTreeSet<RegId>,
    /// Closed net register may-writes on returning paths, not all writes observed
    /// in this function. `None` means no such closed control-flow proof.
    pub returning_writes: Option<BTreeSet<RegId>>,
    /// Independently proved returning lanes when `returning_writes` is open.
    pub returning_preserved: BTreeSet<RegId>,
    /// Coverage that can be sharpened only at a call with a verified link mode.
    pub fixed_return: Option<FixedReturnCoverage>,
    /// Touched ABI callee-saved registers proved preserved at every normal exit of this function.
    pub preserved_registers: BTreeSet<RegId>,
    /// May-writes some nested callee (including a recursive activation) does
    /// not prove it restores ([`Self::preserves`]), whatever this function restores.
    pub nested_clobbers: BTreeSet<RegId>,
    /// `nested_clobbers` includes SP or an ABI callee-saved register. Frame
    /// recovery keeps those registers across every call, so this function's
    /// own restoration proofs (`preserved_registers`, `restored_outputs`) may
    /// rest on a false premise.
    pub nested_saved_clobber: bool,
    /// Registers written here only as frame-proved restorations of their entry
    /// value, so not in `register_outputs`. Moved there once
    /// `nested_saved_clobber` voids that proof.
    pub restored_outputs: BTreeSet<RegId>,
    pub memory_reads: BTreeSet<MemoryRegion>,
    /// Originating sites of ordered immutable reads, including known callees.
    /// These reads are not also included in `memory_reads`.
    pub immutable_reads: BTreeSet<(Address, Site)>,
    pub memory_writes: BTreeSet<MemoryRegion>,
    /// Statically identified destinations, including destinations outside the module.
    pub direct_callees: BTreeSet<Address>,
    /// All statically identified destinations reachable through calls, including direct ones.
    pub transitive_callees: BTreeSet<Address>,
    /// External callees whose effects were included under a bound summary
    /// projection; these are not resident-body observations.
    pub stateful_callees: BTreeSet<Address>,
    pub unresolved_indirect: bool,
    pub device_read: bool,
    pub device_write: bool,
    pub trap: bool,
    pub barrier: bool,
    pub read_input: bool,
    /// A reachable call has neither a modeled body nor an admitted summary.
    /// Its other effects are unknown, even when not reported above.
    pub unknown_call: bool,
    /// There may be memory reads in addition to the reported regions.
    pub unknown_memory_read: bool,
    /// There may be memory writes in addition to the reported regions.
    pub unknown_memory_write: bool,
    /// Opaque register observation in the streamed analysis, including through callees.
    pub register_observer: bool,
    /// Proof inputs include recognized frame saves, unlike the public may-input set.
    pub raw_register_inputs: BTreeSet<RegId>,
    /// There is a finite modeled normal-return path (or the proof was budgeted out).
    pub can_return: bool,
    /// Additional exact SSA constants from local register/SSA propagation.
    /// Not populated from transitive effects or inferred pointee types.
    pub exact_values: BTreeMap<ValueId, u64>,
    // Site-bearing proofs, separate from the may-region lattice and its widening.
    // Values are the shortest known simple forwarding distances to the leaf.
    pub parameter_accesses: BTreeMap<ParameterAccess, u8>,
    /// `parameter_accesses` omits witnesses: a delegated walk stopped at its
    /// dedicated budget here or in an observed callee, or the export cap applied.
    pub parameter_accesses_truncated: bool,
}

const MAX_WORK: usize = 2_000_000;
// A recursive call with a nonzero argument displacement can generate an entire address
// space. Keep the local observations and only this many additional regions per direction.
const PROPAGATED_REGIONS: usize = 128;
// Site-bearing parameter-access proofs exported per imported callee summary.
// They are positive evidence (witnessed fields), not may-effects: truncation loses
// witnesses but never soundness, so no `unknown_*` flag is raised. Deep SCCs can
// otherwise multiply them along every forwarding path. The kept subset is
// deterministic: shortest forwarding distance first, then `ParameterAccess` order.
const PROPAGATED_PARAMETER_ACCESSES: usize = 256;
// Bound exported wrapper paths independently of the size and call order of the
// image. Recursive repetitions are deliberately not part of this evidence.
const DELEGATED_HOPS: usize = 8;

impl Effects {
    pub fn register_transfer_safe(&self) -> bool {
        !self.unknown_call && !self.unresolved_indirect && self.fixed_return.is_none()
            && !self.trap && !self.register_observer
    }

    /// Proved unchanged on returning paths. An opaque effect need not clobber
    /// the continuation if an independent restore proves the final value.
    pub fn preserves(&self, reg: RegId) -> bool {
        self.returning_writes.as_ref().map_or_else(
            || self.returning_preserved.contains(&reg), |writes| !writes.contains(&reg),
        )
    }

    fn coverage_for(&self, token: Option<bool>) -> (bool, bool, bool) {
        let current = (self.unresolved_indirect, self.unknown_memory_read, self.unknown_memory_write);
        match self.fixed_return {
            Some(fixed) if token == Some(fixed.bit) => fixed.bounded.unwrap_or(current),
            Some(_) => (true, true, true),
            None => current,
        }
    }

    fn mode_matches(&self, token: Option<bool>) -> bool {
        self.fixed_return.is_none_or(|fixed| token == Some(fixed.bit))
    }

    /// Keep transferable effects (including bounded parameter-relative proofs),
    /// not SSA values or the transitive closure of call edges.
    pub fn for_import(self) -> Self {
        let Self {
            register_inputs, register_outputs, preserved_registers, nested_clobbers, nested_saved_clobber,
            returning_writes, returning_preserved,
            mut fixed_return,
            memory_reads, memory_writes, unresolved_indirect,
            must_write_regs, raw_register_inputs, can_return,
            device_read, device_write, trap, barrier, read_input, unknown_call,
            unknown_memory_read, unknown_memory_write, register_observer, stateful_callees,
            parameter_accesses, parameter_accesses_truncated, ..
        } = self;
        let bounded = |regions: BTreeSet<_>, unknown| {
            if regions.len() > PROPAGATED_REGIONS {
                (regions.into_iter().take(PROPAGATED_REGIONS).collect(), true)
            } else {
                (regions, unknown)
            }
        };
        if let Some((_, read, write)) = fixed_return.as_mut().and_then(|fixed| fixed.bounded.as_mut()) {
            *read |= memory_reads.len() > PROPAGATED_REGIONS;
            *write |= memory_writes.len() > PROPAGATED_REGIONS;
        }
        let (memory_reads, unknown_memory_read) = bounded(memory_reads, unknown_memory_read);
        let (memory_writes, unknown_memory_write) = bounded(memory_writes, unknown_memory_write);
        Self {
            register_inputs, register_outputs, preserved_registers, nested_clobbers, nested_saved_clobber,
            returning_writes, returning_preserved,
            fixed_return,
            memory_reads, memory_writes, unresolved_indirect,
            must_write_regs, raw_register_inputs, can_return,
            device_read, device_write, trap, barrier, read_input, unknown_call,
            unknown_memory_read, unknown_memory_write, register_observer, stateful_callees,
            parameter_accesses_truncated: parameter_accesses_truncated
                || parameter_accesses.len() > PROPAGATED_PARAMETER_ACCESSES,
            parameter_accesses: bounded_parameter_accesses(parameter_accesses),
            ..Self::default()
        }
    }

    /// Parameter-access witnesses [`Self::for_import`] omits under the
    /// per-summary export cap; callers then see a truncated export.
    pub fn export_omits(&self) -> usize {
        self.parameter_accesses.len().saturating_sub(PROPAGATED_PARAMETER_ACCESSES)
    }
}

fn bounded_parameter_accesses(accesses: BTreeMap<ParameterAccess, u8>) -> BTreeMap<ParameterAccess, u8> {
    if accesses.len() <= PROPAGATED_PARAMETER_ACCESSES {
        return accesses;
    }
    let mut ranked: Vec<_> = accesses.into_iter().collect();
    ranked.sort_unstable_by_key(|&(access, distance)| (distance, access));
    ranked.truncate(PROPAGATED_PARAMETER_ACCESSES);
    ranked.into_iter().collect()
}

pub struct Budget(usize);

impl Budget {
    pub fn spend(&mut self, work: usize) -> Result<(), String> {
        self.0 = self
            .0
            .checked_sub(work)
            .ok_or("effect summary work budget exceeded")?;
        Ok(())
    }
}

struct Work {
    pending: VecDeque<usize>,
    queued: Vec<bool>,
}

impl Work {
    fn new(size: usize) -> Self {
        Self {
            pending: VecDeque::new(),
            queued: vec![false; size],
        }
    }

    fn push(&mut self, id: usize) {
        if !std::mem::replace(&mut self.queued[id], true) {
            self.pending.push_back(id);
        }
    }

    fn pop(&mut self) -> Option<usize> {
        let id = self.pending.pop_front()?;
        self.queued[id] = false;
        Some(id)
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
struct Location {
    base: RegionBase,
    offset: i64,
    arithmetic: AddressArithmetic,
    width: Width,
}

/// A call argument whose value is one element address of a strided sequence:
/// the address form of a [`MemoryRegion`] with an index term, without an
/// access. SSA propagation keeps exact single displacements only.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Element {
    base: RegionBase,
    offset: i64,
    arithmetic: AddressArithmetic,
    width: Width,
    stride: Stride,
}

fn mask(width: Width) -> u64 {
    u64::MAX >> (64 - width.bits())
}

fn signed(width: Width, value: u64) -> i64 {
    let shift = 64 - width.bits();
    ((value << shift) as i64) >> shift
}

impl Location {
    fn new(base: RegionBase, width: Width) -> Self {
        Self {
            base,
            offset: 0,
            arithmetic: AddressArithmetic::Native,
            width,
        }
    }

    fn constant(self) -> Option<u64> {
        if let RegionBase::Global(address) = self.base {
            Some(address)
        } else {
            None
        }
    }

    fn shift(self, amount: i64) -> Self {
        if let RegionBase::Global(address) = self.base {
            return Self::new(
                RegionBase::Global(address.wrapping_add(amount as u64) & mask(self.width)),
                self.width,
            );
        }
        let add = |offset: i64| signed(self.width, offset.wrapping_add(amount) as u64);
        match self.arithmetic {
            AddressArithmetic::Native => Self {
                offset: add(self.offset),
                ..self
            },
            AddressArithmetic::SignExtended { word, outer_offset } => Self {
                arithmetic: AddressArithmetic::SignExtended {
                    word,
                    outer_offset: add(outer_offset),
                },
                ..self
            },
        }
    }

    fn truncate(self, width: Width) -> Option<Self> {
        if width == self.width {
            return Some(self);
        }
        if width > self.width {
            return None;
        }
        if let RegionBase::Global(address) = self.base {
            return Some(Self::new(RegionBase::Global(address & mask(width)), width));
        }
        let (offset, arithmetic) = match self.arithmetic {
            AddressArithmetic::Native => (signed(width, self.offset as u64), self.arithmetic),
            AddressArithmetic::SignExtended { word, outer_offset } if width <= word => (
                signed(width, self.offset.wrapping_add(outer_offset) as u64),
                AddressArithmetic::Native,
            ),
            AddressArithmetic::SignExtended { word, outer_offset } => (
                self.offset,
                AddressArithmetic::SignExtended {
                    word,
                    outer_offset: signed(width, outer_offset as u64),
                },
            ),
        };
        Some(Self {
            width,
            offset,
            arithmetic,
            ..self
        })
    }

    fn sign_extend(self, width: Width) -> Option<Self> {
        if width == self.width {
            return Some(self);
        }
        if width < self.width || width.bits() > 64 {
            return None;
        }
        if let RegionBase::Global(address) = self.base {
            return Some(Self::new(
                RegionBase::Global(signed(self.width, address) as u64 & mask(width)),
                width,
            ));
        }
        if let RegionBase::Loaded(cell) = self.base
            && cell.width == self.width && self.offset == 0 && self.arithmetic == AddressArithmetic::Native
        {
            // The extended word is the loaded pointer itself (see `RegionBase::Loaded`).
            return Some(Self { width, ..self });
        }
        let arithmetic = match self.arithmetic {
            AddressArithmetic::Native => AddressArithmetic::SignExtended {
                word: self.width,
                outer_offset: 0,
            },
            AddressArithmetic::SignExtended { outer_offset: 0, .. } => self.arithmetic,
            AddressArithmetic::SignExtended { .. } => return None,
        };
        Some(Self {
            width,
            arithmetic,
            ..self
        })
    }

    fn region(self, width: Width, stride: Option<Stride>) -> MemoryRegion {
        MemoryRegion {
            base: self.base,
            offset: self.offset,
            arithmetic: self.arithmetic,
            address_width: self.width,
            width,
            stride,
        }
    }

    /// This location, relative to a register, once that register holds `base`.
    fn at(self, base: Self) -> Option<Self> {
        let region = self.region(Width::B8, None).at(base)?;
        Some(Self { base: region.base, offset: region.offset, arithmetic: region.arithmetic, width: region.address_width })
    }
}

#[derive(Default)]
struct State {
    regs: HashMap<RegId, Location>,
    // Registers definitely overwritten locally before this point. Calls preserve this
    // property, but a callee's *may*-writes cannot establish it.
    overwritten: BTreeSet<RegId>,
}

impl State {
    fn copy_from(&mut self, other: &Self) {
        self.regs.clone_from(&other.regs);
        self.overwritten.clone_from(&other.overwritten);
    }

    fn apply(&mut self, inst: &Inst, values: &Values) {
        if let Op::WriteReg(reg, _) = inst.op {
            self.overwritten.insert(reg);
            if let Some(loc) = operand(values, &inst.args[0]) {
                self.regs.insert(reg, loc);
            } else {
                self.regs.remove(&reg);
            }
        } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
            self.regs.clear();
        }
    }

    fn after_call(&mut self, analysis: &Analysis, caller: Address, block: BlockId, callee: Option<Address>) {
        // These are facts about the actual returning state; an ABI stack
        // adjustment is not an extra write on that state.
        if let Some(writes) = callee.and_then(|a| analysis.returning_writes_at(caller, block, a)) {
            self.regs.retain(|r, _| !writes.contains(r));
        } else if let Some(kept) = callee.and_then(|a| analysis.returning_preserved.get(&a)) {
            self.regs.retain(|r, _| kept.contains(r));
        } else {
            self.regs.clear();
        }
    }
}

struct Entry {
    state: State,
    params: Vec<Option<Location>>,
}

impl Entry {
    fn merge(&mut self, state: &State, params: impl Iterator<Item = Option<Location>>) -> bool {
        // A location is a proof only if all incoming values agree. Do not recover
        // it from an arbitrary reaching definition or a reversed type-sketch edge.
        let old = (self.state.regs.len(), self.state.overwritten.len());
        self.state
            .regs
            .retain(|reg, loc| state.regs.get(reg) == Some(loc));
        self.state
            .overwritten
            .retain(|reg| state.overwritten.contains(reg));
        let mut changed = old != (self.state.regs.len(), self.state.overwritten.len());
        for (prior, next) in self.params.iter_mut().zip(params) {
            if prior.is_some() && *prior != next {
                *prior = None;
                changed = true;
            }
        }
        changed
    }
}

#[derive(Default)]
struct Definition {
    block: Option<usize>,
    exact_constant: Option<Location>,
    current: Option<Location>,
    users: Vec<usize>,
}

type Values = HashMap<ValueId, Definition>;

fn literal(bits: &Bits) -> Option<Location> {
    (bits.width().bits() <= 64)
        .then(|| Location::new(RegionBase::Global(bits.low_u64()), bits.width()))
}

fn operand(values: &Values, arg: &Operand) -> Option<Location> {
    match arg {
        Operand::Imm(bits) => literal(bits),
        Operand::Value(id) => values.get(id)?.current,
    }
}

fn singleton(value: crate::value::AbsVal) -> Option<Location> {
    let (lo, hi) = value.unsigned()?;
    (lo == hi).then(|| Location::new(RegionBase::Global(lo), value.width()))
}

fn at_block(ranges: &ValueAnalysis, block: BlockId, arg: &Operand) -> Option<Location> {
    singleton(ranges.operand(block, arg)?)
}

fn result(
    inst: &Inst,
    width: Width,
    values: &Values,
    state: &State,
    scratch: &mut Vec<AbsVal>,
) -> Option<Location> {
    if width.bits() > 64 {
        return None;
    }
    let arg = |i: usize| operand(values, &inst.args[i]);
    let arithmetic = |subtract, carry: i64| {
        let (lhs, rhs) = (arg(0)?, arg(1)?);
        if let Some(delta) = rhs.constant() {
            let amount = (delta as i64).wrapping_add(carry);
            Some(lhs.shift(if subtract {
                amount.wrapping_neg()
            } else {
                amount
            }))
        } else if !subtract {
            Some(rhs.shift((lhs.constant()? as i64).wrapping_add(carry)))
        } else {
            None
        }
    };
    match &inst.op {
        Op::Const(bits) => literal(bits),
        Op::ReadReg(reg, _) => state.regs.get(reg).copied().filter(|loc| loc.width == width),
        Op::Binary(Binary::Add) => arithmetic(false, 0),
        Op::Binary(Binary::Sub) => arithmetic(true, 0),
        Op::Adc => arithmetic(false, arg(2)?.constant()? as i64),
        Op::Sbb => arithmetic(true, arg(2)?.constant()? as i64),
        // A word load rotated by a multiple of its width is the loaded word.
        Op::Binary(Binary::Rol | Binary::Ror)
            if arg(0).is_some_and(|loc| loc.constant().is_none() && loc.width == width)
                && arg(1).and_then(Location::constant).is_some_and(|n| n.is_multiple_of(u64::from(width.bits()))) =>
        {
            arg(0)
        }
        Op::Binary(_) => {
            let fact = |i| {
                let loc = arg(i)?;
                Some(AbsVal::constant(loc.width, loc.constant()?))
            };
            // Reuse the numeric transfer for constants newly grounded through registers,
            // including the mask and shift that compute a lifted word-load rotation.
            transfer_into(&inst.op, &[fact(0)?, fact(1)?], &inst.results, scratch);
            singleton(scratch[0])
        }
        Op::Select => {
            if let Some(cond) = arg(0).and_then(Location::constant) {
                arg(if cond == 0 { 2 } else { 1 })
            } else {
                let (yes, no) = (arg(1)?, arg(2)?);
                (yes == no).then_some(yes)
            }
        }
        Op::Trunc(_) | Op::Extract { lo: 0, .. } => arg(0)?.truncate(width),
        Op::SExt(_) => arg(0)?.sign_extend(width),
        Op::ZExt(_) => {
            let loc = arg(0)?;
            if loc.width == width {
                Some(loc)
            } else {
                Some(Location::new(RegionBase::Global(loc.constant()?), width))
            }
        }
        Op::Unary(_) | Op::Extract { .. } | Op::Concat | Op::LaneMap { .. } | Op::ByteSelect
        | Op::Fp(_) | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..)
        | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => None,
    }
}

/// A pointer-sized word read from a constant address is the root of its own
/// displacements. The fact is where the value came from, not what the cell holds.
fn loaded(access: Access, width: Width, address: Option<Location>, abi: &Abi<'_>) -> Option<Location> {
    let word = match abi.pointer_displacement {
        PointerDisplacement::SignExtended(word) => word,
        PointerDisplacement::Native => abi.pointer_width,
    };
    let cell = CellKey { address: address?.constant()?, width };
    (access.width == width && (width == abi.pointer_width || width == word))
        .then(|| Location::new(RegionBase::Loaded(cell), width))
}

fn define(values: &mut Values, id: ValueId, loc: Option<Location>, work: &mut Work) {
    let def = values.get_mut(&id).expect("verified SSA definition");
    let next = def.exact_constant.or(loc);
    if def.current != next {
        def.current = next;
        for &user in &def.users {
            work.push(user);
        }
    }
}

// Track directional value origins across actual SSA and register versions. The value
// analysis supplies numeric constants; other facts are exact single-base displacements.
fn origins(
    key: Address,
    f: &Function,
    analysis: &Analysis,
    ranges: &ValueAnalysis,
    abi: &Abi<'_>,
    budget: &mut Budget,
) -> Result<(Values, Vec<Option<Entry>>), String> {
    let mut values = Values::new();
    for (index, p) in f.params.iter().enumerate() {
        values.insert(
            p.id,
            Definition {
                current: (p.width.bits() <= 64)
                    .then(|| Location::new(RegionBase::Parameter(index), p.width)),
                ..Definition::default()
            },
        );
    }
    for (block, body) in f.blocks.iter().enumerate() {
        for p in body
            .params
            .iter()
            .chain(body.insts.iter().flat_map(|i| &i.results))
        {
            let constant = analysis
                .values
                .get(&(key, p.id))
                .and_then(|n| analysis.facts.get(n))
                .and_then(|&v| singleton(v));
            values.insert(
                p.id,
                Definition {
                    block: Some(block),
                    exact_constant: constant,
                    current: constant,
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

    let mut work = Work::new(f.blocks.len());
    work.push(0);
    let mut entries: Vec<Option<Entry>> = f.blocks.iter().map(|_| None).collect();
    let width = abi.pointer_width;
    let mut state = State::default();
    state.regs.extend(
        analysis.signatures[&key].inputs.keys()
            .map(|&r| (r, Location::new(RegionBase::Register(r), width))),
    );
    state
        .regs
        .insert(abi.stack_pointer, Location::new(RegionBase::Stack, width));
    entries[0] = Some(Entry {
        state,
        params: Vec::new(),
    });
    let mut state = State::default();
    let mut scratch = Vec::new();
    while let Some(block) = work.pop() {
        let Some(entry) = &entries[block] else {
            continue;
        };
        let body = &f.blocks[block];
        budget
            .spend(1 + entry.state.regs.len() + entry.state.overwritten.len() + body.insts.len())?;
        state.copy_from(&entry.state);
        for (p, &loc) in body.params.iter().zip(&entry.params) {
            define(&mut values, p.id, loc, &mut work);
        }
        for inst in &body.insts {
            if let Some(p) = inst.results.first() {
                let loc = if let Op::ReadMem(access) = inst.op {
                    ranges.spill_copies.get(&p.id).and_then(|source| values.get(source)?.current).or_else(|| {
                        let address = &inst.args[0];
                        let at = at_block(ranges, BlockId(block as u32), address).or_else(|| operand(&values, address));
                        loaded(access, p.width, at, abi)
                    })
                } else {
                    result(inst, p.width, &values, &state, &mut scratch)
                };
                define(&mut values, p.id, loc, &mut work);
            }
            state.apply(inst, &values);
        }
        let taken = match &body.term {
            Term::Call { .. } => {
                state.after_call(analysis, key, BlockId(block as u32), crate::extract::destination(&body.term));
                None
            }
            Term::BranchIf { cond, .. } => at_block(ranges, BlockId(block as u32), cond)
                .and_then(Location::constant)
                .map(|bit| usize::from(bit == 0)),
            Term::Jump(_) | Term::IndirectJump { .. } | Term::Return(_) | Term::TrapExit(_) => None,
        };
        for (which, edge) in body.term.edges().enumerate() {
            let dest = edge.block.0 as usize;
            if !ranges.reachable(edge.block) || taken.is_some_and(|taken| which != taken) {
                continue;
            }
            budget.spend(1 + state.regs.len() + state.overwritten.len() + edge.args.len())?;
            let params = edge.args.iter().map(|arg| operand(&values, arg));
            let changed = if let Some(next) = &mut entries[dest] {
                next.merge(&state, params)
            } else {
                let mut next = Entry {
                    state: State::default(),
                    params: params.collect(),
                };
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

enum Callee<'a> {
    Resident(usize),
    Imported(Address),
    Stateful(&'a Effects),
}

struct Call<'a> {
    block: BlockId,
    target: Address,
    callee: Callee<'a>,
    state: State,
    /// Argument registers without an exact location whose value is one
    /// element address of a strided sequence.
    elements: HashMap<RegId, Element>,
    token: Option<bool>,
    returning_writes: Option<&'a BTreeSet<RegId>>,
}

impl Call<'_> {
    fn preserves(&self, effects: &Effects, reg: RegId) -> bool {
        self.returning_writes.map_or_else(|| effects.preserves(reg), |writes| !writes.contains(&reg))
    }
}

impl Call<'_> {
    /// A callee region based on one of its entry registers, at this call site.
    fn place(&self, reg: RegId, effect: MemoryRegion) -> Option<MemoryRegion> {
        match self.state.regs.get(&reg) {
            Some(&loc) => effect.at(loc),
            None => effect.at_element(*self.elements.get(&reg)?),
        }
    }

    fn rebase(&self, effect: MemoryRegion, stack: RegId) -> Option<MemoryRegion> {
        let reg = match effect.base {
            // The callee's activation, and so each of its loads, is part of the caller's.
            RegionBase::Global(_) | RegionBase::Loaded(_) => return Some(effect),
            RegionBase::Stack => stack,
            RegionBase::Register(reg) => reg,
            // A Term::Call carries a destination and continuation, not SSA arguments.
            RegionBase::Parameter(_) => return None,
        };
        self.place(reg, effect)
    }

    /// The callee's parameter access in the caller's own entry frame, if the
    /// argument is still relative to one of the caller's entry registers.
    fn parameter(&self, access: ParameterAccess) -> Option<ParameterAccess> {
        let RegionBase::Register(reg) = access.region.base else { return None };
        let region = self.place(reg, access.region)?;
        matches!(region.base, RegionBase::Register(_)).then_some(ParameterAccess { region, ..access })
    }
}

#[allow(clippy::too_many_arguments)]
fn local<'a>(
    (key, f): (Address, &Function),
    analysis: &'a Analysis,
    abi: &Abi<'_>,
    indices: &BTreeMap<Address, usize>,
    imports: Option<&BTreeMap<Address, Effects>>,
    sources: Option<&BTreeMap<Address, Provenance>>,
    budget: &mut Budget,
    dead: &BTreeSet<(Address, BlockId)>,
) -> Result<(Effects, Vec<Call<'a>>), String> {
    let ranges = analysis
        .ranges
        .get(&key)
        .ok_or("missing value analysis for effect summary")?;
    let frame = analysis
        .frames
        .get(&key)
        .ok_or("missing frame analysis for effect summary")?;
    let (values, entries) = origins(key, f, analysis, ranges, abi, budget)?;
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
    let stride_sites = analysis
        .strided
        .range((key, Site::Inst(BlockId(0), 0))..=(key, Site::Term(BlockId(u32::MAX))));
    let bases: BTreeSet<_> = stride_sites
        .filter(|(_, a)| a.constant_base.is_none())
        .map(|(_, a)| a.base)
        .collect();
    let by_node: HashMap<_, _> = if bases.is_empty() {
        HashMap::new()
    } else {
        analysis
            .values
            .range((key, ValueId(0))..=(key, ValueId(u32::MAX)))
            .filter(|&(_, node)| bases.contains(node))
            .filter_map(|(&(_, id), &node)| Some((node, values.get(&id)?.current?)))
            .collect()
    };
    let mut effects = Effects {
        returning_writes: analysis.closed_writes.get(&key).cloned(),
        returning_preserved: analysis.returning_preserved.get(&key).cloned().unwrap_or_default(),
        fixed_return: analysis.fixed_writes.get(&key)
            .map(|&(bit, _)| FixedReturnCoverage { bit, bounded: None }),
        ..Effects::default()
    };
    effects.preserved_registers.clone_from(&frame.preserved_registers);
    let mut calls = Vec::new();
    for (n, (body, entry)) in f.blocks.iter().zip(entries).enumerate() {
        let Some(Entry { mut state, .. }) = entry else {
            continue;
        };
        let block = BlockId(n as u32);
        for (i, inst) in body.insts.iter().enumerate() {
            state.apply(inst, &values);
            effects.register_observer |= MemoryContract::Normal.register_effect(&inst.op) != RegisterEffect::Preserve;
            let site = Site::Inst(block, i);
            let (access, regions, unknown) = match inst.op {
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
                ),
                Op::WriteMem(access) => (
                    access,
                    &mut effects.memory_writes,
                    &mut effects.unknown_memory_write,
                ),
                Op::ReadInput(..) => {
                    effects.read_input = true;
                    continue;
                }
                Op::Trap(_) => {
                    effects.trap = true;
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
                Op::Fp(fp) => {
                    // This includes synchronous FP exits, which notify the host
                    // without an explicit Trap instruction or TrapExit.
                    let rounding_can_trap = inst.args.last().and_then(|mode| ranges.operand(block, mode))
                        .and_then(AbsVal::unsigned).is_none_or(|(_, hi)| hi >= 4);
                    effects.trap |= rounding_can_trap
                        || (fp.policy.trap_subnormal && !matches!(fp.kind, FpKind::FromInt { .. }));
                    continue;
                }
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                | Op::LaneMap { .. } | Op::ByteSelect => continue,
            };
            let arg = &inst.args[0];
            let input = ranges
                .operand(block, arg)
                .ok_or("missing operand in effect value analysis")?;
            let addr = singleton(input)
                .or_else(|| operand(&values, arg))
                .or_else(|| {
                    let offset = *stack.get(&site)?;
                    (input.width() == abi.pointer_width).then(|| {
                        Location::new(RegionBase::Stack, input.width()).shift(offset)
                    })
                });
            let region = addr.map(|loc| loc.region(access.width, None)).or_else(|| {
                let a = analysis.strided.get(&(key, site))?;
                let base = if let Some(pc) = a.constant_base {
                    Location::new(RegionBase::Global(pc), input.width())
                } else {
                    *by_node.get(&a.base)?
                };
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
                .at(base)
            });
            insert_region(regions, unknown, region, usize::MAX);
            if let Some(sources) = sources
                && let Some(region) = region
                && matches!(region.base, RegionBase::Register(_))
                && region.address_width == abi.pointer_width
            {
                let source = sources.get(&key).and_then(|p| p.get(&site)).and_then(|bundle| {
                    if let [inst] = bundle.as_ref() { Some(inst.address) } else { None }
                });
                // Bounded by the instructions already charged above: optional
                // evidence spends nothing more from the primary budget.
                effects.parameter_accesses.insert(ParameterAccess {
                    region,
                    leaf: LeafAccess {
                        function: key,
                        site: (block.0, u32::try_from(i).map_err(|_| "memory witness site exceeds u32")?),
                        source,
                        width: access.width,
                        write: matches!(inst.op, Op::WriteMem(_)),
                    },
                }, 0);
            }
        }
        let constant = |arg| {
            at_block(ranges, block, arg)
                .or_else(|| operand(&values, arg))
                .and_then(Location::constant)
        };
        let destination = |context, target| {
            Some(Address {
                context: ContextId(constant(context)? as u32),
                pc: constant(target)?,
            })
        };
        match &body.term {
            Term::Call {
                context, target, ..
            } => {
                let target = if imports.is_some() {
                    crate::extract::destination(&body.term)
                } else {
                    destination(context, target)
                };
                if let Some(target) = target {
                    effects.direct_callees.insert(target);
                }
                let callee = target.and_then(|target| {
                    let callee = if let Some(&callee) = indices.get(&target) {
                        Callee::Resident(callee)
                    } else if imports.is_some_and(|imports| imports.contains_key(&target)) {
                        Callee::Imported(target)
                    } else {
                        let record = analysis.calls.get(&(key, block))?.stateful.as_ref()?;
                        if record.callee != target { return None }
                        Callee::Stateful(record.effects()?)
                    };
                    Some((target, callee))
                });
                if let Some((target, callee)) = callee {
                    let inputs = &analysis.calls[&(key, block)].signature.inputs;
                    state.regs.retain(|reg, _| *reg == abi.stack_pointer || inputs.contains_key(reg));
                    let arguments = analysis.strided_arguments.get(&(key, block)).map_or(&[][..], Vec::as_slice);
                    budget.spend(arguments.len())?;
                    let elements = arguments.iter().filter_map(|argument| {
                        if state.regs.contains_key(&argument.register) || !inputs.contains_key(&argument.register) {
                            return None;
                        }
                        let base = match argument.constant_base {
                            Some(address) => Location::new(RegionBase::Global(address), abi.pointer_width),
                            None => operand(&values, &argument.base)?,
                        };
                        let stride = Stride { step: argument.stride, index_bounds: argument.count_bound };
                        let element = MemoryRegion {
                            base: base.base,
                            offset: argument.offset,
                            arithmetic: argument.arithmetic,
                            address_width: abi.pointer_width,
                            width: Width::B8,
                            stride: Some(stride),
                        }.at(base)?;
                        Some((argument.register, Element {
                            base: element.base,
                            offset: element.offset,
                            arithmetic: element.arithmetic,
                            width: element.address_width,
                            stride,
                        }))
                    }).collect();
                    calls.push(Call {
                        block, target, callee, state, elements,
                        token: analysis.calls[&(key, block)].return_token_bit,
                        returning_writes: analysis.returning_writes_at(key, block, target),
                    });
                } else {
                    effects.unknown_call = true;
                    effects.unknown_memory_read = true;
                    effects.unknown_memory_write = true;
                }
            }
            Term::IndirectJump { .. } => {
                let unresolved = !frame.machine_returns.contains_key(&block)
                    && !dead.contains(&(key, block))
                    && !(effects.fixed_return.is_some() && frame.fixed_returns.contains_key(&block));
                effects.unresolved_indirect |= unresolved;
                if unresolved {
                    // Resolving an address does not model its subsequent effects.
                    effects.unknown_memory_read = true;
                    effects.unknown_memory_write = true;
                }
            }
            Term::TrapExit(_) => effects.trap = true,
            Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) => {}
        }
    }
    effects.transitive_callees.extend(&effects.direct_callees);
    effects.exact_values = values
        .into_iter()
        .filter(|(_, def)| def.exact_constant.is_none())
        .filter_map(|(id, def)| Some((id, def.current?.constant()?)))
        .collect();
    Ok((effects, calls))
}

fn insert_region(
    regions: &mut BTreeSet<MemoryRegion>,
    unknown: &mut bool,
    region: Option<MemoryRegion>,
    limit: usize,
) -> bool {
    if let Some(region) = region {
        if regions.len() < limit {
            return regions.insert(region);
        }
        if regions.contains(&region) {
            return false;
        }
    }
    !std::mem::replace(unknown, true)
}

fn add_flag(current: &mut bool, incoming: bool) -> bool {
    incoming && !std::mem::replace(current, true)
}

#[derive(Clone, Copy)]
struct TransferPolicy {
    keep_origins: bool,
    legacy_register_inputs: bool,
}

/// SP and the ABI callee-saved registers: what frame recovery keeps across every call.
#[derive(Clone, Copy)]
struct Kept<'a> {
    stack: RegId,
    callee_saved: &'a [RegId],
}

impl Kept<'_> {
    fn contains(self, reg: RegId) -> bool {
        reg == self.stack || self.callee_saved.contains(&reg)
    }
}

fn transfer(
    into: &mut Effects,
    from: &Effects,
    call: &Call<'_>,
    kept: Kept<'_>,
    limits: (usize, usize),
    policy: TransferPolicy,
    budget: &mut Budget,
) -> Result<bool, String> {
    let stack = kept.stack;
    let TransferPolicy { keep_origins, legacy_register_inputs } = policy;
    budget.spend(
        1 + (if legacy_register_inputs { from.register_inputs.len() } else { 0 })
            + from.register_outputs.len()
            + from.memory_reads.len()
            + from.memory_writes.len()
            + from.stateful_callees.len()
            + if keep_origins {
                from.transitive_callees.len() + from.immutable_reads.len()
            } else {
                0
            },
    )?;
    let before = (
        into.register_inputs.len(),
        into.register_outputs.len(),
        into.nested_clobbers.len(),
        into.transitive_callees.len(),
        into.immutable_reads.len(),
        into.stateful_callees.len(),
    );
    if legacy_register_inputs {
        into.register_inputs.extend(
            from.register_inputs.iter().filter(|&r| !call.state.overwritten.contains(r)),
        );
    }
    into.register_outputs.extend(&from.register_outputs);
    for &reg in from.register_outputs.iter().filter(|&&r| !call.preserves(from, r)) {
        if into.nested_clobbers.insert(reg) && kept.contains(reg) {
            into.nested_saved_clobber = true;
        }
    }
    into.stateful_callees.extend(&from.stateful_callees);
    if keep_origins {
        into.transitive_callees.extend(&from.transitive_callees);
        into.immutable_reads.extend(&from.immutable_reads);
    }
    let mut changed = before
        != (
            into.register_inputs.len(),
            into.register_outputs.len(),
            into.nested_clobbers.len(),
            into.transitive_callees.len(),
            into.immutable_reads.len(),
            into.stateful_callees.len(),
        );
    let (indirect, unknown_read, unknown_write) = from.coverage_for(call.token);
    changed |= add_flag(&mut into.unresolved_indirect, indirect);
    changed |= add_flag(&mut into.device_read, from.device_read);
    changed |= add_flag(&mut into.device_write, from.device_write);
    changed |= add_flag(&mut into.trap, from.trap);
    changed |= add_flag(&mut into.barrier, from.barrier);
    changed |= add_flag(&mut into.read_input, from.read_input);
    changed |= add_flag(&mut into.register_observer, from.register_observer);
    changed |= add_flag(&mut into.unknown_call, from.unknown_call);
    changed |= add_flag(&mut into.unknown_memory_read, unknown_read);
    changed |= add_flag(&mut into.unknown_memory_write, unknown_write);
    for &read in &from.memory_reads {
        changed |= insert_region(
            &mut into.memory_reads,
            &mut into.unknown_memory_read,
            call.rebase(read, stack),
            limits.0,
        );
    }
    for &write in &from.memory_writes {
        changed |= insert_region(
            &mut into.memory_writes,
            &mut into.unknown_memory_write,
            call.rebase(write, stack),
            limits.1,
        );
    }
    Ok(changed)
}

fn transfer_self(
    into: &mut Effects,
    call: &Call<'_>,
    kept: Kept<'_>,
    limits: (usize, usize),
    scratch: &mut Vec<Option<MemoryRegion>>,
    budget: &mut Budget,
) -> Result<bool, String> {
    // All non-memory information from a self-edge is already included. Stage only
    // the rebased regions so a single edge observes the previous iteration's set.
    // The nested activation writes what this one may write and, by induction on
    // the recursion depth, restores what this one proves it restores.
    budget.spend(into.register_outputs.len())?;
    let unrestored: Vec<_> = into.register_outputs.iter().copied().filter(|&r| !call.preserves(into, r)).collect();
    let before = into.nested_clobbers.len();
    for reg in unrestored {
        if into.nested_clobbers.insert(reg) && kept.contains(reg) {
            into.nested_saved_clobber = true;
        }
    }
    let mut changed = into.nested_clobbers.len() != before;
    if !into.mode_matches(call.token) {
        changed |= add_flag(&mut into.unresolved_indirect, true);
        changed |= add_flag(&mut into.unknown_memory_read, true);
        changed |= add_flag(&mut into.unknown_memory_write, true);
    }
    for (regions, unknown, limit) in [
        (
            &mut into.memory_reads,
            &mut into.unknown_memory_read,
            limits.0,
        ),
        (
            &mut into.memory_writes,
            &mut into.unknown_memory_write,
            limits.1,
        ),
    ] {
        budget.spend(1 + regions.len())?;
        scratch.extend(regions.iter().map(|&region| call.rebase(region, kept.stack)));
        for region in scratch.drain(..) {
            changed |= insert_region(regions, unknown, region, limit);
        }
    }
    Ok(changed)
}

/// Summarize the exact verified functions and ABI used for `analysis`. Unmodeled
/// addresses, missing callees, and widened regions are explicitly unknown.
/// An admitted bound footprint contributes conditional byte envelopes and
/// register may-effects; a rejected call stays unknown.
/// Register values across calls follow the ABI's callee-saved and stack-return conventions.
pub fn summarize(
    functions: &BTreeMap<Address, Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
) -> Result<BTreeMap<Address, Effects>, String> {
    summarize_with_memory(functions, analysis, abi, MemoryContract::Normal)
}

/// As [`summarize`], with an explicit fault-register observation contract.
pub fn summarize_with_memory(
    functions: &BTreeMap<Address, Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    memory: MemoryContract,
) -> Result<BTreeMap<Address, Effects>, String> {
    summarize_impl(functions, analysis, abi, None, &Transfers::default(), None, memory)
        .map(|run| run.effects)
}

pub fn summarize_region(
    functions: &BTreeMap<Address, Function>,
    analysis: &Analysis,
    abi: &Abi<'_>,
    imports: &BTreeMap<Address, Effects>,
    transfers: &Transfers,
    sources: &BTreeMap<Address, Provenance>,
    limits: DelegationLimits,
) -> Result<RegionEffects, String> {
    let Run { mut effects, calls, components, component } =
        summarize_impl(functions, analysis, abi, Some(imports), transfers, Some(sources), MemoryContract::Normal)?;
    let imported = |predicate: fn(&Effects) -> bool| calls.iter().flatten()
        .any(|call| matches!(call.callee, Callee::Imported(addr) if predicate(&imports[&addr])));
    let has_leaf = effects.values().any(|e| !e.parameter_accesses.is_empty())
        || imported(|e| !e.parameter_accesses.is_empty());
    // A truncated import must be walked even when empty, so callers inherit its
    // marker; with no witness anywhere there is nothing to ground.
    let walk_calls = has_leaf || imported(|e| e.parameter_accesses_truncated);
    let addresses: Vec<_> = functions.keys().copied().collect();
    // Grounding and walks spend only this pool: delegated evidence is optional.
    let mut pool = Budget(limits.region_work);
    let (globals, ground) = globals::aggregate_with_call_cells(
        analysis, functions, &effects,
        (has_leaf && calls.iter().any(|c| !c.is_empty())).then_some(&mut pool),
    );
    let mut delegation_truncated = BTreeMap::new();
    let ground = ground.unwrap_or_else(|| {
        // Without grounding no delegated witness can name its pointer cell.
        delegation_truncated.extend(addresses.iter().zip(&calls)
            .filter(|(_, c)| !c.is_empty()).map(|(&a, _)| (a, Truncation::Budget)));
        CellGround::default()
    });
    let mut delegated = BTreeMap::new();
    if walk_calls {
        let eligible: Vec<_> = addresses.iter().map(|a| {
            let e = &effects[a];
            !e.unknown_call && if let Some(fixed) = e.fixed_return {
                !e.coverage_for(Some(fixed.bit)).0
            } else {
                !transfers.incomplete.contains(a) && !e.unresolved_indirect
            }
        }).collect();
        let mut seen = vec![false; effects.len()];
        for members in components {
            for root in members {
                let owner = addresses[root];
                // The root's own sites (distance 0) never depend on the walk or its budget.
                let local = &mut effects.get_mut(&owner).expect("resident effects").parameter_accesses;
                let mut relative = if eligible[root] { std::mem::take(local) } else { BTreeMap::new() };
                let mut concrete = BTreeSet::new();
                let mut truncated = None;
                if !calls[root].is_empty() {
                    let mut budget = Budget(limits.root_work.min(pool.0));
                    let granted = budget.0;
                    let mut walk = Delegation {
                        analysis, imports, calls: &calls, addresses: &addresses, effects: &effects,
                        component: &component, eligible: &eligible, root, ground: &ground,
                        width: abi.pointer_width, budget: &mut budget,
                        relative: &mut relative, concrete: &mut concrete,
                        frame: BTreeMap::new(), expanded: HashMap::new(), path: Vec::new(), tainted: false,
                    };
                    truncated = if walk.walk(&mut seen).is_err() {
                        Some(Truncation::Budget)
                    } else {
                        walk.tainted.then_some(Truncation::Inherited)
                    };
                    pool.0 -= granted - budget.0;
                    if let Some(cause) = truncated {
                        // Grounding failure (Budget) dominates an inherited cut.
                        delegation_truncated.entry(owner).or_insert(cause);
                    }
                }
                let summary = effects.get_mut(&owner).expect("resident effects");
                summary.parameter_accesses = relative;
                summary.parameter_accesses_truncated = truncated.is_some() && eligible[root];
                if !concrete.is_empty() {
                    delegated.insert(owner, concrete);
                }
            }
        }
    }
    let arguments = addresses.iter().zip(&calls).flat_map(|(&caller, sites)| sites.iter().map(move |call| {
        let exact = call.state.regs.iter().map(|(&reg, loc)| (reg, Place {
            base: loc.base, offset: loc.offset, arithmetic: loc.arithmetic, width: loc.width, stride: None,
        }));
        let elements = call.elements.iter().map(|(&reg, element)| (reg, Place {
            base: element.base, offset: element.offset, arithmetic: element.arithmetic, width: element.width,
            stride: Some(element.stride),
        }));
        let mut places: Vec<_> = exact.chain(elements).collect();
        places.sort_unstable_by_key(|&(reg, _)| reg);
        ((caller, call.block), places)
    })).collect();
    Ok(RegionEffects { effects, globals, delegated, delegation_truncated, arguments })
}

#[derive(Clone, Copy, Eq, Hash, PartialEq)]
enum Node {
    Resident(usize),
    Imported(Address),
}

/// Composed forwarding from a walked function's entry registers to the entry
/// frame of the first callee: sorted by register, each with its location
/// relative to one of the first callee's entry registers.
type Forwarding = Box<[(RegId, Location)]>;

/// `None` is the identity, at the first callee itself.
type Projection = Option<Forwarding>;

/// `small ⊆ large` for sorted, duplicate-free slices.
fn subset(small: &[usize], large: &[usize]) -> bool {
    let mut large = large.iter();
    small.iter().all(|x| large.any(|y| y == x))
}

/// One expansion of a state: its depth and the sorted SCC members it blocked.
type Expansion = (usize, Box<[usize]>);

/// Nonrepeating direct call paths of at most [`DELEGATED_HOPS`] hops from one root.
/// Each distinct first callee is expanded once into its own entry frame; every root
/// call site to it then grounds and forwards that frame. Below a first callee, a
/// state (function, projection) is expanded again unless an earlier expansion
/// covers it: no deeper, and blocking a subset of the SCC members on the current
/// path. That expansion already walked every nonrepeating continuation of this
/// one at no greater distance, so the witnesses are exactly those of the paths.
struct Delegation<'a, 'call> {
    analysis: &'a Analysis,
    imports: &'a BTreeMap<Address, Effects>,
    calls: &'a [Vec<Call<'call>>],
    addresses: &'a [Address],
    effects: &'a BTreeMap<Address, Effects>,
    component: &'a [usize],
    eligible: &'a [bool],
    root: usize,
    ground: &'a CellGround,
    width: Width,
    budget: &'a mut Budget,
    relative: &'a mut BTreeMap<ParameterAccess, u8>,
    concrete: &'a mut BTreeSet<GroundedAccess>,
    /// Accesses in the current first callee's entry frame, at their shortest distance from the root.
    frame: BTreeMap<ParameterAccess, u8>,
    /// Expansions of each state below the current first callee; none is
    /// dominated by another.
    expanded: HashMap<(Node, Projection), Vec<Expansion>>,
    /// The root and the members of its SCC on the current call path.
    path: Vec<usize>,
    /// An observed callee export was itself truncated.
    tainted: bool,
}

impl Delegation<'_, '_> {
    fn walk(&mut self, seen: &mut [bool]) -> Result<(), String> {
        seen[self.root] = true;
        self.path.push(self.root);
        let result = self.walk_calls(seen);
        self.path.pop();
        seen[self.root] = false;
        result
    }

    fn walk_calls(&mut self, seen: &mut [bool]) -> Result<(), String> {
        let calls = self.calls;
        let mut frames = HashMap::<Node, BTreeMap<ParameterAccess, u8>>::new();
        for first in &calls[self.root] {
            self.budget.spend(1)?;
            let Some(node) = self.node(first, seen) else { continue };
            let frame = match frames.entry(node) {
                hash_map::Entry::Occupied(frame) => frame.into_mut(),
                hash_map::Entry::Vacant(slot) => {
                    self.frame.clear();
                    self.expanded.clear();
                    self.enter(node, None, 1, seen)?;
                    slot.insert(std::mem::take(&mut self.frame))
                }
            };
            for (&access, &distance) in frame.iter() {
                self.budget.spend(1)?;
                self.forward(first, access, distance);
            }
        }
        Ok(())
    }

    fn node(&self, call: &Call<'_>, seen: &[bool]) -> Option<Node> {
        match call.callee {
            Callee::Resident(callee) if self.eligible[callee] && !seen[callee]
                && self.effects[&self.addresses[callee]].mode_matches(call.token) => Some(Node::Resident(callee)),
            Callee::Imported(addr) if self.imports[&addr].mode_matches(call.token) => Some(Node::Imported(addr)),
            Callee::Resident(_) | Callee::Imported(_) | Callee::Stateful(_) => None,
        }
    }

    /// Expand `node`, reached `depth` hops from the root, unless an earlier
    /// expansion of the same state below this first callee covers this one.
    fn enter(&mut self, node: Node, projection: Projection, depth: usize, seen: &mut [bool]) -> Result<(), String> {
        self.budget.spend(1)?;
        let member = match node {
            Node::Resident(callee) if self.component[callee] == self.component[self.root] => Some(callee),
            Node::Resident(_) | Node::Imported(_) => None,
        };
        // Only members of the root's SCC can be blocked below; other callees just
        // contribute their export, which no path state changes.
        let blocked: Box<[usize]> = match member {
            Some(callee) => {
                let mut path = self.path.clone();
                path.push(callee);
                path.sort_unstable();
                path.into()
            }
            None => Box::default(),
        };
        let prior = self.expanded.entry((node, projection.clone())).or_default();
        self.budget.spend(prior.len())?;
        if prior.iter().any(|(at, set)| *at <= depth && subset(set, &blocked)) {
            return Ok(());
        }
        prior.retain(|(at, set)| !(depth <= *at && subset(&blocked, set)));
        prior.push((depth, blocked));
        let (effects, imports) = (self.effects, self.imports);
        match node {
            Node::Resident(callee) if member.is_some() => {
                seen[callee] = true;
                self.path.push(callee);
                let result = self.expand(callee, &projection, depth, seen);
                self.path.pop();
                seen[callee] = false;
                result
            }
            Node::Resident(callee) => {
                let callee = &effects[&self.addresses[callee]];
                self.tainted |= callee.parameter_accesses_truncated;
                self.observe(callee, &projection, depth, false)
            }
            Node::Imported(addr) => {
                self.tainted |= imports[&addr].parameter_accesses_truncated;
                self.observe(&imports[&addr], &projection, depth, false)
            }
        }
    }

    fn expand(&mut self, at: usize, projection: &Projection, depth: usize, seen: &mut [bool]) -> Result<(), String> {
        let (effects, calls) = (self.effects, self.calls);
        // A peer in this SCC might already have its own expanded export. Use
        // only its actual local sites here; the current walk owns the path.
        self.observe(&effects[&self.addresses[at]], projection, depth, true)?;
        if depth >= DELEGATED_HOPS {
            return Ok(());
        }
        for call in &calls[at] {
            self.budget.spend(1)?;
            let Some(node) = self.node(call, seen) else { continue };
            // No register reaches the first callee: nothing below can project.
            let Some(next) = self.compose(projection, call)? else { continue };
            self.enter(node, Some(next), depth + 1, seen)?;
        }
        Ok(())
    }

    /// Forwarding from `call`'s callee to the first callee, as [`Call::parameter`]
    /// followed by `projection`; `None` if no register survives.
    fn compose(&mut self, projection: &Projection, call: &Call<'_>) -> Result<Option<Forwarding>, String> {
        self.budget.spend(1 + call.state.regs.len())?;
        let mut next: Vec<_> = call.state.regs.iter().filter_map(|(&reg, &loc)| {
            let RegionBase::Register(from) = loc.base else { return None };
            if loc.width != self.width {
                return None;
            }
            let Some(projection) = projection else { return Some((reg, loc)) };
            let &(_, outer) = projection.iter().find(|&&(r, _)| r == from)?;
            Some((reg, loc.at(outer)?))
        }).collect();
        next.sort_unstable_by_key(|&(reg, _)| reg);
        Ok((!next.is_empty()).then(|| next.into_boxed_slice()))
    }

    fn observe(&mut self, effects: &Effects, projection: &Projection, depth: usize, local_only: bool) -> Result<(), String> {
        for (&access, &distance) in &effects.parameter_accesses {
            self.budget.spend(1)?;
            let total = usize::from(distance) + depth;
            if total > DELEGATED_HOPS || (local_only && distance != 0) {
                continue;
            }
            let mut access = access;
            if let Some(projection) = projection {
                let RegionBase::Register(reg) = access.region.base else { continue };
                let Some(&(_, outer)) = projection.iter().find(|&&(r, _)| r == reg) else { continue };
                let Some(region) = access.region.at(outer) else { continue };
                access.region = region;
            }
            let total = total as u8;
            self.frame.entry(access).and_modify(|d| *d = (*d).min(total)).or_insert(total);
        }
        Ok(())
    }

    /// Ground an access in `first`'s callee frame at the root's call site and
    /// forward it into the root's own entry frame. A loaded cell is grounded
    /// through the generating flows of the type graph, as local pointee fields
    /// are; otherwise by the exact argument location: a global address, a
    /// loaded cell, or an element of a strided sequence based on either.
    fn forward(&mut self, first: &Call<'_>, access: ParameterAccess, distance: u8) {
        let RegionBase::Register(reg) = access.region.base else { return };
        let placed = first.place(reg, access.region);
        let exact = access.region.arithmetic == AddressArithmetic::Native && access.region.stride.is_none()
            && access.region.address_width == self.width;
        let node = self.analysis.calls.get(&(self.addresses[self.root], first.block))
            .and_then(|call| call.signature.inputs.get(&reg)).filter(|_| exact);
        let grounded = node.and_then(|&node| self.ground.at(node, self.width)).map(|(cell, offset)| MemoryRegion {
            base: RegionBase::Loaded(cell),
            offset: signed(self.width, offset.wrapping_add(access.region.offset) as u64),
            ..access.region
        }).or_else(|| placed.filter(|region| matches!(region.base, RegionBase::Global(_) | RegionBase::Loaded(_))));
        if let Some(region) = grounded {
            let anchor = match (region.base, first.state.regs.get(&reg)) {
                (RegionBase::Global(_), Some(loc)) => loc.constant(),
                (RegionBase::Global(_), None) => first.elements.get(&reg).and_then(|element| match element.base {
                    RegionBase::Global(base) => Some(base),
                    RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_) => None,
                }),
                (RegionBase::Register(_) | RegionBase::Parameter(_) | RegionBase::Stack | RegionBase::Loaded(_), _) => None,
            };
            self.concrete.insert(GroundedAccess { region, anchor, block: first.block, callee: first.target, leaf: access.leaf });
        }
        if self.eligible[self.root] && let Some(next) = first.parameter(access) {
            self.relative.entry(next).and_modify(|d| *d = (*d).min(distance)).or_insert(distance);
        }
    }
}

struct Run<'a> {
    effects: BTreeMap<Address, Effects>,
    calls: Vec<Vec<Call<'a>>>,
    components: Vec<Vec<usize>>,
    component: Vec<usize>,
}

fn summarize_impl<'a>(
    functions: &BTreeMap<Address, Function>,
    analysis: &'a Analysis,
    abi: &Abi<'_>,
    imports: Option<&BTreeMap<Address, Effects>>,
    transfers: &Transfers,
    sources: Option<&BTreeMap<Address, Provenance>>,
    memory: MemoryContract,
) -> Result<Run<'a>, String> {
    let keep_origins = imports.is_none();
    if abi.pointer_width.bits() > 64 {
        return Err("effect summary pointer width exceeds 64 bits".into());
    }
    let indices: BTreeMap<_, _> = functions.keys().copied().zip(0..).collect();
    let mut budget = Budget(MAX_WORK);
    let mut effects = Vec::with_capacity(functions.len());
    let mut calls = Vec::with_capacity(functions.len());
    for (&key, f) in functions {
        ir_core::verify::verify(f).map_err(|e| format!("{key:?}: {e}"))?;
        let (summary, sites) = local((key, f), analysis, abi, &indices, imports, sources, &mut budget, &transfers.dead)?;
        effects.push(summary);
        calls.push(sites);
    }
    let mut register_graph = registers::Graph::default();
    for ((&key, f), sites) in functions.iter().zip(&calls) {
        let mut sites = sites.iter().peekable();
        let dead = |block: BlockId| transfers.dead.contains(&(key, block));
        let exits = registers::Exits { incomplete: transfers.incomplete.contains(&key), dead: &dead };
        register_graph.add(f, Some(&analysis.ranges[&key]), Some(&analysis.frames[&key]), memory, exits, |block| {
                match sites.next_if(|call| call.block == block).map(|call| &call.callee) {
                    Some(Callee::Resident(i)) => registers::Target::Resident(*i),
                    Some(Callee::Imported(a)) => registers::Target::Imported(&imports.expect("imported call")[a]),
                    Some(Callee::Stateful(e)) => registers::Target::Footprint(e),
                    None => registers::Target::Unknown,
                }
            });
    }
    let register_facts = register_graph.solve(false);
    let policy = TransferPolicy { keep_origins, legacy_register_inputs: register_facts.is_none() };
    if let Some(facts) = register_facts {
        for (e, facts) in effects.iter_mut().zip(facts) {
            e.register_inputs = facts.inputs;
            e.raw_register_inputs = facts.raw_inputs;
            e.must_write_regs = facts.kills;
            e.can_return = facts.can_return;
            e.register_observer |= facts.opaque;
        }
    } else {
        // Keep the original local-write-only may-input propagation, but do
        // not let any streamed consumer apply a register transfer proof.
        for e in &mut effects {
            e.can_return = true;
            e.register_observer = true;
        }
    }
    let limits: Vec<_> = effects
        .iter()
        .map(|e| {
            (
                e.memory_reads.len() + PROPAGATED_REGIONS,
                e.memory_writes.len() + PROPAGATED_REGIONS,
            )
        })
        .collect();
    let edges: Vec<Vec<_>> = calls
        .iter()
        .map(|sites| sites.iter().filter_map(|site| match site.callee {
            Callee::Resident(i) => Some(i),
            Callee::Imported(_) | Callee::Stateful(_) => None,
        }).collect())
        .collect();
    let components = callee_first(&edges);
    let mut component = vec![0; effects.len()];
    for (id, members) in components.iter().enumerate() {
        for &member in members {
            component[member] = id;
        }
    }
    let mut callers = vec![Vec::new(); effects.len()];
    for (caller, callees) in edges.into_iter().enumerate() {
        for callee in callees {
            if component[caller] == component[callee] {
                callers[callee].push(caller);
            }
        }
    }
    let mut work = Work::new(effects.len());
    let mut scratch = Vec::new();
    let kept = Kept { stack: abi.stack_pointer, callee_saved: abi.callee_saved };
    for members in &components {
        for &caller in members {
            work.push(caller);
        }
        while let Some(caller) = work.pop() {
            let mut changed = false;
            for call in &calls[caller] {
                match call.callee {
                    Callee::Imported(addr) => {
                        let from = imports.and_then(|m| m.get(&addr)).ok_or("missing callee effects")?;
                        changed |= transfer(
                            &mut effects[caller], from, call, kept,
                            limits[caller], policy, &mut budget,
                        )?;
                    }
                    Callee::Stateful(from) => {
                        changed |= transfer(
                            &mut effects[caller], from, call, kept,
                            limits[caller], policy, &mut budget,
                        )?;
                    }
                    Callee::Resident(callee) if caller != callee => {
                        let [into, from] = effects.get_disjoint_mut([caller, callee])
                            .expect("distinct resident function indices");
                        changed |= transfer(
                            into, from, call, kept,
                            limits[caller], policy, &mut budget,
                        )?;
                    }
                    Callee::Resident(_) => {
                        changed |= transfer_self(
                            &mut effects[caller], call, kept,
                            limits[caller], &mut scratch, &mut budget,
                        )?;
                    }
                }
                let e = &mut effects[caller];
                if e.nested_saved_clobber && !e.restored_outputs.is_empty() {
                    // The frame proof that made these writes restorations no longer holds.
                    let restored = std::mem::take(&mut e.restored_outputs);
                    e.register_outputs.extend(restored);
                    changed = true;
                }
            }
            if changed {
                for &parent in &callers[caller] {
                    work.push(parent);
                }
            }
        }
    }
    for e in &mut effects {
        if !e.register_transfer_safe() { e.must_write_regs.clear(); }
        if let Some(fixed) = &mut e.fixed_return {
            fixed.bounded = Some((e.unresolved_indirect, e.unknown_memory_read, e.unknown_memory_write));
            e.unresolved_indirect = true;
            e.unknown_memory_read = true;
            e.unknown_memory_write = true;
        }
    }
    Ok(Run { effects: functions.keys().copied().zip(effects).collect(), calls, components, component })
}

#[cfg(test)]
mod tests {
    use super::*;

    fn access(n: u64) -> ParameterAccess {
        ParameterAccess {
            region: Location::new(RegionBase::Register(RegId(0)), Width::B32)
                .shift(i64::try_from(n).expect("small offset")).region(Width::B32, None),
            leaf: LeafAccess {
                function: Address { context: ContextId(0), pc: 0x1000 },
                site: (0, 0),
                source: None,
                width: Width::B32,
                write: false,
            },
        }
    }

    #[test]
    fn imported_parameter_accesses_are_capped_by_distance_then_order() {
        let total = PROPAGATED_PARAMETER_ACCESSES as u64 + 40;
        // Distances descend with the key, so key order alone would keep the farthest.
        let accesses: BTreeMap<_, _> = (0..total)
            .map(|n| (access(n), u8::try_from((total - 1 - n) % 8).expect("bounded distance")))
            .collect();
        let effects = Effects { parameter_accesses: accesses.clone(), ..Effects::default() };
        let imported = effects.for_import();
        assert_eq!(imported.parameter_accesses.len(), PROPAGATED_PARAMETER_ACCESSES);
        assert!(!imported.unknown_memory_read && !imported.unknown_memory_write);
        assert!(imported.parameter_accesses_truncated, "the export cap omits witnesses");
        let worst_kept = imported.parameter_accesses.values().max().copied().expect("nonempty");
        for (access, distance) in &accesses {
            if *distance < worst_kept {
                assert_eq!(imported.parameter_accesses.get(access), Some(distance), "closer witness dropped");
            }
        }
        // Deterministic and idempotent on an already bounded summary.
        let again = Effects { parameter_accesses: accesses, ..Effects::default() }.for_import();
        assert_eq!(again.parameter_accesses, imported.parameter_accesses);
        let small: BTreeMap<_, _> = (0..4).map(|n| (access(n), 3)).collect();
        let kept = Effects { parameter_accesses: small.clone(), ..Effects::default() }.for_import();
        assert_eq!(kept.parameter_accesses, small);
        assert!(!kept.parameter_accesses_truncated);
    }
}

#[cfg(test)]
mod delegation_tests {
    use super::*;
    use arch_gba::{AAPCS, ARM};
    use ir_core::text::parse;

    const CELL: u64 = 0x0300_5d8c;
    const MEMBERS: u64 = 10;

    fn member(i: u64) -> Address {
        Address { context: ARM, pc: 0x1000 + 0x100 * i }
    }

    const CALLER: Address = Address { context: ARM, pc: 0x8000 };

    /// A complete recursive SCC: every member reads its own field of the
    /// forwarded pointer and calls every other member with that pointer. An
    /// outer caller passes a loaded pointer cell. Simple paths of eight hops
    /// number in the hundreds of thousands per root.
    fn branching_scc() -> Result<BTreeMap<Address, Function>, String> {
        let mut fs = BTreeMap::new();
        for i in 0..MEMBERS {
            let mut body = format!("fn @m{i}() -> () {{
                entry:
                    %p: bv32 = read_reg[0, bv32]
                    %f: bv32 = add %p, {}:bv32
                    %v: bv8 = read_mem[bv8, le, align=1] %f
                    %x: bv32 = zext[bv32] %v
                    write_reg[2, bv32] %x
                    jump c0
            ", 4 * i);
            let others: Vec<_> = (0..MEMBERS).filter(|&j| j != i).collect();
            for (n, j) in others.iter().enumerate() {
                body.push_str(&format!("c{n}:
                    write_reg[0, bv32] %p
                    call 0:bv32, {}:bv32, c{}
                ", member(*j).pc, n + 1));
            }
            body.push_str(&format!("c{}: ret\n}}", others.len()));
            fs.insert(member(i), parse(&body)?);
        }
        fs.insert(CALLER, parse(&format!("fn @caller() -> () {{
            entry:
                %c: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
                write_reg[0, bv32] %c
                call 0:bv32, {}:bv32, done
            done: ret
        }}", member(0).pc))?);
        Ok(fs)
    }

    fn region(fs: &BTreeMap<Address, Function>, limits: DelegationLimits) -> Result<RegionEffects, String> {
        let analysis = crate::analyze(fs, &AAPCS)?;
        summarize_region(fs, &analysis, &AAPCS, &BTreeMap::new(), &Transfers::default(), &BTreeMap::new(), limits)
    }

    fn fields(accesses: &BTreeMap<ParameterAccess, u8>) -> BTreeMap<i64, u8> {
        accesses.iter().map(|(a, &d)| (a.region.offset, d)).collect()
    }

    #[test]
    fn branching_recursive_scc_walk_is_memoized_within_the_default_budget() -> Result<(), String> {
        let fs = branching_scc()?;
        let region = region(&fs, DelegationLimits::default())?;
        assert!(region.delegation_truncated.is_empty(), "{:?}", region.delegation_truncated);
        // Every field is one forwarding hop from any member, or local.
        for i in 0..MEMBERS {
            let expected = (0..MEMBERS).map(|j| (4 * j as i64, u8::from(i != j))).collect::<BTreeMap<_, _>>();
            assert_eq!(fields(&region.effects[&member(i)].parameter_accesses), expected, "member {i}");
        }
        let witnesses = &region.delegated[&CALLER];
        assert_eq!(witnesses.len(), MEMBERS as usize);
        for (w, j) in witnesses.iter().zip(0..) {
            assert_eq!((w.region.cell().map(|cell| cell.address), w.region.offset, w.callee, w.leaf.function),
                (Some(CELL), 4 * j, member(0), member(j as u64)));
        }
        Ok(())
    }

    #[test]
    fn exhausted_delegation_budgets_truncate_evidence_but_keep_primary_effects() -> Result<(), String> {
        let fs = branching_scc()?;
        let strip = |region: RegionEffects| -> BTreeMap<Address, Effects> {
            region.effects.into_iter().map(|(a, mut e)| {
                e.parameter_accesses.clear();
                e.parameter_accesses_truncated = false;
                (a, e)
            }).collect()
        };
        let complete = region(&fs, DelegationLimits::default())?;
        let witnesses = complete.delegated[&CALLER].clone();
        let primary = strip(complete);
        let all: BTreeSet<_> = fs.keys().copied().collect();
        for (limits, grounded) in [
            // Each root walk stops early; grounding still fits the region pool.
            (DelegationLimits { root_work: 12, ..DelegationLimits::default() }, true),
            // Grounding cannot fit: no witness can name a cell, and walks share what is left.
            (DelegationLimits { region_work: 12, root_work: 12 }, false),
        ] {
            let truncated = region(&fs, limits)?;
            assert_eq!(truncated.delegation_truncated.keys().copied().collect::<BTreeSet<_>>(), all, "{limits:?}");
            for i in 0..MEMBERS {
                assert_eq!(truncated.delegation_truncated[&member(i)], Truncation::Budget, "{limits:?} member {i}");
            }
            for i in 0..MEMBERS {
                // Local sites never depend on the walk.
                let local = fields(&truncated.effects[&member(i)].parameter_accesses);
                assert_eq!(local.get(&(4 * i as i64)), Some(&0), "{limits:?} member {i}");
            }
            let kept = truncated.delegated.get(&CALLER).cloned().unwrap_or_default();
            assert!(kept.is_subset(&witnesses) && kept.len() < witnesses.len(), "{limits:?}");
            assert!(grounded || kept.is_empty(), "{limits:?}");
            assert_eq!(strip(truncated), primary, "{limits:?}");
        }
        Ok(())
    }

    /// Root R calls A. A reaches C along two equal-length diamond routes, A -> X -> C
    /// (tried first) and A -> B -> C, with identical forwarding. C may call X with
    /// r0 + 16; only the second route can, since X is already on the first route's path.
    /// X reads [r0 + 8]. Exact nonrepeating paths ground both 8 and 24 at R.
    #[test]
    fn diamond_routes_with_different_paths_each_keep_their_witnesses() -> Result<(), String> {
        let [r, a, b, c, x] = [0, 1, 2, 3, 4].map(member);
        let branch = |left: Address, left_offset: i64, right: Address| format!("fn @f(%k: bv1) -> () {{
            entry:
                %p: bv32 = read_reg[0, bv32]
                br_if %k, left, right
            left:
                %q: bv32 = add %p, {left_offset}:bv32
                write_reg[0, bv32] %q
                call 0:bv32, {}:bv32, done
            right:
                write_reg[0, bv32] %p
                call 0:bv32, {}:bv32, done
            done: ret
        }}", left.pc, right.pc);
        let forward = |to: Address| format!("fn @f() -> () {{
            entry:
                %p: bv32 = read_reg[0, bv32]
                write_reg[0, bv32] %p
                call 0:bv32, {}:bv32, done
            done: ret
        }}", to.pc);
        let fs = BTreeMap::from([
            (r, parse(&forward(a))?),
            (a, parse(&branch(x, 0, b))?),
            (b, parse(&forward(c))?),
            (c, parse(&branch(x, 16, r))?),
            (x, parse(&format!("fn @x() -> () {{
                entry:
                    %p: bv32 = read_reg[0, bv32]
                    %f: bv32 = add %p, 8:bv32
                    %v: bv8 = read_mem[bv8, le, align=1] %f
                    write_reg[0, bv32] %p
                    call 0:bv32, {}:bv32, done
                done: ret
            }}", c.pc))?),
        ]);
        let region = region(&fs, DelegationLimits::default())?;
        assert!(region.delegation_truncated.is_empty(), "{:?}", region.delegation_truncated);
        let at_root: BTreeMap<i64, u8> = region.effects[&r].parameter_accesses.iter()
            .filter(|(access, _)| access.leaf.function == x)
            .map(|(access, &distance)| (access.region.offset, distance))
            .collect();
        // R -> A -> X, and R -> A -> B -> C -> X with the shifted pointer.
        assert_eq!(at_root, BTreeMap::from([(8, 2), (24, 4)]));
        Ok(())
    }

    #[test]
    fn truncation_reaches_callers_through_an_empty_export() -> Result<(), String> {
        // leaf reads [r0 + 4]; wrapper only forwards r0; the caller passes a pointer cell.
        let (leaf, wrapper) = (member(0), member(1));
        let inner = BTreeMap::from([
            (leaf, parse("fn @leaf() -> () {
                entry:
                    %p: bv32 = read_reg[0, bv32]
                    %f: bv32 = add %p, 4:bv32
                    %v: bv32 = read_mem[bv32, le, align=4] %f
                    write_reg[2, bv32] %v
                    ret
            }")?),
            (wrapper, parse(&format!("fn @wrapper() -> () {{
                entry:
                    call 0:bv32, {}:bv32, done
                done: ret
            }}", leaf.pc))?),
        ]);
        // The wrapper's walk is cut before it reaches the leaf: it exports nothing, marked.
        let cut = region(&inner, DelegationLimits { root_work: 0, ..DelegationLimits::default() })?;
        assert_eq!(cut.delegation_truncated.get(&wrapper), Some(&Truncation::Budget));
        let export = cut.effects.into_iter().find(|(a, _)| *a == wrapper).ok_or("wrapper effects")?.1.for_import();
        assert!(export.parameter_accesses.is_empty() && export.parameter_accesses_truncated);

        let outer = BTreeMap::from([(CALLER, parse(&format!("fn @caller() -> () {{
            entry:
                %c: bv32 = read_mem[bv32, le, align=4] {CELL}:bv32
                write_reg[0, bv32] %c
                call 0:bv32, {}:bv32, done
            done: ret
        }}", wrapper.pc))?)]);
        let analysis = crate::analyze(&outer, &AAPCS)?;
        let imports = BTreeMap::from([(wrapper, export)]);
        let region = summarize_region(&outer, &analysis, &AAPCS, &imports, &Transfers::default(), &BTreeMap::new(),
            DelegationLimits::default())?;
        assert_eq!(region.delegation_truncated.get(&CALLER), Some(&Truncation::Inherited));
        assert!(region.effects[&CALLER].parameter_accesses_truncated);
        Ok(())
    }
}
