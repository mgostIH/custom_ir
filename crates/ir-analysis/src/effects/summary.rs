//! Effect summaries, evidence, and unknown-memory causes.

use super::address::{MemoryRegion, RegionBase, Stride};
use super::coalesce::coalesce;
use super::out_writes::OutWrite;
use super::summarize::MAX_WORK;
use crate::globals::Globals;
use crate::specialization::Key;
use crate::stride::AddressArithmetic;
use ir_core::ast::{BlockId, RegId, ValueId, Width};
use ir_core::provenance::{Address, Site};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct LeafAccess {
    pub function: Address,
    pub site: (u32, u32),
    pub source: Option<Address>,
    pub width: Width,
    pub write: bool,
    /// Original fixed ABI lane, before any forwarding or grounding.
    pub field: Option<(u16, i64)>,
}

/// One access relative to the entry value of an argument register, with the
/// operation that performs it.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ParameterAccess {
    /// The accessed address: its base is always [`RegionBase::Register`].
    pub(super) region: MemoryRegion,
    pub(super) leaf: LeafAccess,
    /// Calls reaching a potentially guarded operation can certify different
    /// selectors even if they project exactly the same receiver address.
    pub(super) terminal: Option<(Address, BlockId)>,
}

/// Canonical call identities (owner, terminator block). Discovery resolves
/// their issuing PCs, including multi-instruction call bundles.
pub type AccessPath = Box<[(Address, BlockId)]>;

/// A callee's parameter-relative access placed at a direct call site of the
/// caller: the region's base is a global address or a loaded pointer cell.
/// It witnesses a call path to the leaf operation, not a local access.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct GroundedAccess {
    pub region: MemoryRegion,
    /// The constant address the caller passed (or the zero-index address of the
    /// strided sequence it passed an element of), when the region is based at
    /// a global: the object coordinate the callee's displacement is relative to.
    pub anchor: Option<u64>,
    pub block: BlockId,
    pub callee: Address,
    pub leaf: LeafAccess,
    /// Calls after the grounding call, ending at the leaf.
    pub tail: AccessPath,
}

/// One memory operation of a function's own body whose address the region
/// walk placed, every place of it known, at least one of them a constant
/// address or the word read from a constant cell, and not at one constant
/// address alone (the site tables observe those). Evidence for index rows:
/// a caller never imports it. Where the address is one of several places,
/// a constant one below 64 KiB (the null pointer plus a displacement)
/// counts in `places` but is not among `regions`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlacedAccess {
    pub site: Site,
    pub write: bool,
    pub width: Width,
    /// How many places the address may be at: `regions` are those of them
    /// based at a constant address or a constant cell.
    pub places: u8,
    pub regions: Vec<MemoryRegion>,
}

/// Places of a function's own memory operations that no constant address
/// or constant cell roots, by what they are relative to; reads first in
/// each pair. A site at several places counts once per place.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(default, deny_unknown_fields)]
pub struct RelativePlaces {
    /// The entry value of an argument register or SSA parameter.
    #[serde(skip_serializing_if = "unused")]
    pub entry: [u32; 2],
    /// Unlisted entry-SP-relative places without an individual privacy proof.
    #[serde(skip_serializing_if = "unused")]
    pub frame: [u32; 2],
    /// A pointer read through a chain of cells not rooted at one constant
    /// cell, or a place a row has no coordinate for.
    #[serde(skip_serializing_if = "unused")]
    pub other: [u32; 2],
}

fn unused(pair: &[u32; 2]) -> bool { *pair == [0, 0] }

impl RelativePlaces {
    pub fn is_empty(&self) -> bool { *self == Self::default() }

    pub(super) fn count(&mut self, base: RegionBase, write: bool) {
        let slot = match base {
            RegionBase::Register(_) | RegionBase::Parameter(_) => &mut self.entry,
            RegionBase::Stack => &mut self.frame,
            RegionBase::LoadedFrom(_) | RegionBase::Fresh(_) => &mut self.other,
            RegionBase::Global(_) | RegionBase::Loaded(_) => return,
        };
        Self::add(slot, write);
    }

    /// One more place in `slot`, in the direction `write`.
    pub fn add(slot: &mut [u32; 2], write: bool) {
        slot[usize::from(write)] = slot[usize::from(write)].saturating_add(1);
    }
}

/// What discovery established about a region's local transfers.
#[derive(Default)]
pub struct Transfers {
    /// Functions with unresolved local transfers: no delegated walk starts there.
    pub incomplete: BTreeSet<Address>,
    /// Members of `incomplete` whose remaining transfers are present as opaque
    /// terminators, not missing paths. Register analysis observes them at those sites.
    pub register_cfg_complete: BTreeSet<Address>,
    /// Residual indirect terminators proved to have no feasible target
    /// ([`crate::discover::Discovery::dead_transfers`]); they are not unresolved.
    pub dead: BTreeSet<(Address, BlockId)>,
    /// Resident bodies replaced by image-bound exact receipts.
    pub proved_receipts: BTreeSet<Address>,
    /// Allocator premises on resident declared bodies, never inferred from names.
    pub allocators: BTreeMap<Address, crate::project::contracts::Allocation>,
    /// Proved targets of trampoline calls, by calling function and block
    /// ([`crate::codeptr::catalog_trampoline_targets`]): model the pure
    /// trampoline's register effects before entering any of these targets.
    /// If a target is missing, its effects remain unknown.
    pub trampolines: BTreeMap<(Address, BlockId), Vec<Address>>,
    /// Opt in to forwarding callee writes through ABI-private caller bytes.
    pub private_stack_values: bool,
}

pub struct RegionEffects {
    pub effects: BTreeMap<Address, Effects>,
    /// Local observations withheld from the interprocedural walk. Never
    /// export these: an opaque transfer prohibits delegating this summary.
    pub(super) withheld_sites: BTreeMap<Address, BTreeMap<ParameterAccess, AccessPath>>,
    pub globals: Globals,
    pub delegated: BTreeMap<Address, BTreeSet<GroundedAccess>>,
    /// Functions whose delegated evidence is a deterministic subset, and why.
    /// Their `delegated` witnesses and exported parameter accesses are affected.
    pub delegation_truncated: BTreeMap<Address, Truncation>,
    /// By caller and direct call block: the registers the callee may read
    /// whose value there has a known origin, sorted by register.
    pub arguments: BTreeMap<(Address, BlockId), Vec<(RegId, Place)>>,
    /// Direct calls using a range variant, only where the indexed caller's
    /// unconditioned body proves its precondition.
    pub range_uses: Vec<RangeUse>,
}

impl RegionEffects {
    /// This body's sites only, including observations in opaque bodies but
    /// excluding projected witnesses from any other function or call depth.
    pub fn local_parameter_accesses(&self, owner: Address) -> impl Iterator<Item = (&MemoryRegion, &LeafAccess)> {
        self.withheld_sites.get(&owner).unwrap_or_else(|| &self.effects[&owner].parameter_accesses)
            .iter().filter_map(|(access, path)| path.is_empty().then_some((&access.region, &access.leaf)))
    }
}

pub const MAX_RANGE_USES: usize = 128;

pub struct RangeUse {
    pub caller: Address,
    pub callee: Address,
    pub block: BlockId,
    pub key: Key,
    pub bounded_read: bool,
    pub bounded_write: bool,
}

/// Where a register's value at a call came from, as an address form: an exact
/// displacement from its base, or with `stride` one element of a strided
/// sequence. A fact about that call site, not about the callee.
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Place {
    pub base: RegionBase,
    pub offset: i64,
    pub arithmetic: AddressArithmetic,
    pub width: Width,
    pub stride: Option<Stride>,
}

impl Place {
    /// Project the byte at a logical field offset using exactly the same
    /// truncation, shift and extension rules as delegated memory evidence.
    pub fn project_field(self, arithmetic: AddressArithmetic, logical: i64) -> Option<i64> {
        self.project_field_form(arithmetic, logical).map(|(offset, _)| offset)
    }

    /// Keep the composed arithmetic for consumers evaluating a concrete input.
    pub fn project_field_form(self, arithmetic: AddressArithmetic, logical: i64) -> Option<(i64, AddressArithmetic)> {
        if self.stride.is_some() { return None; }
        let offset = match arithmetic {
            AddressArithmetic::Native => logical,
            AddressArithmetic::SignExtended { outer_offset, .. } => logical.checked_sub(outer_offset)?,
        };
        let base = super::origin::Location { offset: self.offset, arithmetic: self.arithmetic,
            ..super::origin::Location::new(self.base, self.width) };
        let field = MemoryRegion { base: self.base, offset, arithmetic, address_width: self.width,
            width: Width::B8, stride: None }.based(base)?;
        Some((field.arithmetic.object_offset(field.offset)?, field.arithmetic))
    }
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
    pub(super) bit: bool,
    /// Unresolved indirect, unknown reads, unknown writes before publishing the open head.
    pub(super) bounded: Option<(bool, bool, bool)>,
}

macro_rules! unknown_causes {
    ($($variant:ident => $name:literal),+ $(,)?) => {
        /// Local reasons an effect has no precise memory region.
        #[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
        #[repr(u8)]
        pub enum UnknownCause { $(#[serde(rename = $name)] $variant),+ }

        impl UnknownCause {
            const ALL: [Self; 0 $(+ { let _ = Self::$variant; 1 })+] = [$(Self::$variant),+];

            pub fn as_str(self) -> &'static str { match self { $(Self::$variant => $name),+ } }
        }
    };
}

unknown_causes! {
    NonAffineAddress => "non_affine_address",
    LoadDepthLimit => "load_depth_limit",
    OriginSetLimit => "origin_set_limit",
    UnmodeledInstruction => "unmodeled_instruction",
    UnknownCall => "unknown_call",
    UnresolvedTransfer => "unresolved_transfer",
    DeclaredMemory => "declared_memory",
    CalleeRebase => "callee_rebase",
    RegionLimit => "region_limit",
    ExportTruncation => "export_truncation",
    StatefulReceipt => "stateful_receipt",
    LinkMode => "link_mode",
    ModeFixedReturn => "mode_fixed_return",
}

/// A fixed-size set, serialized in enum order without duplicating names.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct CauseSet(u16);

impl CauseSet {
    pub fn is_empty(&self) -> bool { self.0 == 0 }

    pub fn contains(self, cause: UnknownCause) -> bool { self.0 & (1 << cause as u8) != 0 }

    pub fn insert(&mut self, cause: UnknownCause) { self.0 |= 1 << cause as u8; }

    pub fn remove(&mut self, cause: UnknownCause) { self.0 &= !(1 << cause as u8); }

    pub fn iter(self) -> impl Iterator<Item = UnknownCause> {
        UnknownCause::ALL.into_iter().filter(move |&cause| self.contains(cause))
    }

    pub fn union(&mut self, other: Self) { self.0 |= other.0; }
}

const _: () = assert!(UnknownCause::ALL.len() <= u16::BITS as usize);

impl serde::Serialize for CauseSet {
    fn serialize<S: serde::Serializer>(&self, serializer: S) -> Result<S::Ok, S::Error> {
        serializer.collect_seq(self.iter())
    }
}

impl<'de> serde::Deserialize<'de> for CauseSet {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct Visitor;
        impl<'de> serde::de::Visitor<'de> for Visitor {
            type Value = CauseSet;

            fn expecting(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
                out.write_str("distinct memory effect causes in enum order")
            }

            fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut causes: A) -> Result<CauseSet, A::Error> {
                let mut set = CauseSet::default();
                let mut previous = None;
                while let Some(cause) = causes.next_element()? {
                    if previous.is_some_and(|prev| prev >= cause) {
                        return Err(serde::de::Error::custom("unsorted or duplicate memory effect causes"));
                    }
                    set.insert(cause);
                    previous = Some(cause);
                }
                Ok(set)
            }
        }
        deserializer.deserialize_seq(Visitor)
    }
}

/// Causes that originate at this function, never copies from its callees.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, serde::Serialize, serde::Deserialize)]
#[serde(deny_unknown_fields)]
pub struct UnknownCauses {
    #[serde(default, skip_serializing_if = "CauseSet::is_empty")]
    pub read: CauseSet,
    #[serde(default, skip_serializing_if = "CauseSet::is_empty")]
    pub write: CauseSet,
}

impl UnknownCauses {
    pub fn is_empty(&self) -> bool { self.read.is_empty() && self.write.is_empty() }

    pub(super) fn both(&mut self, cause: UnknownCause) {
        self.read.insert(cause);
        self.write.insert(cause);
    }
}

impl std::fmt::Display for UnknownCauses {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for (n, (direction, causes)) in [("read", self.read), ("write", self.write)].into_iter().enumerate() {
            if n != 0 { write!(out, "; ")?; }
            write!(out, "{direction} [")?;
            for (i, cause) in causes.iter().enumerate() {
                write!(out, "{}{}", if i == 0 { "" } else { ", " }, cause.as_str())?;
            }
            write!(out, "]")?;
        }
        Ok(())
    }
}

/// Sites a [`CauseSites`] list keeps per direction.
pub const MAX_CAUSE_SITES: usize = 4;

/// Where in this function's own body a local cause arose, per direction: an
/// access whose address has no place, or a call (its terminator) whose callee
/// is unknown or whose effects did not rebase or fit. The first
/// [`MAX_CAUSE_SITES`] by block, then position in it, whatever order the
/// analysis met them in; never copied from callees.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct CauseSites {
    pub read: Vec<(Site, UnknownCause)>,
    pub write: Vec<(Site, UnknownCause)>,
    /// More sites than the lists keep.
    pub read_truncated: bool,
    pub write_truncated: bool,
}

impl CauseSites {
    /// Block, then position, a terminator last.
    pub fn order(site: Site) -> (u32, usize) {
        match site {
            Site::Inst(block, op) => (block.0, op),
            Site::Term(block) => (block.0, usize::MAX),
        }
    }

    pub(super) fn note(&mut self, write: bool, site: Site, causes: CauseSet) {
        let (list, truncated) = if write { (&mut self.write, &mut self.write_truncated) } else { (&mut self.read, &mut self.read_truncated) };
        for cause in causes.iter() {
            if let Err(at) = list.binary_search_by_key(&(Self::order(site), cause), |&(at, held)| (Self::order(at), held)) {
                list.insert(at, (site, cause));
                if list.len() > MAX_CAUSE_SITES {
                    list.pop();
                    *truncated = true;
                }
            }
        }
    }

    pub(super) fn both(&mut self, site: Site, cause: UnknownCause) {
        let mut causes = CauseSet::default();
        causes.insert(cause);
        self.note(false, site, causes);
        self.note(true, site, causes);
    }
}

#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Effects {
    /// Explicit non-bookkeeping reads that may observe the entry value, including through known calls.
    pub register_inputs: BTreeSet<RegId>,
    /// Entry-value reads witnessed locally or imported through closed calls.
    pub direct_inputs: BTreeSet<RegId>,
    /// The register graph exhausted its work budget here or in a reachable callee.
    pub direct_inputs_incomplete: bool,
    /// An unmodeled transfer or exhausted analysis prevents closing the call paths.
    pub register_inputs_open: bool,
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
    /// May expose host-visible state or reach an opaque transfer. When a
    /// fixed link mode is required, this is the observation in that mode.
    pub host_observer: bool,
    /// A concrete host observation, independent of the incoming link mode.
    /// Opaque transfers alone are not evidence of such an observation. Under
    /// ABI-private Normal memory, neither is an unmodeled instruction alone.
    pub arch_host_observer: bool,
    pub barrier: bool,
    pub read_input: bool,
    /// A trap notification that execution continues past, here or in a
    /// callee: one that is not the last instruction of a block ending in a
    /// trap exit. Its handler is not analyzed and may come back with other
    /// registers.
    pub trap_resumes: bool,
    /// A reachable call has neither a modeled body nor an admitted summary.
    /// Its other effects are unknown, even when not reported above.
    pub unknown_call: bool,
    /// There may be memory reads in addition to the reported regions.
    pub unknown_memory_read: bool,
    /// There may be memory writes in addition to the reported regions.
    pub unknown_memory_write: bool,
    pub unknown_causes: UnknownCauses,
    /// Where this body's own `unknown_causes` arose. Never imported.
    pub cause_sites: CauseSites,
    /// Opaque register observation in the streamed analysis, including through callees.
    pub register_observer: bool,
    /// Tracked registers whose entry value cannot reach any opaque observation
    /// without an intervening write. Unlisted registers are not proved overwritten.
    /// Kept for in-memory imports; not represented in index wire summaries.
    pub opaque_overwritten_regs: BTreeSet<RegId>,
    /// Target-conditioned overwrite proofs for a pure dispatch prefix.
    /// Local SCC imports only: linked summaries do not carry these addresses.
    pub dispatch_writes: Option<std::sync::Arc<super::registers::DispatchWrites>>,
    /// Proof inputs include recognized frame saves, unlike the public may-input set.
    pub raw_register_inputs: BTreeSet<RegId>,
    /// There is a finite modeled normal-return path (or the proof was budgeted out).
    pub can_return: bool,
    /// An admitted declaration rules out all normal continuations.
    /// Unlike `!can_return`, this is not just absence of a modeled return.
    pub declared_noreturn: bool,
    /// Cold effects were omitted under a declared non-returning contract.
    pub normal_return_only: bool,
    /// Additional exact SSA constants from local register/SSA propagation.
    /// Not populated from transitive effects or inferred pointee types.
    pub exact_values: BTreeMap<ValueId, u64>,
    // Site-bearing proofs, separate from the may-region lattice and its widening.
    // Keep the shortest simple path per location and selector-bearing call.
    pub parameter_accesses: BTreeMap<ParameterAccess, AccessPath>,
    /// `parameter_accesses` omits witnesses: a delegated walk stopped at its
    /// dedicated budget here or in an observed callee, or the export cap applied.
    pub parameter_accesses_truncated: bool,
    /// What each ABI result register holds at every modeled return: the
    /// address of one of these one-byte accesses, relative to this function's
    /// entry state, each one address or any element of an unbounded sequence.
    /// A null pointer is the address zero. Sorted; never empty. Only for a
    /// function whose returning paths are closed and fixed to no link mode,
    /// and never an address in its own frame. A caller's origins for the
    /// register after the call, not an effect.
    pub return_origins: BTreeMap<RegId, Vec<MemoryRegion>>,
    /// Proved final payloads of exact entry-register or fresh-result fields.
    /// When [`Self::out_write_mode`] is set, only that link mode is covered.
    pub out_writes: Vec<OutWrite>,
    /// Allocator operations only on the entry that declares the contract.
    pub allocator: Option<crate::project::contracts::Allocation>,
    /// A called allocator may retire memory; nested releases conservatively
    /// invalidate live-object facts if their pointer is not transported.
    pub may_retire: bool,
    /// Returned allocation extent under the declared heap-lifetime premise.
    pub fresh_results: BTreeMap<RegId, u64>,
    /// Structural vptr loads only; never substituted in the value analysis.
    pub dispatch_loads: BTreeMap<ValueId, (u64, bool)>,
    /// Object fields supplied by linked callees, by exact call/argument.
    pub linked_initializers: Vec<super::LinkedInitializer>,
    /// Memory effects (and any out-writes) rely on a callee summary restricted
    /// to a proved interval whose branch decision was followed through a
    /// private frame spill, or on an out-write reloaded from a private frame
    /// slot: they hold under the opt-in private-stack value contract. Register
    /// facts never do ([`Self::memory_over`]).
    pub guarded: bool,
    /// Local out-write reloads; their dependent call-argument places are not
    /// published as unguarded known-caller evidence.
    pub uses_out_write_values: bool,
    /// An effect uses a range variant at a call site that proved its precondition.
    /// It does not impose that precondition on all callers of the selected callee.
    pub range_specialized: bool,
    /// A callee here or below is analyzed as a body its project declares in
    /// place of the lifted one: every fact of this summary that crosses such
    /// a call holds only if the declared body describes that callee.
    pub declared: bool,
    /// This body or a callee was analyzed using an exact, image-bound proof receipt.
    pub proved_receipt: bool,
    /// A callee here or below is a function of another image, taken from
    /// the summary its index exports ([`linked`](super::linked)): every fact of this
    /// summary that crosses such a call holds only if that index describes
    /// the library the process loads.
    pub linked: bool,
    /// This body's own memory operations placed at constant addresses or
    /// constant cells beyond what the site tables observe
    /// ([`PlacedAccess`]), in site order. Never imported by a caller.
    pub placed_accesses: Vec<PlacedAccess>,
    /// This body's own places relative to other roots. Never imported.
    pub relative_places: RelativePlaces,
    /// This body's own memory operations whose address rests on a value
    /// reloaded from a frame slot a callee's out-write filled (or derived
    /// from one): the local accesses [`Self::guarded`] covers. Never imported.
    pub guarded_sites: BTreeSet<Site>,
}

// A recursive call with a nonzero argument displacement can generate an entire address
// space. Keep the local observations and only this many additional regions per direction.
pub(super) const PROPAGATED_REGIONS: usize = 128;
// Site-bearing parameter-access proofs exported per imported callee summary.
// They are positive evidence (witnessed fields), not may-effects: truncation loses
// witnesses but never soundness, so no `unknown_*` flag is raised. Deep SCCs can
// otherwise multiply them along every forwarding path. The kept subset is
// deterministic: shortest forwarding distance first, then `ParameterAccess` order.
pub(super) const PROPAGATED_PARAMETER_ACCESSES: usize = 256;

impl Effects {
    /// Causes that arose at the call ending `block`: this body's own, and
    /// sited at that call.
    pub(super) fn note_at_call(&mut self, block: BlockId, arose: UnknownCauses) {
        self.unknown_causes.read.union(arose.read);
        self.unknown_causes.write.union(arose.write);
        self.cause_sites.note(false, Site::Term(block), arose.read);
        self.cause_sites.note(true, Site::Term(block), arose.write);
    }

    pub fn register_transfer_safe(&self) -> bool {
        !self.unknown_call && !self.unresolved_indirect && self.fixed_return.is_none()
            && !self.trap && !self.register_observer
    }

    /// Can an opaque observation see this register before any overwrite?
    /// Summaries without an overwrite proof conservatively include untracked lanes.
    pub fn opaque_may_read_register(&self, reg: RegId) -> bool {
        !self.register_transfer_safe() && !self.opaque_overwritten_regs.contains(&reg)
    }

    /// Includes concrete bookkeeping reads as well as opaque observations.
    pub fn may_read_register(&self, reg: RegId) -> bool {
        self.register_inputs.contains(&reg) || self.raw_register_inputs.contains(&reg)
            || self.opaque_may_read_register(reg)
    }

    /// Proved unchanged on returning paths. An opaque effect need not clobber
    /// the continuation if an independent restore proves the final value.
    pub fn preserves(&self, reg: RegId) -> bool {
        self.returning_writes.as_ref().map_or_else(
            || self.returning_preserved.contains(&reg), |writes| !writes.contains(&reg),
        )
    }

    pub(super) fn coverage_for(&self, token: Option<bool>) -> (bool, bool, bool) {
        let current = (self.unresolved_indirect, self.unknown_memory_read, self.unknown_memory_write);
        match self.fixed_return {
            Some(fixed) if token == Some(fixed.bit) => fixed.bounded.unwrap_or(current),
            Some(_) => (true, true, true),
            None => current,
        }
    }

    pub(super) fn mode_matches(&self, token: Option<bool>) -> bool {
        self.fixed_return.is_none_or(|fixed| token == Some(fixed.bit))
    }

    /// Opaque transfers and resumable or host-visible effects can expose machine state.
    pub fn host_observer_for(&self, token: Option<bool>) -> bool {
        self.host_observer || self.arch_host_observer_for(token) || self.unknown_call
            || self.coverage_for(token).0
    }

    /// Concrete observations also count for callers outside a fixed link mode.
    pub fn arch_host_observer_for(&self, _token: Option<bool>) -> bool {
        self.arch_host_observer || self.device_read || self.device_write || self.barrier || self.trap_resumes
    }

    pub(super) fn inputs_closed_for(&self, token: Option<bool>) -> bool {
        !self.register_inputs_open && !self.unknown_call && !self.coverage_for(token).0
    }

    pub fn out_write_mode(&self) -> Option<bool> {
        self.fixed_return.map(|fixed| fixed.bit)
    }

    /// Whether a cross-image export can carry a returned allocation's fields.
    pub fn has_returned_out_writes(&self) -> bool {
        self.out_writes.iter().any(|field| field.return_min_bytes.is_some())
    }

    pub(super) fn out_write_safe(&self, token: Option<bool>) -> bool {
        (self.returning_writes.is_some() || self.fixed_return.is_some()) && self.mode_matches(token)
            && {
                let (indirect, _, write) = self.coverage_for(token);
                !write && !indirect
            } && !self.unknown_call
            && !self.trap_resumes && !self.device_read && !self.device_write && !self.barrier
    }

    /// For a function with a return that is an exit in one link mode only:
    /// that incoming link bit, and (unresolved indirect, unknown reads,
    /// unknown writes) as a call establishing it imports them, after the
    /// export cap ([`Self::for_import`]). The published flags hold for any
    /// other caller.
    pub fn link_mode_coverage(&self) -> Option<(bool, (bool, bool, bool))> {
        let fixed = self.fixed_return?;
        let (indirect, read, write) = self.coverage_for(Some(fixed.bit));
        Some((fixed.bit, (indirect, read || exported_cut(&self.memory_reads), write || exported_cut(&self.memory_writes))))
    }

    /// Keep transferable effects (including bounded parameter-relative proofs),
    /// not SSA values or the transitive closure of call edges.
    pub fn for_import(self) -> Self {
        let Self {
            register_inputs, register_outputs, preserved_registers, nested_clobbers, nested_saved_clobber,
            direct_inputs, direct_inputs_incomplete, register_inputs_open, host_observer, arch_host_observer,
            returning_writes, returning_preserved,
            mut fixed_return,
            memory_reads, memory_writes, unresolved_indirect,
            must_write_regs, raw_register_inputs, opaque_overwritten_regs, dispatch_writes, can_return,
            normal_return_only, declared_noreturn,
            allocator, may_retire, fresh_results,
            device_read, device_write, trap, trap_resumes, barrier, read_input, unknown_call,
            unknown_memory_read, unknown_memory_write, register_observer, stateful_callees,
            mut unknown_causes,
            parameter_accesses, parameter_accesses_truncated, guarded, range_specialized, declared, proved_receipt, linked, return_origins,
            mut out_writes, ..
        } = self;
        // Past the export cap, nearby regions merge into hulls of their bytes
        // first; only what still does not fit is cut.
        let (memory_reads, cut_reads) = exported(memory_reads);
        let (memory_writes, cut_writes) = exported(memory_writes);
        if cut_reads { unknown_causes.read.insert(UnknownCause::ExportTruncation); }
        if cut_writes {
            unknown_causes.write.insert(UnknownCause::ExportTruncation);
            out_writes.clear();
        }
        if let Some((_, read, write)) = fixed_return.as_mut().and_then(|fixed| fixed.bounded.as_mut()) {
            *read |= cut_reads;
            *write |= cut_writes;
        }
        Self {
            register_inputs, register_outputs, preserved_registers, nested_clobbers, nested_saved_clobber,
            direct_inputs, direct_inputs_incomplete, register_inputs_open, host_observer, arch_host_observer,
            returning_writes, returning_preserved,
            fixed_return,
            memory_reads, memory_writes, unresolved_indirect,
            must_write_regs, raw_register_inputs, opaque_overwritten_regs, dispatch_writes, can_return,
            normal_return_only, declared_noreturn,
            allocator, may_retire, fresh_results,
            device_read, device_write, trap, trap_resumes, barrier, read_input, unknown_call,
            unknown_memory_read: unknown_memory_read || cut_reads,
            unknown_memory_write: unknown_memory_write || cut_writes,
            register_observer, stateful_callees,
            unknown_causes,
            guarded, range_specialized, declared, proved_receipt, linked, return_origins,
            out_writes,
            parameter_accesses_truncated: parameter_accesses_truncated
                || parameter_accesses.len() > PROPAGATED_PARAMETER_ACCESSES,
            parameter_accesses: bounded_parameter_accesses(parameter_accesses),
            ..Self::default()
        }
    }

    /// This summary's memory effects with every other fact of `generic`, the
    /// summary of the whole body this one covers a part of. A restriction
    /// made under a contract the generic summary does not rest on may narrow
    /// only what [`Self::guarded`] marks; registers, control transfers and
    /// return closure stay those proved for every activation.
    pub fn memory_over(self, generic: &Self) -> Self {
        let fixed_return = generic.fixed_return.map(|fixed| FixedReturnCoverage {
            bounded: fixed.bounded.map(|(indirect, ..)| {
                let (_, read, write) = self.coverage_for(Some(fixed.bit));
                (indirect, read, write)
            }),
            ..fixed
        });
        Self {
            memory_reads: self.memory_reads,
            memory_writes: self.memory_writes,
            unknown_memory_read: self.unknown_memory_read,
            unknown_memory_write: self.unknown_memory_write,
            unknown_causes: self.unknown_causes,
            device_read: self.device_read,
            device_write: self.device_write,
            parameter_accesses: self.parameter_accesses,
            parameter_accesses_truncated: self.parameter_accesses_truncated,
            guarded: true,
            range_specialized: self.range_specialized || generic.range_specialized,
            proved_receipt: self.proved_receipt || generic.proved_receipt,
            fixed_return,
            ..generic.clone()
        }
    }

    /// Name this function's own witness sites by `blocks[n]` instead of block
    /// `n`: a summary of a sliced body, in the numbering of the whole one.
    pub fn relabel_leaf_blocks(&mut self, function: Address, blocks: &[BlockId]) {
        self.relabel_leaf_sites(function, blocks, None, None, |_| true);
    }

    pub(crate) fn relabel_leaf_sites(
        &mut self,
        function: Address,
        blocks: &[BlockId],
        insts: Option<&[Vec<usize>]>,
        generic: Option<&Self>,
        is_direct_call: impl Fn(BlockId) -> bool,
    ) {
        let mut remapped = BTreeMap::new();
        let mut dropped = false;
        'entry: for (mut access, mut distance) in std::mem::take(&mut self.parameter_accesses) {
            for (caller, block) in &mut distance {
                if *caller == function {
                    let Some(&mapped) = blocks.get(block.0 as usize) else { dropped = true; continue 'entry; };
                    if !is_direct_call(mapped) {
                        dropped = true;
                        continue 'entry;
                    }
                    *block = mapped;
                }
            }
            if let Some((caller, block)) = &mut access.terminal && *caller == function {
                let Some(&mapped) = blocks.get(block.0 as usize) else { dropped = true; continue 'entry; };
                if !is_direct_call(mapped) {
                    dropped = true;
                    continue 'entry;
                }
                *block = mapped;
            }
            let (block, inst) = access.leaf.site;
            if access.leaf.function == function && let Some(mapped) = blocks.get(block as usize) {
                access.leaf.site.0 = mapped.0;
                if let Some(insts) = insts {
                    access.leaf.site.1 = insts[block as usize][inst as usize] as u32;
                }
            }
            // A specialized variant can collapse a loop/dynamic address into a
            // fixed field offset that the unspecialized row never recorded in
            // `param_fields`. Only keep `leaf.field` when the generic summary
            // certifies the exact same local field access.
            if access.leaf.function == function && access.leaf.field.is_some()
                && !generic.is_some_and(|g| g.parameter_accesses.iter().any(|(a, path)| {
                    path.is_empty() && a.leaf == access.leaf
                }))
            {
                access.leaf.field = None;
            }
            remapped.entry(access)
                .and_modify(|prev: &mut AccessPath| if distance.len() < prev.len() { *prev = distance.clone(); })
                .or_insert(distance);
        }
        if dropped {
            self.parameter_accesses_truncated = true;
        }
        self.parameter_accesses = remapped;
    }

    /// Parameter-access witnesses [`Self::for_import`] omits under the
    /// per-summary export cap; callers then see a truncated export.
    pub fn export_omits(&self) -> usize {
        self.parameter_accesses.len().saturating_sub(PROPAGATED_PARAMETER_ACCESSES)
    }
}

#[cfg(test)]
#[test]
fn guarded_memory_overlay_preserves_receipt_provenance_from_either_summary() {
    let receipt = || Effects { proved_receipt: true, ..Effects::default() };
    assert!(receipt().memory_over(&Effects::default()).for_import().proved_receipt);
    assert!(Effects::default().memory_over(&receipt()).for_import().proved_receipt);
}

#[cfg(test)]
#[test]
fn relabel_leaf_sites_keeps_only_generic_certified_local_fields() {
    let f = Address { context: ir_core::ast::ContextId(0), pc: 0x1000 };
    let callee = Address { context: ir_core::ast::ContextId(0), pc: 0x2000 };
    let region = MemoryRegion {
        base: RegionBase::Register(RegId(4)),
        offset: 4,
        width: Width::B16,
        address_width: Width::B64,
        arithmetic: AddressArithmetic::Native,
        stride: None,
    };
    let mk = |function, site, field| ParameterAccess {
        region,
        terminal: None,
        leaf: LeafAccess { function, site, source: None, width: Width::B16, write: true, field },
    };
    let certified = mk(f, (2, 1), Some((4, 4)));
    let variant_only = mk(f, (2, 2), Some((4, 4)));
    let from_callee = mk(callee, (1, 0), Some((4, 8)));
    let mut from_callee_guarded = from_callee;
    from_callee_guarded.terminal = Some((f, BlockId(0)));
    let mut from_callee_relabeled = from_callee;
    from_callee_relabeled.terminal = Some((f, BlockId(2)));
    let folded_indirect = mk(callee, (1, 1), Some((4, 8)));

    let mut generic = Effects::default();
    generic.parameter_accesses.insert(certified, Box::default());
    generic.parameter_accesses.insert(mk(f, (2, 2), None), Box::default());

    let mut variant = Effects::default();
    variant.parameter_accesses.insert(mk(f, (0, 1), Some((4, 4))), Box::default());
    variant.parameter_accesses.insert(mk(f, (0, 2), Some((4, 4))), Box::default());
    variant.parameter_accesses.insert(from_callee_guarded, Box::from([(f, BlockId(0))]));
    variant.parameter_accesses.insert(folded_indirect, Box::from([(f, BlockId(1))]));

    variant.relabel_leaf_sites(f, &[BlockId(2), BlockId(5)], None, Some(&generic), |b| b == BlockId(2));
    let keys: Vec<_> = variant.parameter_accesses.keys().copied().collect();
    assert!(keys.contains(&certified));
    assert!(keys.contains(&mk(f, (2, 2), None)));
    assert!(!keys.contains(&variant_only));
    assert_eq!(variant.parameter_accesses.get(&from_callee_relabeled).map(AsRef::as_ref), Some(&[(f, BlockId(2))][..]));
    assert!(!keys.contains(&folded_indirect));
    assert!(variant.parameter_accesses_truncated);
}

/// Whether [`exported`] cuts `regions`.
fn exported_cut(regions: &BTreeSet<MemoryRegion>) -> bool {
    regions.len() > PROPAGATED_REGIONS && coalesce(regions, PROPAGATED_REGIONS).is_none()
}

/// At most [`PROPAGATED_REGIONS`] regions for callers to import: the set
/// itself, its [`coalesce`]d hulls, or else its first regions, cut.
fn exported(regions: BTreeSet<MemoryRegion>) -> (BTreeSet<MemoryRegion>, bool) {
    if regions.len() <= PROPAGATED_REGIONS {
        return (regions, false);
    }
    match coalesce(&regions, PROPAGATED_REGIONS) {
        Some(merged) => (merged, false),
        None => (regions.into_iter().take(PROPAGATED_REGIONS).collect(), true),
    }
}

fn bounded_parameter_accesses(accesses: BTreeMap<ParameterAccess, AccessPath>) -> BTreeMap<ParameterAccess, AccessPath> {
    if accesses.len() <= PROPAGATED_PARAMETER_ACCESSES {
        return accesses;
    }
    let mut ranked: Vec<_> = accesses.into_iter().collect();
    ranked.sort_unstable_by_key(|(access, path)| (path.len(), *access));
    ranked.truncate(PROPAGATED_PARAMETER_ACCESSES);
    ranked.into_iter().collect()
}
