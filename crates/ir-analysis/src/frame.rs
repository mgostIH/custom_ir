//! Recover stack accesses as side-table metadata over verified IR.
use std::collections::{BTreeMap, BTreeSet, HashMap, VecDeque};

use arch_common::{Abi, PointerDisplacement, ReturnAddress};
use crate::memory::{Interval, Span, checked_coordinate, may_derive, signed};
use ir_core::{
    ast::*,
    memory::{MemoryContract, RegisterEffect},
    provenance::Site,
    verified::VerifiedFunction,
    verify::verify,
};

mod loans;
pub use loans::{LinkLoans, LoanReturns};
mod returns;
mod token;
mod webs;
#[cfg(test)]
mod oracle_tests;
pub use returns::MachineReturn;
pub use webs::ScopedSlot;

/// Typed internal reason for refusing or deferring a machine-return proof.
/// String spellings are preserved verbatim at persistence and display boundaries.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum ReturnRejection {
    WrongContext,
    UnsupportedWidth,
    StackPointerLost,
    WrongExitSp,
    NoWeb,
    EscapingReturnSlot,
    Overlap,
    ArgumentConflict,
    FloorAboveSlot,
    NoEntryLinkProvenance,
    InvalidInterworkTarget,
    IncompleteFixedMode,
    RegisterFlowLimit,
    PointerStore,
    PointerStoreBeforeLoad,
    BranchCondition,
    BranchConditionBeforeLoad,
    CallArgument,
    CallArgumentAboveSpill,
    CallFrame,
    CallTarget,
    JumpTarget,
    ReturnValue,
    ResultEscape,
    TrapOrBarrier,
    OpaqueEffect,
    StackUnknown,
    UnknownStore,
    NonEntryCanary,
    UnknownBorrower,
    BorrowerOverlap,
    BorrowerBounds,
    BorrowerLive,
    BorrowerDepth,
}

impl ReturnRejection {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::WrongContext => "wrong_context",
            Self::UnsupportedWidth => "unsupported_width",
            Self::StackPointerLost => "sp_lost",
            Self::WrongExitSp => "wrong_exit_sp",
            Self::NoWeb => "no_web",
            Self::EscapingReturnSlot => "escaping_return_slot",
            Self::Overlap => "overlap",
            Self::ArgumentConflict => "argument_conflict",
            Self::FloorAboveSlot => "floor_above_slot",
            Self::NoEntryLinkProvenance => "no_entry_link_provenance",
            Self::InvalidInterworkTarget => "invalid_interwork_target",
            Self::IncompleteFixedMode => "incomplete_fixed_mode",
            Self::RegisterFlowLimit => "register_flow_limit",
            Self::PointerStore => "pointer_store",
            Self::PointerStoreBeforeLoad => "pointer_store_before_load",
            Self::BranchCondition => "branch_condition",
            Self::BranchConditionBeforeLoad => "branch_condition_before_load",
            Self::CallArgument => "call_argument",
            Self::CallArgumentAboveSpill => "call_argument_above_spill",
            Self::CallFrame => "call_frame",
            Self::CallTarget => "call_target",
            Self::JumpTarget => "jump_target",
            Self::ReturnValue => "return_value",
            Self::ResultEscape => "result_escape",
            Self::TrapOrBarrier => "trap_or_barrier",
            Self::OpaqueEffect => "opaque_effect",
            Self::StackUnknown => "stack_unknown",
            Self::UnknownStore => "unknown_store",
            Self::NonEntryCanary => "non_entry_canary",
            Self::UnknownBorrower => "unknown_borrower",
            Self::BorrowerOverlap => "borrower_overlap",
            Self::BorrowerBounds => "borrower_bounds",
            Self::BorrowerLive => "borrower_live",
            Self::BorrowerDepth => "borrower_depth",
        }
    }

    pub const fn is_borrower(self) -> bool {
        matches!(
            self,
            Self::UnknownBorrower
                | Self::BorrowerOverlap
                | Self::BorrowerBounds
                | Self::BorrowerLive
                | Self::BorrowerDepth
        )
    }
}

impl std::fmt::Display for ReturnRejection {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(self.as_str())
    }
}

/// ABI isolation assumptions used for prologue spills and incoming home space.
pub const PROLOGUE_SPILL_CONTRACT: &str = "conforming callees do not clobber the caller's prologue \
    return-address or callee-saved spill slots, or the return address its call pushed, through an unrelated lower-local pointer; \
    unrelated ordinary stores do not alias unescaped local bytes below entry SP or callee-owned incoming home space; \
    stack-derived aliases, overlapping outgoing frames or tail calls, and strict flat memory do not provide this isolation";

/// Whether a body may stand in for the code a call reaches and end in a bare
/// `ret`: only where the ABI's machine return leaves the stack pointer where
/// the call found it. A return that also pops (x86-64's `RET`, after `CALL`
/// pushed) is an effect no such body has, and a proof that the body keeps
/// the stack pointer would place the caller's continuation that much too low.
/// Scalar receipt substitution rests on this.
pub fn bare_return(abi: &Abi<'_>) -> Result<(), String> {
    match abi.call_return_stack_adjust {
        0 => Ok(()),
        adjust => Err(format!("the ABI's return moves the stack pointer by {adjust} bytes, which a body standing in for the callee does not model")),
    }
}

/// Supported machine return that advances SP rather than preserving it.
pub fn has_stack_return(abi: &Abi<'_>) -> bool {
    abi.pointer_width == Width::B64 && abi.call_return_stack_adjust == 8
        && matches!(abi.return_address, ReturnAddress::Stack { .. })
}

/// Check the stack effect on every normal leaf exit without any private-frame
/// no-alias assumption. Architectural exceptions are not returns: the caller
/// must separately prove completion on its domain. Synthetic exits stay open.
pub fn check_stack_return(body: &Function, abi: &Abi<'_>) -> Result<Frame, String> {
    if !has_stack_return(abi) {
        return Err("unsupported stack-return ABI".into());
    }
    let frame = recover_with_contract(body, abi, FrameContract::StrictFlatMemory)?;
    if !frame.return_slot_intact {
        return Err("return-address slot is not proved intact".into());
    }
    if body.blocks.iter().enumerate().any(|(i, b)| match b.term {
        Term::Jump(_) | Term::BranchIf { .. } => false,
        Term::IndirectJump { .. } => !frame.machine_returns.contains_key(&BlockId(i as u32)),
        Term::TrapExit(TrapReason::Arch(_)) => false,
        Term::Return(_) | Term::Call { .. } | Term::TrapExit(_) => true,
    }) || frame.machine_returns.is_empty() || frame.exit_sp != Some(i64::from(abi.call_return_stack_adjust)) {
        return Err(format!("not every exit returns through the entry slot with SP = entry SP + {}", abi.call_return_stack_adjust));
    }
    Ok(frame)
}

/// Check that a replacement has the stack effect of the machine return,
/// without using assumptions about the returns of other functions.
pub fn check_replacement_return(body: &Function, abi: &Abi<'_>) -> Result<(), String> {
    let adjust = abi.call_return_stack_adjust;
    if adjust == 0 { return Ok(()); }
    let mut returns = false;
    for block in &body.blocks {
        match block.term {
            Term::Return(_) => returns = true,
            Term::Call { .. } | Term::IndirectJump { .. } => return bare_return(abi),
            Term::Jump(_) | Term::BranchIf { .. } | Term::TrapExit(_) => {}
        }
    }
    if !returns || recover_with_contract(body, abi, FrameContract::StrictFlatMemory)?.exit_sp == Some(i64::from(adjust)) {
        Ok(())
    } else {
        bare_return(abi)
    }
}

/// Memory and call assumptions used to recover stack def-use webs.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum FrameContract {
    /// Assume an ABI-conforming, downward-growing stack and ordinary byte-addressed RAM.
    /// Unrelated ordinary stores do not alias unescaped local bytes below entry SP
    /// or unescaped callee-owned ABI home space
    /// `[entry SP + return adjustment, entry SP + return adjustment + home size)`.
    /// Slots must fit wholly inside that interval; their entry contents are unknown.
    /// Published stack aliases and overlapping outgoing frames or tail calls can
    /// clobber home space. Strict flat memory makes no isolation assumption.
    ///
    /// ABI calls preserve only the part still allocated at the call outside the
    /// *outgoing* argument home area. ABI argument registers and the explicit call
    /// target/context can expose additional addresses.
    ///
    /// Callers must also exclude unmodeled outgoing stack arguments and any other
    /// callee-addressable storage not described by `Abi`. Bytes below the current
    /// allocation, including a leaf red zone at a call, are never protected this way.
    /// An incoming object pointer is disjoint from fresh stack bytes below
    /// entry SP that a call allocates by committing the pushed SP. This does
    /// not make the return slot non-escaping across the call.
    /// For word-encoded SPs, the private frame must be a contiguous canonical object.
    ///
    /// Prologue spill isolation: conforming callees (and stores through pointers
    /// they return) do not clobber the caller's prologue return-address or
    /// callee-saved spill slots through an unrelated lower-local pointer. A
    /// prologue spill slot is written once in the entry block (for link
    /// ABIs, along its single-entry chain with only trapping side exits)
    /// with the entry value of the link register or an
    /// ABI callee-saved register, and no other recovered access overlaps the
    /// spill region `[lowest spill, entry SP)`. When the only stack addresses a
    /// function publishes are exact ABI call arguments strictly below that
    /// region, every other slot escapes but the spill slots stay private. Any
    /// other publication, an inexact stack address, a published address at or
    /// above the lowest spill, or a missing spill region taints every slot.
    /// Independently of this lower-local assumption, a complete non-capture
    /// and footprint proof for every borrower can establish that a saved
    /// link is untouched. It does not isolate the borrowed bytes.
    /// Where the call pushes the return address, its slot `[entry SP, entry
    /// SP + pointer)` is private in the same way: unrelated stores leave it,
    /// and so do exact arguments strictly below entry SP.
    /// A native pointer to a lower local stored wholly below entry SP
    /// or in owned home space need not escape the frame. This does *not*
    /// bound subsequent uses: after publication, require no unclassified
    /// stores or calls. Independently of slot privacy, a return load
    /// can capture the entry token before any such hazard reaches it.
    /// This also applies to foreign publications, but never makes the
    /// destination private. Even a word above the outgoing
    /// home area might be a stack argument. Never apply this to stores
    /// through foreign pointers for privatization. This proves an ordinary return load,
    /// not preservation across a tail transfer: a reloaded pointer can
    /// escape in the transfer's arguments.
    /// The same spill-only exception applies in incoming home space when
    /// every published argument is an exact address strictly below entry SP.
    /// A pointer into home space carries no object bound that isolates other
    /// slots there.
    #[default]
    AbiPrivateLocals,
    /// Do not assume frame isolation: a call or unclassified store may alias any slot.
    /// Only native-width affine stack addresses are recovered under this contract.
    /// Any published stack address, including a call argument, taints every slot.
    StrictFlatMemory,
}

/// Return analysis for a verified body under a selected ABI and memory contract.
pub struct FrameRequest<'f> {
    verified: &'f VerifiedFunction<'f>,
    abi: &'f Abi<'f>,
    contract: FrameContract,
    context: Option<ContextId>,
}

impl<'f> FrameRequest<'f> {
    pub fn new(verified: &'f VerifiedFunction<'f>, abi: &'f Abi<'f>, contract: FrameContract) -> Self {
        Self { verified, abi, contract, context: None }
    }

    /// Constrain the entry mode as in [`recover_at`].
    pub fn at_context(mut self, context: ContextId) -> Self {
        self.context = Some(context);
        self
    }
}

/// A proved transfer to the ABI's entry return token.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ReturnEvidence {
    pub transfer: MachineReturn,
    pub contract: FrameContract,
    /// Common entry-relative SP displacement across the frame's recognized normal exits.
    pub exit_sp: Option<i64>,
    /// Whether the entry stack return slot is independently proved intact.
    pub entry_slot_intact: bool,
}

/// The first failed predicate reported by the existing return-token proof.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FrameRefusalReason {
    WrongContext,
    UnsupportedWidth,
    StackPointerLost,
    WrongExitSp,
    NoWeb,
    EscapingReturnSlot,
    Overlap,
    ArgumentConflict,
    FloorAboveSlot,
    NoEntryLinkProvenance,
    InvalidInterworkTarget,
    IncompleteFixedMode,
    PointerStore,
    PointerStoreBeforeLoad,
    BranchCondition,
    BranchConditionBeforeLoad,
    CallArgument,
    CallArgumentAboveSpill,
    CallFrame,
    CallTarget,
    JumpTarget,
    ResultEscape,
    TrapOrBarrier,
    OpaqueEffect,
    StackUnknown,
    UnknownStore,
    NonEntryCanary,
    UnknownBorrower,
    BorrowerOverlap,
    BorrowerBounds,
    BorrowerLive,
    BorrowerDepth,
    /// Retain unrecognized diagnostics from the legacy public rejection table.
    UnrecognizedRejection(&'static str),
}

impl FrameRefusalReason {
    fn from_rejection(reason: ReturnRejection) -> Self {
        match reason {
            ReturnRejection::WrongContext => Self::WrongContext,
            ReturnRejection::UnsupportedWidth => Self::UnsupportedWidth,
            ReturnRejection::StackPointerLost => Self::StackPointerLost,
            ReturnRejection::WrongExitSp => Self::WrongExitSp,
            ReturnRejection::NoWeb => Self::NoWeb,
            ReturnRejection::EscapingReturnSlot => Self::EscapingReturnSlot,
            ReturnRejection::Overlap => Self::Overlap,
            ReturnRejection::ArgumentConflict => Self::ArgumentConflict,
            ReturnRejection::FloorAboveSlot => Self::FloorAboveSlot,
            ReturnRejection::NoEntryLinkProvenance => Self::NoEntryLinkProvenance,
            ReturnRejection::InvalidInterworkTarget => Self::InvalidInterworkTarget,
            ReturnRejection::IncompleteFixedMode => Self::IncompleteFixedMode,
            ReturnRejection::PointerStore => Self::PointerStore,
            ReturnRejection::PointerStoreBeforeLoad => Self::PointerStoreBeforeLoad,
            ReturnRejection::BranchCondition => Self::BranchCondition,
            ReturnRejection::BranchConditionBeforeLoad => Self::BranchConditionBeforeLoad,
            ReturnRejection::CallArgument => Self::CallArgument,
            ReturnRejection::CallArgumentAboveSpill => Self::CallArgumentAboveSpill,
            ReturnRejection::CallFrame => Self::CallFrame,
            ReturnRejection::CallTarget => Self::CallTarget,
            ReturnRejection::JumpTarget => Self::JumpTarget,
            ReturnRejection::ResultEscape => Self::ResultEscape,
            ReturnRejection::TrapOrBarrier => Self::TrapOrBarrier,
            ReturnRejection::OpaqueEffect => Self::OpaqueEffect,
            ReturnRejection::StackUnknown => Self::StackUnknown,
            ReturnRejection::UnknownStore => Self::UnknownStore,
            ReturnRejection::NonEntryCanary => Self::NonEntryCanary,
            ReturnRejection::UnknownBorrower => Self::UnknownBorrower,
            ReturnRejection::BorrowerOverlap => Self::BorrowerOverlap,
            ReturnRejection::BorrowerBounds => Self::BorrowerBounds,
            ReturnRejection::BorrowerLive => Self::BorrowerLive,
            ReturnRejection::BorrowerDepth => Self::BorrowerDepth,
            other @ (ReturnRejection::RegisterFlowLimit | ReturnRejection::ReturnValue) => {
                Self::UnrecognizedRejection(other.as_str())
            }
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FrameFrontier {
    /// This transfer returns only if the incoming interworking link bit matches.
    ConditionalLinkBit(bool),
    RegisterFlowLimit,
    /// No machine-return classification was recorded for this block.
    NoClassification,
    /// Frame recovery stopped before a verdict could be produced.
    RecoveryFailed(String),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ReturnVerdict {
    ProvedMachineReturn(ReturnEvidence),
    Refused(FrameRefusalReason),
    Open(FrameFrontier),
}

/// Recover the frame and classify the machine return at one block.
pub fn evaluate_return(request: FrameRequest<'_>, block: BlockId) -> ReturnVerdict {
    match recover_verified(request.verified.function(), request.abi, request.contract, request.context) {
        Ok(frame) => frame.return_verdict(block),
        Err(error) => ReturnVerdict::Open(FrameFrontier::RecoveryFailed(error)),
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Frame {
    pub slots: BTreeMap<(i64, Width), Slot>,
    /// Local accesses relative to [`Self::realigned_anchor`], never entry SP.
    pub realigned_slots: BTreeMap<(i64, Width), Slot>,
    realigned_anchor: Option<RealignedAnchor>,
    /// Def-use webs for slots that can be tracked without ambiguous aliases.
    pub scoped: Vec<ScopedSlot>,
    /// Proofs for indirect terminators, without rewriting the executable IR.
    pub machine_returns: BTreeMap<BlockId, MachineReturn>,
    /// First failed token predicate, not evidence of a return encoding.
    pub return_rejections: BTreeMap<BlockId, ReturnRejection>,
    pub return_escape: Option<(ReturnRejection, Site)>,
    /// A reaching obstruction for the load actually feeding this exit.
    pub return_causes: BTreeMap<BlockId, (ReturnRejection, Site)>,
    return_slot_rejection: Option<ReturnRejection>,
    pub realigned_fallback: bool,
    /// Alternate normal exits, conditional on the incoming interworking link bit.
    pub(crate) fixed_returns: BTreeMap<BlockId, bool>,
    pub(crate) fixed_preserved: BTreeSet<RegId>,
    /// Constant transfers that leave the callee's entry contract in place: the
    /// stack pointer at its entry value and the return address where entry
    /// put it (the link register's entry value, or an intact stack return
    /// slot). Such a transfer to another function's entry is a tail call.
    pub(crate) tail_ready: BTreeSet<BlockId>,
    /// The stack pointer's displacement from its entry value at every normal
    /// exit (proved and mode-fixed machine returns, IR returns), when there is
    /// one and every exit agrees: what a call of this function advances it by.
    pub(crate) exit_sp: Option<i64>,
    return_slot_intact: bool,
    /// Touched callee-saved registers proved to carry their entry value at all normal exits.
    pub preserved_registers: BTreeSet<RegId>,
    pub(crate) save_reads: BTreeSet<Site>,
    pub(crate) restore_writes: BTreeSet<Site>,
    pub(crate) contract: FrameContract,
    entry_stack: Option<EntryStack>,
    /// Unclassified ordinary stores proved disjoint from all non-escaping slots.
    pub(crate) disjoint_writes: Vec<Site>,
    /// Sites that may be the first call exposed to the caller's local addresses.
    /// Separately from def-use webs; each needs the complete callee footprint.
    pub(crate) out_loans: BTreeMap<BlockId, i64>,
    // An entry-block forwarding call must reserve its entire outgoing
    // frame below entry SP, even if its continuation later restores SP.
    entry_call_contained: bool,
    call_stack_arguments: BTreeMap<BlockId, (i64, Vec<(RegId, i64)>)>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct EntryStack {
    reg: RegId,
    pointer_width: Width,
    alignment: u16,
    word_width: Option<Width>,
}

impl Frame {
    /// The anchor of `realigned_slots`, when realignment and restoration were proved.
    pub fn realigned_anchor(&self) -> Option<RealignedAnchor> { self.realigned_anchor }

    pub(crate) fn slot_for_web(&self, web: &ScopedSlot) -> &Slot {
        let slots = if web.realigned.is_some() { &self.realigned_slots } else { &self.slots };
        &slots[&(web.offset, web.width)]
    }

    /// Alias and ABI assumptions used to recover this function's frame.
    pub fn contract(&self) -> FrameContract {
        self.contract
    }

    /// A return proved only if the incoming interworking link bit has this value.
    pub fn fixed_return_link_bit(&self, block: BlockId) -> Option<bool> {
        self.fixed_returns.get(&block).copied()
    }

    /// Interpret the existing machine-return proof or rejection for this block.
    pub fn return_verdict(&self, block: BlockId) -> ReturnVerdict {
        if let Some(&transfer) = self.machine_returns.get(&block) {
            return ReturnVerdict::ProvedMachineReturn(ReturnEvidence {
                transfer,
                contract: self.contract,
                exit_sp: self.exit_sp,
                entry_slot_intact: self.return_slot_intact,
            });
        }
        if let Some(bit) = self.fixed_return_link_bit(block) {
            return ReturnVerdict::Open(FrameFrontier::ConditionalLinkBit(bit));
        }
        match self.return_rejections.get(&block).copied() {
            Some(ReturnRejection::RegisterFlowLimit) => ReturnVerdict::Open(FrameFrontier::RegisterFlowLimit),
            Some(reason) => ReturnVerdict::Refused(FrameRefusalReason::from_rejection(reason)),
            None => ReturnVerdict::Open(FrameFrontier::NoClassification),
        }
    }

    /// Outgoing pointers relative to entry SP under the nominal ABI call-frame
    /// contract. These establish addresses, not contents or callee effects.
    pub fn call_stack_arguments(&self, block: BlockId) -> &[(RegId, i64)] {
        self.call_stack_arguments.get(&block).map_or(&[], |(_, args)| args.as_slice())
    }

    /// Caller entry-relative SP displacement after the machine call setup.
    pub fn call_stack_pointer(&self, block: BlockId) -> Option<i64> {
        self.call_stack_arguments.get(&block).map(|&(sp, _)| sp)
    }

    /// ABI stack register used for recovery; absent in a default, unrecovered frame.
    pub fn stack_pointer(&self) -> Option<RegId> {
        self.entry_stack.map(|entry| entry.reg)
    }

    /// Full physical width of the stack register used for recovery.
    pub fn stack_pointer_width(&self) -> Option<Width> {
        self.entry_stack.map(|entry| entry.pointer_width)
    }

    /// Entry stack-pointer alignment in bytes for the ABI used for recovery.
    pub fn stack_alignment(&self) -> Option<u16> {
        self.entry_stack.map(|entry| entry.alignment)
    }

    /// Width of the narrower sign-extended entry pointer word, if any.
    pub fn stack_word_width(&self) -> Option<Width> {
        self.entry_stack.and_then(|entry| entry.word_width)
    }

    /// The ABI makes these bytes callee-owned at entry; the vptr cell rooted
    /// at an incoming receiver cannot overlap them. Escape affects the slot's
    /// contents, not its disjointness from that entry receiver.
    pub fn entry_receiver_disjoint_home(&self, abi: &Abi<'_>, offset: i64, width: Width) -> bool {
        abi.pointer_displacement == PointerDisplacement::Native && owned_home_slot(abi, self.contract, offset, width)
    }

    /// Whether this function's ordinary store at `site` was proved disjoint
    /// from every non-escaping slot under the frame's recovery contract.
    pub fn is_disjoint_write(&self, site: Site) -> bool {
        self.disjoint_writes.binary_search(&site).is_ok()
    }

    pub(crate) fn private_out_slot(&self, block: BlockId, offset: i64, width: Width, pointer: Width) -> bool {
        let bytes = i64::from(width.bits() / 8);
        self.out_loans.get(&block).is_some_and(|&floor| offset >= floor && offset <= -bytes)
            && self.slots.get(&(offset, width)).is_some_and(|slot| !slot.reads.is_empty())
            && self.slots.keys().all(|&(other, bits)| {
                (other, bits) == (offset, width)
                    || crate::effects::clear_of_field(pointer, offset, width, other, bits)
            })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SlotKind {
    /// Starts below entry SP, or fits entirely in callee-owned ABI home space.
    Local,
    /// Other bytes at or above entry SP, including stack arguments and return addresses.
    Incoming,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SlotLifetime {
    /// No ambiguous alias along a continuing path. A terminal host event can
    /// still observe the slot; scoped webs do not hide that observation.
    NonEscaping,
    /// May be exposed, overlapped, or clobbered through a continuing untracked effect.
    Escaping,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Slot {
    /// Signed byte displacement from the owning slot map's SP anchor.
    pub offset: i64,
    pub width: Width,
    pub kind: SlotKind,
    pub lifetime: SlotLifetime,
    pub reads: Vec<Site>,
    pub writes: Vec<Site>,
}

impl Slot {
    /// A non-escaping slot wholly inside a local region, not straddling entry SP.
    pub(crate) fn is_private_local(&self) -> bool {
        self.kind == SlotKind::Local && self.lifetime == SlotLifetime::NonEscaping
            && (self.offset >= 0 || self.offset <= -i64::from(self.width.bits().div_ceil(8)))
    }
}

/// `align_down(entry SP + entry_offset, alignment)` in a native-width frame.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct RealignedAnchor {
    pub entry_offset: i64,
    pub alignment: u64,
}

impl RealignedAnchor {
    /// Inclusive possible start offsets in entry-SP coordinates. Starts
    /// between these endpoints occur at the ABI's entry alignment.
    pub(crate) fn entry_offsets(self, offset: i64, entry_alignment: u16) -> Option<(i64, i64)> {
        let entry_alignment = i64::from(entry_alignment);
        let min_pad = self.entry_offset.rem_euclid(entry_alignment);
        let max_pad = i64::try_from(self.alignment).ok()? - entry_alignment + min_pad;
        let unaligned = self.entry_offset.checked_add(offset)?;
        Some((unaligned.checked_sub(max_pad)?, unaligned.checked_sub(min_pad)?))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum StackForm {
    /// Full-width arithmetic from entry SP.
    Native,
    /// An exact expression in the low word of entry SP.
    Word,
    /// Sign-extend a Word and then add this full-width displacement.
    Extended(i64),
    /// Native displacement from a dynamic, downward alignment of an entry-based address.
    Realigned(RealignedAnchor),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct StackAddress {
    offset: i64,
    form: StackForm,
}

impl StackAddress {
    const ENTRY: Self = Self {
        offset: 0,
        form: StackForm::Native,
    };

    fn width(self, abi: &Abi<'_>) -> Width {
        match self.form {
            StackForm::Word => abi.pointer_displacement.word_width(abi.pointer_width),
            StackForm::Native | StackForm::Extended(_) | StackForm::Realigned(_) => abi.pointer_width,
        }
    }

    fn shift(self, width: Width, delta: u64) -> Self {
        let add = |offset: i64| signed(width, (offset as u64).wrapping_add(delta));
        match self.form {
            StackForm::Extended(tail) => Self {
                form: StackForm::Extended(add(tail)),
                ..self
            },
            StackForm::Native | StackForm::Word | StackForm::Realigned(_) => Self {
                offset: add(self.offset),
                ..self
            },
        }
    }

    fn low_word(self, word: Width) -> Self {
        let tail = match self.form {
            StackForm::Extended(tail) => tail,
            StackForm::Word | StackForm::Native => 0,
            StackForm::Realigned(_) => unreachable!("realigned frames use native pointers"),
        };
        Self {
            offset: signed(word, self.offset.wrapping_add(tail) as u64),
            form: StackForm::Word,
        }
    }

    fn sign_extend(self) -> Self {
        Self {
            form: StackForm::Extended(0),
            ..self
        }
    }

    // The aligned entry pointer and any sign extension leave these low bits
    // unchanged; signed offsets still add modulo the aligned region.
    fn low_offset(self) -> u64 {
        match self.form {
            StackForm::Extended(tail) => self.offset.wrapping_add(tail) as u64,
            StackForm::Native | StackForm::Word | StackForm::Realigned(_) => self.offset as u64,
        }
    }

    fn realigned(self) -> Option<RealignedAnchor> {
        match self.form {
            StackForm::Realigned(realigned) => Some(realigned),
            StackForm::Native | StackForm::Word | StackForm::Extended(_) => None,
        }
    }

    fn displacement(self, abi: &Abi<'_>, contract: FrameContract) -> Option<i64> {
        let word = abi.pointer_displacement.word_width(abi.pointer_width);
        let offset = match self.form {
            StackForm::Native => self.offset,
            StackForm::Extended(tail) if contract == FrameContract::AbiPrivateLocals => {
                // In an ABI stack object, this native-width tail cannot traverse
                // the noncanonical gap. Never reduce it modulo the word width.
                if signed(word, tail as u64) != tail {
                    return None;
                }
                self.offset.checked_add(tail)?
            }
            StackForm::Extended(_) | StackForm::Word | StackForm::Realigned(_) => return None,
        };
        let width = if contract == FrameContract::AbiPrivateLocals {
            word
        } else {
            abi.pointer_width
        };
        (signed(width, offset as u64) == offset).then_some(offset)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Fact {
    Unknown,
    Const(u64),
    Stack(StackAddress),
    /// `v ^ Stack(key)` for non-stack `v`: still `stack_derived()` at every sink,
    /// unless algebraically cancelled by `^ Stack(key)` back to `Unknown`.
    CanaryXor(StackAddress),
    /// Stack-derived on at least one path, but no single affine displacement is valid.
    StackUnknown,
}

impl Fact {
    fn stack_derived(self) -> bool {
        matches!(self, Self::Stack(_) | Self::CanaryXor(_) | Self::StackUnknown)
    }

    fn exact(self) -> Option<Self> {
        matches!(self, Self::Const(_) | Self::Stack(_)).then_some(self)
    }

    fn join(self, other: Self) -> Self {
        if self == other {
            self
        } else if self.stack_derived() || other.stack_derived() {
            Self::StackUnknown
        } else {
            Self::Unknown
        }
    }
}

type Registers = HashMap<RegId, Fact>;
type Values = HashMap<ValueId, Definition>;

struct Definition {
    block: usize,
    fact: Fact,
    users: Vec<usize>,
}

fn definitions(f: &Function) -> Values {
    let mut defs = Values::new();
    for (block, body) in f.blocks.iter().enumerate() {
        let bindings = body
            .params
            .iter()
            .chain(body.insts.iter().flat_map(|i| &i.results));
        for binding in bindings {
            defs.insert(
                binding.id,
                Definition {
                    block,
                    fact: Fact::Unknown,
                    users: Vec::new(),
                },
            );
        }
    }
    // A definition can be used directly in any dominated block, not just on its outgoing edges.
    for (block, body) in f.blocks.iter().enumerate() {
        let mut watch = |arg: &Operand| {
            if let Operand::Value(id) = arg
                && let Some(def) = defs.get_mut(id)
                && def.block != block
                && def.users.last() != Some(&block)
            {
                def.users.push(block);
            }
        };
        body.insts.iter().flat_map(|i| &i.args).for_each(&mut watch);
        body.term.visit_operands(watch);
    }
    defs
}

fn immediate(bits: &Bits) -> Option<Fact> {
    (bits.width().bits() <= 64).then(|| Fact::Const(bits.low_u64()))
}

fn operand(values: &Values, arg: &Operand) -> Fact {
    match arg {
        Operand::Imm(bits) => immediate(bits).unwrap_or(Fact::Unknown),
        Operand::Value(id) => values.get(id).map_or(Fact::Unknown, |def| def.fact),
    }
}

fn write_reg(regs: &mut Registers, reg: RegId, width: Width, mut fact: Fact, abi: &Abi<'_>) {
    if reg == abi.stack_pointer && width != abi.pointer_width
        || matches!(fact, Fact::Stack(address) | Fact::CanaryXor(address) if width != address.width(abi))
    {
        fact = if fact.stack_derived() {
            Fact::StackUnknown
        } else {
            Fact::Unknown
        };
    }
    if fact == Fact::Unknown {
        regs.remove(&reg);
    } else {
        regs.insert(reg, fact);
    }
}

struct Work {
    queue: VecDeque<usize>,
    queued: Vec<bool>,
}

impl Work {
    fn push(&mut self, block: usize) {
        if !self.queued[block] {
            self.queued[block] = true;
            self.queue.push_back(block);
        }
    }

    fn pop(&mut self) -> Option<usize> {
        let block = self.queue.pop_front()?;
        self.queued[block] = false;
        Some(block)
    }

    fn define(&mut self, values: &mut Values, id: ValueId, fact: Fact) {
        let def = values.get_mut(&id).expect("verified definition");
        if def.fact != fact {
            def.fact = fact;
            for &user in &def.users {
                self.push(user);
            }
        }
    }
}

fn binary(
    op: Binary,
    lhs: Fact,
    rhs: Fact,
    carry: u64,
    width: Width,
    entry_alignment: u64,
) -> Option<Fact> {
    use Fact::{Const, Stack};
    let shift = 64 - width.bits();
    let mask = u64::MAX >> shift;
    let constant = |bits| Const(bits & mask);
    let add = |a: u64, b| a.wrapping_add(b).wrapping_add(carry);
    let sub = |a: u64, b| a.wrapping_sub(b).wrapping_sub(carry);
    Some(match (op, lhs, rhs) {
        (Binary::Add, Const(a), Const(b)) => constant(add(a, b)),
        (Binary::Sub, Const(a), Const(b)) => constant(sub(a, b)),
        (Binary::And, Const(a), Const(b)) => constant(a & b),
        (Binary::Add, Stack(a), Const(b)) | (Binary::Add, Const(b), Stack(a)) => {
            Stack(a.shift(width, add(0, b)))
        }
        (Binary::Sub, Stack(a), Const(b)) => Stack(a.shift(width, sub(0, b))),
        (Binary::Sub, Stack(a), Stack(b)) => match (a.form, b.form) {
            (StackForm::Native, StackForm::Native) | (StackForm::Word, StackForm::Word) => {
                constant(sub(a.offset as u64, b.offset as u64))
            }
            (StackForm::Extended(x), StackForm::Extended(y)) if a.offset == b.offset => {
                constant(sub(x as u64, y as u64))
            }
            (StackForm::Realigned(x), StackForm::Realigned(y)) if x == y => {
                constant(sub(a.offset as u64, b.offset as u64))
            }
            _ => return None,
        },
        (Binary::And, Stack(address), Const(bits)) | (Binary::And, Const(bits), Stack(address)) => {
            let cleared = !bits & mask;
            // These bits of the anchor are known from alignment alone.
            let low = address.low_offset();
            let alignment = address.realigned().map_or(entry_alignment, |anchor| anchor.alignment);
            let aligned_bits = (alignment - 1) & mask;
            if bits & !aligned_bits == 0 {
                return Some(constant(low & bits));
            }
            if cleared & !aligned_bits != 0 {
                return None;
            }
            Stack(address.shift(width, (low & cleared).wrapping_neg()))
        }
        _ => return None,
    })
}

fn exact_result(inst: &Inst, values: &Values, abi: &Abi<'_>) -> Option<Fact> {
    use Fact::{Const, Stack};
    let width = inst.results.first()?.width;
    if width.bits() > 64 {
        return None;
    }
    let arg = |i: usize| operand(values, &inst.args[i]).exact();
    let carry = || match arg(2)? {
        Const(bits) => Some(bits),
        Stack(_) | Fact::CanaryXor(_) | Fact::Unknown | Fact::StackUnknown => None,
    };
    let mask = u64::MAX >> (64 - width.bits());
    let arith = |op, carry| {
        binary(
            op,
            arg(0)?,
            arg(1)?,
            carry,
            width,
            u64::from(abi.stack_alignment),
        )
    };
    let slice = |lo| match arg(0)? {
        Const(bits) => Some(Const(bits.checked_shr(u32::from(lo))? & mask)),
        Stack(address) if address.realigned().is_some_and(|anchor| {
            u32::from(lo) + u32::from(width.bits()) <= anchor.alignment.trailing_zeros()
        }) => Some(Const((address.low_offset() >> lo) & mask)),
        Stack(address) if lo == 0 && address.width(abi) == width => Some(Stack(address)),
        Stack(address) if lo == 0 => match abi.pointer_displacement {
            PointerDisplacement::SignExtended(word)
                if address.width(abi) == abi.pointer_width && width == word =>
            {
                Some(Stack(address.low_word(word)))
            }
            PointerDisplacement::Native | PointerDisplacement::SignExtended(_) => None,
        },
        Stack(_) | Fact::CanaryXor(_) | Fact::Unknown | Fact::StackUnknown => None,
    };
    match &inst.op {
        Op::Const(bits) => immediate(bits),
        Op::Binary(op) => match op {
            Binary::Add | Binary::Sub | Binary::And => arith(*op, 0),
            Binary::Eq | Binary::Ne => {
                let (Const(lhs), Const(rhs)) = (arg(0)?, arg(1)?) else {
                    return None;
                };
                Some(Const(u64::from((lhs == rhs) == (*op == Binary::Eq))))
            }
            Binary::Mul | Binary::UDiv | Binary::SDiv | Binary::URem | Binary::SRem
            | Binary::Or | Binary::Xor | Binary::Shl | Binary::LShr | Binary::AShr
            | Binary::Rol | Binary::Ror | Binary::ULt | Binary::ULe | Binary::SLt
            | Binary::SLe => None,
        },
        Op::Adc => arith(Binary::Add, carry()?),
        Op::Sbb => arith(Binary::Sub, carry()?),
        Op::Unary(op) => {
            let Const(bits) = arg(0)? else { return None };
            let folded = match op {
                Unary::Neg => bits.wrapping_neg(),
                Unary::Not => !bits,
                Unary::Clz | Unary::Ctz | Unary::Popcnt => return None,
            };
            Some(Const(folded & mask))
        }
        Op::Extract { lo, .. } => slice(*lo),
        Op::Trunc(_) => slice(0),
        Op::ZExt(_) => match arg(0)? {
            Const(bits) => Some(Const(bits)),
            Stack(address) if address.width(abi) == width => Some(Stack(address)),
            Stack(_) | Fact::CanaryXor(_) | Fact::Unknown | Fact::StackUnknown => None,
        },
        Op::SExt(_) => {
            let Stack(address) = arg(0)? else { return None };
            if address.width(abi) == width {
                return Some(Stack(address));
            }
            match abi.pointer_displacement {
                PointerDisplacement::SignExtended(_)
                    if address.form == StackForm::Word && width == abi.pointer_width =>
                {
                    Some(Stack(address.sign_extend()))
                }
                PointerDisplacement::Native | PointerDisplacement::SignExtended(_) => None,
            }
        }
        Op::Select
        | Op::Concat
        | Op::LaneMap { .. }
        | Op::ByteSelect
        | Op::Fp(_)
        | Op::ReadReg(..)
        | Op::WriteReg(..)
        | Op::ReadMem(_)
        | Op::WriteMem(_)
        | Op::ReadInput(..)
        | Op::Havoc(_)
        | Op::Observe(_)
        | Op::Trap(_)
        | Op::Barrier(_)
        | Op::DeviceRead(..)
        | Op::DeviceWrite(..) => None,
    }
}

fn stack_taint(inst: &Inst, values: &Values) -> Fact {
    if may_derive(inst, |id| values.get(id).is_some_and(|def| def.fact.stack_derived())) {
        Fact::StackUnknown
    } else {
        Fact::Unknown
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct PrologueCanary {
    store: Site,
    slot: (i64, Width),
    endian: Endian,
    key: StackAddress,
}

fn realigned_result(inst: &Inst, values: &Values, abi: &Abi<'_>) -> Option<Fact> {
    if inst.op != Op::Binary(Binary::And) || inst.results[0].width != abi.pointer_width {
        return None;
    }
    let (ptr, mask) = match (operand(values, &inst.args[0]), operand(values, &inst.args[1])) {
        (Fact::Stack(ptr), Fact::Const(mask)) | (Fact::Const(mask), Fact::Stack(ptr)) => (ptr, mask),
        _ => return None,
    };
    let alignment = mask.wrapping_neg();
    if !alignment.is_power_of_two() || alignment <= u64::from(abi.stack_alignment)
        || alignment > i64::MAX as u64 || ptr.form != StackForm::Native || ptr.offset >= 0
    {
        return None;
    }
    let anchor = RealignedAnchor { entry_offset: ptr.offset, alignment };
    Some(Fact::Stack(StackAddress { offset: 0, form: StackForm::Realigned(anchor) }))
}

#[derive(Clone, Copy)]
struct RecoveryMode<'a> {
    contract: FrameContract,
    canary: Option<&'a PrologueCanary>,
    realign: bool,
}

fn result(
    inst: &Inst,
    site: Site,
    values: &Values,
    regs: &Registers,
    abi: &Abi<'_>,
    RecoveryMode { contract, canary, realign }: RecoveryMode<'_>,
) -> Fact {
    if let Op::ReadReg(reg, width) = inst.op {
        let fact = regs.get(&reg).copied().unwrap_or(Fact::Unknown);
        if reg == abi.stack_pointer && (width != abi.pointer_width || fact == Fact::Unknown)
            || matches!(fact, Fact::Stack(address) | Fact::CanaryXor(address) if width != address.width(abi))
        {
            Fact::StackUnknown
        } else {
            fact
        }
    } else if inst.op == Op::Select {
        let arg = |i: usize| operand(values, &inst.args[i]);
        match arg(0) {
            Fact::Const(0) => arg(2),
            Fact::Const(_) => arg(1),
            cond @ (Fact::Unknown | Fact::Stack(_) | Fact::CanaryXor(_) | Fact::StackUnknown) => {
                let (yes, no) = (arg(1), arg(2));
                if cond.stack_derived() && (yes != no || yes.exact().is_none()) {
                    Fact::StackUnknown
                } else {
                    yes.join(no)
                }
            }
        }
    } else if inst.op == Op::Binary(Binary::Xor)
        && contract == FrameContract::AbiPrivateLocals
        && inst.results.first().is_some_and(|r| r.width == abi.pointer_width)
    {
        match (operand(values, &inst.args[0]), operand(values, &inst.args[1])) {
            (Fact::Unknown | Fact::Const(_), Fact::Stack(key))
            | (Fact::Stack(key), Fact::Unknown | Fact::Const(_))
                if key.width(abi) == abi.pointer_width && key.displacement(abi, contract).is_some() =>
            {
                Fact::CanaryXor(key)
            }
            (Fact::CanaryXor(k1), Fact::Stack(k2)) | (Fact::Stack(k2), Fact::CanaryXor(k1)) if k1 == k2 => {
                Fact::Unknown
            }
            (Fact::Stack(k1), Fact::Stack(k2)) if k1 == k2 => Fact::Const(0),
            _ => exact_result(inst, values, abi).unwrap_or_else(|| stack_taint(inst, values)),
        }
    } else if inst.op.is_pure() {
        exact_result(inst, values, abi)
            .or_else(|| if realign { realigned_result(inst, values, abi) } else { None })
            .unwrap_or_else(|| stack_taint(inst, values))
    } else if let Op::ReadMem(access) = inst.op
        && let Some(canary) = canary
        && access.width == canary.slot.1
        // Detection checked dominance across blocks, not block-number order.
        && !matches!((site, canary.store), (Site::Inst(a, i), Site::Inst(b, j)) if a == b && i <= j)
        && let Fact::Stack(address) = operand(values, &inst.args[0])
        && address.displacement(abi, contract) == Some(canary.slot.0)
    {
        if access.endian == canary.endian {
            Fact::CanaryXor(canary.key)
        } else {
            // The byte-swapped value still derives from SP, but the
            // original key no longer cancels it.
            Fact::StackUnknown
        }
    } else {
        // A load does not derive its payload from its address. Stores of stack-derived
        // values already make the frame ineligible for splitting.
        Fact::Unknown
    }
}

struct Inputs {
    regs: Registers,
    params: Vec<Fact>,
}

impl Inputs {
    fn merge(&mut self, regs: &Registers, params: impl Iterator<Item = Fact>) -> bool {
        let mut changed = false;
        self.regs.retain(|reg, fact| {
            let joined = fact.join(regs.get(reg).copied().unwrap_or(Fact::Unknown));
            changed |= *fact != joined;
            *fact = joined;
            joined != Fact::Unknown
        });
        for (&reg, &fact) in regs {
            if fact.stack_derived()
                && let std::collections::hash_map::Entry::Vacant(slot) = self.regs.entry(reg)
            {
                slot.insert(Fact::StackUnknown);
                changed = true;
            }
        }
        for (old, new) in self.params.iter_mut().zip(params) {
            let joined = old.join(new);
            changed |= *old != joined;
            *old = joined;
        }
        changed
    }
}

fn mark_overlaps(slots: &mut BTreeMap<(i64, Width), Slot>, pointer_width: Width) {
    if slots.len() < 2 {
        return;
    }
    // Work in unsigned residues to avoid signed overflow and detect aliases across either
    // boundary of the guest address space. Split circular byte intervals into linear spans.
    let mut spans = Vec::with_capacity(slots.len());
    for &key @ (offset, width) in slots.keys() {
        spans.extend(Span::scalar(offset, width.bits()).segments(pointer_width).map(|(start, end)| (start, end, key)));
    }
    spans.sort_unstable();
    let mut active = None;
    for (start, end, key) in spans {
        // The span ending last is a witness for any overlap of this span. Any other
        // still-active span already met that witness or a previous span ending later.
        if let Some((previous_end, previous_key)) = active
            && start < previous_end
        {
            slots.get_mut(&key).expect("known slot").lifetime = SlotLifetime::Escaping;
            slots.get_mut(&previous_key).expect("known slot").lifetime = SlotLifetime::Escaping;
        }
        if active.is_none_or(|(previous_end, _)| end > previous_end) {
            active = Some((end, key));
        }
    }
}

fn terminal_trap(f: &Function, edge: &Edge) -> bool {
    let target = &f.blocks[edge.block.0 as usize];
    matches!(target.term, Term::TrapExit(_))
        && target.insts.iter().all(|i| i.op.is_pure() || matches!(i.op, Op::WriteReg(..) | Op::Trap(_)))
}

fn call_stack_floor(regs: &Registers, abi: &Abi<'_>, contract: FrameContract) -> Option<i64> {
    let Fact::Stack(address) = *regs.get(&abi.stack_pointer)? else {
        return None;
    };
    // At a machine call, SP may already include a pushed return address. Exclude
    // both those bytes and the callee's register-argument home interval.
    let reserved = i64::from(abi.call_return_stack_adjust) + i64::from(abi.call_stack_home);
    checked_coordinate(address.displacement(abi, contract)?, reserved, abi.pointer_displacement.word_width(abi.pointer_width))
}

#[derive(Default)]
struct Exposure {
    all: bool,
    // Unknown readers observe even a callee-save spill, but cannot kill it.
    observed: bool,
    // First spill for diagnostics; one reachability seed per spill block.
    pointer_site: Option<Site>,
    pointer_blocks: Vec<BlockId>,
    seed: Option<(ReturnRejection, Site)>,
    argument_site: Option<Site>,
    floor_site: Option<Site>,
    // Unknown ordinary stores may hit storage outside private local slots.
    unknown_store: bool,
    // A tail call can pass our own home space on to its callee.
    tail_floor: Option<i64>,
    // Intersect the private ranges across calls with continuations.
    floor: Option<i64>,
    // Exact entry-SP offsets published only as ABI call arguments (ABI-private only).
    arguments: Vec<(BlockId, RegId, i64)>,
    term_hazards: BTreeMap<BlockId, ReturnRejection>,
    checked_cookie: Option<Site>,
    // Calls made in entry coordinates are compared against every possible
    // realigned placement. Calls on the same aligned anchor have an exact floor.
    realigned_entry_floor: Option<i64>,
    realigned_floor: Option<i64>,
}

fn owned_home_slot(abi: &Abi<'_>, contract: FrameContract, offset: i64, width: Width) -> bool {
    has_owned_home(abi, contract) && Interval::slot(offset, 0, width, abi.pointer_width).is_some_and(|s| s.incoming_home(abi))
}

fn has_owned_home(abi: &Abi<'_>, contract: FrameContract) -> bool {
    contract == FrameContract::AbiPrivateLocals
        && abi.call_return_stack_adjust > 0 && abi.call_stack_home > 0
}

struct ProtectedSpills {
    link_saves: BTreeSet<Site>,
    local_low: Option<i64>,
    local_candidates: BTreeSet<(i64, Width)>,
    home: BTreeSet<(i64, Width)>,
}

/// Prologue spill slots (see [`FrameContract::AbiPrivateLocals`]): local spills
/// in `[local_low, 0)` and callee-owned home-space spills in
/// `[call_return_stack_adjust, call_return_stack_adjust + call_stack_home)`.
fn prologue_spills(f: &Function, abi: &Abi<'_>, slots: &BTreeMap<(i64, Width), Slot>) -> ProtectedSpills {
    let mut out = ProtectedSpills {
        link_saves: BTreeSet::new(),
        local_low: None,
        local_candidates: BTreeSet::new(),
        home: BTreeSet::new(),
    };
    let link = match abi.return_address {
        ReturnAddress::Interwork { reg } | ReturnAddress::Link { reg, .. } => Some(reg),
        ReturnAddress::None | ReturnAddress::Stack { .. } => None,
    };
    // Only link ABIs need to locate the return spill. Extending the spill
    // region across blocks on a stack-return ABI could instead change the
    // ownership of unrelated saved registers and local objects.
    let mut incoming = link.map(|_| vec![0u8; f.blocks.len()]);
    for edge in f.blocks.iter().flat_map(|b| b.term.edges()) {
        if edge.block == BlockId(0) { return out; }
        if let Some(incoming) = &mut incoming {
            let n = &mut incoming[edge.block.0 as usize];
            *n = n.saturating_add(1);
        }
    }
    let saved = |reg: RegId| reg != abi.stack_pointer && (abi.callee_saved.contains(&reg) || Some(reg) == link);
    // SSA values still equal to a saved register's entry value, including an
    // exact low-word truncation (an O32 `sw $ra`).
    let mut entry_values = HashMap::new();
    let mut written = BTreeSet::new();
    let mut saves = BTreeSet::new();
    let mut id = BlockId(0);
    'chain: loop {
        let block = &f.blocks[id.0 as usize];
        for (i, inst) in block.insts.iter().enumerate() {
            if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                break 'chain;
            }
            match (&inst.op, inst.args.as_slice()) {
                (Op::ReadReg(reg, _), _) if saved(*reg) && !written.contains(reg) => {
                    entry_values.insert(inst.results[0].id, *reg);
                }
                (Op::WriteReg(reg, _), _) => {
                    written.insert(*reg);
                }
                (Op::Trunc(_) | Op::Extract { lo: 0, .. }, [Operand::Value(source)]) => {
                    if let Some(&reg) = entry_values.get(source) {
                        entry_values.insert(inst.results[0].id, reg);
                    }
                }
                (Op::WriteMem(_), [_, Operand::Value(value)]) if entry_values.contains_key(value) => {
                    saves.insert(Site::Inst(id, i));
                    if Some(entry_values[value]) == link { out.link_saves.insert(Site::Inst(id, i)); }
                }
                _ => {}
            }
        }
        let Some(incoming) = &incoming else { break };
        let trap = |edge: &Edge| matches!(f.blocks[edge.block.0 as usize].term, Term::TrapExit(_));
        let next = match &block.term {
            Term::Jump(edge) => edge,
            Term::BranchIf { yes, no, .. } if trap(yes) => no,
            Term::BranchIf { yes, no, .. } if trap(no) => yes,
            #[cfg(test)]
            Term::BranchIf { no, .. } if oracle_tests::ignoring(oracle_tests::Mutant::SideExit) => no,
            _ => break,
        };
        if incoming[next.block.0 as usize] != 1 { break; }
        id = next.block;
    }
    let is_entry_save = |slot: &Slot| matches!(slot.writes.as_slice(), [site] if saves.contains(site));
    out.local_candidates = slots.iter()
        .filter(|(_, slot)| slot.offset < 0 && is_entry_save(slot))
        .map(|(&key, _)| key)
        .collect();
    if let Some(low) = out.local_candidates.iter().map(|&(offset, _)| offset).min() {
        // No other recovered access may overlap the region from the lowest spill to entry SP.
        let overlaps = |&(offset, width): &(i64, Width)| {
            offset < 0 && offset.saturating_add(i64::from(width.bits() / 8)) > low
        };
        if slots.keys().filter(|key| overlaps(key)).all(|key| out.local_candidates.contains(key)) {
            out.local_low = Some(low);
        }
    }
    if abi.call_stack_home != 0 {
        for (&key @ (offset, width), slot) in slots {
            if slot.kind == SlotKind::Local && offset >= 0 && is_entry_save(slot) {
                let end = offset.saturating_add(i64::from(width.bits().div_ceil(8)));
                let disjoint = slots.keys().all(|&other @ (o_off, o_w)| {
                    other == key
                        || o_off >= end
                        || o_off.saturating_add(i64::from(o_w.bits().div_ceil(8))) <= offset
                });
                if disjoint {
                    out.home.insert(key);
                }
            }
        }
    }
    out
}

/// Check only the payload of each late spill, without using stack contents or
/// the canary-refined CFG. The spill does not itself become a private slot.
fn saves_entry_registers<'a>(
    f: &Function, abi: &Abi<'_>, slots: impl Iterator<Item = &'a Slot>,
) -> bool {
    let mut stores = Vec::new();
    for slot in slots {
        let [Site::Inst(block, index)] = slot.writes[..] else { return false };
        // Entry-block saves already had their chance in `prologue_spills`.
        if block == BlockId(0) {
            return false;
        }
        let [_, Operand::Value(value)] = f.blocks[block.0 as usize].insts[index].args[..] else { return false };
        stores.push(value);
    }
    if stores.is_empty() {
        return true;
    }

    let mut sources = HashMap::new();
    let mut clobbers = Vec::with_capacity(f.blocks.len());
    // A larger register bank is fine; only the first 64 callee-saved registers
    // participate in this optional proof.
    let mask = |reg| abi.callee_saved.iter().take(64).position(|&r| r == reg)
        .filter(|_| reg != abi.stack_pointer).map_or(0, |i| 1u64 << i);
    for (n, block) in f.blocks.iter().enumerate() {
        let mut written = 0;
        for inst in &block.insts {
            if let Op::WriteReg(reg, _) = inst.op {
                written |= mask(reg);
            } else if let Op::ReadReg(reg, width) = inst.op {
                let still_entry = mask(reg) & !written;
                if width >= abi.pointer_width && still_entry != 0 {
                    sources.insert(inst.results[0].id, (n, still_entry));
                }
            } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                written = u64::MAX;
            }
        }
        clobbers.push(written);
    }

    // May-clobbers before block entry. Join by union: a write on even one
    // path invalidates the register there. ABI calls preserve these registers;
    // explicit call-site register writes and all host clobbers were counted above.
    let mut incoming = vec![None; f.blocks.len()];
    incoming[0] = Some(0);
    let mut work = Work { queue: VecDeque::new(), queued: vec![false; f.blocks.len()] };
    work.push(0);
    while let Some(n) = work.pop() {
        let outgoing = incoming[n].expect("queued reachable block") | clobbers[n];
        for edge in f.blocks[n].term.edges() {
            let dest = edge.block.0 as usize;
            let joined = Some(incoming[dest].unwrap_or(0) | outgoing);
            if incoming[dest] != joined {
                incoming[dest] = joined;
                work.push(dest);
            }
        }
    }

    stores.into_iter().all(|value| sources.get(&value).is_some_and(|&(n, still_entry)| {
        incoming[n].is_some_and(|before| before & still_entry == 0)
    }))
}

impl Exposure {
    // A spill in a sibling branch cannot expose a previously captured
    // return word. Include backedges, even those into the spill block.
    fn after_publication(&mut self, f: &Function) -> Vec<bool> {
        let pending = &mut self.pointer_blocks;
        let mut seen = vec![false; f.blocks.len()];
        while let Some(block) = pending.pop() {
            if std::mem::replace(&mut seen[block.0 as usize], true) { continue; }
            pending.extend(f.blocks[block.0 as usize].term.edges().map(|edge| edge.block));
        }
        seen
    }

    fn expose(&mut self, reason: ReturnRejection, site: Site) {
        self.all = true;
        self.seed.get_or_insert((reason, site));
        if let Site::Term(block) = site {
            self.term_hazards.entry(block).or_insert(reason);
        }
    }

    fn publish_arguments(&mut self, regs: &Registers, abi: &Abi<'_>, contract: FrameContract, site: Site) {
        for reg in abi.all_arg_registers_with_companions() {
            match regs.get(&reg).copied() {
                Some(Fact::Stack(address)) => match address.displacement(abi, contract) {
                    Some(offset) => {
                        if (0..i64::from(abi.pointer_width.bits() / 8)).contains(&offset) { self.argument_site.get_or_insert(site); }
                        let Site::Term(block) = site else { unreachable!() };
                        self.arguments.push((block, reg, offset));
                    }
                    None => self.expose(ReturnRejection::CallArgument, site),
                },
                Some(Fact::StackUnknown | Fact::CanaryXor(_)) => self.expose(ReturnRejection::CallArgument, site),
                _ => (),
            }
        }
    }

    fn expose_tail_home(&mut self, regs: &Registers, abi: &Abi<'_>, contract: FrameContract) {
        let floor = call_stack_floor(regs, abi, contract).unwrap_or(i64::MAX);
        self.tail_floor = Some(self.tail_floor.map_or(floor, |old| old.max(floor)));
    }

    fn alias_unowned(&mut self, contract: FrameContract, floor: Option<i64>, site: Site) {
        if contract == FrameContract::AbiPrivateLocals
            && let Some(floor) = floor
        {
            if floor > 0 { self.floor_site.get_or_insert(site); }
            self.floor = Some(self.floor.map_or(floor, |old| old.max(floor)));
        } else {
            self.expose(if floor.is_none() { ReturnRejection::StackPointerLost } else { ReturnRejection::CallFrame }, site);
        }
    }

    fn aliases(&self, slot: &Slot) -> bool {
        self.all
            || (self.unknown_store && !slot.is_private_local())
            || self.floor.is_some_and(|floor| slot.offset < floor || !slot.is_private_local())
            || (slot.offset >= 0 && slot.kind == SlotKind::Local
                && self.tail_floor.is_some_and(|floor| slot.offset < floor))
    }
}

/// Mask and value of the architectural stack pointer's known low bits.
pub(crate) fn entry_stack_bits(abi: &Abi<'_>) -> Result<(u64, u64), String> {
    let word = stack_word_width(abi)?;
    let arch_common::StackCongruence { modulus, residue } = abi.entry_stack_congruence();
    let pointer_mask = u64::MAX >> (64 - word.bits());
    if !modulus.is_power_of_two() || residue >= modulus || !modulus.is_multiple_of(abi.stack_alignment)
        || !residue.is_multiple_of(abi.stack_alignment) || u64::from(residue) > pointer_mask
    {
        return Err("invalid entry stack congruence".into());
    }
    Ok((u64::from(modulus - 1) & pointer_mask, u64::from(residue)))
}

/// Exact residues modulo the ABI entry congruence at each native-width SP read.
/// The caller must assume ABI-preserved calls, including the return adjustment.
/// Use fixed-point definitions so an exact offset on just one path is not a fact.
pub(crate) fn stack_read_residues<'a>(
    f: &'a Function,
    abi: &Abi<'_>,
) -> Result<(u64, impl Iterator<Item = (ValueId, u64)> + use<'a>), String> {
    let (mask, residue) = entry_stack_bits(abi)?;
    let read = Op::ReadReg(abi.stack_pointer, abi.pointer_width);
    let values = if mask == 0 {
        Values::new()
    } else {
        affine(f, abi, FrameContract::StrictFlatMemory, None, &mut Registers::new(), None, false)?.values
    };
    let reads = f.blocks.iter().flat_map(|b| &b.insts).filter_map(move |inst| {
        if mask != 0 && inst.op == read && let Fact::Stack(address) = values[&inst.results[0].id].fact {
            Some((inst.results[0].id, residue.wrapping_add(address.low_offset()) & mask))
        } else {
            None
        }
    });
    Ok((mask, reads))
}

struct Affine {
    values: Values,
    inputs: Vec<Option<Inputs>>,
    has_realigned_value: bool,
}

/// Recover stack slots using [`FrameContract::AbiPrivateLocals`], including
/// separately anchored locals in a proved dynamically realigned frame.
pub fn recover(f: &Function, abi: &Abi<'_>) -> Result<Frame, String> {
    recover_with_contract(f, abi, FrameContract::default())
}

/// Recover stack slots under a selected frame-isolation contract.
///
/// Affine address recovery treats calls as preserving callee-saved registers and applying the
/// ABI's return adjustment to SP at the continuation. Clobbering host effects may change any
/// register. Escaping and potentially aliased slots retain coarse reads and writes but have no
/// def-use webs.
pub fn recover_with_contract(
    f: &Function,
    abi: &Abi<'_>,
    contract: FrameContract,
) -> Result<Frame, String> {
    verify(f)?;
    recover_verified(f, abi, contract, None)
}

/// Recover a frame with the same entry-mode constraint as module analysis.
pub fn recover_at(f: &Function, abi: &Abi<'_>, contract: FrameContract, context: ContextId) -> Result<Frame, String> {
    verify(f)?;
    recover_verified(f, abi, contract, Some(context))
}

/// Recover a caller's ABI frame with additional callee register preservation.
pub fn recover_call_frame(f: &Function, abi: &Abi<'_>, context: ContextId,
    preserved: &dyn Fn(&Term, RegId) -> bool) -> Result<Frame, String> {
    verify(f)?;
    let keeps = |term: &Term, reg| reg == abi.stack_pointer || abi.callee_saved.contains(&reg) || preserved(term, reg);
    recover_inner(f, abi, FrameContract::AbiPrivateLocals, Some(context), Some(&keeps))
}

fn stack_word_width(abi: &Abi<'_>) -> Result<Width, String> {
    if abi.pointer_width.bits() > 64 {
        return Err("stack pointer width exceeds 64 bits".into());
    }
    let word = abi.pointer_displacement.word_width(abi.pointer_width);
    if !abi.stack_alignment.is_power_of_two() {
        return Err("entry stack alignment must be a power of two".into());
    }
    if matches!(abi.pointer_displacement, PointerDisplacement::SignExtended(_))
        && (word >= abi.pointer_width || word.bits() < abi.stack_alignment.trailing_zeros() as u16)
    {
        return Err("invalid signed ABI pointer word width".into());
    }
    Ok(word)
}

fn affine(
    f: &Function,
    abi: &Abi<'_>,
    contract: FrameContract,
    canary: Option<&PrologueCanary>,
    regs: &mut Registers,
    preserves: Option<&crate::value::Preserves<'_>>,
    realign: bool,
) -> Result<Affine, String> {
    let mut values = definitions(f);
    let mut has_realigned_value = false;
    let mut inputs: Vec<Option<Inputs>> = f.blocks.iter().map(|_| None).collect();
    // Entry has an implicit predecessor even when an IR edge branches back to it.
    inputs[0] = Some(Inputs {
        regs: Registers::from([(abi.stack_pointer, Fact::Stack(StackAddress::ENTRY))]),
        params: Vec::new(),
    });
    let mut work = Work {
        queue: VecDeque::new(),
        queued: vec![false; f.blocks.len()],
    };
    work.push(0);
    // Charge block visits to initial reachability, at most two losses of precision per
    // input component, or up to three notifications (including first definition) per SSA use.
    let reg_count = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|inst| matches!(inst.op, Op::WriteReg(..)))
        .count()
        .saturating_add(1)
        .min(usize::from(u16::MAX) + 1);
    let mut visits_left = f.blocks.iter().fold(0usize, |bound, b| {
        bound
            .saturating_add(1 + 2 * reg_count)
            .saturating_add(b.params.len().saturating_mul(2))
    });
    for def in values.values() {
        visits_left = visits_left.saturating_add(def.users.len().saturating_mul(3));
    }
    // First visits follow reachable edges, so dominant SSA definitions have already run.
    // After that, a register or SSA fact can only lose precision, preserving stack provenance.
    while let Some(index) = work.pop() {
        visits_left = visits_left
            .checked_sub(1)
            .ok_or("stack affine recovery iteration bound exceeded")?;
        let Some(input) = &inputs[index] else {
            continue;
        };
        let body = &f.blocks[index];
        regs.clear();
        regs.extend(input.regs.iter().map(|(&id, &fact)| (id, fact)));
        for (param, &fact) in body.params.iter().zip(&input.params) {
            work.define(&mut values, param.id, fact);
        }
        for (inst_index, inst) in body.insts.iter().enumerate() {
            if let Op::WriteReg(reg, width) = inst.op {
                write_reg(regs, reg, width, operand(&values, &inst.args[0]), abi);
            } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                regs.clear();
            } else if let Some(binding) = inst.results.first() {
                let site = Site::Inst(BlockId(index as u32), inst_index);
                let fact = result(inst, site, &values, regs, abi, RecoveryMode { contract, canary, realign });
                has_realigned_value |= matches!(fact, Fact::Stack(address) if address.realigned().is_some());
                work.define(&mut values, binding.id, fact);
                if inst.results.len() > 1 {
                    let taint = stack_taint(inst, &values);
                    for binding in &inst.results[1..] {
                        work.define(&mut values, binding.id, taint);
                    }
                }
            }
        }
        if matches!(body.term, Term::Call { .. }) {
            regs.retain(|&reg, _| preserves.map_or_else(
                || reg == abi.stack_pointer || abi.callee_saved.contains(&reg),
                |proof| proof(&body.term, reg),
            ));
            // Without proofs the ABI is assumed; a proof for SP where a return
            // pops is that the callee's returns advance it by exactly that much.
            if abi.call_return_stack_adjust != 0
                && let Some(sp) = regs.get_mut(&abi.stack_pointer)
            {
                *sp = binary(
                    Binary::Add,
                    *sp,
                    Fact::Const(abi.call_return_stack_adjust.into()),
                    0,
                    abi.pointer_width,
                    abi.stack_alignment.into(),
                )
                .unwrap_or(*sp);
            }
        }
        // If a fact is lost, the other edge becomes reachable as well. Unknown never deletes an
        // earlier contribution. Edge arguments read the source SSA values in parallel.
        let taken = match &body.term {
            Term::BranchIf { cond, .. } => match operand(&values, cond) {
                Fact::Const(bits) => Some(usize::from(bits == 0)),
                Fact::Unknown | Fact::Stack(_) | Fact::CanaryXor(_) | Fact::StackUnknown => None,
            },
            Term::Jump(_) | Term::IndirectJump { .. } | Term::Call { .. } | Term::Return(_)
            | Term::TrapExit(_) => None,
        };
        for (edge_index, edge) in body.term.edges().enumerate() {
            if taken.is_some_and(|taken| taken != edge_index) {
                continue;
            }
            let dest = edge.block.0 as usize;
            let params = edge.args.iter().map(|arg| operand(&values, arg));
            let changed = if let Some(input) = &mut inputs[dest] {
                input.merge(regs, params)
            } else {
                inputs[dest] = Some(Inputs {
                    regs: regs.clone(),
                    params: params.collect(),
                });
                true
            };
            if changed {
                work.push(dest);
            }
        }
    }
    Ok(Affine { values, inputs, has_realigned_value })
}

pub(crate) fn validate_observe_layout(
    f: &Function,
    abi: &Abi<'_>,
    layout: &ir_core::observation::ReplayLayout,
) -> Result<(), String> {
    let link_reg = match abi.return_address {
        ReturnAddress::Link { reg, .. } | ReturnAddress::Interwork { reg } => Some(reg),
        ReturnAddress::None | ReturnAddress::Stack { .. } => None,
    };
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Op::Observe(ir_core::ast::ObservationOp::WriteStatus(slot)) = inst.op {
            let carrier = layout
                .carrier(slot)
                .ok_or_else(|| format!("replay layout missing status slot {}", slot.index()))?;
            let tracked = carrier == abi.stack_pointer
                || abi.program_counter == Some(carrier)
                || link_reg == Some(carrier)
                || abi.args.contains(&carrier)
                || abi.callee_saved.contains(&carrier)
                || abi.open_call_flags.contains(&carrier)
                || f.blocks.iter().flat_map(|b| &b.insts).any(|other| {
                    matches!(other.op, Op::ReadReg(reg, _) | Op::WriteReg(reg, _) if reg == carrier)
                });
            if tracked {
                return Err(format!(
                    "replay-bound private-stack recovery cannot ignore WriteStatus({}) bound to tracked register r{}",
                    slot.index(),
                    carrier.0
                ));
            }
        }
    }
    Ok(())
}

pub(crate) fn recover_verified(
    f: &Function,
    abi: &Abi<'_>,
    contract: FrameContract,
    context: Option<ContextId>,
) -> Result<Frame, String> {
    recover_inner(f, abi, contract, context, None)
}

/// Recheck without assuming that opaque calls preserve register or spill values.
pub(crate) fn recover_with_preservation(
    f: &Function, abi: &Abi<'_>, context: ContextId, preserves: &crate::value::Preserves<'_>,
) -> Result<Frame, String> {
    recover_inner(f, abi, FrameContract::StrictFlatMemory, Some(context), Some(preserves))
}

fn detect_prologue_canary(
    f: &Function,
    abi: &Abi<'_>,
    contract: FrameContract,
    values: &Values,
) -> Option<PrologueCanary> {
    if contract != FrameContract::AbiPrivateLocals
        || f.blocks.iter().any(|b| b.term.edges().any(|e| e.block == BlockId(0)))
    {
        return None;
    }
    let mut found = None;
    let bytes = i64::from(abi.pointer_width.bits().div_ceil(8));
    for (block, body) in f.blocks.iter().enumerate() {
        for (index, inst) in body.insts.iter().enumerate() {
            let Op::WriteMem(access) = inst.op else { continue };
            let Fact::CanaryXor(key) = operand(values, &inst.args[1]) else { continue };
            if access.width != abi.pointer_width || found.is_some() { return None; }
            let Fact::Stack(slot_addr) = operand(values, &inst.args[0]) else { return None };
            let offset = slot_addr.displacement(abi, contract).filter(|&off| off <= -bytes)?;
            found = Some(PrologueCanary {
                store: Site::Inst(BlockId(block as u32), index),
                slot: (offset, access.width),
                endian: access.endian,
                key,
            });
        }
    }
    let canary = found?;
    let Site::Inst(owner, _) = canary.store else { unreachable!() };
    if owner != BlockId(0) {
        // A guarded prologue need not dominate exits that bypass it. It must
        // dominate every reload, and the store must execute at most once.
        let mut seen = vec![false; f.blocks.len()];
        let mut pending = vec![BlockId(0)];
        let mut reached = false;
        while let Some(id) = pending.pop() {
            if id == owner { reached = true; continue; }
            if std::mem::replace(&mut seen[id.0 as usize], true) { continue; }
            let body = &f.blocks[id.0 as usize];
            if body.insts.iter().any(|inst| matches!(inst.op, Op::ReadMem(_))
                && matches!(operand(values, &inst.args[0]), Fact::Stack(a)
                    if a.displacement(abi, contract) == Some(canary.slot.0))) {
                return None;
            }
            pending.extend(body.term.edges().map(|edge| edge.block));
        }
        if !reached { return None; }
        seen.fill(false);
        pending.push(owner);
        while let Some(id) = pending.pop() {
            if std::mem::replace(&mut seen[id.0 as usize], true) { continue; }
            for edge in f.blocks[id.0 as usize].term.edges() {
                if edge.block == owner { return None; }
                pending.push(edge.block);
            }
        }
    }
    Some(canary)
}

fn recover_inner(
    f: &Function, abi: &Abi<'_>, contract: FrameContract, context: Option<ContextId>,
    preserves: Option<&crate::value::Preserves<'_>>,
) -> Result<Frame, String> {
    let realign = contract == FrameContract::AbiPrivateLocals
        && abi.pointer_displacement == PointerDisplacement::Native && has_stack_return(abi);
    if realign && let Some(frame) = recover_pass(f, abi, contract, context, preserves, true, None, None)? {
        return Ok(frame);
    }
    let mut frame = recover_pass(f, abi, contract, context, preserves, false, None, None)?
        .ok_or_else(|| "stack frame recovery failed without realignment".to_owned())?;
    frame.realigned_fallback = realign;
    Ok(frame)
}

/// A frame record may save entry SP beside the link register. Do not
/// turn a reload into an affine fact. Require its only use to be the
/// terminal SP restore, and forbid any possible intervening exposure.
fn private_saved_sp(f: &Function, abi: &Abi<'_>, frame: &Frame, off: i64, exposure: &Exposure) -> bool {
    #[cfg(test)]
    if oracle_tests::ignoring(oracle_tests::Mutant::SavedSpUse) { return true; }
    if exposure.observed || exposure.pointer_site.is_some()
        || !exposure.arguments.is_empty() || exposure.floor.is_some()
        || f.blocks.iter().any(|b| matches!(b.term, Term::Call { .. }) || b.term.edges().any(|e| e.block == BlockId(0))) {
        return false;
    }
    let width = abi.pointer_width;
    let slot = &frame.slots[&(off, width)];
    // Ordinary unplaced stores are disjoint only under AbiPrivateLocals
    // and only while the saved pointer is confined to the exit restore.
    if exposure.aliases(slot) { return false; }
    let [Site::Inst(BlockId(0), save)] = slot.writes[..] else { return false };
    if frame.slots.keys().any(|&(offset, w)| (offset, w) != (off, width)
        && Span::scalar(off, width.bits()).overlaps(Span::scalar(offset, w.bits()), width)) {
        return false;
    }
    let Op::WriteMem(stored) = f.blocks[0].insts[save].op else { unreachable!() };
    let mut loads = BTreeSet::new();
    for &site in &slot.reads {
        let Site::Inst(id, index) = site else { unreachable!() };
        let block = &f.blocks[id.0 as usize];
        let load = &block.insts[index];
        if id == BlockId(0) && index <= save || !matches!(block.term, Term::IndirectJump { .. })
            || !matches!(load.op, Op::ReadMem(a) if a.endian == stored.endian) { return false; }
        loads.insert(load.results[0].id);
    }
    let uses = |op: &Operand| matches!(op, Operand::Value(v) if loads.contains(v));
    for block in &f.blocks {
        let mut restored = false;
        for inst in &block.insts {
            if restored && matches!(inst.op, Op::ReadReg(reg, _) if reg == abi.stack_pointer) { return false; }
            if inst.args.iter().any(uses) {
                if inst.op != Op::WriteReg(abi.stack_pointer, width) { return false; }
                restored = true;
            }
        }
        let mut escapes = false;
        block.term.visit_operands(|arg| escapes |= uses(arg));
        if escapes { return false; }
    }
    !loads.is_empty()
}

#[allow(clippy::too_many_arguments)]
fn recover_pass(
    f: &Function, abi: &Abi<'_>, contract: FrameContract, context: Option<ContextId>,
    preserves: Option<&crate::value::Preserves<'_>>, realign: bool,
    provisional_returns: Option<&BTreeSet<BlockId>>, loans: Option<&LinkLoans>,
) -> Result<Option<Frame>, String> {
    let word = stack_word_width(abi)?;
    let mut regs = Registers::new();
    let mut aff = affine(f, abi, contract, None, &mut regs, preserves, realign)?;
    let mut active_canary = detect_prologue_canary(f, abi, contract, &aff.values);
    if let Some(canary) = active_canary.as_ref() {
        let refined = affine(f, abi, contract, Some(canary), &mut regs, preserves, realign)?;
        if detect_prologue_canary(f, abi, contract, &refined.values) == active_canary {
            aff = refined;
        } else {
            active_canary = None;
        }
    }
    let Affine { values, inputs, has_realigned_value } = aff;
    let mut realigned = None;
    if has_realigned_value {
        for def in values.values() {
            if let Fact::Stack(address) = def.fact
                && let Some(anchor) = address.realigned()
                && realigned.replace(anchor).is_some_and(|prior| prior != anchor)
            {
                return Ok(None);
            }
        }
    }
    let frame_pointer = if let Some(anchor) = realigned {
        let Some(reg) = frame_pointer_save(f, abi, &values, anchor) else { return Ok(None); };
        Some((reg, Fact::Stack(StackAddress { offset: anchor.entry_offset, form: StackForm::Native })))
    } else {
        None
    };
    let lost_frame_pointer = |regs: &Registers| frame_pointer.is_some_and(|(reg, addr)| {
        matches!(regs.get(&abi.stack_pointer), Some(Fact::Stack(sp)) if sp.realigned().is_some())
            && regs.get(&reg) != Some(&addr)
    });

    // Emit only fixed-point facts, not provisional offsets seen on the first pass through a loop.
    let mut frame = Frame {
        contract,
        realigned_anchor: realigned,
        entry_stack: Some(EntryStack {
            reg: abi.stack_pointer,
            pointer_width: abi.pointer_width,
            alignment: abi.stack_alignment,
            word_width: (word < abi.pointer_width).then_some(word),
        }),
        ..Frame::default()
    };
    let mut exposure = Exposure::default();
    let mut saved_sp = None;
    let mut loan_calls = Vec::new();
    let publishes = |arg: &Operand| operand(&values, arg).stack_derived();
    let mut stack_at_exit = vec![None; f.blocks.len()];
    let mut skipped_indirect = Vec::new();
    for (block, (body, input)) in f.blocks.iter().zip(&inputs).enumerate() {
        let Some(input) = input else { continue };
        regs.clear();
        regs.extend(input.regs.iter().map(|(&id, &fact)| (id, fact)));
        for (index, inst) in body.insts.iter().enumerate() {
            let site = Site::Inst(BlockId(block as u32), index);
            let (access, write) = match inst.op {
                Op::ReadMem(access) => (access, false),
                Op::WriteMem(access) => (access, true),
                Op::WriteReg(reg, width) => {
                    write_reg(&mut regs, reg, width, operand(&values, &inst.args[0]), abi);
                    if frame_pointer.is_some_and(|(owner, _)| owner == reg) && lost_frame_pointer(&regs) {
                        return Ok(None);
                    }
                    continue;
                }
                // Status carriers are one-bit cells, never frame addresses.
                Op::Observe(_) => continue,
                Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => {
                    // The callback still observes machine state (e.g. in a slice
                    // rooted at this event). If it accepts the trap, TrapExit ends
                    // execution before any other instruction can see its writes.
                    let terminal_trap = matches!(inst.op, Op::Trap(_))
                        && index + 1 == body.insts.len()
                        && matches!(body.term, Term::TrapExit(_));
                    if !terminal_trap { exposure.expose(ReturnRejection::TrapOrBarrier, site); }
                    regs.clear();
                    continue;
                }
                Op::Const(_)
                | Op::Unary(_)
                | Op::Binary(_)
                | Op::Adc
                | Op::Sbb
                | Op::Select
                | Op::Extract { .. }
                | Op::Concat
                | Op::ZExt(_)
                | Op::SExt(_)
                | Op::Trunc(_)
                | Op::LaneMap { .. }
                | Op::ByteSelect
                | Op::Fp(_) => {
                    // Computing with a stack address is not an alias by itself.
                    // Its taint follows the result to an address or publication sink.
                    continue;
                }
                Op::ReadReg(..) | Op::ReadInput(..) | Op::Havoc(_) => continue,
            };
            // Lifted register flushes can commit SP before the frame pointer.
            // Require complementary anchors before any observable access.
            if lost_frame_pointer(&regs) { return Ok(None); }
            let address = operand(&values, &inst.args[0]);
            // There are no recovered object bounds, so a published or unbounded stack
            // address may alias anything. Non-stack reads do not kill reaching stores.
            let canary_store = active_canary.is_some_and(|canary| canary.store == site);
            #[cfg(test)]
            let address = if write && address == Fact::StackUnknown && oracle_tests::ignoring(oracle_tests::Mutant::InexactWrite) {
                Fact::Unknown
            } else { address };
            #[cfg(test)]
            let publishes = |arg: &Operand| !oracle_tests::ignoring(oracle_tests::Mutant::Publication) && publishes(arg);
            if !write && address == Fact::StackUnknown {
                exposure.observed = true;
            } else if matches!(address, Fact::StackUnknown | Fact::CanaryXor(_)) {
                exposure.expose(ReturnRejection::StackUnknown, site);
            } else if write && !canary_store && publishes(&inst.args[1]) {
                let payload = operand(&values, &inst.args[1]);
                if contract == FrameContract::AbiPrivateLocals && has_stack_return(abi)
                    && abi.pointer_displacement == PointerDisplacement::Native && realigned.is_none()
                    && access.width == abi.pointer_width
                    && let (Fact::Stack(dst), Fact::Stack(src)) = (address, payload)
                    && let Some(offset) = dst.displacement(abi, contract)
                    && (offset <= -i64::from(access.width.bits().div_ceil(8))
                        || owned_home_slot(abi, contract, offset, access.width))
                    && src.displacement(abi, contract).is_some_and(|p| p < 0
                        && active_canary.is_none_or(|c| p < c.slot.0))
                {
                    exposure.pointer_site.get_or_insert(site);
                    let id = BlockId(block as u32);
                    if exposure.pointer_blocks.last() != Some(&id) { exposure.pointer_blocks.push(id); }
                } else if block == 0 && contract == FrameContract::AbiPrivateLocals
                    && matches!(abi.return_address, ReturnAddress::Interwork { .. })
                    && access.width == abi.pointer_width && saved_sp.is_none()
                    && let (Fact::Stack(dst), Fact::Stack(src)) = (address, payload)
                    && src.displacement(abi, contract) == Some(0)
                    && let Some(off) = dst.displacement(abi, contract)
                    && off <= -i64::from(access.width.bits() / 8)
                {
                    saved_sp = Some((off, site));
                } else {
                    exposure.expose(if matches!(payload, Fact::CanaryXor(_)) { ReturnRejection::NonEntryCanary } else { ReturnRejection::PointerStore }, site);
                }
            }
            if let Fact::Stack(address) = address && let Some(realigned) = address.realigned() {
                let end = address.offset.checked_add(i64::from(access.width.bits().div_ceil(8)));
                if end.is_none_or(|end| end > 0) || realigned.entry_offsets(address.offset, abi.stack_alignment).is_none()
                {
                    return Ok(None);
                }
                record_slot(&mut frame.realigned_slots, address.offset, access.width, SlotKind::Local, site, write);
                continue;
            }
            let offset = if let Fact::Stack(address) = address {
                let offset = address.displacement(abi, contract);
                if offset.is_none() { exposure.expose(ReturnRejection::StackUnknown, site); }
                offset
            } else {
                None
            };
            let Some(offset) = offset else {
                if write && !exposure.all {
                    // L1 can defer the architectural SP write across ordinary stores.
                    // Only calls expose the allocation boundary to another stack user.
                    if contract == FrameContract::AbiPrivateLocals {
                        exposure.unknown_store = true;
                        frame.disjoint_writes.push(site);
                    } else {
                        exposure.expose(ReturnRejection::UnknownStore, site);
                    }
                }
                continue;
            };
            if let Some(realigned) = realigned
                && (offset < realigned.entry_offset
                    || offset.checked_add(i64::from(access.width.bits().div_ceil(8))).is_none())
            {
                return Ok(None);
            }
            let kind = if offset < 0 || owned_home_slot(abi, contract, offset, access.width) {
                SlotKind::Local
            } else {
                SlotKind::Incoming
            };
            #[cfg(test)]
            if write && access.width < abi.pointer_width && oracle_tests::ignoring(oracle_tests::Mutant::PartialWrite) {
                continue;
            }
            record_slot(&mut frame.slots, offset, access.width, kind, site, write);
        }
        if lost_frame_pointer(&regs) { return Ok(None); }
        if let Some(Fact::Stack(address)) = regs.get(&abi.stack_pointer) {
            stack_at_exit[block] = address.displacement(abi, contract);
        }
        let term = Site::Term(BlockId(block as u32));
        match &body.term {
            Term::Call {
                context, target, ..
            } => {
                if publishes(context) || publishes(target) { exposure.expose(ReturnRejection::CallTarget, term); }
                let floor = call_stack_floor(&regs, abi, contract);
                if block == 0 { frame.entry_call_contained = floor.is_some_and(|end| end <= 0); }
                if contract == FrameContract::AbiPrivateLocals {
                    let before = exposure.arguments.len();
                    exposure.publish_arguments(&regs, abi, contract, term);
                    if exposure.arguments.len() != before {
                        loan_calls.push((block, floor));
                        if let Some(sp) = stack_at_exit[block] {
                            let floor = sp.saturating_add(i64::from(abi.call_return_stack_adjust));
                            let args: Vec<_> = abi.args.iter().filter_map(|&reg| {
                                let Some(Fact::Stack(address)) = regs.get(&reg) else { return None };
                                let off = address.displacement(abi, contract)?;
                                (floor..0).contains(&off).then_some((reg, off))
                            }).collect();
                            if !args.is_empty() { frame.call_stack_arguments.insert(BlockId(block as u32), (sp, args)); }
                        }
                    }
                } else {
                    if abi.all_arg_registers_with_companions().any(|reg| regs.get(&reg).is_some_and(|fact| fact.stack_derived())) {
                        exposure.expose(ReturnRejection::CallArgument, term);
                    }
                }
                // A tail call replaces this activation, so its home area can
                // expose our home bytes even without a continuing path.
                if !is_tail_call(f, &body.term) {
                    if let Some(realigned) = realigned {
                        if let Some(floor) = floor {
                            exposure.realigned_entry_floor = Some(exposure.realigned_entry_floor.map_or(floor, |old| old.max(floor)));
                        } else if let Some(Fact::Stack(sp)) = regs.get(&abi.stack_pointer)
                            && sp.realigned() == Some(realigned)
                            && let Some(aligned_floor) = sp.offset.checked_add(i64::from(abi.call_return_stack_adjust) + i64::from(abi.call_stack_home))
                            && let Some((_, entry_floor)) = realigned.entry_offsets(aligned_floor, abi.stack_alignment)
                        {
                            exposure.realigned_floor = Some(exposure.realigned_floor.map_or(aligned_floor, |old| old.max(aligned_floor)));
                            exposure.alias_unowned(contract, Some(entry_floor), term);
                            continue;
                        } else {
                            return Ok(None);
                        }
                    }
                    exposure.alias_unowned(contract, floor, term);
                } else if has_owned_home(abi, contract) {
                    exposure.expose_tail_home(&regs, abi, contract);
                }
            }
            Term::Return(args) => {
                if args.iter().any(publishes) || abi.all_result_registers_with_companions().any(|reg| regs.get(&reg).is_some_and(|fact| fact.stack_derived())) {
                    exposure.expose(ReturnRejection::ReturnValue, term);
                }
            }
            // Machine returns are represented by indirect jumps and expose ABI result registers.
            Term::IndirectJump { context, target } => {
                if publishes(context) || publishes(target) { exposure.expose(ReturnRejection::JumpTarget, term); }
                else if abi.all_result_registers_with_companions().any(|reg| regs.get(&reg).is_some_and(|fact| fact.stack_derived())) {
                    exposure.expose(ReturnRejection::ReturnValue, term);
                }
                if has_owned_home(abi, contract) {
                    let block = BlockId(block as u32);
                    if provisional_returns.is_none_or(|returns| returns.contains(&block)) {
                        skipped_indirect.push((block, abi.all_arg_registers_with_companions()
                            .any(|reg| regs.get(&reg).is_some_and(|fact| fact.stack_derived()))));
                    } else {
                        exposure.publish_arguments(&regs, abi, contract, term);
                        exposure.expose_tail_home(&regs, abi, contract);
                    }
                }
            }
            Term::BranchIf { cond, yes, no } => {
                // A terminal fault can flush registers for the trap callback,
                // but cannot publish an address along the continuing path.
                if publishes(cond) && !terminal_trap(f, yes) && !terminal_trap(f, no) { exposure.expose(ReturnRejection::BranchCondition, term); }
            }
            Term::Jump(_) | Term::TrapExit(_) => (),
        }
    }
    // Ambiguous or published aligned pointers fall back to the original
    // entry-only analysis. It sees dynamic addresses as tainted, not disjoint.
    if realigned.is_some() && (exposure.all || !exposure.arguments.is_empty()) {
        return Ok(None);
    }
    // Published arguments taint every slot except proved prologue spills
    // strictly above all of them; otherwise every slot escapes. Where the
    // call pushes the return address, its slot at entry SP is as private as
    // a prologue spill: arguments strictly below it (or in upward-growing
    // home/incoming storage at or above `entry SP + pointer`) leave it alone,
    // and so do calls whose stack floor is not above it.
    let pointer = i64::from(abi.pointer_width.bits() / 8);
    let stack_return = matches!(abi.return_address, ReturnAddress::Stack { .. });
    let protected = (!exposure.arguments.is_empty()).then(|| prologue_spills(f, abi, &frame.slots));
    if let Some(canary) = active_canary {
        let canary_key @ (canary_off, canary_w) = canary.slot;
        let canary_bytes = i64::from(canary_w.bits() / 8);
        let single_write = frame.slots.get(&canary_key).is_some_and(|s| s.writes.len() == 1);
        let disjoint = frame.slots.keys().all(|&other @ (o_off, o_w)| {
            other == canary_key
                || o_off >= canary_off.saturating_add(canary_bytes)
                || o_off.saturating_add(i64::from(o_w.bits().div_ceil(8))) <= canary_off
        });
        let above_floor = exposure.floor.is_none_or(|floor| canary_off >= floor);
        let above_args = exposure.arguments.iter().all(|&(_, _, arg)| arg < canary_off || (stack_return && arg >= pointer));
        // A lower-local loan only protects a canary above ordinary locals.
        // MSVC can place callee-saved spills above it on conditional paths.
        let higher_locals = frame.slots.iter().filter_map(|(&key @ (offset, width), slot)| {
            (key != canary_key && offset < 0
                && offset.saturating_add(i64::from(width.bits().div_ceil(8))) > canary_off
                && !protected.as_ref().is_some_and(|p| p.local_candidates.contains(&key)))
                .then_some(slot)
        });
        // An unplaced reader could extract the raw stack-derived cookie
        // without the checked reload and cancellation above.
        if !(!exposure.observed && single_write && disjoint && above_floor && above_args
            && (!exposure.arguments.iter().any(|&(_, _, arg)| arg < canary_off)
                || saves_entry_registers(f, abi, higher_locals))) {
            exposure.expose(ReturnRejection::NonEntryCanary, canary.store);
        } else {
            // Validate the cookie independently of whole-frame escape.
            // Any alias that could invalidate its cancellation before the
            // return load is also a kill in the token-only walk.
            exposure.checked_cookie = Some(canary.store);
        }
    }
    if let Some((off, site)) = saved_sp && !exposure.all && !private_saved_sp(f, abi, &frame, off, &exposure) {
        exposure.expose(ReturnRejection::PointerStore, site);
    }
    if let Some(site) = exposure.pointer_site && !exposure.all {
        // A later unplaced store might use a reloaded and adjusted
        // pointer. Even a direct call might consume an outgoing stack
        // argument. In either case only certify loads on disjoint paths,
        // never the slot itself or a tail transfer.
        let after = exposure.after_publication(f);
        let reached = |site: &Site| matches!(site, Site::Inst(id, _) if after[id.0 as usize]);
        // First classify potential returns. Retry with every other exit
        // treated as a tail observer, even if the spill itself isn't private.
        let tail = f.blocks.iter().enumerate().any(|(i,b)| after[i] && matches!(b.term, Term::IndirectJump { .. })
            && (exposure.floor_site.is_some() || exposure.tail_floor.is_some()
                || provisional_returns.is_some_and(|returns| !returns.contains(&BlockId(i as u32)))));
        #[cfg(test)]
        let tail = tail && !oracle_tests::ignoring(oracle_tests::Mutant::TailPublication);
        let hazard = tail || frame.disjoint_writes.iter().any(reached)
            || f.blocks.iter().zip(&after).any(|(b, &seen)| seen && matches!(b.term, Term::Call { .. }));
        if hazard || !exposure.arguments.is_empty() {
            exposure.expose(ReturnRejection::PointerStore, site);
        }
    }
    if !exposure.all && !exposure.observed && !loan_calls.is_empty() && abi.pointer_displacement == PointerDisplacement::Native {
        // A call might see an alias the preceding borrower exposed. Ignore
        // any loan reachable from a prior loan, even via its own backedge.
        let mut pending = Vec::new();
        let mut seen = vec![false; f.blocks.len()];
        let follow = |n: usize, seen: &mut [bool], pending: &mut Vec<usize>| {
            for edge in f.blocks[n].term.edges() {
                let next = edge.block.0 as usize;
                if !std::mem::replace(&mut seen[next], true) { pending.push(next); }
            }
        };
        for &(call, _) in &loan_calls { follow(call, &mut seen, &mut pending); }
        while let Some(n) = pending.pop() { follow(n, &mut seen, &mut pending); }
        frame.out_loans.extend(loan_calls.into_iter().filter_map(|(call, floor)| {
            (!seen[call]).then_some((BlockId(call as u32), floor?))
        }));
    }
    let local_spills = protected.as_ref().and_then(|p| {
        let low = p.local_low?;
        exposure.arguments.iter().all(|&(_, _, offset)| offset < low || (stack_return && offset >= pointer)).then_some(&p.local_candidates)
    });
    let home_spills = protected.as_ref().and_then(|p| {
        (!p.home.is_empty() && exposure.arguments.iter().all(|&(_, _, offset)| offset < 0)).then_some(&p.home)
    });
    let return_slot = (contract == FrameContract::AbiPrivateLocals && stack_return
        && exposure.arguments.iter().all(|&(_, _, offset)| offset < 0 || offset >= pointer)).then_some((0, abi.pointer_width));
    if !exposure.arguments.is_empty() && local_spills.is_none() && home_spills.is_none() && return_slot.is_none() {
        exposure.all = true;
        if let Some(site) = exposure.argument_site { exposure.seed.get_or_insert((ReturnRejection::CallArgument, site)); }
    }
    if stack_return {
        frame.return_escape = exposure.seed.or_else(|| exposure.argument_site.map(|s| (ReturnRejection::CallArgument, s)))
            .or_else(|| exposure.floor_site.map(|s| (ReturnRejection::CallFrame, s)));
        frame.return_slot_rejection = if exposure.seed.is_some_and(|(reason, _)| reason == ReturnRejection::CallArgument) || !exposure.all && exposure.argument_site.is_some() {
            Some(ReturnRejection::ArgumentConflict)
        } else if exposure.all { Some(ReturnRejection::EscapingReturnSlot) }
        else if exposure.floor_site.is_some() { Some(ReturnRejection::FloorAboveSlot) }
        else { None };
    }
    for (key, slot) in &mut frame.slots {
        // Keep a verified canary slot itself escaping so `mem2reg` never folds away
        // a runtime stack-protector load.
        if active_canary.is_some_and(|canary| canary.slot == *key) {
            slot.lifetime = SlotLifetime::Escaping;
            continue;
        }
        let returned = Some(*key) == return_slot && slot.kind == SlotKind::Incoming;
        let kept_spill = local_spills.is_some_and(|s| s.contains(key)) || home_spills.is_some_and(|s| s.contains(key));
        let argument = !exposure.arguments.is_empty() && !returned && !kept_spill;
        // A call made with SP above entry SP lets its callee's frame cover the slot.
        let clobbered = if returned {
            exposure.all || exposure.floor.is_some_and(|floor| key.0 < floor)
        } else {
            exposure.aliases(slot)
        };
        if argument || clobbered || !returned && exposure.pointer_site.is_some() {
            slot.lifetime = SlotLifetime::Escaping;
        }
    }
    if let Some(realigned) = realigned {
        for slot in frame.realigned_slots.values_mut() {
            let (low, _) = realigned.entry_offsets(slot.offset, abi.stack_alignment).expect("checked realigned slot");
            if exposure.realigned_floor.is_some_and(|floor| slot.offset < floor)
                || exposure.realigned_entry_floor.is_some_and(|floor| low < floor)
            {
                slot.lifetime = SlotLifetime::Escaping;
            }
        }
        mark_overlaps(&mut frame.realigned_slots, abi.pointer_width);
    }
    if !exposure.all {
        let width = if contract == FrameContract::AbiPrivateLocals {
            word
        } else {
            abi.pointer_width
        };
        mark_overlaps(&mut frame.slots, width);
    }
    if stack_return && frame.return_slot_rejection.is_none()
        && frame.slots.get(&(0, abi.pointer_width)).is_some_and(|s| s.lifetime == SlotLifetime::Escaping) {
        frame.return_slot_rejection = Some(if return_slot.is_some() { ReturnRejection::Overlap } else { ReturnRejection::EscapingReturnSlot });
    }
    frame.scoped = webs::split(f, &frame)?;
    // The callee of a tail call returns through the entry return slot: nothing
    // this frame wrote, published or let a callee's frame cover may be there,
    // whether or not this frame ever touched it itself.
    // A reloaded pointer spill can reach an indirect tail callee as an
    // untracked argument even if no ordinary call follows the spill.
    frame.return_slot_intact = stack_return && !exposure.all && exposure.pointer_site.is_none()
        && exposure.floor.is_none_or(|floor| floor <= 0)
        && frame.slots.iter().all(|(&(offset, width), slot)| {
            offset >= pointer || offset.saturating_add(i64::from(width.bits().div_ceil(8))) <= 0
                || slot.writes.is_empty() && slot.lifetime == SlotLifetime::NonEscaping
        });
    let reachable = |n: usize| realigned.is_none() || inputs[n].is_some();
    let captures = if contract == FrameContract::AbiPrivateLocals && realigned.is_none()
        && (active_canary.is_none() || exposure.checked_cookie.is_some()) && saved_sp.is_none()
        && f.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. }))
        && frame.slots.values().any(|s| s.lifetime == SlotLifetime::Escaping && !s.reads.is_empty()
            && if stack_return { s.offset == 0 } else { s.offset < 0 && !s.writes.is_empty() })
    {
        let protected = protected.or_else(|| (!stack_return).then(|| prologue_spills(f, abi, &frame.slots)));
        token::captures(f, abi, &values, &frame, &exposure, protected.as_ref(), &stack_at_exit, loans)
    } else { BTreeMap::new() };
    returns::classify(f, abi, context, &stack_at_exit, &mut frame, preserves, reachable, &captures);
    if exposure.observed {
        // The webs above prove reaching *writes* for returns and restores
        // only. An indexed reader can see any store, including a save, so
        // no client may eliminate one or hide its register dependencies.
        frame.scoped.clear();
        frame.save_reads.clear();
        frame.restore_writes.clear();
        for slot in frame.slots.values_mut().chain(frame.realigned_slots.values_mut()) {
            slot.lifetime = SlotLifetime::Escaping;
        }
    }
    // Prove returns before treating other indirect exits as tail transfers.
    // The added exposures can invalidate the shared entry return slot, so
    // a return skipped on the next pass must still have a proof on that pass.
    let has_private_home = !skipped_indirect.is_empty()
        && frame.slots.values().any(|slot| slot.offset >= 0 && slot.is_private_local());
    let unproved_exit = exposure.pointer_site.is_some() && !exposure.all
        && f.blocks.iter().enumerate().any(|(i,b)| {
            let id = BlockId(i as u32);
            matches!(b.term,Term::IndirectJump { .. }) && !frame.machine_returns.contains_key(&id)
                && provisional_returns.is_none_or(|prior| prior.contains(&id))
        });
    if unproved_exit || skipped_indirect.iter().any(|&(block, publishes)| {
        !frame.machine_returns.contains_key(&block)
            && (publishes || has_private_home)
    }) {
        let returns = frame.machine_returns.keys().copied()
            .filter(|block| provisional_returns.is_none_or(|prior| prior.contains(block)))
            .collect();
        return recover_pass(f, abi, contract, context, preserves, realign, Some(&returns), loans);
    }
    let mut exits = f.blocks.iter().enumerate().filter(|&(n, b)| {
        let block = BlockId(n as u32);
        matches!(b.term, Term::Return(_)) || frame.machine_returns.contains_key(&block) || frame.fixed_returns.contains_key(&block)
    }).map(|(n, _)| stack_at_exit[n]);
    frame.exit_sp = exits.next().flatten().filter(|&first| exits.all(|sp| sp == Some(first)));
    // No realigned facts escape recovery unless every reachable return
    // comes back through the entry slot, with the original frame register.
    if let Some((reg, _)) = frame_pointer
        && (frame.exit_sp != Some(i64::from(abi.call_return_stack_adjust))
            || !frame.preserved_registers.contains(&reg)
            || f.blocks.iter().enumerate().any(|(n, block)| {
                inputs[n].is_some() && matches!(block.term, Term::Return(_) | Term::IndirectJump { .. })
                    && !frame.machine_returns.contains_key(&BlockId(n as u32))
            }))
    {
        return Ok(None);
    }
    Ok(Some(frame))
}

/// Canonicalization can keep the pre-alignment SP entirely in SSA, eliding
/// the physical frame-pointer assignment and its later read. Identify that
/// register by the native-width prologue save at the alignment boundary.
fn frame_pointer_save(f: &Function, abi: &Abi<'_>, values: &Values, anchor: RealignedAnchor) -> Option<RegId> {
    if f.blocks.iter().flat_map(|b| b.term.edges()).any(|edge| edge.block == BlockId(0)) {
        return None;
    }
    let body = &f.blocks[0].insts;
    let address = Fact::Stack(StackAddress { offset: anchor.entry_offset, form: StackForm::Native });
    let (index, store) = body.iter().take_while(|inst| MemoryContract::Normal.register_effect(&inst.op) != RegisterEffect::Clobber)
        .enumerate().find(|(_, inst)| {
            matches!(inst.op, Op::WriteMem(access) if access.width == abi.pointer_width)
                && operand(values, &inst.args[0]) == address
        })?;
    let Operand::Value(saved) = store.args[1] else { return None; };
    let entry = &body[..index];
    let (index, reg) = entry.iter().enumerate().find_map(|(i, inst)| {
        let Op::ReadReg(reg, width) = inst.op else { return None; };
        (inst.results[0].id == saved && width == abi.pointer_width).then_some((i, reg))
    })?;
    (reg != abi.stack_pointer && abi.callee_saved.contains(&reg)
        && !entry[..index].iter().any(|inst| matches!(inst.op, Op::WriteReg(dst, _) if dst == reg)))
        .then_some(reg)
}

fn record_slot(slots: &mut BTreeMap<(i64, Width), Slot>, offset: i64, width: Width, kind: SlotKind, site: Site, write: bool) {
    let slot = slots.entry((offset, width)).or_insert_with(|| Slot {
        offset, width, kind,
        lifetime: SlotLifetime::NonEscaping, reads: Vec::new(), writes: Vec::new(),
    });
    if write { &mut slot.writes } else { &mut slot.reads }.push(site);
}

/// A call whose continuation only returns from the function: the callee of a
/// discovered tail call runs in place of this function's own return.
pub(crate) fn is_tail_call(f: &Function, term: &Term) -> bool {
    matches!(term, Term::Call { continuation, .. } if f.blocks.get(continuation.block.0 as usize)
        .is_some_and(|resume| resume.insts.is_empty() && matches!(resume.term, Term::Return(ref values) if values.is_empty())))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verified_requests_report_stack_return_evidence_and_distinct_refusals() -> Result<(), String> {
        let proved = ReturnVerdict::ProvedMachineReturn(ReturnEvidence {
            transfer: MachineReturn { scratch: None },
            contract: FrameContract::StrictFlatMemory,
            exit_sp: Some(8),
            entry_slot_intact: true,
        });
        for (pop, context, expected) in [
            (8, 0, proved),
            (0, 0, ReturnVerdict::Refused(FrameRefusalReason::WrongExitSp)),
            (8, 1, ReturnVerdict::Refused(FrameRefusalReason::WrongContext)),
        ] {
            let f = ir_core::text::parse(&format!("fn @stack_return() -> () {{
              entry:
                %sp: bv64 = read_reg[4, bv64]
                %target: bv64 = read_mem[bv64, le, align=8] %sp
                %next: bv64 = add %sp, {pop}:bv64
                write_reg[4, bv64] %next
                indirect_jump {context}:bv32, %target
            }}"))?;
            let verified = VerifiedFunction::verify(&f).map_err(|error| error.to_string())?;
            let request = FrameRequest::new(&verified, &arch_common::abi::SYSV, FrameContract::StrictFlatMemory);
            assert_eq!(evaluate_return(request, BlockId(0)), expected);
        }
        Ok(())
    }

    #[test]
    fn conditional_interworking_return_remains_open() -> Result<(), String> {
        let f = ir_core::text::parse("fn @thumb_return() -> () {
          entry:
            %lr: bv32 = read_reg[14, bv32]
            %target: bv32 = and %lr, 0xfffffffe:bv32
            indirect_jump 1:bv32, %target
        }")?;
        let verified = VerifiedFunction::verify(&f).map_err(|error| error.to_string())?;
        let request = FrameRequest::new(&verified, &arch_common::abi::AAPCS, FrameContract::default());
        assert_eq!(evaluate_return(request.at_context(arch_common::registers::gba::THUMB), BlockId(0)),
            ReturnVerdict::Open(FrameFrontier::ConditionalLinkBit(true)));
        Ok(())
    }

    #[test]
    fn realigned_slot_bounds_cover_each_entry_residue_without_crossing_the_partition() {
        for entry_offset in [-16, -13, -8] {
            let anchor = RealignedAnchor { entry_offset, alignment: 32 };
            let starts = (0..32i64).step_by(8).map(|sp| ((sp + entry_offset) & -32) - 8 - sp);
            let (low, high) = anchor.entry_offsets(-8, 8).expect("bounded slot");
            let exact = starts.collect::<BTreeSet<_>>();
            assert_eq!(exact, (low..=high).step_by(8).collect());
            assert!(high + 8 <= entry_offset);
            assert_eq!(anchor.entry_offsets(i64::MIN, 8), None);
        }
    }

    #[test]
    fn indirect_tail_exposes_incoming_home() -> Result<(), String> {
        for before_jump in ["", "%lower: bv64 = sub %sp, 40:bv64\n\
            write_reg[4, bv64] %lower\nwrite_reg[1, bv64] %home"] {
            let f = ir_core::text::parse(&format!("fn @tail() -> () {{
              entry:
                %sp: bv64 = read_reg[4, bv64]
                %home: bv64 = add %sp, 16:bv64
                write_mem[bv64, le, align=1] %home, 42:bv64
                %value: bv64 = read_mem[bv64, le, align=1] %home
                write_reg[0, bv64] %value
                %target: bv64 = read_reg[2, bv64]
                {before_jump}
                indirect_jump 0:bv32, %target
            }}"))?;
            let frame = recover(&f, &arch_common::abi::WIN64)?;
            assert_eq!(frame.slots[&(16, Width::B64)].lifetime, SlotLifetime::Escaping);
            assert!(!frame.scoped.iter().any(|web| web.offset == 16));
        }
        Ok(())
    }

    #[test]
    fn o32_argument_home_is_incoming() -> Result<(), String> {
        let f = ir_core::text::parse("fn @home() -> () {
          entry:
            %sp: bv64 = read_reg[29, bv64]
            %last: bv64 = add %sp, 12:bv64
            write_mem[bv32, be, align=1] %sp, 1:bv32
            write_mem[bv32, be, align=1] %last, 2:bv32
            ret
        }")?;
        let frame = recover(&f, &arch_common::abi::O32)?;
        for offset in [0, 12] {
            assert_eq!(frame.slots[&(offset, Width::B32)].kind, SlotKind::Incoming);
        }
        Ok(())
    }

    #[test]
    fn replay_write_status_rejects_tracked_abi_carrier() -> Result<(), String> {
        use ir_core::ast::{Block, Inst, ObservationOp, Operand};
        use ir_core::observation::{ReplayLayout, StatusBinding, StatusSlot};
        let slot = StatusSlot::new(0).map_err(|e| e.to_string())?;
        let f = Function {
            name: "status_sp".into(),
            params: vec![],
            returns: vec![],
            blocks: vec![Block {
                params: vec![],
                insts: vec![Inst {
                    results: vec![],
                    op: Op::Observe(ObservationOp::WriteStatus(slot)),
                    args: vec![Operand::Imm(ir_core::ast::Bits::from_u64(Width::B1, 1))],
                }],
                term: Term::Return(vec![]),
            }],
        };
        let bad_layout = ReplayLayout::new([StatusBinding::new(slot, arch_common::abi::SYSV.stack_pointer)], [])
            .map_err(|e| e.to_string())?;
        let err = validate_observe_layout(&f, &arch_common::abi::SYSV, &bad_layout)
            .expect_err("WriteStatus on SP must be rejected");
        assert!(err.contains("WriteStatus(0)"), "unexpected error: {err}");
        let ok_layout = ReplayLayout::new([StatusBinding::new(slot, RegId(200))], [])
            .map_err(|e| e.to_string())?;
        validate_observe_layout(&f, &arch_common::abi::SYSV, &ok_layout)?;
        Ok(())
    }
}

