use super::*;
use discover::DirectCallSite;
use std::cell::OnceCell;

#[derive(Clone, Copy, Debug)]
pub enum OpenControlReason {
    DirectReentry(DirectCallSite),
    SyntheticExit(BlockId),
    IndirectCall(BlockId),
    OpaqueCall(DirectCallSite),
    ReceiptWithoutClosedControl(BlockId),
    UnresolvedJump(BlockId),
    FrameRecoveryFailed,
    MissingMachineProvenance,
}

#[derive(Clone, Copy, Debug)]
pub struct ControlIssue {
    pub kind: OpenControlReason,
    pub block: Option<BlockId>,
    pub source: Option<Address>,
    pub call: Option<DirectCallSite>,
}

impl ControlIssue {
    fn name(self) -> &'static str {
        use OpenControlReason::*;
        match self.kind {
            DirectReentry(_) => "direct_reentry",
            SyntheticExit(_) => "synthetic_exit",
            IndirectCall(_) => "indirect_call",
            OpaqueCall(_) => "opaque_call",
            ReceiptWithoutClosedControl(_) => "receipt_without_closed_control",
            UnresolvedJump(_) => "unresolved_jump",
            FrameRecoveryFailed => "frame_recovery_failed",
            MissingMachineProvenance => "missing_machine_provenance",
        }
    }
    pub fn reason(self) -> &'static str {
        use OpenControlReason::*;
        match self.kind {
            DirectReentry(_) => "direct call into retained code",
            SyntheticExit(_) => "synthetic lift exit",
            IndirectCall(_) => "unresolved indirect call",
            OpaqueCall(_) => "opaque direct call may re-enter retained code",
            ReceiptWithoutClosedControl(_) => "receipt has no transitive control proof excluding re-entry",
            UnresolvedJump(_) => "unresolved indirect jump",
            FrameRecoveryFailed => "strict frame recovery failed",
            MissingMachineProvenance => "missing machine provenance",
        }
    }
    pub(super) fn record(self) -> Value {
        json!({"kind":self.name(),"block":self.block.map(|b|b.0),"source":self.source.map(ir_analysis::Pc::from),
            "machine_target":self.call.map(|c|ir_analysis::Pc::from(c.original_target)),
            "linked_target":self.call.map(|c|ir_analysis::Pc::from(c.linked_target))})
    }
}

impl std::fmt::Display for ControlIssue {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "open CFG: {}", self.reason())?;
        if let Some(source) = self.source {
            write!(out, " at {:#x}/ctx{}", source.pc, source.context.0)?;
        } else if let Some(block) = self.block {
            write!(out, " at bb{}", block.0)?;
        }
        if let Some(call) = self.call {
            write!(
                out,
                " (machine target {:#x}/ctx{}",
                call.original_target.pc, call.original_target.context.0
            )?;
            if call.original_target != call.linked_target {
                write!(
                    out,
                    ", linked target {:#x}/ctx{}",
                    call.linked_target.pc, call.linked_target.context.0
                )?;
            }
            write!(out, ")")?;
        }
        Ok(())
    }
}

#[derive(Clone, Debug)]
pub enum Premise {
    MatchedCallee {
        block: BlockId,
        call: DirectCallSite,
        returns: Vec<(RegId, AbsVal)>,
    },
    CallerRanges(Vec<(RegId, AbsVal)>),
    PrivateStack,
    DefaultMxcsr,
}

impl Premise {
    /// Canonical receipt-domain premise identity when one exists.
    pub fn premise_id(&self) -> Option<ir_sat::receipt::PremiseId> {
        match self {
            Self::DefaultMxcsr => Some(ir_sat::receipt::PremiseId::default_mxcsr()),
            Self::MatchedCallee { .. } | Self::CallerRanges(_) | Self::PrivateStack => None,
        }
    }
}

pub(super) type PremiseSet = Vec<Premise>;

pub(super) struct ControlInventory {
    pub reentry: Option<DirectCallSite>,
    pub redirected: Vec<DirectCallSite>,
    pub windows: Vec<(Address, u64)>,
    strict: OnceCell<Result<Frame, String>>,
}

impl ControlInventory {
    pub fn new(reentry: Option<DirectCallSite>, redirected: Vec<DirectCallSite>, windows: Vec<(Address, u64)>) -> Self {
        Self {
            reentry,
            redirected,
            windows,
            strict: OnceCell::new(),
        }
    }
    fn admits(&self, address: Address) -> bool {
        self.windows
            .iter()
            .any(|&(first, last)| first.context == address.context && (first.pc..=last).contains(&address.pc))
    }
}

pub fn machine_return(frame: &Frame, block: BlockId) -> bool {
    frame.machine_returns.contains_key(&block)
}

impl MachineSubject<'_> {
    pub(super) fn return_frame(&self) -> Result<&Frame, &str> {
        if let Some(frame) = self.prepared.frame() {
            return Ok(frame);
        }
        self.control
            .strict
            .get_or_init(|| {
                ir_analysis::frame::recover_at(
                    self.prepared.function(),
                    self.image.abi(),
                    FrameContract::StrictFlatMemory,
                    self.entry.expect("machine entry").context,
                )
            })
            .as_ref()
            .map_err(String::as_str)
    }
    pub fn control_issue(&self) -> Option<ControlIssue> {
        assess_control(self).issue()
    }

    pub(super) fn call_site(&self, id: BlockId, target: Address) -> Option<DirectCallSite> {
        let source = self.provenance.get(&Site::Term(id))?.first()?.address;
        if let Some(binding) = self.calls.as_ref().and_then(|calls| calls.site(id)) {
            let key = binding.invocation().site();
            return (source == key.source && target == key.linked_target).then_some(DirectCallSite {
                source,
                original_target: key.machine_target,
                linked_target: key.linked_target,
            });
        }
        Some(
            self.control
                .redirected
                .iter()
                .find(|call| call.source == source && call.linked_target == target)
                .copied()
                .unwrap_or(DirectCallSite {
                    source,
                    original_target: target,
                    linked_target: target,
                }),
        )
    }
}

pub(super) enum ControlAssessment<'a> {
    Standalone,
    Closed(&'a SubjectOwner),
    Conditional(&'a SubjectOwner, &'a [Premise]),
    Open(ControlIssue),
}
impl ControlAssessment<'_> {
    pub fn issue(&self) -> Option<ControlIssue> {
        match self {
            Self::Open(issue) => Some(*issue),
            Self::Standalone | Self::Closed(_) | Self::Conditional(..) => None,
        }
    }
}

/// Consult the pre-canonicalization windows before considering any call
/// contract. A matched return or a receipt cannot waive direct re-entry.
pub(super) fn assess_control<'a>(s: &'a MachineSubject<'_>) -> ControlAssessment<'a> {
    use ControlAssessment::*;
    use OpenControlReason::*;
    let blocks = &s.prepared.function().blocks;
    let issue = |kind, block: Option<BlockId>, call: Option<DirectCallSite>| {
        let source = call.map(|c| c.source).or_else(|| {
            let id = block?;
            s.provenance
                .get(&Site::Term(id))
                .and_then(|b| b.last())
                .or_else(|| {
                    let last = blocks.get(id.0 as usize)?.insts.len().checked_sub(1)?;
                    s.provenance.get(&Site::Inst(id, last)).and_then(|b| b.last())
                })
                .map(|inst| inst.address)
        });
        Open(ControlIssue {
            kind,
            block,
            source,
            call,
        })
    };
    if let Some(call) = s.control.reentry {
        return issue(DirectReentry(call), None, Some(call));
    }
    if s.provenance.is_empty() {
        return issue(MissingMachineProvenance, None, None);
    }
    for (n, b) in blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if ir_sat::prune::synthetic_exit(b) {
            return issue(SyntheticExit(id), Some(id), None);
        }
        if !matches!(b.term, Term::Call { .. }) {
            continue;
        }
        let Some(target) = destination(&b.term) else {
            return issue(IndirectCall(id), Some(id), None);
        };
        let Some(call) = s.call_site(id, target) else {
            return issue(MissingMachineProvenance, Some(id), None);
        };
        if s.control.admits(call.original_target) || s.control.admits(call.linked_target) {
            return issue(DirectReentry(call), Some(id), Some(call));
        }
        if let Some(binding) = s.calls.as_ref().and_then(|p| p.site(id)) {
            if matches!(binding.control(), ir_sat::receipt::ControlEffect::Closed(_)) {
                continue;
            }
            return issue(ReceiptWithoutClosedControl(id), Some(id), Some(call));
        }
        if !s.premises.iter().any(|p| matches!(p, Premise::MatchedCallee { block, call:c, .. }
            if *block == id && c.source == call.source && c.original_target == call.original_target && c.linked_target == target)) {
            return issue(OpaqueCall(call),Some(id),Some(call));
        }
    }
    for (n, b) in blocks.iter().enumerate() {
        if !matches!(b.term, Term::IndirectJump { .. }) {
            continue;
        }
        let id = BlockId(n as u32);
        let Ok(frame) = s.return_frame() else {
            return issue(FrameRecoveryFailed, Some(id), None);
        };
        if !machine_return(frame, id) {
            return issue(UnresolvedJump(id), Some(id), None);
        }
    }
    if s.premises.is_empty() {
        Closed(&s.owner)
    } else {
        Conditional(&s.owner, &s.premises)
    }
}
