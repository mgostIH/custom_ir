//! Original SysV `(pointer, length) -> int` cut points. A continuation has a
//! fixed memory placement, not a license to splice a different total length
//! into the prefix that reached it. All non-environment live registers are
//! independent residual inputs (including any cached end pointer).
use crate::{
    proof::{AttemptBudget, Exhaustion, Peaks, Work},
    receipt::{MachineKind, Program},
};
use arch_common::{abi::SYSV, registers::x86};
use ir_core::{
    ast::{BlockId, Op, RegId, Width},
    provenance::{Address, Site, SiteOrigin},
};
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ExtraByteTreatment {
    /// A property of the caller's object, not an assumption about general RAM.
    Zero,
    /// Fresh bytes. Certification requires independence of the observation.
    Arbitrary,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PaddingPolicy {
    NoExtraReads,
    /// Private stack storage at the cut SP. The machine must initialize it;
    /// this never expands the readable extent of the input object.
    OwnedZeroedScratch {
        bytes: u16,
    },
    CallerProvided {
        readable_after_end: u16,
        treatment: ExtraByteTreatment,
    },
}

impl PaddingPolicy {
    fn extra(self) -> u16 {
        match self {
            Self::CallerProvided {
                readable_after_end, ..
            } => readable_after_end,
            Self::NoExtraReads | Self::OwnedZeroedScratch { .. } => 0,
        }
    }

    pub fn allows_input_read(self, logical_len: usize, offset: usize, bytes: usize) -> bool {
        let Some(end) = offset.checked_add(bytes) else {
            return false;
        };
        logical_len
            .checked_add(self.extra().into())
            .is_some_and(|available| end <= available)
    }

    pub(super) fn scratch(self) -> u16 {
        match self {
            Self::OwnedZeroedScratch { bytes } => bytes,
            Self::NoExtraReads | Self::CallerProvided { .. } => 0,
        }
    }
}

#[derive(Clone, Copy, Debug)]
pub struct ContinuationMemory<'a> {
    /// First suffix byte. Even an unaligned base is allowed.
    pub cursor: u64,
    pub stack_pointer: u64,
    /// Original call's return word. Never writable by the harness.
    pub return_slot: u64,
    pub return_pc: u64,
    /// Immutable, concrete runtime data, not a static-dispatch projection.
    pub readonly: &'a [(u64, &'a [u8])],
    pub padding: PaddingPolicy,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum FinishError {
    InvalidCut,
    InvalidLayout,
    InvalidAccess(Site),
    Unsupported(Site),
    UndefinedTerminal,
    DependsOnExtraInput,
    SuffixLimit { requested: usize, limit: u16 },
    CycleLimit(BlockId),
    Exhausted(Exhaustion),
    Solver(sat_smt::Reason),
}

impl From<Exhaustion> for FinishError {
    fn from(error: Exhaustion) -> Self {
        Self::Exhausted(error)
    }
}

// The exclusive end must be representable. A range cannot jump across the
// noncanonical hole, even if both endpoints happen to be canonical.
pub(super) fn end(base: u64, bytes: u64) -> Option<u64> {
    let past = base.checked_add(bytes)?;
    let last = past.saturating_sub(1).max(base);
    (x86::canonical(base) && x86::canonical(last) && base >> 47 == last >> 47).then_some(past)
}

impl ContinuationMemory<'_> {
    fn validate(self, limit: u16) -> Result<(), FinishError> {
        let invalid = FinishError::InvalidLayout;
        let input_end = end(
            self.cursor,
            u64::from(limit) + u64::from(self.padding.extra()),
        )
        .ok_or(invalid.clone())?;
        let scratch_end =
            end(self.stack_pointer, self.padding.scratch().into()).ok_or(invalid.clone())?;
        let stack_end = end(self.return_slot, 8).ok_or(invalid.clone())?;
        // Half-open intersection is empty even for a cursor *inside* the
        // other object when neither a suffix nor caller padding is present.
        let overlaps_input = |start: u64, stop: u64| self.cursor.max(start) < input_end.min(stop);
        if self.return_slot % 16 != 8
            || scratch_end > self.return_slot
            || !x86::canonical(self.return_pc)
            || overlaps_input(self.stack_pointer, stack_end)
        {
            return Err(invalid);
        }
        let mut previous_end = 0;
        for &(start, span) in self.readonly {
            let stop = end(start, span.len() as u64).ok_or(invalid.clone())?;
            if start < previous_end
                || overlaps_input(start, stop)
                || (start < stack_end && self.stack_pointer < stop)
            {
                return Err(invalid);
            }
            previous_end = stop;
        }
        Ok(())
    }
}

/// The verified recurrent window and its exact register live-ins. Only SP
/// and the input placement are frozen. Length is supplied by each profile.
#[derive(Debug)]
pub struct ContinuationInterface<'a> {
    pub(super) program: &'a Program,
    pub(super) cut: BlockId,
    pub(super) memory: ContinuationMemory<'a>,
    pub(super) history: BTreeMap<RegId, Width>,
    pub(super) order: Vec<usize>,
    pub(super) suffix_limit: u16,
}

impl<'a> ContinuationInterface<'a> {
    /// Resolve the original window's local block zero, never a later guard,
    /// fault block or optimized descendant with the same instruction bytes.
    pub fn locate(program: &Program, at: Address) -> Result<BlockId, FinishError> {
        let machine = program.machine_body().ok_or(FinishError::InvalidCut)?;
        let original = program.original();
        let cut = original.reverse_postorder().iter().copied().find(|&block| {
            matches!(machine.provenance.origin(Site::Term(block)), SiteOrigin::Original(origin)
                if origin.window_address == at && origin.original_local_site == Site::Term(BlockId(0)))
        }).ok_or(FinishError::InvalidCut)?;
        let mut preds = original.predecessors(cut).ok_or(FinishError::InvalidCut)?;
        if !preds.any(|pred| original.dominates(cut, pred))
            || !original.function().blocks[cut.0 as usize].params.is_empty()
            || original
                .block_live_ins(cut)
                .is_none_or(|live| !live.is_empty())
        {
            return Err(FinishError::InvalidCut);
        }
        Ok(cut)
    }

    pub fn recover(
        program: &'a Program,
        at: Address,
        memory: ContinuationMemory<'a>,
        suffix_limit: u16,
        budget: &mut AttemptBudget,
    ) -> Result<Self, FinishError> {
        if program.machine() != MachineKind::X86SysVElf64
            || program.specialized()
            || program.stack_abi().is_none()
        {
            return Err(FinishError::InvalidCut);
        }
        let original = program.original();
        let blocks = &original.function().blocks;
        budget.reserve(
            Work {
                checker_work: (blocks.len() + memory.readonly.len()) as u64,
                ..Work::default()
            },
            Peaks::default(),
        )?;
        let cut = Self::locate(program, at)?;
        memory.validate(suffix_limit)?;
        // Backwards may-liveness. Across a back edge a later write must not
        // hide a read on another path. A register definition kills only its
        // own cell; packed and partial writes already have explicit L0 reads.
        let mut live = vec![BTreeSet::new(); blocks.len()];
        let mut order = vec![0; blocks.len()];
        loop {
            let mut changed = false;
            for (rank, &block) in original.reverse_postorder().iter().enumerate().rev() {
                let index = block.0 as usize;
                order[index] = rank;
                let body = &blocks[index];
                budget.reserve(
                    Work {
                        checker_work: body.insts.len() as u64 + 1,
                        ..Work::default()
                    },
                    Peaks::default(),
                )?;
                let mut current = BTreeSet::new();
                for edge in body.term.edges() {
                    current.extend(&live[edge.block.0 as usize]);
                }
                if matches!(body.term, ir_core::ast::Term::IndirectJump { .. }) {
                    current.extend([SYSV.results[0], x86::RSP]);
                }
                for inst in body.insts.iter().rev() {
                    if let Op::ReadReg(reg, _) = inst.op {
                        current.insert(reg);
                    }
                    if let Op::WriteReg(reg, _) = inst.op {
                        current.remove(&reg);
                    }
                }
                if live[index] != current {
                    live[index] = current;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        let mut history = BTreeMap::new();
        let cells = &mut live[cut.0 as usize];
        for reg in [SYSV.args[0], SYSV.args[1], x86::RSP] {
            if !cells.remove(&reg) || original.reg_width(reg) != Some(Width::B64) {
                return Err(FinishError::InvalidCut);
            }
        }
        for &reg in cells.iter() {
            history.insert(reg, original.reg_width(reg).ok_or(FinishError::InvalidCut)?);
        }
        Ok(Self {
            program,
            cut,
            memory,
            history,
            order,
            suffix_limit,
        })
    }

    pub fn cut(&self) -> BlockId {
        self.cut
    }
    pub fn cursor(&self) -> RegId {
        SYSV.args[0]
    }
    pub fn remaining(&self) -> RegId {
        SYSV.args[1]
    }
    pub fn history(&self) -> &BTreeMap<RegId, Width> {
        &self.history
    }
    pub fn memory(&self) -> ContinuationMemory<'a> {
        self.memory
    }
    pub fn suffix_limit(&self) -> u16 {
        self.suffix_limit
    }
}
