//! Original ABI cut points. Fixed two-argument profiles and symbolic disjoint
//! I/O profiles both keep non-environment live-ins as residual inputs. Neither
//! permits splicing a different total length into the prefix reaching the cut.
use crate::{
    compare::{DisjointIoDomain, io_span},
    equiv::relational::io,
    proof::{AttemptBudget, Exhaustion, Peaks, Work},
    receipt::{MachineKind, Program},
};
use arch_common::registers::x86;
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

/// Host callbacks may replace the register bank; havoc has no preservation
/// contract. Neither can establish an ABI register role across a cut.
pub(super) fn implicit_clobber(op: &Op) -> bool {
    matches!(
        op,
        Op::Barrier(_)
            | Op::DeviceRead(..)
            | Op::DeviceWrite(..)
            | Op::Havoc(_)
            | Op::Trap(_)
    )
}

/// Include every predecessor path and backedge, but not exit-only epilogues.
/// Both verified ownership forms provide the same predecessor iterator.
pub(super) fn reaching_blocks<I: Iterator<Item = BlockId>>(
    blocks: usize,
    roots: impl IntoIterator<Item = BlockId>,
    predecessors: impl Fn(BlockId) -> I,
) -> impl Iterator<Item = BlockId> {
    let mut seen = vec![false; blocks];
    let mut pending: Vec<_> = roots.into_iter().collect();
    std::iter::from_fn(move || {
        while let Some(block) = pending.pop() {
            if !std::mem::replace(&mut seen[block.0 as usize], true) {
                pending.extend(predecessors(block));
                return Some(block);
            }
        }
        None
    })
}

/// The verified recurrent window, ABI argument locations and register live-ins.
#[derive(Debug)]
pub struct ContinuationInterface<'a> {
    pub(super) program: &'a Program,
    pub(super) cut: BlockId,
    pub(super) memory: ContinuationMemory<'a>,
    pub(super) domain: Option<DisjointIoDomain>,
    pub(super) abi: &'static arch_common::Abi<'static>,
    pub(super) history: BTreeMap<RegId, Width>,
    pub(super) written_before_cut: BTreeSet<RegId>,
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
        Self::recover_with(program, at, memory, None, suffix_limit, budget)
    }

    /// The concrete placements are an inhabitation witness, not fixed inputs
    /// to the symbolic finish. Only the depth below the return slot is fixed.
    /// The remaining length may be below the entry minimum after a prefix.
    pub fn recover_io(
        program: &'a Program,
        at: Address,
        memory: ContinuationMemory<'a>,
        output: u64,
        domain: DisjointIoDomain,
        suffix_limit: u16,
        budget: &mut AttemptBudget,
    ) -> Result<Self, FinishError> {
        Self::recover_with(
            program,
            at,
            memory,
            Some((domain, output)),
            suffix_limit,
            budget,
        )
    }

    fn recover_with(
        program: &'a Program,
        at: Address,
        memory: ContinuationMemory<'a>,
        io: Option<(DisjointIoDomain, u64)>,
        suffix_limit: u16,
        budget: &mut AttemptBudget,
    ) -> Result<Self, FinishError> {
        let abi = program.stack_abi().ok_or(FinishError::InvalidCut)?;
        if program.machine() != MachineKind::X86SysVElf64 || program.specialized() {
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
        let mut written_before_cut = BTreeSet::new();
        if let Some((domain, output)) = io {
            let span = |base, len| io_span(base, len).map_err(|_| FinishError::InvalidLayout);
            let low = memory
                .return_slot
                .checked_sub(domain.stack_bytes())
                .ok_or(FinishError::InvalidLayout)?;
            let frame = span(low, domain.stack_bytes() + 8)?;
            let out = span(output, DisjointIoDomain::OUTPUT_CAPACITY.into())?;
            if memory.padding != PaddingPolicy::NoExtraReads
                || memory.return_slot % 16 != 8
                || memory.return_slot.checked_add(8).is_none()
                || !x86::canonical(memory.return_pc)
                || !(low..=memory.return_slot).contains(&memory.stack_pointer)
                || domain
                    .max_len()
                    .is_some_and(|max| u64::from(suffix_limit) > max)
                || out.overlaps(frame)
            {
                return Err(FinishError::InvalidLayout);
            }
            let input = (suffix_limit != 0)
                .then(|| span(memory.cursor, suffix_limit.into()))
                .transpose()?;
            if input.is_some_and(|s| s.overlaps(out) || s.overlaps(frame)) {
                return Err(FinishError::InvalidLayout);
            }
            let mut last = None;
            for &(base, bytes) in memory.readonly {
                let image = span(base, bytes.len() as u64)?;
                if last.is_some_and(|end| base <= end)
                    || input.is_some_and(|s| s.overlaps(image))
                    || image.overlaps(frame)
                    || image.overlaps(out)
                {
                    return Err(FinishError::InvalidLayout);
                }
                last = Some(base + (image.size() - 1));
            }
            // Only untouched saved cells can be identified with the original
            // entry. Include loop-carried writes, not just the first prefix.
            for id in reaching_blocks(blocks.len(), [cut], |b| {
                original.predecessors(b).expect("verified block")
            }) {
                let block = &blocks[id.0 as usize];
                budget.reserve(
                    Work {
                        checker_work: block.insts.len() as u64 + 1,
                        ..Work::default()
                    },
                    Peaks::default(),
                )?;
                if matches!(block.term, ir_core::ast::Term::Call { .. }) {
                    return Err(FinishError::Unsupported(Site::Term(id)));
                }
                for (index, inst) in block.insts.iter().enumerate() {
                    if implicit_clobber(&inst.op) {
                        return Err(FinishError::Unsupported(Site::Inst(id, index)));
                    }
                    if let Op::WriteReg(reg, _) = inst.op
                        && io::preserved(reg)
                    {
                        written_before_cut.insert(reg);
                    }
                }
            }
        } else {
            memory.validate(suffix_limit)?;
        }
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
                    current.extend([abi.results[0], abi.stack_pointer]);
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
        let domain = io.map(|(domain, _)| domain);
        for reg in [abi.args[0], abi.args[1], abi.stack_pointer]
            .into_iter()
            .chain(domain.map(DisjointIoDomain::output_pointer))
        {
            let used = cells.remove(&reg);
            if (domain.is_none() && (!used || original.reg_width(reg).is_none()))
                || original
                    .reg_width(reg)
                    .is_some_and(|w| w != abi.pointer_width)
            {
                return Err(FinishError::InvalidCut);
            }
        }
        if domain.is_some() {
            // A write that kills an incoming value still owes restoration.
            cells.extend(
                abi.callee_saved
                    .iter()
                    .copied()
                    .chain([x86::DF, x86::MXCSR])
                    .filter(|&r| io::preserved(r) && original.reg_width(r).is_some()),
            );
        }
        for &reg in cells.iter() {
            let width = original
                .reg_width(reg)
                .or_else(|| domain.and_then(|_| x86::BANK.width(reg)))
                .ok_or(FinishError::InvalidCut)?;
            history.insert(reg, width);
        }
        Ok(Self {
            program,
            cut,
            memory,
            domain,
            abi,
            history,
            written_before_cut,
            order,
            suffix_limit,
        })
    }

    pub fn cut(&self) -> BlockId {
        self.cut
    }
    pub fn cursor(&self) -> RegId {
        self.abi.args[0]
    }
    pub fn remaining(&self) -> RegId {
        self.abi.args[1]
    }
    pub fn output_pointer(&self) -> Option<RegId> {
        self.domain.map(DisjointIoDomain::output_pointer)
    }
    pub fn domain(&self) -> Option<DisjointIoDomain> {
        self.domain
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
