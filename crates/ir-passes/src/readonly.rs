use std::{borrow::Cow, collections::{BTreeMap, HashMap, HashSet}};

use ir_core::{
    MemoryContract,
    ast::*,
    provenance::{Provenance, Site},
    verify::verify,
};

/// Produce an independent L1 view specialized to caller-supplied immutable bytes.
/// Every successful read in a supplied range must agree with the byte image for
/// the lifetime of the view. Do not supply RAM, MMIO, protected BIOS, save-bus or
/// cartridge peripheral windows. Address aliases must be supplied explicitly.
///
/// Only naturally aligned, IR-aligned reads wholly inside a single slice qualify.
/// In particular an unaligned ARM7 word is **not** interpreted as four sequential
/// bytes at the CPU's effective address. The original memory event is retained:
/// host callbacks, faults and trace ordering are observable even when uses of the
/// loaded word become constants. Neither the source nor its provenance is edited.
/// Empty ranges are ignored; overlapping or address-wrapping ranges are rejected.
pub fn fold_readonly_memory(l1: &Function, ranges: &[(u64, &[u8])]) -> Result<Function, String> {
    fold(l1, ranges, |_| {})
}

/// Also report surviving read sites whose bound value was actually substituted
/// at a use. A cast, edge argument or pure computation is as much a use as a
/// register write. The returned sites index the output view, not its source.
pub fn fold_readonly_memory_with_sites(
    l1: &Function,
    ranges: &[(u64, &[u8])],
) -> Result<(Function, Vec<Site>), String> {
    let mut replaced = HashSet::new();
    let view = fold(l1, ranges, |id| {
        replaced.insert(id);
    })?;
    let mut sites = Vec::new();
    for (b, block) in view.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate() {
            if matches!(inst.op, Op::ReadMem(_)) && replaced.contains(&inst.results[0].id) {
                sites.push(Site::Inst(BlockId(b as u32), i));
            }
        }
    }
    Ok((view, sites))
}

fn fold(
    l1: &Function,
    ranges: &[(u64, &[u8])],
    substituted: impl FnMut(ValueId),
) -> Result<Function, String> {
    verify(l1)?;
    let image = ReadOnlyImage::new(ranges)?;
    let mut view = l1.clone();
    if !image.ranges.is_empty() {
        super::simplify::simplify_with_reads(
            &mut view,
            |addr, access| image.read(addr, access),
            substituted,
        )?;
        verify(&view)?;
    }
    Ok(view)
}

/// Validated caller-provided immutable byte ranges. See [`fold_readonly_memory`]
/// for the memory contract. Sorting and validation are shared by all reads.
pub struct ReadOnlyImage<'a> {
    ranges: Cow<'a, [(u64, &'a [u8])]>,
    admits: Option<&'a (dyn Fn(u64, u64) -> bool + Sync)>,
    track_writes: bool,
}

impl<'a> ReadOnlyImage<'a> {
    pub fn new(ranges: &'a [(u64, &'a [u8])]) -> Result<Self, String> {
        let ordered = if ranges.iter().all(|(_, bytes)| !bytes.is_empty())
            && ranges.is_sorted_by_key(|&(base, _)| base)
        {
            Cow::Borrowed(ranges)
        } else {
            let mut v: Vec<_> = ranges
                .iter()
                .copied()
                .filter(|(_, b)| !b.is_empty())
                .collect();
            v.sort_unstable_by_key(|&(base, _)| base);
            Cow::Owned(v)
        };
        let mut previous_end = None;
        for &(base, bytes) in ordered.iter() {
            if previous_end.is_some_and(|last| base <= last) {
                return Err(format!("overlapping read-only range at {base:#x}"));
            }
            previous_end = Some(
                base.checked_add((bytes.len() - 1) as u64)
                    .ok_or("read-only range crosses the address space")?,
            );
        }
        Ok(Self { ranges: ordered, admits: None, track_writes: false })
    }

    /// Retain the read identity behind folded pointer commits in split
    /// image views without changing canonical code or constant propagation.
    pub fn track_folded_writes(mut self) -> Self {
        self.track_writes = true;
        self
    }

    /// Apply loader constraints to the entire word before substituting a
    /// constant. A contiguous byte mapping may span several loader sections.
    pub fn restrict_reads(mut self, admits: &'a (dyn Fn(u64, u64) -> bool + Sync)) -> Self {
        self.admits = Some(admits);
        self
    }

    /// Whether there are no immutable bytes in this image.
    pub fn is_empty(&self) -> bool {
        self.ranges.is_empty()
    }

    /// The nonempty, disjoint ranges in address order.
    pub fn ranges(&self) -> &[(u64, &'a [u8])] {
        &self.ranges
    }

    /// The complete validated load, in memory order. Wide copies can
    /// consume individual words without rematerializing the whole value.
    pub fn read_bytes(&self, addr: u64, access: Access) -> Option<&'a [u8]> {
        let count = u64::from(access.width.bits() / 8);
        if count == 0 || !addr.is_multiple_of(count) || !addr.is_multiple_of(u64::from(access.align)) {
            return None;
        }
        let i = self.ranges
            .partition_point(|&(base, _)| base <= addr)
            .checked_sub(1)?;
        let (base, image) = self.ranges[i];
        let offset = usize::try_from(addr - base).ok()?;
        let bytes = image.get(offset..)?.get(..count as usize)?;
        if self.admits.is_some_and(|admits| !admits(addr, count)) { return None; }
        Some(bytes)
    }

    pub fn read(&self, addr: u64, access: Access) -> Option<Bits> {
        let bytes = self.read_bytes(addr,access)?;
        Some(match access.endian {
            Endian::Little => Bits::from_le_bytes(access.width, bytes),
            Endian::Big => Bits::from_be_bytes(access.width, bytes),
        })
    }
}

/// Source locations for unchanged events and terminators in the canonicalized
/// output. Synthetic and rewritten pure operations are unmapped.
pub struct ViewSources {
    pub provenance: Provenance,
    pub terminators: Vec<BlockId>,
    /// Canonical transfers depending on immutable substitutions, including
    /// control flow that may have selected a particular reaching definition.
    pub readonly_transfers: HashSet<BlockId>,
    /// Commits of a read result which became an immediate. The read event
    /// survives specialization; its SSA ID, not its value, identifies it.
    pub folded_writes: BTreeMap<Site, ValueId>,
}

pub(super) struct BlockOrigin {
    pub entry: BlockId,
    pub term: BlockId,
    pub events: Vec<Site>,
    pub writes: Vec<Option<ValueId>>,
}

pub(super) fn tracked_event(op: &Op) -> bool {
    !op.is_total_pure() && !matches!(op, Op::ReadReg(..) | Op::WriteReg(..))
}

/// Promote registers and specialize immutable reads in an owned analysis copy,
/// remapping exact source sites through block removal and fusion. Register
/// accesses are not tracked events here: the reads nothing uses are dropped.
pub fn canonicalize_with_sources(
    f: &mut Function,
    source: &Provenance,
    image: &ReadOnlyImage<'_>,
) -> Result<ViewSources, String> {
    canonicalize_registers(f, source, image, MemoryContract::Normal, false)
}

/// Canonicalization for executable residuals whose faulting accesses expose
/// the architectural register snapshot as well as the original source PC.
pub fn canonicalize_faults_with_sources(
    f: &mut Function,
    source: &Provenance,
    image: &ReadOnlyImage<'_>,
) -> Result<ViewSources, String> {
    canonicalize_registers(f, source, image, MemoryContract::PreciseFaults, false)
}

/// Like [`canonicalize_with_sources`], but also commit register values at local
/// terminators so an intermediate observer can resolve the reaching value.
pub fn canonicalize_observing_registers_with_sources(
    f: &mut Function,
    source: &Provenance,
    image: &ReadOnlyImage<'_>,
) -> Result<ViewSources, String> {
    canonicalize_registers(f, source, image, MemoryContract::Normal, true)
}

fn canonicalize_registers(
    f: &mut Function,
    source: &Provenance,
    image: &ReadOnlyImage<'_>,
    contract: MemoryContract,
    observe_terminators: bool,
) -> Result<ViewSources, String> {
    transform_with_sources(
        f, source, Some(contract),
        |f| super::promote::registers(f, contract, observe_terminators),
        (!image.is_empty()).then_some(image),
    )
}

/// Saturation changes the number and order of pure instructions, but not the
/// block, order or identity of host events. Keep those witnesses through the
/// subsequent cleanup. Never transfer an old instruction index to a new DAG.
pub fn saturate_with_fact_sources(
    f: &mut Function,
    source: &Provenance,
    facts: &std::collections::HashMap<ValueId, super::KnownBits>,
) -> Result<ViewSources, String> {
    saturate_with_pack_sources(f, source, facts, super::saturate::RulePacks::CORE)
}

/// Preserve the same event/exit witnesses when using an opt-in rewrite pack.
pub fn saturate_with_pack_sources(
    f: &mut Function,
    source: &Provenance,
    facts: &std::collections::HashMap<ValueId, super::KnownBits>,
    packs: super::saturate::RulePacks,
) -> Result<ViewSources, String> {
    transform_with_sources(f, source, None,
        |f| super::saturate::saturate_with_packs(f, facts, packs).map(drop), None)
}

/// Opt-in compiler/ISA presentation pass. The cleanup's dominator-scoped value
/// numbering also shares identical total expressions separated by an event or region limit.
pub fn clean_with_pack_sources(
    f: &mut Function,
    source: &Provenance,
    facts: &std::collections::HashMap<ValueId, super::KnownBits>,
    packs: super::saturate::RulePacks,
) -> Result<ViewSources, String> {
    transform_with_sources(f, source, None,
        |f| super::saturate::saturate_with_packs(f, facts, packs).map(drop), None)
}

/// Clean up dead address computations and unused phis after a promotion whose
/// caller already remapped the surviving events. No further axioms or rewrites.
pub fn cleanup_with_sources(f: &mut Function, source: &Provenance) -> Result<ViewSources, String> {
    transform_with_sources(f, source, None, |_| Ok(()), None)
}

/// Capture def-use arcs *after* register promotion, before any substitution
/// can erase a data dependency. The simplifier reports the IDs it actually
/// substitutes. Only read results among them seed the forward closure. Edge
/// arguments feed their particular phi, never every value in the successor.
#[derive(Default)]
struct TransferUses {
    reads: HashSet<ValueId>,
    arcs: Vec<(ValueId, ValueId)>,
    transfers: Vec<(ValueId, BlockId)>,
    conditions: Vec<ValueId>,
}

impl TransferUses {
    fn capture(f: &Function) -> Self {
        let mut uses = Self::default();
        for (i, block) in f.blocks.iter().enumerate() {
            if let Term::Call { target, context, .. } | Term::IndirectJump { target, context } = &block.term {
                for operand in [target, context] {
                    if let Operand::Value(id) = operand { uses.transfers.push((*id, BlockId(i as u32))); }
                }
            }
        }
        if uses.transfers.is_empty() { return uses; }
        for block in &f.blocks {
            for inst in &block.insts {
                if matches!(inst.op, Op::ReadMem(_)) { uses.reads.insert(inst.results[0].id); }
                for arg in &inst.args {
                    if let Operand::Value(id) = arg { uses.arcs.extend(inst.results.iter().map(|r| (*id, r.id))); }
                }
            }
            if let Term::BranchIf { cond: Operand::Value(id), .. } = block.term {
                uses.conditions.push(id);
            }
            for edge in block.term.edges() {
                for (arg, param) in edge.args.iter().zip(&f.blocks[edge.block.0 as usize].params) {
                    if let Operand::Value(id) = arg { uses.arcs.push((*id, param.id)); }
                }
            }
        }
        uses
    }

    fn affected(mut self, mut pending: Vec<ValueId>) -> HashSet<BlockId> {
        if pending.is_empty() { return HashSet::new(); }
        self.arcs.sort_unstable();
        let mut seen = HashSet::new();
        while let Some(id) = pending.pop() {
            if !seen.insert(id) { continue; }
            let start = self.arcs.partition_point(|&(from, _)| from < id);
            pending.extend(self.arcs[start..].iter().take_while(|&&(from, _)| from == id).map(|&(_, to)| to));
        }
        // A folded edge can select a constant phi input without any SSA arc
        // from the condition to the transfer. Conservatively retain the premise
        // on every computed transfer in this view, including fused successors.
        let control = self.conditions.iter().any(|id| seen.contains(id));
        self.transfers.into_iter().filter_map(|(id, block)| (control || seen.contains(&id)).then_some(block)).collect()
    }
}

/// Register promotion carries values across machine windows on edges. Follow
/// only identity parameters: an immediate on even one input, or two distinct
/// inputs which merely fold to the same bits, cannot prove a binding read.
fn read_commits(f: &Function, reads: &HashSet<ValueId>, origins: &mut [BlockOrigin]) {
    let mut inputs = HashMap::new();
    for edge in f.blocks.iter().flat_map(|b| b.term.edges()) {
        for (arg,param) in edge.args.iter().zip(&f.blocks[edge.block.0 as usize].params) {
            if param.width != Width::B64 { continue; }
            let source = match arg {
                Operand::Value(id) => Some(*id),
                Operand::Imm(_) => None,
            };
            let first = inputs.entry(param.id).or_insert(source);
            if *first != source { *first = None; }
        }
    }
    let mut path = Vec::new();
    let mut read = |inst: &Inst| {
        let Operand::Value(mut id) = *inst.args.last()? else { return None };
        // Mark visited before following an edge to reject cycles. Compress
        // both hits and failures so the total walk is linear.
        let result = loop {
            if reads.contains(&id) { break Some(id); }
            let Some(next) = inputs.get_mut(&id).and_then(Option::take) else { break None };
            path.push(id);
            id = next;
        };
        for param in path.drain(..) { inputs.insert(param,result); }
        result
    };
    for (origin,block) in origins.iter_mut().zip(&f.blocks) {
        origin.writes.extend(block.insts.iter().filter(|inst| pointer_commit(&inst.op)).map(&mut read));
    }
}

fn pointer_commit(op: &Op) -> bool {
    matches!(op, Op::WriteReg(_, Width::B64) | Op::WriteMem(Access {width:Width::B64,..}))
}

/// Promotion reorders register commits and deletes redundant reads. Track
/// surviving reads by their stable SSA result, not by event order: an
/// unbound register or invalid status bit faults at the original read PC.
fn transform_with_sources(
    f: &mut Function,
    source: &Provenance,
    promotion: Option<MemoryContract>,
    transform: impl FnOnce(&mut Function) -> Result<(), String>,
    image: Option<&ReadOnlyImage<'_>>,
) -> Result<ViewSources, String> {
    verify(f)?;
    let keep = |op: &Op| match promotion {
        Some(MemoryContract::PreciseFaults) => tracked_event(op) || crate::specialize::use_check(op),
        Some(MemoryContract::Normal) => tracked_event(op),
        None => !op.is_total_pure(),
    };
    let precise_read = |op: &Op| promotion == Some(MemoryContract::PreciseFaults) && matches!(op, Op::ReadReg(..));
    let mut reads = HashMap::new();
    let mut origins: Vec<_> = f.blocks.iter().enumerate().map(|(index, block)| {
        let term = BlockId(index as u32);
        let events = block.insts.iter().enumerate()
            .filter(|&(index, inst)| {
                if precise_read(&inst.op) && let Some(bundle) = source.get(&Site::Inst(term, index)) {
                    reads.insert(inst.results[0].id, bundle);
                }
                keep(&inst.op)
            })
            .map(|(index, _)| Site::Inst(term, index))
            .collect();
        BlockOrigin { entry: term, term, events, writes: Vec::new() }
    }).collect();
    transform(f)?;
    let mut uses = image.map_or_else(TransferUses::default, |_| TransferUses::capture(f));
    // Capture only direct payload uses, after register promotion but
    // before arithmetic and equal-valued immediates become inseparable.
    // Writes survive simplification in order, even across block fusion.
    let track = image.is_some_and(|im| im.track_writes) && !uses.reads.is_empty();
    if track { read_commits(f, &uses.reads, &mut origins); }
    let mut substituted = Vec::new();
    super::simplify::simplify_tracked(
        f,
        |addr, access| image?.read(addr, access),
        |id| if uses.reads.remove(&id) { substituted.push(id); },
        Some(&mut origins),
        None,
    )?;
    let affected = uses.affected(substituted);
    let mut readonly_transfers = HashSet::new();
    if let Some(contract) = promotion {
        super::promote::drop_unused_reads(f, contract);
    }
    verify(f)?;
    if origins.len() != f.blocks.len() {
        return Err("analysis view lost block origins".into());
    }

    let mut provenance = Provenance::new();
    let mut terminators = Vec::with_capacity(origins.len());
    let mut folded_writes = BTreeMap::new();
    for (index, (block, origin)) in f.blocks.iter().zip(origins).enumerate() {
        let id = BlockId(index as u32);
        let mut writes = origin.writes.into_iter();
        let mut events = origin.events.into_iter();
        for (index, inst) in block.insts.iter().enumerate() {
            if track && pointer_commit(&inst.op)
                && let Some(read) = writes.next().ok_or("analysis view lost a write origin")?
                && matches!(inst.args.last(), Some(Operand::Imm(_))) {
                folded_writes.insert(Site::Inst(id,index),read);
            }
            if keep(&inst.op)
                && let Some(bundle) = source.get(&events.next().ok_or("analysis view lost an event origin")?)
            {
                provenance.insert(Site::Inst(id, index), bundle.clone());
            } else if precise_read(&inst.op) && let Some(&bundle) = reads.get(&inst.results[0].id) {
                provenance.insert(Site::Inst(id, index), bundle.clone());
            }
        }
        if events.next().is_some() {
            return Err("analysis view retained a stale event origin".into());
        }
        if let Some(bundle) = source.get(&Site::Term(origin.term)) {
            provenance.insert(Site::Term(id), bundle.clone());
        }
        if affected.contains(&origin.term) { readonly_transfers.insert(id); }
        terminators.push(origin.term);
    }
    Ok(ViewSources { provenance, terminators, readonly_transfers, folded_writes })
}
