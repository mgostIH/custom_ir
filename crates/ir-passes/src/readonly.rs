use std::{borrow::Cow, collections::{BTreeMap, HashMap, HashSet}};

use ir_core::{
    observation::{Addressing, CommitPoint, IoPolicy, ObservationContract, ReadPolicy},
    ast::*,
    provenance::{Provenance, Site},
    verify::verify,
};

use crate::{SiteMap, SiteStatus, TransformedBody, VerifiedBody};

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
        Self::validate(Cow::Borrowed(ranges))
    }

    /// Keep a loader's span inventory without copying the mapped bytes.
    pub fn from_owned(ranges: Vec<(u64, &'a [u8])>) -> Result<Self, String> {
        Self::validate(Cow::Owned(ranges))
    }

    fn validate(mut ordered: Cow<'a, [(u64, &'a [u8])]>) -> Result<Self, String> {
        if ordered.iter().any(|(_, bytes)| bytes.is_empty()) {
            ordered.to_mut().retain(|(_, bytes)| !bytes.is_empty());
        }
        if !ordered.is_sorted_by_key(|&(base, _)| base) {
            ordered.to_mut().sort_unstable_by_key(|&(base, _)| base);
        }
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

/// Canonicalization and correspondence of surviving definitions, events and
/// terminators. A site need not have machine bytes to have a correspondence.
pub struct Canonicalization {
    pub transformed: TransformedBody,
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

/// Promote registers and specialize immutable reads, remapping source sites.
/// Instruction stepping keeps every architectural effect at its original phase.
pub fn canonicalize(input: VerifiedBody, image: &ReadOnlyImage<'_>) -> Result<Canonicalization, super::PassError> {
    let immutable = !image.is_empty() && input.observation().addressing() == Addressing::Flat
        && input.observation().io() == IoPolicy::Ordinary;
    transform_with_sources(input, true, super::promote::registers, immutable.then_some(image))
}

/// Saturation changes the number and order of pure instructions, but not the
/// identity of host events. Keep those witnesses through the subsequent cleanup.
pub fn saturate_with_fact_sources(
    input: VerifiedBody, facts: &HashMap<ValueId, super::KnownBits>,
) -> Result<Canonicalization, String> {
    saturate_with_pack_sources(input, facts, super::saturate::RulePacks::CORE)
}

pub fn saturate_with_pack_sources(
    input: VerifiedBody, facts: &HashMap<ValueId, super::KnownBits>, packs: super::saturate::RulePacks,
) -> Result<Canonicalization, String> {
    transform_with_sources(input, false,
        |f, _| super::saturate::saturate_with_packs(f, facts, packs).map(drop), None)
}

pub fn cleanup_with_sources(input: VerifiedBody) -> Result<Canonicalization, String> {
    transform_with_sources(input, false, |_, _| Ok(()), None)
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
    input: VerifiedBody,
    promotion: bool,
    transform: impl FnOnce(&mut Function, &ObservationContract) -> Result<(), String>,
    image: Option<&ReadOnlyImage<'_>>,
) -> Result<Canonicalization, String> {
    if input.observation().commits() == CommitPoint::Instruction {
        let sites = SiteMap::identity(input.function());
        let terminators = (0..input.verified().block_count()).map(|i| BlockId(i as u32)).collect();
        return Ok(Canonicalization {
            transformed: TransformedBody { body: input, sites }, terminators,
            readonly_transfers: HashSet::new(), folded_writes: BTreeMap::new(),
        });
    }
    transform_borrowed(&input, promotion, transform, image)
}

pub(super) fn transform_borrowed(
    input: &VerifiedBody,
    promotion: bool,
    transform: impl FnOnce(&mut Function, &ObservationContract) -> Result<(), String>,
    image: Option<&ReadOnlyImage<'_>>,
) -> Result<Canonicalization, String> {
    let original = input.function();
    let observation = input.observation();
    let source = input.provenance();
    // Compare the final definitions and edges against the input, not against
    // their position or the presence of a machine-byte witness.
    let mut function = original.clone();
    let f = &mut function;
    let keep = |op: &Op| if promotion { tracked_event(op) } else { !op.is_total_pure() };
    let precise_read = |op: &Op| promotion && observation.reads() == ReadPolicy::Fallible && matches!(op, Op::ReadReg(..));
    let mut definitions = HashMap::new();
    let reserved = original.params.iter().chain(original.blocks.iter().flat_map(|b| {
        b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))
    })).map(|r| r.id).collect();
    let mut sites = SiteMap::elided(original);
    let mut origins: Vec<_> = f.blocks.iter().enumerate().map(|(index, block)| {
        let term = BlockId(index as u32);
        let events = block.insts.iter().enumerate()
            .filter(|&(index, inst)| {
                if inst.op.is_total_pure() || precise_read(&inst.op) {
                    definitions.extend(inst.results.iter().map(|r| (r.id, Site::Inst(term, index))));
                }
                keep(&inst.op)
            })
            .map(|(index, _)| Site::Inst(term, index))
            .collect();
        BlockOrigin { entry: term, term, events, writes: Vec::new() }
    }).collect();
    transform(f, observation)?;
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
        |id| {
            if uses.reads.remove(&id) { substituted.push(id); }
            if let Some(&site) = definitions.get(&id) { sites.record(site, SiteStatus::Folded); }
        },
        Some(&mut origins),
        Some(&reserved),
    )?;
    let affected = uses.affected(substituted);
    let mut readonly_transfers = HashSet::new();
    if promotion { super::promote::drop_unused_reads(f, observation); }
    if origins.len() != f.blocks.len() {
        return Err("analysis view lost block origins".into());
    }

    let mut provenance = Provenance::new();
    let new_to_old: Vec<_> = origins.iter().map(|o| o.entry).collect();
    let mut record = |from, to, unchanged| {
        sites.record(from, SiteStatus::retained(to, unchanged));
        provenance.copy_site(source, from, to);
    };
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
            let from = if keep(&inst.op) {
                Some(events.next().ok_or("analysis view lost an event origin")?)
            } else {
                // A reduced multi-result operation can keep any one of its original IDs.
                inst.results.iter().find_map(|r| definitions.get(&r.id).copied())
            };
            if let Some(from) = from {
                record(from, Site::Inst(id, index), super::correspondence::instruction(original, from) == inst);
            }
        }
        if events.next().is_some() {
            return Err("analysis view retained a stale event origin".into());
        }
        let old = &original.blocks[origin.term.0 as usize].term;
        record(Site::Term(origin.term), Site::Term(id), super::correspondence::same_terminator(old, &block.term, &new_to_old));
        if affected.contains(&origin.term) { readonly_transfers.insert(id); }
        terminators.push(origin.term);
    }
    let body = VerifiedBody::new(function, provenance, observation)?;
    Ok(Canonicalization { transformed: TransformedBody { body, sites }, terminators, readonly_transfers, folded_writes })
}
