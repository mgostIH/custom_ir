//! Static transport for a single-threaded, ordinary RAM machine. Only the
//! projection constructor runs the solver. Lookups consume immutable originals,
//! an admitted trace bound, and the actual installed generation on this route.
use super::*;
use ir_analysis::{
    codeptr::flow::{self, Body, Path},
    frame::{FrameContract, ReturnEvidence, ReturnVerdict, recover_with_contract},
};
use ir_core::ast::{Binary, Endian, Width};
use std::{num::NonZeroU64, ops::Range};

#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub struct FrameKey {
    pub image: Key<ImageTag>,
    pub mapping: Key<MapTag>,
    pub entry: Address,
    pub body: Key<BodyTag>,
    pub abi: Key<AbiTag>,
    pub host: Key<SemanticsTag>,
}

/// Coordinates are proposals, not authority. All are compared against the
/// original lifted owner, factory, storage provider and callee below.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ObjectIdentity {
    pub owner: Address,
    pub definition: BlockId,
    pub register: RegId,
    pub factory: Address,
    pub generation: BlockId,
    pub source: Address,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProtectedCell {
    pub root: ObjectIdentity,
    pub displacement: i64,
    pub bytes: NonZeroU64,
}
#[derive(Debug)]
pub struct ActualBindings<'a> {
    pub site: BlockId,
    pub source: Address,
    pub target: Address,
    pub arguments: &'a [(RegId, Path)],
}
/// Bound to this exact inventory of originals. A section is a storage extent,
/// not a heap allocation inferred from an observed write or a caller's slice.
pub struct SeparationBasis<'a> {
    frames: &'a CheckedFrames,
    image: Range<i128>,
    writable: Vec<(u64, &'a [u8])>,
}
impl<'a> SeparationBasis<'a> {
    pub fn frames(&self) -> &'a CheckedFrames { self.frames }
    pub fn writable(&self) -> &[(u64, &'a [u8])] { &self.writable }
}
pub struct PreservationRequest<'a> {
    pub protected: &'a [ProtectedCell],
    pub bindings: ActualBindings<'a>,
    pub basis: &'a SeparationBasis<'a>,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, Ord, PartialOrd)]
pub enum PreservationRefusal {
    UnavailableProof,
    Subject,
    Control,
    Guard,
    UnknownGeneration,
    UnknownActual,
    Extent,
    Arithmetic,
    Overlap,
    Stack,
    Retirement,
    Capture,
    Register,
    Observation,
    Budget,
}
use PreservationRefusal as Reject;
#[derive(Debug)]
pub enum PreservationResult {
    Preserved(Preservation),
    Refused(PreservationRefusal),
}
#[derive(Debug)]
pub struct Crossing {
    pub key: FrameKey,
    pub block: BlockId,
    pub source: Address,
    pub resume: Address,
    pub cells: Box<[ProtectedCell]>,
    pub allocation: ByteSpan,
    pub stack: ByteSpan,
    pub bindings: Box<[(RegId, i64)]>,
    pub writes: Box<[Range<i128>]>,
    pub proof: Key<ProofTag>,
    pub dependencies: Box<[Dependency]>,
}

struct Entry {
    key: FrameKey,
    frame: Checked<ByteFrame, Closed>,
    domain: wire::Domain,
    invocations: BTreeMap<(Address, BlockId), Invocation>,
}

/// Issued only by `Plan::checked_frames`. The same verified functions are
/// borrowed by the consumer for collection; there is no address-only rebinding.
pub struct CheckedFrames {
    entries: BTreeMap<Address, Entry>,
    programs: BTreeMap<Address, Program>,
    flow: BTreeMap<Address, Body>,
    reservations: BTreeMap<(Address, BlockId), ByteSpan>,
    returns: BTreeSet<(Address, BlockId)>,
}

fn mapped(p: &Program) -> Result<&MappedBody, Refusal> {
    match p.origin() {
        Origin::Machine(m) => Ok(m),
        Origin::SuppliedIr { .. } => Err(Refusal::BodyMismatch),
    }
}

fn trap_sink(b: &ir_core::ast::Block) -> bool {
    matches!(b.term, ExitTerm::TrapExit(ir_core::ast::TrapReason::Arch(_)))
        && b.insts.iter().all(|i| matches!(i.op, Op::Trap(ir_core::ast::TrapReason::Arch(_))))
}

/// Validate an acyclic chain of x86 canonical-address guards (`rsp`, `rsp + 7`,
/// and `ret_pc`) terminating at the unique ordinary machine `RET` block `end`.
/// Returns `guard_block -> trap_sink_block`.
fn canonical_ret_guards(
    p: &Program,
    machine: &MachineBody,
    end: BlockId,
) -> BTreeMap<BlockId, BlockId> {
    let blocks = &p.original().function().blocks;
    let Some(normal) = blocks.get(end.0 as usize) else {
        return BTreeMap::new();
    };
    if !machine.ordinary_ret(Site::Term(end)) {
        return BTreeMap::new();
    }
    let ExitTerm::IndirectJump { target: Operand::Value(ret_pc), .. } = &normal.term else {
        return BTreeMap::new();
    };
    let end_prov = machine.provenance.get(&Site::Term(end));
    let all_defs: BTreeMap<_, _> = blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter_map(|i| {
            let [res] = i.results.as_slice() else { return None };
            Some((res.id, i))
        })
        .collect();
    let is_sp_load = |id| {
        all_defs.get(&id).is_some_and(|i| {
            matches!(i.op, Op::ReadReg(r, Width::B64) if r == machine.sp)
        })
    };
    let is_sp_or_last = |id| {
        if is_sp_load(id) {
            return true;
        }
        all_defs.get(&id).is_some_and(|i| {
            let Op::Binary(Binary::Add) = i.op else { return false };
            matches!(
                i.args.as_slice(),
                [Operand::Value(base), Operand::Imm(k)] if is_sp_load(*base) && k.width() == Width::B64 && k.low_u64() == 7
            ) || matches!(
                i.args.as_slice(),
                [Operand::Imm(k), Operand::Value(base)] if is_sp_load(*base) && k.width() == Width::B64 && k.low_u64() == 7
            )
        })
    };
    let is_sext48_eq = |cond_id| -> Option<ir_core::ast::ValueId> {
        let eq_inst = all_defs.get(&cond_id)?;
        let Op::Binary(Binary::Eq) = eq_inst.op else { return None };
        let [Operand::Value(lhs), Operand::Value(rhs)] = eq_inst.args.as_slice() else { return None };
        let check = |sext_id, full_id| {
            let Some(sext_inst) = all_defs.get(&sext_id) else { return false };
            if !matches!(sext_inst.op, Op::SExt(Width::B64)) {
                return false;
            }
            let [Operand::Value(ext_id)] = sext_inst.args.as_slice() else { return false };
            let Some(ext_inst) = all_defs.get(ext_id) else { return false };
            matches!(ext_inst.op, Op::Extract { lo: 0, width } if width.bits() == 48)
                && ext_inst.args.as_slice() == [Operand::Value(full_id)]
        };
        if check(*lhs, *rhs) {
            Some(*rhs)
        } else if check(*rhs, *lhs) {
            Some(*lhs)
        } else {
            None
        }
    };
    let block_ok = |idx: usize, b: &ir_core::ast::Block| {
        b.insts.iter().enumerate().all(|(i, inst)| {
            if !inst.op.is_total_pure()
                && machine.provenance.get(&Site::Inst(BlockId(idx as u32), i)) != end_prov
            {
                return false;
            }
            match inst.op {
                Op::ReadReg(r, Width::B64) => r == machine.sp,
                Op::ReadMem(a) => a.width == Width::B64 && a.endian == Endian::Little,
                Op::WriteReg(r, Width::B64) => r == machine.sp || p.stack_abi().and_then(|a| a.program_counter) == Some(r),
                Op::Binary(Binary::Add | Binary::Sub | Binary::Eq)
                | Op::Const(_)
                | Op::SExt(Width::B64) => true,
                Op::Extract { lo: 0, width } => width.bits() == 48,
                Op::Observe(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb
                | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_)
                | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_)
                | Op::ReadReg(..) | Op::WriteReg(..) | Op::WriteMem(_)
                | Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_) | Op::Barrier(_)
                | Op::DeviceRead(..) | Op::DeviceWrite(..) => false,
            }
        })
    };
    let mut candidates: BTreeMap<BlockId, (BlockId, BlockId)> = BTreeMap::new();
    for (idx, b) in blocks.iter().enumerate() {
        let ExitTerm::BranchIf { cond: Operand::Value(cond_id), yes, no } = &b.term else {
            continue;
        };
        if !yes.args.is_empty() || !no.args.is_empty() {
            continue;
        }
        let Some(trap) = blocks.get(no.block.0 as usize) else { continue };
        if !trap_sink(trap) || !block_ok(idx, b) {
            continue;
        }
        let Some(checked) = is_sext48_eq(*cond_id) else { continue };
        if checked != *ret_pc && !is_sp_or_last(checked) {
            continue;
        }
        candidates.insert(BlockId(idx as u32), (yes.block, no.block));
    }
    let mut verified = BTreeMap::new();
    for (&start, &(_, trap_id)) in &candidates {
        let mut cur = start;
        let mut seen = BTreeSet::new();
        let ok = loop {
            if cur == end {
                break true;
            }
            if !seen.insert(cur) {
                break false;
            }
            if let Some(&(next, _)) = candidates.get(&cur) {
                cur = next;
            } else if let Some(blk) = blocks.get(cur.0 as usize)
                && let ExitTerm::Jump(edge) = &blk.term
                && edge.args.is_empty()
                && block_ok(cur.0 as usize, blk)
            {
                cur = edge.block;
            } else {
                break false;
            }
        };
        if ok {
            verified.insert(start, trap_id);
        }
    }
    verified
}

// A straight-line leaf. In particular SP participates *only* in the actual
// near RET, and its load can flow only into the return PC. Thus relocating
// the token and home area to another disjoint ABI stack preserves the entire
// non-stack trace, not just its final array. No pointer-dependent payload,
// branch, writable root, result, notification or callback is admitted.
pub(super) fn leaf(p: &Program) -> Result<(), Refusal> {
    let abi = p.stack_abi().ok_or(Refusal::AbiMismatch)?;
    let machine = p.machine_body().ok_or(Refusal::BodyMismatch)?;
    let pc = abi.program_counter.ok_or(Refusal::AbiMismatch)?;
    let blocks = &p.original().function().blocks;
    let ret_blocks: Vec<BlockId> = blocks
        .iter()
        .enumerate()
        .filter_map(|(n, b)| {
            let id = BlockId(n as u32);
            (matches!(b.term, ExitTerm::IndirectJump { .. }) && machine.ordinary_ret(Site::Term(id))).then_some(id)
        })
        .collect();
    let (guard_blocks, guard_traps) = if let [end] = ret_blocks.as_slice() {
        let guards = canonical_ret_guards(p, machine, *end);
        let traps: BTreeSet<_> = guards.values().copied().collect();
        (guards, traps)
    } else {
        (BTreeMap::new(), BTreeSet::new())
    };
    let mut exits = 0;
    let mut roots = BTreeSet::new();
    for (n, b) in blocks.iter().enumerate() {
        let id = BlockId(n as u32);
        if guard_traps.contains(&id) {
            continue;
        }
        let is_guard = guard_blocks.contains_key(&id);
        let ret = machine.ordinary_ret(Site::Term(id)) || is_guard;
        match &b.term {
            ExitTerm::Jump(_) if !machine.ordinary_ret(Site::Term(id)) => (),
            ExitTerm::IndirectJump { .. } if machine.ordinary_ret(Site::Term(id)) => exits += 1,
            ExitTerm::BranchIf { .. } if is_guard => (),
            ExitTerm::Jump(_)
            | ExitTerm::IndirectJump { .. }
            | ExitTerm::Call { .. }
            | ExitTerm::Return(_)
            | ExitTerm::BranchIf { .. }
            | ExitTerm::TrapExit(_) => return Err(Refusal::OpenControl),
        }
        for (i, inst) in b.insts.iter().enumerate() {
            // Linking retains sources on effectful ops, not pure SSA adds.
            if ret
                && !inst.op.is_total_pure()
                && machine.provenance.get(&Site::Inst(id, i))
                    != machine.provenance.get(&Site::Term(id))
                && !(is_guard
                    && ret_blocks.len() == 1
                    && machine.provenance.get(&Site::Inst(id, i))
                        == machine.provenance.get(&Site::Term(ret_blocks[0])))
            {
                return Err(Refusal::OpenControl);
            }
            match inst.op {
                Op::ReadReg(r, Width::B64) if (r == machine.sp) == ret && r != pc => {
                    roots.insert(r);
                }
                Op::WriteReg(r, Width::B64) if ret && (r == machine.sp || r == pc) => (),
                Op::WriteReg(r, Width::B64)
                    if !ret
                        && r != machine.sp
                        && !roots.contains(&r)
                        && !abi.args.contains(&r)
                        && !abi.results.contains(&r)
                        && !abi.callee_saved.contains(&r)
                        && matches!(inst.args[0], Operand::Imm(_)) => {}
                Op::ReadMem(a) if ret && a.width == Width::B64 && a.endian == Endian::Little => (),
                Op::WriteMem(a)
                    if !ret && a.align == 1 && matches!(inst.args[1], Operand::Imm(_)) => {}
                Op::Binary(Binary::Add | Binary::Sub) | Op::Const(_) => (),
                Op::Binary(Binary::Eq) | Op::SExt(Width::B64) if is_guard => (),
                Op::Extract { lo: 0, width } if is_guard && width.bits() == 48 => (),
                Op::WriteReg(..) | Op::WriteMem(_) => return Err(Refusal::Capture),
                Op::Barrier(_) | Op::DeviceWrite(..) | Op::DeviceRead(..) | Op::ReadInput(..) => {
                    return Err(Refusal::Retirement);
                }
                Op::ReadReg(..)
                | Op::ReadMem(_)
                | Op::Binary(_)
                | Op::Unary(_)
                | Op::Select
                | Op::Extract { .. }
                | Op::Concat
                | Op::ZExt(_)
                | Op::SExt(_)
                | Op::Trunc(_)
                | Op::LaneMap { .. }
                | Op::ByteSelect
                | Op::Adc
                | Op::Sbb
                | Op::Fp(_)
                | Op::Havoc(_) | Op::Observe(_)
                | Op::Trap(_) => return Err(Refusal::UnsupportedOperation),
            }
        }
    }
    if exits != 1 {
        return Err(Refusal::OpenControl);
    }
    Ok(())
}

impl Plan {
    /// Preflight outside the index. Rebind the complete machine identity, then
    /// prove the requested bound against every committed original store.
    pub fn checked_frames(
        &self,
        programs: impl IntoIterator<Item = Program>,
        bounds: impl IntoIterator<Item = (Address, ByteFootprint)>,
    ) -> Result<CheckedFrames, Refusal> {
        let mut live = BTreeMap::new();
        for p in programs {
            mapped(&p)?;
            if live.len() >= wire::MAX_NODES {
                return Err(Refusal::Budget("static bodies"));
            }
            if live.insert(p.entry(), p).is_some() {
                return Err(Refusal::BodyMismatch);
            }
        }
        let root = live.values().next().ok_or(Refusal::BodyMismatch)?;
        let abi = root.stack_abi().ok_or(Refusal::AbiMismatch)?;
        let mut flow = BTreeMap::new();
        let mut reservations = BTreeMap::new();
        let mut returns = BTreeSet::new();
        let mut spans = BTreeMap::new();
        let mut direct = BTreeMap::<Address, BTreeMap<Address, Vec<BlockId>>>::new();
        for (&at, p) in &live {
            if p.abi() != root.abi() || p.machine() != root.machine() {
                return Err(Refusal::AbiMismatch);
            }
            if mapped(p)?.image != mapped(root)?.image {
                return Err(Refusal::ImageMismatch);
            }
            // No competing instruction interpretation or control re-entry
            // into a checked body through a second catalog root.
            for extent in &mapped(p)?.extents {
                let start = extent.start.pc;
                let end = start
                    .checked_add(extent.bytes.get())
                    .ok_or(Refusal::MappingMismatch)?;
                if spans
                    .range(..end)
                    .next_back()
                    .is_some_and(|(_, &hi)| hi > start)
                {
                    return Err(Refusal::Overlap);
                }
                spans.insert(start, end);
            }
            for (i, block) in p.original().function().blocks.iter().enumerate() {
                if let Some(target) = ir_analysis::extract::destination(&block.term) {
                    direct
                        .entry(target)
                        .or_default()
                        .entry(at)
                        .or_default()
                        .push(BlockId(i as u32));
                }
            }
            let m = p.machine_body().ok_or(Refusal::BodyMismatch)?;
            if Some(m.base) != root.machine_body().map(|b| b.base) {
                return Err(Refusal::MappingMismatch);
            }
            if let Ok(frame) = recover_with_contract(
                p.original().function(), abi, FrameContract::AbiPrivateLocals,
            ) {
                for &id in frame.machine_returns.keys() {
                    if m.ordinary_ret(Site::Term(id)) && matches!(frame.return_verdict(id),
                        ReturnVerdict::ProvedMachineReturn(ReturnEvidence {
                            entry_slot_intact: true, exit_sp: Some(8), ..
                        })) {
                        returns.insert((at, id));
                    }
                }
                for &id in m.calls.keys() {
                    if let Ok(stack) = reservation(p, id, &frame) {
                        reservations.insert((at, id), stack);
                    }
                }
            }
            if let Ok(body) = flow::collect(
                p.original().function(),
                abi,
                FrameContract::AbiPrivateLocals,
                &m.provenance,
                &|_, _| None,
            ) {
                flow.insert(at, body);
            }
        }
        let mut entries = BTreeMap::new();
        for (at, writes) in bounds {
            let source = self.closed_source(at)?;
            let p = live.get(&at).ok_or(Refusal::BodyMismatch)?;
            let m = mapped(p)?;
            let (o, domain) = self.contract(at).ok_or(Refusal::HostMismatch)?;
            if self.programs[&at].abi() != p.abi() {
                return Err(Refusal::AbiMismatch);
            }
            if mapped(&self.programs[&at])?.image != m.image {
                return Err(Refusal::ImageMismatch);
            }
            if Subject::new(p, o, &[], &[])?.id() != source.statement().subject().id()
                || entries.contains_key(&at)
            {
                return Err(Refusal::BodyMismatch);
            }
            if !source.evidence().dependencies().is_empty()
                || !p.machine_body().is_some_and(|b| b.calls.is_empty())
            {
                return Err(Refusal::OpenControl);
            }
            if o.host.address != AddressRule::Flat64
                || o.host.stack != StackPolicy::Flat
                || o.host.fault != FaultPolicy::RequireCompletion
                || o.host.events != EventPolicy::OrderedStores
                || o.host.immutable_write != ImmutableWrite::RejectContractViolation
                || domain
                    .regions
                    .iter()
                    .any(|r| r.kind != wire::RegionKind::Ram)
                || self
                    .interfaces
                    .get(&at)
                    .is_some_and(|i| !i.contract.binary_args.is_empty())
            {
                return Err(Refusal::HostMismatch);
            }
            let guards = domain
                .registers
                .iter()
                .filter(|r| !matches!(r.init, wire::RegisterInit::Full))
                .count();
            if source.statement().domain().conjuncts.len() != guards {
                return Err(Refusal::UnprovedGuard);
            }
            let frame = self.byte_frame(at, writes)?;
            let key = FrameKey {
                image: m.image,
                mapping: m.mapping,
                entry: at,
                body: m.bytes,
                abi: p.abi(),
                host: o.host.id(),
            };
            let mut invocations = BTreeMap::new();
            for (&owner, sites) in direct.get(&at).into_iter().flatten() {
                let originals = OriginalBodies::new(
                    owner,
                    [live[&owner].clone(), p.clone()],
                    o.clone(),
                    domain.clone(),
                    Precondition::default(),
                )?;
                for &block in sites {
                    let inv = originals.invocation(owner, block, at)?;
                    if inv.site().machine_target != at
                        || inv.boundary().return_boundary != p.boundary()
                    {
                        return Err(Refusal::UnresolvedTarget);
                    }
                    invocations.insert((owner, block), inv);
                }
            }
            entries.insert(
                at,
                Entry {
                    key,
                    frame,
                    domain: domain.clone(),
                    invocations,
                },
            );
        }
        Ok(CheckedFrames {
            entries,
            programs: live,
            flow,
            reservations,
            returns,
        })
    }
}

fn physical(base: u64, displacement: i128, len: u64) -> Result<Range<i128>, Reject> {
    let interval = checked_interval(i128::from(base), displacement, len, 64)
        .map_err(|_| Reject::Arithmetic)?;
    let half = |n: i128| n >> 47;
    if !matches!(half(interval.start), 0 | 0x1ffff)
        || half(interval.start) != half(interval.end - 1)
        || half(interval.start) != half(i128::from(base))
    {
        return Err(Reject::Arithmetic);
    }
    Ok(interval)
}

#[cfg(test)]
#[test]
fn canonical_half_open_endpoints_never_wrap() {
    let end = 1_i128 << 64;
    assert_eq!(physical(u64::MAX, -7, 8), Ok(end - 8..end));
    assert_eq!(physical(u64::MAX, -7, 9), Err(Reject::Arithmetic));
    assert_eq!(physical(0, -1, 1), Err(Reject::Arithmetic));
    assert_eq!(physical(1, i128::MAX, 1), Err(Reject::Arithmetic));
    assert_eq!(physical((1 << 47) - 1, 0, 2), Err(Reject::Arithmetic));
    assert_eq!(
        physical(0, (1_i128 << 64) - (1 << 47), 1),
        Err(Reject::Arithmetic)
    );
}

// The token is the actual lifted push, not an arbitrary store at a plausible
// offset. Require the complete outgoing reservation below the caller's entry.
fn reservation(
    p: &Program,
    block: BlockId,
    frame: &ir_analysis::frame::Frame,
) -> Result<ByteSpan, Reject> {
    let machine = p.machine_body().ok_or(Reject::Subject)?;
    let f = p.original().function();
    let term = machine
        .provenance
        .get(&Site::Term(block))
        .ok_or(Reject::Stack)?;
    let [call] = term.as_ref() else {
        return Err(Reject::Stack);
    };
    let mut pushes = frame.slots.values().filter(|s| s.width == Width::B64 && s.writes.iter().any(|&site| {
        let Site::Inst(b,i) = site else { return false };
        let inst = &f.blocks[b.0 as usize].insts[i];
        b == block && machine.provenance.get(&site) == Some(term)
            && matches!(&inst.args[1], Operand::Imm(v) if Some(v.low_u64()) == call.address.pc.checked_add(call.bytes.len() as u64))
    }));
    let sp = pushes.next().ok_or(Reject::Stack)?.offset;
    let len = 8 + u64::from(machine.home);
    if pushes.next().is_some()
        || sp.rem_euclid(i64::from(machine.stack.modulus)) != 0
        || i128::from(sp) + i128::from(len) > 0
    {
        return Err(Reject::Stack);
    }
    Ok(ByteSpan {
        base: Base::EntrySp,
        displacement: sp,
        len: NonZeroU64::new(len).ok_or(Reject::Stack)?,
    })
}

impl CheckedFrames {
    /// Only preferred-base, fully backed writable non-code sections. Reject
    /// images requiring import, TLS or configuration slot binding: those can
    /// carve loader-owned holes in an otherwise writable section.
    pub fn pe_basis<'a>(&'a self, file: &'a [u8]) -> Result<SeparationBasis<'a>, Refusal> {
        use arch_common::{FileOffset, StaticVa};
        use ir_analysis::pe::layout;
        let pe = layout(file, None).map_err(|_| Refusal::MappingMismatch)?;
        let key = MachineKind::X86Win64Pe32Plus.image_key(file);
        if pe.directories.as_chunks::<8>().0.iter().enumerate().any(|(i, dir)|
            !matches!(i, 0 | 3 | 4 | 5) && *dir != [0; 8]) {
            return Err(Refusal::MappingMismatch);
        }
        for p in self.programs.values() {
            if p.machine() != MachineKind::X86Win64Pe32Plus || mapped(p)?.image != key {
                return Err(Refusal::ImageMismatch);
            }
            let m = p.machine_body().ok_or(Refusal::BodyMismatch)?;
            if m.base != pe.preferred || !pe.sections.iter().any(|s| {
                s.geometry.is_immutable_executable()
                    && s.geometry
                        .contains_backed_slice(StaticVa(m.mapped_start), m.mapped_len)
                        == Some(FileOffset(m.file_offset))
            }) {
                return Err(Refusal::MappingMismatch);
            }
        }
        let image_span = pe.image_span();
        let image = i128::from(image_span.start().get())..i128::from(image_span.end_raw());
        let writable = pe.sections.iter().filter(|s| {
            s.geometry.is_writable_data() && s.geometry.is_fully_backed()
        }).map(|s| (s.geometry.vaddr().get(), s.data)).collect();
        Ok(SeparationBasis { frames: self, image, writable })
    }
    /// Authenticate an immutable x86-64 SysV ELF64 image and derive its
    /// executable/writable `PT_LOAD` separation basis. Any forged image bytes,
    /// wrong ABI, or unbacked/executable mismatch is refused.
    pub fn elf_basis<'a>(&'a self, file: &'a [u8]) -> Result<SeparationBasis<'a>, Refusal> {
        use arch_common::{FileOffset, StaticVa};
        use ir_analysis::elf::layout;
        let key = MachineKind::X86SysVElf64.image_key(file);
        let mut base = None;
        for p in self.programs.values() {
            if p.machine() != MachineKind::X86SysVElf64 {
                return Err(Refusal::AbiMismatch);
            }
            if mapped(p)?.image != key {
                return Err(Refusal::ImageMismatch);
            }
            let m = p.machine_body().ok_or(Refusal::BodyMismatch)?;
            match base {
                None => base = Some(m.base),
                Some(prev) if prev != m.base => return Err(Refusal::MappingMismatch),
                Some(_) => {}
            }
        }
        let base = base.ok_or(Refusal::BodyMismatch)?;
        let elf = layout(file, base).map_err(|_| Refusal::MappingMismatch)?;
        for p in self.programs.values() {
            let m = p.machine_body().ok_or(Refusal::BodyMismatch)?;
            if !elf.loads.iter().any(|s| {
                s.geometry.is_immutable_executable()
                    && s.geometry
                        .contains_backed_slice(StaticVa(m.mapped_start), m.mapped_len)
                        == Some(FileOffset(m.file_offset))
            }) {
                return Err(Refusal::MappingMismatch);
            }
        }
        let image = i128::from(elf.image_start)..i128::from(elf.image_end);
        // Never trust raw file-backed writable segment bytes as initial data when
        // `PT_DYNAMIC` is present because dynamic relocations mutate them at load.
        // Exclude segments overlapping either unrounded `declared_relro` or the
        // full `mprotect` pages (`relro_full_pages`) matching `ir-image`.
        let writable = if elf.has_dynamic {
            Vec::new()
        } else {
            let full_relro_pages = elf
                .declared_relro
                .and_then(ir_analysis::geometry::relro_full_pages);
            elf.loads
                .iter()
                .filter(|s| {
                    let span = s.geometry.virtual_span();
                    s.geometry.is_writable_data()
                        && s.geometry.is_fully_backed()
                        && elf
                            .declared_relro
                            .is_none_or(|relro| !span.overlaps(relro))
                        && full_relro_pages.is_none_or(|pages| !span.overlaps(pages))
                })
                .map(|s| (s.geometry.vaddr().get(), s.data))
                .collect()
        };
        Ok(SeparationBasis { frames: self, image, writable })
    }
    pub fn programs(&self) -> &BTreeMap<Address, Program> {
        &self.programs
    }
    pub fn get(&self, at: Address) -> Option<(&FrameKey, &Checked<ByteFrame, Closed>)> {
        self.entries.get(&at).map(|e| (&e.key, &e.frame))
    }
    pub fn preserves(&self, request: PreservationRequest<'_>) -> PreservationResult {
        match self.check(request) {
            Ok(c) => PreservationResult::Preserved(c),
            Err(r) => PreservationResult::Refused(r),
        }
    }
    fn stack(&self, owner: Address, block: BlockId) -> Result<ByteSpan, Reject> {
        self.reservations
            .get(&(owner, block))
            .copied()
            .ok_or(Reject::Stack)
    }
    fn body(&self, at: Address) -> Result<&Body, Reject> {
        self.flow.get(&at).ok_or(Reject::UnknownGeneration)
    }
    fn direct(&self, owner: Address, id: BlockId) -> Result<Address, Reject> {
        let p = self.programs.get(&owner).ok_or(Reject::Subject)?;
        let f = p.original().function();
        let term = &f.blocks.get(id.0 as usize).ok_or(Reject::Control)?.term;
        let dest = ir_analysis::extract::destination(term).ok_or(Reject::Control)?;
        let call = p
            .machine_body()
            .and_then(|b| b.calls.get(&id))
            .ok_or(Reject::Control)?;
        if call
            .bind(owner, f, id, dest)
            .map_err(|_| Reject::Control)?
            .machine_target
            != dest
        {
            return Err(Reject::Control);
        }
        Ok(dest)
    }
    // An installed return alone says nothing about extent. Accept only the
    // single-generation, nonpublishing factory whose sole child returns a
    // fixed loader-backed allocation on its unique ordinary machine exit.
    fn generation(
        &self,
        root: ObjectIdentity,
        protected: &[ProtectedCell],
    ) -> Result<(u64, Address), Reject> {
        if self.direct(root.owner, root.definition)? != root.factory {
            return Err(Reject::UnknownGeneration);
        }
        let factory = self.body(root.factory)?;
        let storage = self.direct(root.factory, root.generation)?;
        let provider = self.body(storage)?;
        let result = flow::Base::Result(root.generation, root.register);
        let exit =
            |owner: Address, body: &Body, calls: usize| -> Result<BlockId, Reject> {
                let p = &self.programs[&owner];
                let machine = p.machine_body().ok_or(Reject::Subject)?;
                let [end] = body.exits.as_slice() else {
                    return Err(Reject::UnknownGeneration);
                };
                if !self.returns.contains(&(owner, *end)) {
                    return Err(Reject::UnknownGeneration);
                }
                let blocks = &p.original().function().blocks;
                let guards = canonical_ret_guards(p, machine, *end);
                let guarded_traps: BTreeSet<_> = guards.values().copied().collect();
                for (idx, b) in blocks.iter().enumerate() {
                    let id = BlockId(idx as u32);
                    if guards.contains_key(&id) || guarded_traps.contains(&id) {
                        continue;
                    }
                    if matches!(b.term, ExitTerm::BranchIf { .. })
                        || (matches!(b.term, ExitTerm::TrapExit(_)) && (idx == 0 || !trap_sink(b)))
                    {
                        return Err(Reject::UnknownGeneration);
                    }
                }
                if machine.calls.len() != calls
                    || !body.direct_tails.is_empty()
                    || body.blocks.iter().any(|b| {
                        b.clobber.is_some()
                            || b.indirect_call
                            || b.unresolved_tail
                            || b.predecessors.len() > 1
                    })
                    || blocks.iter().enumerate().any(|(idx, b)| {
                        matches!(b.term, ExitTerm::TrapExit(_))
                            && !guarded_traps.contains(&BlockId(idx as u32))
                    })
                {
                    return Err(Reject::UnknownGeneration);
                }
                Ok(*end)
            };
        let end = exit(root.factory, factory, 1)?;
        let born = exit(storage, provider, 0)?;
        if factory.blocks[root.generation.0 as usize].call_source != Some(root.source)
            || !factory
                .results
                .contains(&(end, root.register, Path::new(result)))
            || provider.blocks.iter().any(|b| !b.stores.is_empty())
            || factory.blocks.iter().flat_map(|b| &b.stores).any(|s| {
                s.address
                    .is_none_or(|a| a.base != result || a.index.stride != 0)
                    || s.value
                        .is_none_or(|v| !matches!(v.base, flow::Base::Static(_)))
            })
        {
            return Err(Reject::UnknownGeneration);
        }
        for cell in protected {
            if cell.root != root
                || !factory.blocks.iter().flat_map(|b| &b.stores).any(|s| {
                    s.address.is_some_and(|a| a.offset == cell.displacement)
                        && s.source.is_some()
                        && s.access.endian == Endian::Little
                        && u64::from(s.access.width.bits() / 8) == cell.bytes.get()
                })
            {
                return Err(Reject::UnknownGeneration);
            }
        }
        self.stack(root.factory, root.generation)?;
        let addr = provider
            .results
            .iter()
            .find_map(|&(id, r, p)| match p.base {
                flow::Base::Static(a)
                    if id == born && r == root.register && p.offset == 0 && p.index.stride == 0 =>
                {
                    Some(a)
                }
                flow::Base::Entry(_)
                | flow::Base::Result(..)
                | flow::Base::Load(_)
                | flow::Base::Static(_) => None,
            })
            .ok_or(Reject::UnknownGeneration)?;
        Ok((addr, storage))
    }

    fn check(&self, request: PreservationRequest<'_>) -> Result<Preservation, Reject> {
        let PreservationRequest {
            protected,
            bindings: b,
            basis,
        } = request;
        if !std::ptr::eq(basis.frames, self) { return Err(Reject::Subject); }
        let root = protected.first().ok_or(Reject::UnknownGeneration)?.root;
        if protected.len() > 16 {
            return Err(Reject::Budget);
        }
        let entry = self
            .entries
            .get(&b.target)
            .ok_or(Reject::UnavailableProof)?;
        let inv = entry
            .invocations
            .get(&(root.owner, b.site))
            .ok_or(Reject::Subject)?;
        let machine = &self.programs[&root.owner];
        let abi = machine.stack_abi().ok_or(Reject::Subject)?;
        let owner = self.body(root.owner)?;
        let actual = &owner.blocks[b.site.0 as usize];
        if inv.site().source != b.source
            || self.direct(root.owner, b.site)? != b.target
            || actual.arguments != b.arguments
            || abi.results.first() != Some(&root.register)
        {
            return Err(Reject::Subject);
        }
        let effects = &entry.frame.statement().claim().effects;
        if !matches!(effects.control, ControlEffect::Closed(_)) {
            return Err(Reject::Control);
        }
        if effects.escape != EscapeEffect::None {
            return Err(Reject::Capture);
        }
        if effects.lifetime != LifetimeEffect::PreservesGeneration {
            return Err(Reject::Retirement);
        }
        let tracked = flow::Base::Result(root.definition, root.register);
        let mut fuel = 4096;
        if root.definition.0 as usize >= owner.blocks.len()
            || owner.single_instance(root.definition, &mut fuel).is_none()
            || !owner.frame_disjoint(tracked)
        {
            return Err(Reject::Stack);
        }
        // Discharge exactly one invocation, never an arbitrarily selected
        // predecessor or a loop iteration. Other calls on this route still
        // need their own proofs, checked by the installed-return epoch.
        let mut cursor = b.site;
        let mut carried = false;
        while cursor != root.definition {
            fuel = fuel.checked_sub(1).ok_or(Reject::Budget)?;
            let block = &owner.blocks[cursor.0 as usize];
            if block.indirect_call || block.clobber.is_some() || block.unresolved_tail {
                return Err(Reject::Control);
            }
            if block
                .stores
                .iter()
                .any(|s| !owner.disjoint_local(s, tracked))
            {
                return Err(Reject::Capture);
            }
            if cursor != b.site && block.callee.is_some() {
                // A callee-saved flow coordinate is conditional at an open
                // edge. Validate the register transport independently. A
                // writing leaf still requires its own bound at this site.
                let target = self.direct(root.owner, cursor)?;
                let prior = self.programs.get(&target).ok_or(Reject::UnknownActual)?;
                leaf(prior).map_err(|_| Reject::Register)?;
                self.stack(root.owner, cursor)?;
                if prior
                    .original()
                    .function()
                    .blocks
                    .iter()
                    .flat_map(|b| &b.insts)
                    .any(|i| matches!(i.op, Op::WriteMem(_)))
                    && !self
                        .entries
                        .get(&target)
                        .is_some_and(|e| e.invocations.contains_key(&(root.owner, cursor)))
                {
                    return Err(Reject::UnavailableProof);
                }
                carried = true;
            }
            let [prev] = block.predecessors.as_slice() else {
                return Err(Reject::Control);
            };
            cursor = *prev;
        }
        if b.site == root.definition {
            return Err(Reject::Control);
        }
        let (base, storage) = self.generation(root, protected)?;
        let (_, data) = basis
            .writable
            .iter()
            .find(|(a, _)| *a == base)
            .ok_or(Reject::Extent)?;
        let d = &entry.domain;
        let object = d
            .regions
            .iter()
            .find(|r| r.absolute_base().ok() == Some(base) && r.bytes.len() == data.len())
            .ok_or(Reject::Extent)?;
        let size = object.bytes.len() as u64;
        let extent = physical(base, 0, size)?;
        let allocation = ByteSpan::absolute(base, size).map_err(|_| Reject::Extent)?;
        let factory = self.stack(root.owner, root.definition)?;
        let provider = self.stack(root.factory, root.generation)?;
        let stack = self.stack(root.owner, b.site)?;
        let sp = abi.stack_pointer;
        let proof_sp = d
            .registers
            .iter()
            .find_map(|r| {
                if r.reg != sp { return None; }
                let wire::RegisterInit::Fixed { bytes } = &r.init else { return None; };
                let bits = wire::decode_bits_le(r.width, bytes).ok()?;
                (r.width.bits() <= 64).then_some(bits.low_u64())
            })
            .ok_or(Reject::Guard)?;
        let token = inv.site().resume;
        let congruence = machine.machine_body().ok_or(Reject::Subject)?.stack;
        if proof_sp % u64::from(congruence.modulus) != u64::from(congruence.residue) {
            return Err(Reject::Stack);
        }
        // The helper's proof coordinate determines the owner's entry SP.
        // Include both nested reservations and the incoming token/home area.
        let owner_sp = -i128::from(stack.displacement);
        let nested = owner_sp + i128::from(factory.displacement) + i128::from(provider.displacement);
        let bottom = nested.min(0);
        let top = owner_sp + i128::from(stack.len.get());
        let reserved = physical(proof_sp, bottom, u64::try_from(top - bottom).map_err(|_| Reject::Arithmetic)?)?;
        if reserved.start < basis.image.end && basis.image.start < reserved.end {
            return Err(Reject::Stack);
        }
        if d.target != Some(token.into())
            || d.regions.len() != 2
            || !object.bytes.iter().all(|&b| b == (0, 255))
            || !d.regions.iter().any(|r| {
                r.absolute_base().ok() == Some(proof_sp)
                    && r.bytes.len() >= stack.len.get() as usize
                    && r.bytes[..8]
                        .iter()
                        .copied()
                        .eq(token.pc.to_le_bytes().map(|x| (x, 0)))
                    && r.bytes[8..].iter().all(|&b| b == (0, 255))
            })
        {
            return Err(Reject::Guard);
        }
        let mut offsets = BTreeMap::new();
        for entry in &d.registers {
            let reg = entry.reg;
            if reg == sp || matches!(entry.init, wire::RegisterInit::Full) {
                continue;
            }
            let arg = actual.argument(reg).ok_or(Reject::UnknownActual)?;
            if arg.base != tracked
                || arg.index.stride != 0
                || arg.conditions.open_call_preservation && !carried
                || !abi.args.contains(&reg)
            {
                return Err(Reject::UnknownActual);
            }
            let (lo, hi) = match &entry.init {
                wire::RegisterInit::Full => continue,
                wire::RegisterInit::Fixed { bytes } => {
                    let b = wire::decode_bits_le(entry.width, bytes).map_err(|_| Reject::Guard)?;
                    if entry.width.bits() > 64 { return Err(Reject::Guard); }
                    (b.low_u64(), b.low_u64())
                }
                wire::RegisterInit::Range { lo, hi } => {
                    let lo_b = wire::decode_bits_le(entry.width, lo).map_err(|_| Reject::Guard)?;
                    let hi_b = wire::decode_bits_le(entry.width, hi).map_err(|_| Reject::Guard)?;
                    if entry.width.bits() > 64 { return Err(Reject::Guard); }
                    (lo_b.low_u64(), hi_b.low_u64())
                }
            };
            let x = physical(base, i128::from(arg.offset), 1)?.start;
            if x < i128::from(lo) || x > i128::from(hi) || !extent.contains(&x) {
                return Err(Reject::Guard);
            }
            offsets.insert(reg, arg.offset);
        }
        let within = |off: i128, len| {
            let range = physical(base, off, len)?;
            if range.start < extent.start || range.end > extent.end {
                return Err(Reject::Extent);
            }
            Ok(range)
        };
        for store in self.body(root.factory)?.blocks.iter().flat_map(|b| &b.stores) {
            let address = store.address.ok_or(Reject::UnknownGeneration)?;
            within(i128::from(address.offset), u64::from(store.access.width.bits() / 8))?;
        }
        let mut cells = Vec::new();
        let mut absolute = Vec::new();
        for c in protected {
            let cell = within(i128::from(c.displacement), c.bytes.get())?;
            absolute.push(
                ByteSpan::absolute(cell.start as u64, c.bytes.get())
                    .map_err(|_| Reject::Arithmetic)?,
            );
            cells.push(cell);
        }
        let mut writes = Vec::new();
        let spans = match &effects.writes {
            WriteEffect::Preserve => &[][..],
            WriteEffect::MayWrite(ByteFootprint::Bounded(spans)) => spans.as_ref(),
            WriteEffect::MayWrite(ByteFootprint::All | ByteFootprint::Empty) => {
                return Err(Reject::UnknownActual);
            }
        };
        for span in spans {
            let Base::EntryReg(reg) = span.base else {
                return Err(Reject::UnknownActual);
            };
            let off = *offsets.get(&reg).ok_or(Reject::UnknownActual)?;
            if effects.registers.effect(reg) != RegisterEffect::Preserve {
                return Err(Reject::Register);
            }
            let start = i128::from(off)
                .checked_add(i128::from(span.displacement))
                .ok_or(Reject::Arithmetic)?;
            let range = within(start, span.len.get())?;
            if cells
                .iter()
                .any(|c| c.start < range.end && range.start < c.end)
            {
                return Err(Reject::Overlap);
            }
            writes.push(range);
        }
        let proof = entry.frame.evidence().root();
        let bindings: Box<[_]> = offsets.into_iter().collect();
        let body = |a| {
            mapped(&self.programs[&a])
                .map(|m| m.bytes)
                .map_err(|_| Reject::Subject)
        };
        let generation = [body(root.factory)?, body(storage)?];
        let definition = owner.blocks[root.definition.0 as usize]
            .call_source
            .ok_or(Reject::UnknownGeneration)?;
        let basis = crossing_key(
            preservation_key(inv.id(), proof, &absolute),
            generation,
            [definition, root.source],
            allocation,
            stack,
            &bindings,
        );
        Ok(Preservation {
            invocation: inv.id(),
            frame: entry.frame.statement().id(),
            protected: absolute.into(),
            basis,
            crossing: Some(Box::new(Crossing {
                key: entry.key,
                block: b.site,
                source: b.source,
                resume: token,
                cells: protected.into(),
                allocation,
                stack,
                bindings,
                writes: writes.into(),
                proof,
                dependencies: entry.frame.evidence().dependencies().into(),
            })),
        })
    }
}
