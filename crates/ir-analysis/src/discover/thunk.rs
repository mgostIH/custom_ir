//! Bounded, exact expansion of direct calls to small computed-link leaves.
//!
//! Recognition only decides where to inline. It does not erase the leaf's
//! register writes, stack traffic, loads, faults, or original computed exit.
//! Exhaustiveness still requires ordinary discovery on the resulting caller CFG.

use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Abi, Lifted, ReturnAddress};
use ir_core::{ast::*, provenance::{Address, Provenance, Site}};
use ir_passes::{ReadOnlyImage, cfg, inline::{CalleeReturn, inline_call}};

use super::{DiagnosticKind, decode_raw};
use crate::frame::{self, FrameContract, SlotKind, SlotLifetime};

const MAX_WINDOWS: usize = 16;
const MAX_BLOCKS: usize = 32;
const MAX_INSTS: usize = 256;

pub(super) struct Leaf {
    function: Function,
    provenance: Provenance,
    exit: BlockId,
}

/// Pass windows from a rejected (or separately rooted) probe on to ordinary
/// discovery under the same decoder extent. Successful lifts move, never clone.
#[derive(Default)]
pub(super) struct Probe {
    pub(super) leaf: Option<Leaf>,
    windows: BTreeMap<Address, Lifted>,
    failure: Option<(Address, DiagnosticKind)>,
}

impl Probe {
    pub(super) fn take(&mut self, address: Address) -> Option<Result<Lifted, DiagnosticKind>> {
        if self.failure.as_ref().is_some_and(|(at, _)| *at == address) {
            return self.failure.take().map(|(_, kind)| Err(kind));
        }
        self.windows.remove(&address).map(Ok)
    }
}

/// The compiler's table need not occupy all the bytes following the call, but
/// for this ROM discovery pass the nominal return site must be in the image.
pub(super) fn can_probe(abi: &Abi<'_>, image: &ReadOnlyImage<'_>, resume: Address) -> bool {
    matches!(abi.return_address, ReturnAddress::Interwork { .. } | ReturnAddress::Link { .. })
        && image.ranges().partition_point(|&(base, _)| base <= resume.pc).checked_sub(1)
            .is_some_and(|i| {
                let (base, bytes) = image.ranges()[i];
                resume.pc - base < bytes.len() as u64
            })
}

pub(super) fn probe(
    decode: &mut impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    abi: &Abi<'_>,
    max_blocks: usize,
    entry: Address,
) -> Probe {
    let mut probe = Probe::default();
    probe.leaf = scan(&mut probe, decode, abi, max_blocks, entry);
    probe
}

fn scan(
    probe: &mut Probe,
    decode: &mut impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    abi: &Abi<'_>,
    max_blocks: usize,
    entry: Address,
) -> Option<Leaf> {
    let mut next = entry;
    let mut budget = (MAX_BLOCKS.min(max_blocks), MAX_INSTS);
    for _ in 0..MAX_WINDOWS {
        let unit = match decode_raw(decode, abi.pointer_width, entry, next) {
            Ok(unit) => probe.windows.entry(next).or_insert(unit),
            Err(error) => {
                probe.failure = Some((next, error));
                return None;
            }
        };
        match following(unit, next, &mut budget)? {
            Some(address) => next = address,
            None => return classify(&probe.windows, entry, abi),
        }
    }
    None
}

/// When the callee was already explored as a root, inspect those admitted
/// windows instead of fetching them again on a later call.
pub(super) fn from_admitted(windows: &BTreeMap<Address, Lifted>, entry: Address, abi: &Abi<'_>) -> Probe {
    let mut probe = Probe::default();
    if windows.len() <= MAX_WINDOWS {
        let mut next = entry;
        let mut budget = (MAX_BLOCKS, MAX_INSTS);
        while let Some(unit) = windows.get(&next) {
            match following(unit, next, &mut budget) {
                Some(Some(address)) => next = address,
                Some(None) => {
                    probe.leaf = classify(windows, entry, abi);
                    break;
                }
                None => break,
            }
        }
    }
    probe
}

fn following(unit: &Lifted, at: Address, (blocks, insts): &mut (usize, usize)) -> Option<Option<Address>> {
    if unit.exits.call_site().is_some()
        || !unit.function.params.is_empty() || !unit.function.returns.is_empty()
    {
        return None;
    }
    *blocks = blocks.checked_sub(unit.function.blocks.len())?;
    for block in &unit.function.blocks {
        *insts = insts.checked_sub(block.insts.len())?;
        if matches!(block.term, Term::Call { .. } | Term::Return(_))
            || block.insts.iter().any(|i| !allowed(&i.op))
        {
            return None;
        }
    }
    // Only the single sequential successor is admitted. Another branch,
    // unavailable code, or a call leaves the original call unchanged.
    let (_, exits) = cfg::window_exits(at, unit).ok()?;
    match exits.as_slice() {
        [] => Some(None),
        [(_, next)] if *next == (Address { pc: at.pc.checked_add(unit.len as u64)?, ..at }) => Some(Some(*next)),
        _ => None,
    }
}

fn classify(windows: &BTreeMap<Address, Lifted>, entry: Address, abi: &Abi<'_>) -> Option<Leaf> {
    let (ReturnAddress::Link { reg, .. } | ReturnAddress::Interwork { reg }) = abi.return_address else {
        return None;
    };
    let (function, provenance) = cfg::link_with_provenance(entry, windows).ok()?;
    let exit = single_exit(&function)?;
    // Classify independently of the caller's LR and of ROM contents.
    let mut canonical = ir_passes::canonical_body(&function, &ir_passes::CANONICAL).ok()?;
    let normalized_exit = single_exit(&canonical)?;
    recognized(&mut canonical, normalized_exit, abi, reg).then_some(Leaf { function, provenance, exit })
}

fn allowed(op: &Op) -> bool {
    op.is_total_pure() || matches!(op, Op::ReadReg(..) | Op::WriteReg(..) | Op::ReadMem(_) | Op::WriteMem(_))
}

fn single_exit(f: &Function) -> Option<BlockId> {
    let mut exits = f.blocks.iter().enumerate().filter(|(_, b)| b.term.edges().next().is_none());
    let (n, block) = exits.next()?;
    (matches!(block.term, Term::IndirectJump { .. }) && exits.next().is_none()
        && f.blocks.iter().enumerate().all(|(n, b)| b.term.edges().all(|edge| edge.block.0 as usize > n)))
        .then_some(BlockId(n as u32))
}

#[derive(Clone, Copy, Default)]
struct Dependency {
    link: bool,
    offset: bool,
    relative: bool,
}

fn recognized(f: &mut Function, exit: BlockId, abi: &Abi<'_>, lr: RegId) -> bool {
    // Treat just the leaf's single exit as a return for checking balance. This
    // is a shape test only; no ABI/frame assumptions justify the expansion.
    let term = std::mem::replace(&mut f.blocks[exit.0 as usize].term, Term::Return(vec![]));
    let Ok(frame) = frame::recover_verified(f, abi, FrameContract::StrictFlatMemory, None) else { return false };
    if !frame.preserved_registers.contains(&abi.stack_pointer) {
        return false;
    }
    let mut local = BTreeSet::new();
    for slot in frame.slots.values().filter(|s| s.kind == SlotKind::Local && s.lifetime == SlotLifetime::NonEscaping) {
        local.extend(slot.reads.iter().chain(&slot.writes).copied());
    }

    // The linked leaf is in execution order; multiple-path SSA operands that
    // cannot be followed through this small slice simply won't match.
    let mut defs = BTreeMap::new();
    let dependency = |defs: &BTreeMap<_, _>, operand: &Operand| match operand {
        Operand::Value(id) => defs.get(id).copied().unwrap_or_default(),
        Operand::Imm(bits) => Dependency { offset: *bits != Bits::from_u64(bits.width(), 0), ..Dependency::default() },
    };
    for (n, block) in f.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate() {
            let site = Site::Inst(BlockId(n as u32), i);
            let arg = |i: usize| dependency(&defs, &inst.args[i]);
            let fact = match inst.op {
                Op::ReadReg(reg, _) => Dependency { link: reg == lr, offset: reg != lr, relative: false },
                Op::ReadMem(_) if local.contains(&site) || arg(0).link => {
                    Dependency { offset: true, ..Dependency::default() }
                }
                Op::WriteMem(_) if local.contains(&site) => continue,
                Op::WriteReg(..) => continue,
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                | Op::LaneMap { .. } | Op::ByteSelect => {
                    let mut fact = Dependency::default();
                    for arg in &inst.args {
                        let dep = dependency(&defs, arg);
                        fact.link |= dep.link;
                        fact.offset |= dep.offset;
                        fact.relative |= dep.relative;
                    }
                    if matches!(inst.op, Op::Binary(Binary::Add | Binary::Sub)) {
                        let (base, offset) = (arg(0), arg(1));
                        fact.relative |= (base.link && !offset.link && offset.offset)
                            || (matches!(inst.op, Op::Binary(Binary::Add)) && offset.link && !base.link && base.offset);
                    }
                    fact
                }
                Op::ReadMem(_) | Op::WriteMem(_) | Op::Fp(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_)
                | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => return false,
            };
            for b in &inst.results {
                defs.insert(b.id, fact);
            }
        }
    }
    let Term::IndirectJump { target, .. } = term else { return false };
    dependency(&defs, &target).relative
}

impl Leaf {
    pub(super) fn expand(&self, unit: &mut Lifted, site: BlockId, remaining: usize) -> bool {
        let Some(blocks) = unit.function.blocks.len().checked_add(self.function.blocks.len()) else { return false };
        // The synthesized resume has exactly one predecessor, removed by the splice.
        if blocks - 1 > remaining {
            return false;
        }
        // The inliner's prune step indexes edge destinations before checking the
        // merged function. A malformed caller window must not reach it.
        if unit.function.blocks.iter().flat_map(|b| b.term.edges())
            .any(|edge| edge.block.0 as usize >= unit.function.blocks.len())
        {
            return false;
        }
        let Ok(inlined) = inline_call(&unit.function, site, &self.function, CalleeReturn::Ret) else { return false };
        let call_site = Site::Term(site);
        let relocate = |site, block: &dyn Fn(BlockId) -> Option<BlockId>| match site {
            Site::Inst(id, i) => block(id).map(|id| Site::Inst(id, i)),
            Site::Term(id) => block(id).map(Site::Term),
        };
        let mut provenance = unit.provenance.remap(|site| relocate(site, &|id| inlined.caller.get(id.0 as usize).copied().flatten()));
        provenance.merge(self.provenance.remap(|site| relocate(site, &|id| inlined.callee.get(id.0 as usize).copied())));
        if (unit.provenance.contains_key(&call_site) || unit.provenance.transfer(site).is_some())
            && let Some(&exit) = inlined.callee.get(self.exit.0 as usize)
        {
            // Identify the contextual dispatch by the call site, not a shared
            // BX in the leaf. Its memory events retain their own source PCs.
            provenance.copy_site(&unit.provenance, call_site, Site::Term(exit));
        }
        unit.function = inlined.function;
        unit.provenance = provenance;
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn inline_keeps_unsourced_caller_and_leaf_origins() -> Result<(), String> {
        let entry = Address { context: ContextId(0), pc: 0x1000 };
        let target = Address { pc: 0x2000, ..entry };
        let mut caller = Lifted::new(ir_core::text::parse("fn @caller() -> () {
            entry: call 0:bv32, 8192:bv32, resume
            resume: ret
        }")?, Provenance::new(), 4);
        let mut callee = Lifted::new(ir_core::text::parse("fn @leaf() -> () {
            entry: %target: bv32 = read_reg[0, bv32]
            indirect_jump 0:bv32, %target
        }")?, Provenance::new(), 4);
        caller.bind_origins(entry);
        callee.bind_origins(target);
        let leaf = Leaf { function: callee.function, provenance: callee.provenance, exit: BlockId(0) };
        assert!(leaf.expand(&mut caller, BlockId(0), 8));
        let exit = BlockId(caller.function.blocks.iter().position(|b| matches!(b.term, Term::IndirectJump { .. }))
            .ok_or("missing inlined jump")? as u32);
        assert_eq!(caller.provenance.phase(Site::Inst(exit, 0)), Some((target, 0)));
        assert_eq!(caller.provenance.phase(Site::Term(exit)), Some((entry, 0)));
        assert!(caller.provenance.is_empty());
        Ok(())
    }
}
