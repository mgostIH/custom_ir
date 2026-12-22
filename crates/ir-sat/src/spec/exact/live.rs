//! Backwards may-read-before-write register demand on the original CFG at
//! invocation granularity. SSA operands (including addresses, flags, target
//! expressions and delay slots) are charged at their `ReadReg` definitions.
//! Values already captured in SSA survive a call unchanged.
use super::*;
use ast::Width;
use crate::spec::CutValue;
use std::collections::{BTreeMap, BTreeSet, VecDeque};

type Live = BTreeSet<RegId>;

struct BlockTransfer {
    /// Registers demanded by the block itself before any full-width kill
    /// preceding them (includes `ReadReg`, fault/side-effect demands, and
    /// terminator demands for non-call terminators).
    reads: Live,
    /// Full-width architectural writes guaranteed along this block's linear
    /// body. Partial-width writes are never placed here.
    kill: Live,
    /// For `Term::Call`, the continuation block index whose live-in set feeds
    /// the interprocedural callee transfer.
    call_continuation: Option<usize>,
}

fn is_full_width_write(widths: Option<&BTreeMap<RegId, Width>>, reg: RegId, width: Width) -> bool {
    widths.is_none_or(|m| m.get(&reg) == Some(&width))
}

fn collect_all(c: &Contract, plan: &crate::receipt::CallPlan, inherited: Option<&Live>) -> Live {
    let mut all = inherited
        .cloned()
        .unwrap_or_else(|| plan.observed_registers().iter().copied().collect());
    all.extend(plan.all_guard_registers());
    if inherited.is_none() {
        for cut in &c.loops {
            let args = cut
                .invariant
                .args
                .iter()
                .chain(cut.extra.iter().flat_map(|p| &p.args))
                .chain(cut.variant.iter().flat_map(|m| &m.args))
                .chain(cut.split.iter().map(|s| &s.value));
            for arg in args {
                if let CutValue::Register(r) = arg {
                    all.insert(*r);
                }
            }
        }
    }
    for p in plan.bodies.programs().values() {
        if let Some(m) = p.machine_body() {
            all.insert(m.sp);
        }
        if let Some(arch_common::call::ReturnStorage::Link { reg }) = p.boundary().map(|b| b.storage()) {
            all.insert(reg);
        }
        for i in p.original().function().blocks.iter().flat_map(|b| &b.insts) {
            if let Op::ReadReg(r, _) | Op::WriteReg(r, _) = i.op {
                all.insert(r);
            }
        }
    }
    all
}

/// Analyze one function under a caller-supplied post-return demand `inherited`.
/// Returns `(entry_live, per_block_live, hit_cycle_fallback)`.
///
/// Soundness invariants:
/// - Only full-width `WriteReg`s guaranteed on the path remove a register.
/// - Partial-width writes are treated conservatively (never kill).
/// - `Term::TrapExit(_)` drops the execution path in `spec::exact` (`exact.rs:1633`)
///   without observing architectural registers; any branch guards computing the
///   trap edge and any memory/fault/event ops before it remain charged.
/// - Unresolved indirect jumps, missing `plan.site` bindings, cyclic call chains,
///   and unmodeled observations fall back conservatively to `all`.
fn analyze(
    c: &Contract,
    plan: &crate::receipt::CallPlan,
    at: Address,
    inherited: Option<&Live>,
    all: &Live,
    visiting: &mut BTreeSet<Address>,
    cache: &mut BTreeMap<(Address, Live), Live>,
) -> (Vec<Live>, bool) {
    let program = &plan.bodies.programs()[&at];
    let f = program.original().function();
    let mut roots = inherited
        .cloned()
        .unwrap_or_else(|| plan.observed_registers().iter().copied().collect());
    if let Some(m) = program.machine_body() {
        roots.insert(m.sp);
    }
    if let Some(arch_common::call::ReturnStorage::Link { reg }) = program.boundary().map(|b| b.storage()) {
        roots.insert(reg);
    }
    let n = f.blocks.len();
    let mut preds = vec![Vec::new(); n];
    let mut transfers = Vec::with_capacity(n);
    for (index, b) in f.blocks.iter().enumerate() {
        let id = BlockId(index as u32);
        for edge in b.term.edges() {
            preds[edge.block.0 as usize].push(index);
        }
        let mut reads = Live::new();
        let mut kill = Live::new();
        let mut call_continuation = None;
        match &b.term {
            ast::Term::Return(_) => reads.extend(&roots),
            ast::Term::IndirectJump { .. }
                if crate::receipt::return_operand(program, id).is_some()
                    || (inherited.is_none() && matches!(c.binary_exit, BinaryExit::Indirect(_))) =>
            {
                reads.extend(&roots);
            }
            // `exact.rs:1633` discards `TrapExit(_)` paths without reading registers.
            ast::Term::TrapExit(_) => (),
            // Unresolved indirect transfers retain full-demand fallback.
            ast::Term::IndirectJump { .. } => reads.extend(all),
            ast::Term::Call { continuation, .. } => {
                call_continuation = Some(continuation.block.0 as usize);
            }
            ast::Term::Jump(_) | ast::Term::BranchIf { .. } => (),
        }
        for i in b.insts.iter().rev() {
            match i.op {
                Op::ReadReg(r, _) => {
                    reads.insert(r);
                }
                // The lifters express a partial register update as an explicit
                // read/merge/full write. Never kill a wider architectural cell.
                Op::WriteReg(r, w)
                    if is_full_width_write(program.machine_body().map(|m| &m.registers), r, w) =>
                {
                    reads.remove(&r);
                    kill.insert(r);
                }
                Op::ReadMem(_) | Op::WriteMem(_) | Op::Fp(_) => {
                    // The fault successor leaves before any following write.
                    reads.extend(&roots);
                }
                Op::ReadInput(0, ast::Width::B16)
                    if c.symbolic_undefined_flags && c.binary_bus == Bus::Flat => {}
                // `exact.rs:1471-1479` cuts and discards `Op::Trap(_)` paths without
                // reading registers (and elimination is disabled when `self.open`).
                // Any branch guards and prior reads/writes remain charged.
                Op::Trap(_) => (),
                Op::ReadInput(..)
                | Op::Havoc(_)
                | Op::Observe(_)
                | Op::DeviceRead(..)
                | Op::DeviceWrite(..)
                | Op::Barrier(_) => reads.extend(all),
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
                | Op::WriteReg(..) => (),
            }
        }
        transfers.push(BlockTransfer {
            reads,
            kill,
            call_continuation,
        });
    }
    if inherited.is_none() {
        for cut in &c.loops {
            let args = cut
                .invariant
                .args
                .iter()
                .chain(cut.extra.iter().flat_map(|p| &p.args))
                .chain(cut.variant.iter().flat_map(|m| &m.args))
                .chain(cut.split.iter().map(|s| &s.value));
            for arg in args {
                if let CutValue::Register(r) = arg {
                    transfers[cut.header].reads.insert(*r);
                }
            }
        }
    }
    let mut incoming = vec![Live::new(); n];
    let mut hit_cycle = false;
    let mut work: VecDeque<_> = (0..n).rev().collect();
    let mut queued = vec![true; n];
    while let Some(i) = work.pop_front() {
        queued[i] = false;
        let t = &transfers[i];
        let out_live = if let Some(cont) = t.call_continuation {
            let id = BlockId(i as u32);
            let after = &incoming[cont];
            call_transfer(c, plan, at, id, after, all, visiting, cache, &mut hit_cycle)
        } else {
            let mut out = Live::new();
            for edge in f.blocks[i].term.edges() {
                out.extend(&incoming[edge.block.0 as usize]);
            }
            out
        };
        let mut next = t.reads.clone();
        next.extend(out_live.difference(&t.kill));
        let old = incoming[i].len();
        incoming[i].append(&mut next);
        if incoming[i].len() != old {
            for &pred in &preds[i] {
                if !std::mem::replace(&mut queued[pred], true) {
                    work.push_back(pred);
                }
            }
        }
    }
    (incoming, hit_cycle)
}

#[allow(clippy::too_many_arguments)]
fn call_transfer(
    c: &Contract,
    plan: &crate::receipt::CallPlan,
    owner: Address,
    site: BlockId,
    after: &Live,
    all: &Live,
    visiting: &mut BTreeSet<Address>,
    cache: &mut BTreeMap<(Address, Live), Live>,
    hit_cycle: &mut bool,
) -> Live {
    let Some(binding) = plan.site(owner, site) else {
        *hit_cycle = true;
        return all.clone();
    };
    let callee = binding.program.entry();
    let mut required = Live::new();
    // Always retain receipt guard inputs, callee stack pointer, and link
    // register even if the original callee body overwrites them later.
    required.extend(plan.guard_registers(owner, site));
    if let Some(m) = binding.program.machine_body() {
        required.insert(m.sp);
    }
    if let Some(arch_common::call::ReturnStorage::Link { reg }) = binding.program.boundary().map(|b| b.storage()) {
        required.insert(reg);
    }
    if !visiting.insert(callee) {
        *hit_cycle = true;
        return all.clone();
    }
    let key = (callee, after.clone());
    let callee_live = if let Some(cached) = cache.get(&key) {
        cached.clone()
    } else {
        let (blocks, sub_cyclic) = analyze(c, plan, callee, Some(after), all, visiting, cache);
        let entry_live = blocks.into_iter().next().unwrap_or_default();
        if sub_cyclic {
            *hit_cycle = true;
        } else {
            cache.insert(key, entry_live.clone());
        }
        entry_live
    };
    visiting.remove(&callee);
    required.extend(callee_live);
    required
}

pub(super) fn continuation(
    c: &Contract,
    plan: &crate::receipt::CallPlan,
    at: Address,
    inherited: Option<&Live>,
) -> Vec<Live> {
    let all = collect_all(c, plan, inherited);
    let mut visiting = BTreeSet::from([at]);
    let mut cache = BTreeMap::new();
    let (live, _) = analyze(c, plan, at, inherited, &all, &mut visiting, &mut cache);
    live
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn partial_width_write_never_kills_wider_architectural_register() {
        let mut widths = BTreeMap::new();
        widths.insert(RegId(0), Width::B64);
        widths.insert(RegId(3), Width::B16);
        assert!(is_full_width_write(Some(&widths), RegId(0), Width::B64));
        assert!(!is_full_width_write(Some(&widths), RegId(0), Width::B32));
        assert!(!is_full_width_write(Some(&widths), RegId(0), Width::B8));
        assert!(is_full_width_write(Some(&widths), RegId(3), Width::B16));
        assert!(!is_full_width_write(Some(&widths), RegId(3), Width::B8));
        // Unknown register in a mapped machine body is never assumed killed.
        assert!(!is_full_width_write(Some(&widths), RegId(9), Width::B64));
        // Unmapped non-machine bodies have no width map.
        assert!(is_full_width_write(None, RegId(3), Width::B8));
    }
}
