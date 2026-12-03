use std::collections::{BTreeSet, VecDeque};

use arch_common::{Abi, ReturnAddress};
use ir_core::{MemoryContract, ast::*, memory::RegisterEffect};

use crate::{extract::destination, frame::{self, FrameContract}, project::BoundSummaries};

use super::{CalleeInputs, Plan, Projection};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Live {
    regs: BTreeSet<RegId>,
    // Abi does not give a closed architectural register bank. A callback or
    // unresolved transfer can observe registers not mentioned anywhere in the IR.
    opaque: bool,
}

/// First assume all eligible candidates are inlined. Remove those whose omitted
/// outputs are observed; repeat because restoring a covered machine call can
/// expose additional machine inputs absent from the inlined spec.
pub(super) fn reject(
    f: &Function, abi: &Abi<'_>, summaries: &BoundSummaries, projection: Projection,
    inputs: &CalleeInputs, plans: &mut [Option<Plan<'_>>],
) -> Result<Vec<(usize, String)>, String> {
    let private = projection == Projection::AbiPrivate;
    let link = match abi.return_address {
        ReturnAddress::Interwork { reg } | ReturnAddress::Link { reg, .. } => Some(reg),
        ReturnAddress::None | ReturnAddress::Stack { .. } => None,
    };
    let recovered = if f.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. })) {
        let contract = if private { FrameContract::AbiPrivateLocals } else { FrameContract::StrictFlatMemory };
        Some(frame::recover_verified(f, abi, contract, None)?)
    } else { None };
    let returns = |n: usize| recovered.as_ref().is_some_and(|r| r.machine_returns.contains_key(&BlockId(n as u32)));
    let abi_exit: BTreeSet<_> = abi.results.iter().chain(abi.callee_saved).copied().chain([abi.stack_pointer]).collect();
    let mut predecessors = vec![vec![]; f.blocks.len()];
    for (n, b) in f.blocks.iter().enumerate() {
        for edge in b.term.edges() { predecessors[edge.block.0 as usize].push(n); }
    }
    let covered: Vec<_> = plans.iter().map(|plan| plan.as_ref()
        .filter(|p| p.unresolved.is_empty()).map(|p| p.summary)).collect();
    let mut rejected = Vec::new();
    loop {
        let mut ins = vec![Live::default(); f.blocks.len()];
        let mut pending: VecDeque<_> = (0..ins.len()).rev().collect();
        let mut queued = vec![true; ins.len()];
        while let Some(n) = pending.pop_front() {
            queued[n] = false;
            let block = &f.blocks[n];
            let mut live = Live::default();
            for e in block.term.edges() {
                let other = &ins[e.block.0 as usize];
                live.regs.extend(other.regs.iter().copied());
                live.opaque |= other.opaque;
            }
            match &block.term {
                Term::Return(_) => live.regs.extend(abi_exit.iter().copied()),
                Term::IndirectJump { .. } if returns(n) => live.regs.extend(abi_exit.iter().copied()),
                Term::IndirectJump { .. } | Term::TrapExit(_) => live.opaque = true,
                Term::Call { .. } => {
                    if let Some(summary) = covered[n] {
                        let c = &summary.record.contract;
                        for r in &c.results { live.regs.remove(&RegId(r.register)); }
                        live.regs.extend(c.parameters.iter().map(|r| RegId(r.register)));
                        if plans[n].is_none() {
                            // The domain is still established. The real callee may read
                            // more registers to produce its nonscalar outputs, but need
                            // not be treated as an entirely unknown ABI call.
                            live.regs.extend(summary.record.footprint.register_reads.iter().copied().map(RegId));
                            live.regs.extend(link);
                        }
                    } else if private {
                        // Caller arguments (and any additional known uses) are observations.
                        // No inferred continuation kill here: residual calls have no exact output.
                        let target = destination(&block.term);
                        if let Some(used) = target.and_then(|a| inputs.for_abi(&a, abi)) {
                            live.regs.extend(used);
                        } else {
                            live.regs.extend(abi.args.iter().copied());
                        }
                        live.regs.extend(abi.callee_saved.iter().copied());
                        live.regs.insert(abi.stack_pointer);
                        live.regs.extend(link);
                        if let Some(summary) = target.and_then(|a| summaries.get(&a)) {
                            live.regs.extend(summary.record.footprint.register_reads.iter().copied().map(RegId));
                        }
                    } else {
                        live.opaque = true;
                    }
                }
                Term::BranchIf { .. } | Term::Jump(_) => {}
            }
            for inst in block.insts.iter().rev() {
                if let Op::ReadReg(r, _) = inst.op {
                    live.regs.insert(r);
                } else if let Op::WriteReg(r, _) = inst.op {
                    live.regs.remove(&r);
                } else if MemoryContract::Normal.register_effect(&inst.op) != RegisterEffect::Preserve {
                    live.opaque = true;
                }
            }
            if live != ins[n] {
                ins[n] = live;
                for &p in &predecessors[n] {
                    if !std::mem::replace(&mut queued[p], true) { pending.push_back(p); }
                }
            }
        }
        let before = rejected.len();
        for (n, plan) in plans.iter_mut().enumerate() {
            let Some(candidate) = plan else { continue; };
            let Term::Call { continuation, .. } = &f.blocks[n].term else { unreachable!("planned call"); };
            let live = &ins[continuation.block.0 as usize];
            let c = &candidate.summary.record.contract;
            let unmodeled = live.regs.iter().filter(|r| {
                !c.preserved.contains(&r.0) && !c.results.iter().any(|p| p.register == r.0)
            }).map(|r| format!("r{}", r.0)).collect::<Vec<_>>();
            let reason = if !unmodeled.is_empty() {
                format!("continuation may observe unmodeled register outputs: {}", unmodeled.join(", "))
            } else if live.opaque {
                "continuation can expose the unmodeled register bank at an opaque event or transfer".into()
            } else { continue; };
            *plan = None;
            rejected.push((n, reason));
        }
        if rejected.len() == before { return Ok(rejected); }
    }
}
