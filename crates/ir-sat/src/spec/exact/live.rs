//! Backwards register demand on the original CFG. SSA operands (including
//! addresses, flags, target expressions and delay slots) are charged at their
//! ReadReg definitions. Values already captured in SSA survive a call unchanged.
use super::*;
use crate::spec::CutValue;
use std::collections::{BTreeSet, VecDeque};

type Live = BTreeSet<RegId>;

fn call_reads(plan: &crate::receipt::CallPlan, owner: Address, site: BlockId, all: &Live) -> Live {
    let mut reads = Live::new();
    let mut visited = BTreeSet::new();
    let mut work = vec![(owner, site)];
    while let Some((at, block)) = work.pop() {
        let Some(binding) = plan.site(at, block) else { return all.clone() };
        let p = &binding.program;
        reads.extend(plan.guard_registers(at, block));
        if !visited.insert(p.entry()) { continue; }
        if let Some(m) = p.machine_body() { reads.insert(m.sp); }
        if let Some(arch_common::call::ReturnStorage::Link { reg }) = p.boundary().map(|b| b.storage()) {
            reads.insert(reg);
        }
        for (n, b) in p.original().function().blocks.iter().enumerate() {
            if matches!(b.term, ast::Term::Call { .. }) { work.push((p.entry(), BlockId(n as u32))); }
            for i in &b.insts {
                if let Op::ReadReg(r, _) = i.op { reads.insert(r); }
            }
        }
    }
    reads
}

pub(super) fn continuation(c: &Contract, plan: &crate::receipt::CallPlan, at: Address, inherited: Option<&Live>) -> Vec<Live> {
    let program = &plan.bodies.programs()[&at];
    let f = program.original().function();
    let mut roots = inherited.cloned().unwrap_or_else(|| plan.observed_registers().iter().copied().collect());
    if let Some(m) = program.machine_body() { roots.insert(m.sp); }
    let mut all = roots.clone();
    for p in plan.bodies.programs().values() {
        for i in p.original().function().blocks.iter().flat_map(|b| &b.insts) {
            if let Op::ReadReg(r, _) | Op::WriteReg(r, _) = i.op { all.insert(r); }
        }
    }
    let n = f.blocks.len();
    let mut incoming = vec![Live::new(); n];
    let mut preds = vec![Vec::new(); n];
    let mut reads = vec![Live::new(); n];
    let mut kills = vec![Live::new(); n];
    for (index, b) in f.blocks.iter().enumerate() {
        let id = BlockId(index as u32);
        for edge in b.term.edges() { preds[edge.block.0 as usize].push(index); }
        let demand = &mut reads[index];
        match b.term {
            ast::Term::Return(_) => demand.extend(&roots),
            ast::Term::IndirectJump { .. } if crate::receipt::return_operand(program, id).is_some()
                || (inherited.is_none() && matches!(c.binary_exit, BinaryExit::Indirect(_))) => demand.extend(&roots),
            ast::Term::TrapExit(_) | ast::Term::IndirectJump { .. } => demand.extend(&all),
            ast::Term::Call { .. } => demand.extend(call_reads(plan, at, id, &all)),
            ast::Term::Jump(_) | ast::Term::BranchIf { .. } => (),
        }
        for i in b.insts.iter().rev() {
            match i.op {
                Op::ReadReg(r, _) => { demand.insert(r); }
                // The lifters express a partial register update as an explicit
                // read/merge/full write. Never kill a wider architectural cell.
                Op::WriteReg(r, w) if program.machine_body().is_none_or(|m| m.registers.get(&r) == Some(&w)) => {
                    demand.remove(&r);
                    kills[index].insert(r);
                }
                Op::ReadMem(_) | Op::WriteMem(_) | Op::Fp(_) => {
                    // The fault successor leaves before any following write.
                    demand.extend(&roots);
                }
                Op::ReadInput(0, ast::Width::B16) if c.symbolic_undefined_flags && c.binary_bus == Bus::Flat => (),
                Op::ReadInput(..) | Op::Havoc(_) | Op::Trap(_) | Op::Observe(_) | Op::DeviceRead(..)
                | Op::DeviceWrite(..) | Op::Barrier(_) => demand.extend(&all),
                Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select
                | Op::Extract { .. } | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_)
                | Op::LaneMap { .. } | Op::ByteSelect | Op::WriteReg(..) => (),
            }
        }
    }
    if inherited.is_none() {
        for cut in &c.loops {
            let args = cut.invariant.args.iter().chain(cut.extra.iter().flat_map(|p| &p.args))
                .chain(cut.variant.iter().flat_map(|m| &m.args)).chain(cut.split.iter().map(|s| &s.value));
            for arg in args {
                if let CutValue::Register(r) = arg { reads[cut.header].insert(*r); }
            }
        }
    }
    // Generate/kill transfer functions are monotone. Each newly demanded
    // architectural identity propagates to all predecessors until stable.
    let mut work: VecDeque<_> = (0..n).rev().collect();
    let mut queued = vec![true; n];
    while let Some(i) = work.pop_front() {
        queued[i] = false;
        let mut next = std::mem::take(&mut reads[i]);
        for edge in f.blocks[i].term.edges() { next.extend(incoming[edge.block.0 as usize].difference(&kills[i])); }
        let old = incoming[i].len();
        incoming[i].append(&mut next);
        if incoming[i].len() != old {
            for &pred in &preds[i] {
                if !std::mem::replace(&mut queued[pred], true) { work.push_back(pred); }
            }
        }
    }
    incoming
}
