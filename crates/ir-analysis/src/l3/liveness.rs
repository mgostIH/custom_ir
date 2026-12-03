use std::collections::{BTreeMap, BTreeSet, VecDeque};

use arch_common::{Abi, ReturnAddress};
use ir_core::{MemoryContract, ast::*, memory::RegisterEffect, provenance::{Provenance, Site}};

use crate::{extract::destination, frame::{self, FrameContract}, project::{BoundSummaries, BoundSummary}};

use super::{CalleeInputs, Plan, Projection};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Live {
    regs: BTreeSet<RegId>,
    // Abi does not give a closed architectural register bank. A callback or
    // unresolved transfer can observe registers not mentioned anywhere in the IR.
    opaque: bool,
}

impl Live {
    fn observe_all(&mut self, bank: &BTreeSet<RegId>) {
        self.regs.extend(bank.iter().copied());
        self.opaque = true;
    }

    fn step(&mut self, op: &Op, bank: &BTreeSet<RegId>) -> bool {
        if let Op::ReadReg(r, _) = *op {
            self.regs.insert(r);
        } else if let Op::WriteReg(r, _) = *op {
            return self.regs.remove(&r);
        } else if MemoryContract::Normal.register_effect(op) != RegisterEffect::Preserve {
            self.observe_all(bank);
        }
        true
    }
}

pub(super) struct Calls<'a> {
    pub abi: &'a Abi<'a>,
    pub summaries: &'a BoundSummaries,
    pub inputs: &'a CalleeInputs,
}

impl Calls<'_> {
    fn link(&self) -> Option<RegId> {
        match self.abi.return_address {
            ReturnAddress::Interwork { reg } | ReturnAddress::Link { reg, .. } => Some(reg),
            ReturnAddress::None | ReturnAddress::Stack { .. } => None,
        }
    }

    fn observe(
        &self, term: &Term, covered: Option<&BoundSummary>, live: &mut Live, bank: &BTreeSet<RegId>,
    ) {
        let Some(target) = destination(term) else { live.observe_all(bank); return; };
        let summary = covered.or_else(|| self.summaries.get(&target));
        let (used, kills) = self.inputs.for_abi(&target, self.abi);
        if let Some(kills) = kills && !summary.is_some_and(|s| s.record.footprint.may_trap) {
            live.regs.retain(|r| !kills.contains(r));
        }
        if let Some(used) = used {
            live.regs.extend(used);
        } else if covered.is_none() {
            live.regs.extend(self.abi.args.iter().copied());
        }
        live.regs.extend(self.abi.callee_saved.iter().copied());
        live.regs.insert(self.abi.stack_pointer);
        live.regs.extend(self.link());
        if let Some(summary) = summary {
            let footprint = &summary.record.footprint;
            live.regs.extend(footprint.register_reads.iter().copied().map(RegId));
            if footprint.may_trap { live.observe_all(bank); }
        }
    }
}

struct Flow {
    predecessors: Vec<Vec<usize>>,
    abi_exit: BTreeSet<RegId>,
    machine_returns: BTreeMap<BlockId, frame::MachineReturn>,
}

impl Flow {
    fn new(f: &Function, abi: &Abi<'_>, projection: Projection) -> Result<Self, String> {
        let machine_returns = if f.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. })) {
            let contract = match projection {
                Projection::AbiPrivate => FrameContract::AbiPrivateLocals,
                Projection::NoPrivateStack => FrameContract::StrictFlatMemory,
            };
            frame::recover_verified(f, abi, contract, None)?.machine_returns
        } else { BTreeMap::new() };
        let abi_exit = abi.results.iter().chain(abi.callee_saved).copied().chain([abi.stack_pointer]).collect();
        let mut predecessors = vec![vec![]; f.blocks.len()];
        for (n, b) in f.blocks.iter().enumerate() {
            for edge in b.term.edges() { predecessors[edge.block.0 as usize].push(n); }
        }
        Ok(Self { predecessors, abi_exit, machine_returns })
    }

    fn at_term(
        &self, n: usize, term: &Term, ins: &[Live], bank: &BTreeSet<RegId>,
        call: &impl Fn(usize, &Term, &mut Live),
    ) -> Live {
        let mut live = Live::default();
        for e in term.edges() {
            let successor = &ins[e.block.0 as usize];
            live.regs.extend(successor.regs.iter().copied());
            live.opaque |= successor.opaque;
        }
        match term {
            Term::Return(_) => live.regs.extend(self.abi_exit.iter().copied()),
            Term::IndirectJump { .. } if self.machine_returns.contains_key(&BlockId(n as u32)) =>
            {
                // The context and target operands still carry the machine link.
                // Even a result used as a GBA return scratch is an ABI result.
                live.regs.extend(self.abi_exit.iter().copied());
            }
            Term::IndirectJump { .. } | Term::TrapExit(_) => live.observe_all(bank),
            Term::Call { .. } => call(n, term, &mut live),
            Term::BranchIf { .. } | Term::Jump(_) => {}
        }
        live
    }

    fn solve(
        &self, f: &Function, bank: &BTreeSet<RegId>, call: &impl Fn(usize, &Term, &mut Live),
    ) -> Vec<Live> {
        let mut ins = vec![Live::default(); f.blocks.len()];
        let mut pending: VecDeque<_> = (0..ins.len()).rev().collect();
        let mut queued = vec![true; ins.len()];
        while let Some(n) = pending.pop_front() {
            queued[n] = false;
            let block = &f.blocks[n];
            let mut live = self.at_term(n, &block.term, &ins, bank, call);
            for inst in block.insts.iter().rev() { live.step(&inst.op, bank); }
            if live != ins[n] {
                ins[n] = live;
                for &p in &self.predecessors[n] {
                    if !std::mem::replace(&mut queued[p], true) { pending.push_back(p); }
                }
            }
        }
        ins
    }
}

/// First assume all eligible candidates are inlined. Remove those whose omitted
/// outputs are observed; repeat because restoring a covered machine call can
/// expose additional machine inputs absent from the inlined spec.
pub(super) fn reject(
    f: &Function, projection: Projection, calls: &Calls<'_>, covered: &[Option<&BoundSummary>],
    plans: &mut [Option<Plan<'_>>],
) -> Result<Vec<(usize, String)>, String> {
    let flow = Flow::new(f, calls.abi, projection)?;
    let bank = BTreeSet::new();
    let private = projection == Projection::AbiPrivate;
    let mut rejected = Vec::new();
    loop {
        let ins = flow.solve(f, &bank, &|n, term, live| {
            if let Some(summary) = covered[n] {
                let c = &summary.record.contract;
                if plans[n].is_some() || !private {
                    for r in &c.results { live.regs.remove(&RegId(r.register)); }
                }
                live.regs.extend(c.parameters.iter().map(|r| RegId(r.register)));
                if plans[n].is_none() {
                    if private {
                        calls.observe(term, Some(summary), live, &bank);
                    } else {
                        live.regs.extend(summary.record.footprint.register_reads.iter().copied().map(RegId));
                        live.regs.extend(calls.link());
                    }
                }
            } else if private {
                calls.observe(term, None, live, &bank);
            } else {
                live.observe_all(&bank);
            }
        });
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

/// Remove dead architectural assignments from the projected copy, including
/// commits of SSA values that promotion had to spill at a call or machine exit.
/// Keep every explicit register read, even if its SSA result is unused.
pub(super) fn trim_writes(
    f: &mut Function, source: &mut Provenance, calls: &Calls<'_>,
    origins: &[BlockId], covered: &[Option<&BoundSummary>],
) -> Result<bool, String> {
    // At an opaque barrier, only registers actually written in this function
    // are candidates for removal. A definite overwrite still kills demand.
    let bank: BTreeSet<_> = f.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| {
        if let Op::WriteReg(r, _) = i.op { Some(r) } else { None }
    }).collect();
    if bank.is_empty() { return Ok(false); }
    let flow = Flow::new(f, calls.abi, Projection::AbiPrivate)?;
    let call = |n: usize, term: &Term, live: &mut Live| {
        calls.observe(term, covered.get(origins[n].0 as usize).copied().flatten(), live, &bank);
    };
    let ins = flow.solve(f, &bank, &call);
    let mut trimmed = false;
    let mut dead = Vec::new();
    for (n, b) in f.blocks.iter_mut().enumerate() {
        let mut live = flow.at_term(n, &b.term, &ins, &bank, &call);
        dead.extend(b.insts.iter().enumerate().rev().filter_map(|(i, inst)| {
            (!live.step(&inst.op, &bank)).then_some(i)
        }));
        if dead.is_empty() { continue; }
        trimmed = true;
        let mut old = 0;
        let mut new = 0;
        let id = BlockId(n as u32);
        b.insts.retain(|_| {
            let keep = dead.last() != Some(&old);
            if !keep { dead.pop(); }
            if !keep || old != new {
                let bundle = source.remove(&Site::Inst(id, old));
                if keep && let Some(bundle) = bundle {
                    source.insert(Site::Inst(id, new), bundle);
                }
            }
            old += 1;
            new += usize::from(keep);
            keep
        });
    }
    Ok(trimmed)
}
