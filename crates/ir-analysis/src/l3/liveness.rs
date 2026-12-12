use std::collections::{BTreeMap, BTreeSet, VecDeque};

use arch_common::{Abi, ReturnAddress};
use ir_core::{ast::*, provenance::Provenance};

use crate::{
    extract::destination, frame::{self, FrameContract}, project::{BoundSummaries, BoundSummary},
    slice::{Seed, SliceGraph},
};

use super::{CalleeInputs, ContinuationObservation, Plan, Projection};

#[derive(Clone, Debug, Default, PartialEq, Eq)]
struct Live {
    regs: BTreeSet<RegId>,
    // Abi does not give a closed architectural register bank. A callback or
    // unresolved transfer can observe registers not mentioned anywhere in the IR.
    opaque: u8,
}

const DEVICE: u8 = 1 << 0;
const BARRIER: u8 = 1 << 1;
const TRAP: u8 = 1 << 2;
const FLOAT_FAULT: u8 = 1 << 3;
const INDIRECT: u8 = 1 << 4;
const CALL: u8 = 1 << 5;

fn observations(opaque: u8) -> Vec<&'static str> {
    [(DEVICE, "device callback"), (BARRIER, "host barrier"), (TRAP, "trap"),
        (FLOAT_FAULT, "floating-point fault"), (INDIRECT, "unresolved indirect transfer"), (CALL, "unprojected call")]
        .into_iter().filter_map(|(bit, name)| (opaque & bit != 0).then_some(name)).collect()
}

impl Live {
    fn observe_all(&mut self, bank: &BTreeSet<RegId>, cause: u8) {
        self.regs.extend(bank.iter().copied());
        self.opaque |= cause;
    }

    fn step(&mut self, op: &Op, bank: &BTreeSet<RegId>) -> bool {
        match *op {
            Op::ReadReg(reg, _) => { self.regs.insert(reg); }
            Op::WriteReg(reg, _) => return self.regs.remove(&reg),
            Op::DeviceRead(..) | Op::DeviceWrite(..) => self.observe_all(bank, DEVICE),
            Op::Barrier(_) => self.observe_all(bank, BARRIER),
            Op::Fp(_) => self.observe_all(bank, FLOAT_FAULT),
            Op::Trap(_) => self.observe_all(bank, TRAP),
            Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Const(_) | Op::Unary(_)
            | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. } | Op::Concat | Op::ZExt(_)
            | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect => {}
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
        let Some(target) = destination(term) else { live.observe_all(bank, INDIRECT); return; };
        let summary = covered.or_else(|| self.summaries.get(&target));
        let (used, kills) = self.inputs.for_abi(&target, self.abi);
        if let Some(kills) = kills && !summary.is_some_and(|s| s.record.footprint.may_trap) {
            live.regs.retain(|r| !kills.contains(r));
        }
        if let Some(used) = used {
            live.regs.extend(used);
        } else if covered.is_none() {
            live.regs.extend(self.abi.args.iter().copied());
            // A missing callee signature does not establish FP inputs. Keep
            // existing definitions that it could read, without inventing lanes.
            live.regs.extend(self.abi.fp_args.iter().filter(|r| bank.contains(r)).copied());
        }
        live.regs.extend(self.abi.callee_saved.iter().copied());
        live.regs.insert(self.abi.stack_pointer);
        live.regs.extend(self.link());
        if let Some(summary) = summary {
            let footprint = &summary.record.footprint;
            live.regs.extend(footprint.register_reads.iter().copied().map(RegId));
            // A scoped return proof observes the entry divisor even if the
            // original machine body can compute its result without reading it.
            if let Some(claim) = summary.record.guarded_return {
                live.regs.insert(RegId(claim.divisor));
            }
            if footprint.may_trap { live.observe_all(bank, TRAP); }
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
        let abi_exit = abi.all_result_registers().chain(abi.callee_saved.iter().copied()).chain([abi.stack_pointer]).collect();
        let mut predecessors = vec![vec![]; f.blocks.len()];
        for (n, b) in f.blocks.iter().enumerate() {
            for edge in b.term.edges() { predecessors[edge.block.0 as usize].push(n); }
        }
        Ok(Self { predecessors, abi_exit, machine_returns })
    }

    fn at_term(
        &self, n: usize, term: &Term, ins: &[Live], bank: &BTreeSet<RegId>,
        call: &mut impl FnMut(usize, &Term, &mut Live),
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
            Term::IndirectJump { .. } => live.observe_all(bank, INDIRECT),
            Term::TrapExit(_) => live.observe_all(bank, TRAP),
            Term::Call { .. } => call(n, term, &mut live),
            Term::BranchIf { .. } | Term::Jump(_) => {}
        }
        live
    }

    fn solve(
        &self, f: &Function, bank: &BTreeSet<RegId>, call: &mut impl FnMut(usize, &Term, &mut Live),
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

struct ResultUses {
    conditions: Vec<RegId>,
    returns: Vec<(RegId, Vec<RegId>)>,
}

impl ResultUses {
    fn recover(summary: &BoundSummary) -> Result<Self, String> {
        let spec = summary.scalar_spec()?;
        let contract = &summary.record.contract;
        let graph = SliceGraph::new(spec)?;
        let registers = |params: &BTreeSet<ValueId>| {
            spec.params.iter().zip(&contract.parameters).filter_map(|(arg, reg)| {
                params.contains(&arg.id).then_some(RegId(reg.register))
            }).collect()
        };
        // The entire spec is total and pure. A dead result need not keep its
        // inputs live, but all still-executed branch conditions do.
        let conditions = graph.backward_all(spec.blocks.iter().filter_map(|block| {
            if let Term::BranchIf { cond, .. } = &block.term { Some(Seed::Operand(cond)) } else { None }
        }))?;
        let returns = contract.results.iter().enumerate().map(|(i, binding)| {
            let result = graph.backward_all(spec.blocks.iter().filter_map(|block| {
                if let Term::Return(values) = &block.term { Some(Seed::Operand(&values[i])) } else { None }
            }))?;
            Ok((RegId(binding.register), registers(&result.params)))
        }).collect::<Result<_, String>>()?;
        Ok(Self { conditions: registers(&conditions.params), returns })
    }

    fn transfer(&self, live: &mut Live, needed: &mut Vec<RegId>) {
        for (reg, inputs) in &self.returns {
            if live.regs.remove(reg) || live.opaque != 0 { needed.extend(inputs); }
        }
        live.regs.extend(needed.drain(..));
        live.regs.extend(&self.conditions);
    }
}

/// First assume all eligible candidates are inlined. Remove those whose omitted
/// outputs are observed; repeat because restoring a covered machine call can
/// expose additional machine inputs absent from the inlined spec.
pub(super) fn reject(
    f: &Function, projection: Projection, calls: &Calls<'_>, covered: &[Option<&BoundSummary>],
    plans: &mut [Option<Plan<'_>>],
) -> Result<Vec<(usize, ContinuationObservation)>, String> {
    let flow = Flow::new(f, calls.abi, projection)?;
    // Opaque callees can read incoming FP arguments even if they are absent
    // from every receipt. This is substitution liveness, not ABI input evidence.
    let bank: BTreeSet<_> = calls.abi.fp_args.iter().copied().chain(plans.iter().flatten().flat_map(|plan| {
        let record = &plan.summary.record;
        record.contract.clobbers.iter().chain(&record.footprint.register_writes).copied().map(RegId)
            .filter(|&reg| calls.abi.is_fp_arg(reg) || calls.abi.is_fp_result(reg))
    })).collect();
    let private = projection == Projection::AbiPrivate;
    let mut result_uses = BTreeMap::new();
    if private {
        for plan in plans.iter().flatten().filter(|p| p.summary.record.contract.results.len() > 1) {
            result_uses.entry(plan.callee).or_insert_with(|| ResultUses::recover(plan.summary).ok());
        }
    }
    let mut needed = Vec::new();
    let mut rejected = Vec::new();
    loop {
        let ins = flow.solve(f, &bank, &mut |n, term, live| {
            if let Some(plan) = &plans[n] && (private || covered[n].is_some()) {
                let c = &plan.summary.record.contract;
                let fallback = if plan.unresolved.is_empty() { None } else {
                    let mut fallback = live.clone();
                    calls.observe(term, None, &mut fallback, &bank);
                    Some(fallback)
                };
                if let Some(Some(uses)) = result_uses.get(&plan.callee) {
                    uses.transfer(live, &mut needed);
                } else {
                    for r in &c.results { live.regs.remove(&RegId(r.register)); }
                    live.regs.extend(c.parameters.iter().map(|r| RegId(r.register)));
                }
                if let Some(fallback) = fallback {
                    live.regs.extend(fallback.regs);
                    live.regs.extend(plan.unresolved.iter().map(|guard| RegId(guard.register)));
                    live.opaque |= fallback.opaque;
                }
            } else if let Some(summary) = covered[n] {
                if private {
                    calls.observe(term, Some(summary), live, &bank);
                } else {
                    for r in &summary.record.contract.results { live.regs.remove(&RegId(r.register)); }
                    live.regs.extend(summary.record.footprint.register_reads.iter().copied().map(RegId));
                    live.regs.extend(calls.link());
                }
            } else if private {
                calls.observe(term, None, live, &bank);
            } else {
                live.observe_all(&bank, CALL);
            }
        });
        let before = rejected.len();
        for (n, plan) in plans.iter_mut().enumerate() {
            let Some(candidate) = plan else { continue; };
            let Term::Call { continuation, .. } = &f.blocks[n].term else { unreachable!("planned call"); };
            let live = &ins[continuation.block.0 as usize];
            let c = &candidate.summary.record.contract;
            let unmodeled = live.regs.iter().filter(|r| {
                !(c.preserved.contains(&r.0) || c.results.iter().any(|p| p.register == r.0)
                    || **r == calls.abi.stack_pointer && candidate.summary.record.stack_return_adjust().is_some())
            }).copied().collect::<Vec<_>>();
            if unmodeled.is_empty() && live.opaque == 0 { continue; }
            *plan = None;
            rejected.push((n, ContinuationObservation {
                block: continuation.block, registers: unmodeled, host_observations: observations(live.opaque),
            }));
        }
        if rejected.len() == before { return Ok(rejected); }
    }
}

/// Remove dead architectural assignments from the projected copy, including
/// commits of SSA values that promotion had to spill at a call or machine exit.
/// The following SSA cleanup may remove now-unused infallible register reads.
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
    let mut call = |n: usize, term: &Term, live: &mut Live| {
        calls.observe(term, covered.get(origins[n].0 as usize).copied().flatten(), live, &bank);
    };
    let ins = flow.solve(f, &bank, &mut call);
    let mut trimmed = false;
    let mut dead = Vec::new();
    for (n, b) in f.blocks.iter_mut().enumerate() {
        let mut live = flow.at_term(n, &b.term, &ins, &bank, &mut call);
        dead.extend(b.insts.iter().enumerate().rev().filter_map(|(i, inst)| {
            (!live.step(&inst.op, &bank)).then_some(i)
        }));
        if dead.is_empty() { continue; }
        trimmed = true;
        super::tidy::retain_insts(b, BlockId(n as u32), source, |i, _| {
            if dead.last() == Some(&i) { dead.pop(); false } else { true }
        });
    }
    Ok(trimmed)
}
