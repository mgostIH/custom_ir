use std::collections::{BTreeMap, BTreeSet, VecDeque};

use arch_common::{Abi, ReturnAddress};
use ir_core::{ast::*, provenance::Provenance};

use crate::{extract::destination, frame::{self, FrameContract}};
use super::{CalleeInputs, ContinuationObservation};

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
            Op::Observe(_) | Op::Barrier(_) => self.observe_all(bank, BARRIER),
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
        &self, term: &Term, live: &mut Live, bank: &BTreeSet<RegId>,
    ) {
        let Some(target) = destination(term) else { live.observe_all(bank, INDIRECT); return; };
        let (used, kills) = self.inputs.for_abi(&target, self.abi);
        if let Some(kills) = kills {
            live.regs.retain(|r| !kills.contains(r));
        }
        if let Some(used) = used {
            live.regs.extend(used);
        } else {
            live.regs.extend(self.abi.args.iter().copied());
            // A missing callee signature does not establish FP inputs. Keep
            // existing definitions that it could read, without inventing lanes.
            live.regs.extend(
                self.abi
                    .fp_args
                    .iter()
                    .flat_map(|&r| [Some(r), self.abi.vector_high_companion(r)].into_iter().flatten())
                    .filter(|r| bank.contains(r)),
            );
        }
        live.regs.extend(self.abi.callee_saved.iter().copied());
        live.regs.insert(self.abi.stack_pointer);
        live.regs.extend(self.link());
    }
}

struct Flow {
    predecessors: Vec<Vec<usize>>,
    abi_exit: BTreeSet<RegId>,
    machine_returns: BTreeMap<BlockId, frame::MachineReturn>,
}

impl Flow {
    fn new(f: &Function, abi: &Abi<'_>, contract: FrameContract) -> Result<Self, String> {
        let machine_returns = if f.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. })) {
            frame::recover_verified(f, abi, contract, None)?.machine_returns
        } else { BTreeMap::new() };
        let abi_exit = abi
            .all_result_registers_with_companions()
            .chain(abi.callee_saved.iter().copied())
            .chain([abi.stack_pointer])
            .collect();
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

/// Register demand and opaque observations at each original call continuation,
/// keyed by the caller block. This does not decide which calls can be bound.
pub fn continuations(
    f: &Function, abi: &Abi<'_>, frame: FrameContract, inputs: &CalleeInputs,
) -> Result<BTreeMap<BlockId, ContinuationObservation>, String> {
    ir_core::verify::verify(f)?;
    let flow = Flow::new(f, abi, frame)?;
    let bank = abi
        .fp_args
        .iter()
        .flat_map(|&r| [Some(r), abi.vector_high_companion(r)].into_iter().flatten())
        .collect();
    let calls = Calls { abi, inputs };
    let ins = flow.solve(f, &bank, &mut |_, term, live| match frame {
        FrameContract::StrictFlatMemory => live.observe_all(&bank, CALL),
        FrameContract::AbiPrivateLocals => calls.observe(term, live, &bank),
    });
    Ok(f.blocks.iter().enumerate().filter_map(|(n, b)| {
        let Term::Call { continuation, .. } = &b.term else { return None };
        let live = &ins[continuation.block.0 as usize];
        Some((BlockId(n as u32), ContinuationObservation {
            block: continuation.block, registers: live.regs.iter().copied().collect(),
            host_observations: observations(live.opaque),
        }))
    }).collect())
}

/// Remove dead architectural assignments from the projected copy, including
/// commits of SSA values that promotion had to spill at a call or machine exit.
/// The following SSA cleanup may remove now-unused infallible register reads.
pub(super) fn trim_writes(
    f: &mut Function, source: &mut Provenance, calls: &Calls<'_>,
) -> Result<bool, String> {
    // At an opaque barrier, only registers actually written in this function
    // are candidates for removal. A definite overwrite still kills demand.
    let bank: BTreeSet<_> = f.blocks.iter().flat_map(|b| &b.insts).filter_map(|i| {
        if let Op::WriteReg(r, _) = i.op { Some(r) } else { None }
    }).collect();
    if bank.is_empty() { return Ok(false); }
    let flow = Flow::new(f, calls.abi, FrameContract::AbiPrivateLocals)?;
    let mut call = |_: usize, term: &Term, live: &mut Live| calls.observe(term, live, &bank);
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
