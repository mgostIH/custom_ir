//! Recover stack accesses as side-table metadata over verified IR.
use std::collections::{BTreeMap, HashMap, VecDeque};

use arch_common::Abi;
use ir_core::{
    ast::*,
    memory::{MemoryContract, RegisterEffect},
    provenance::Site,
    verify::verify,
};

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Frame {
    pub slots: BTreeMap<(i64, Width), Slot>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SlotKind {
    Local,
    /// At or above entry SP; may hold arguments or ABI bookkeeping such as a return address.
    Incoming,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Slot {
    /// Signed byte displacement from the function's entry stack pointer.
    pub offset: i64,
    pub width: Width,
    pub kind: SlotKind,
    pub reads: Vec<Site>,
    pub writes: Vec<Site>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Fact {
    Const(u64),
    Stack(i64),
}

type Registers = HashMap<RegId, Fact>;
type Values = HashMap<ValueId, Definition>;

struct Definition {
    block: usize,
    fact: Option<Fact>,
    users: Vec<usize>,
}

fn definitions(f: &Function) -> Values {
    let mut defs = Values::new();
    for (block, body) in f.blocks.iter().enumerate() {
        let bindings = body
            .params
            .iter()
            .chain(body.insts.iter().flat_map(|i| &i.results));
        for binding in bindings {
            defs.insert(
                binding.id,
                Definition {
                    block,
                    fact: None,
                    users: Vec::new(),
                },
            );
        }
    }
    // A definition can be used directly in any dominated block, not just on its outgoing edges.
    for (block, body) in f.blocks.iter().enumerate() {
        let mut watch = |arg: &Operand| {
            if let Operand::Value(id) = arg
                && let Some(def) = defs.get_mut(id)
                && def.block != block
                && def.users.last() != Some(&block)
            {
                def.users.push(block);
            }
        };
        body.insts.iter().flat_map(|i| &i.args).for_each(&mut watch);
        body.term.visit_operands(watch);
    }
    defs
}

fn immediate(bits: &Bits) -> Option<Fact> {
    (bits.width().bits() <= 64).then(|| Fact::Const(bits.low_u64()))
}

fn operand(values: &Values, arg: &Operand) -> Option<Fact> {
    match arg {
        Operand::Imm(bits) => immediate(bits),
        Operand::Value(id) => values.get(id).and_then(|def| def.fact),
    }
}

struct Work {
    queue: VecDeque<usize>,
    queued: Vec<bool>,
}

impl Work {
    fn push(&mut self, block: usize) {
        if !self.queued[block] {
            self.queued[block] = true;
            self.queue.push_back(block);
        }
    }

    fn pop(&mut self) -> Option<usize> {
        let block = self.queue.pop_front()?;
        self.queued[block] = false;
        Some(block)
    }

    fn define(&mut self, values: &mut Values, id: ValueId, fact: Option<Fact>) {
        let def = values.get_mut(&id).expect("verified definition");
        if def.fact != fact {
            def.fact = fact;
            for &user in &def.users {
                self.push(user);
            }
        }
    }
}

fn binary(
    op: Binary,
    lhs: Fact,
    rhs: Fact,
    carry: u64,
    width: Width,
    entry_alignment: u64,
) -> Option<Fact> {
    use Fact::{Const, Stack};
    let shift = 64 - width.bits();
    let mask = u64::MAX >> shift;
    let constant = |bits| Const(bits & mask);
    // Bitvector displacements use the unique signed representative at the pointer width.
    let stack = |bits: u64| Stack(((bits << shift) as i64) >> shift);
    let add = |a: u64, b| a.wrapping_add(b).wrapping_add(carry);
    let sub = |a: u64, b| a.wrapping_sub(b).wrapping_sub(carry);
    Some(match (op, lhs, rhs) {
        (Binary::Add, Const(a), Const(b)) => constant(add(a, b)),
        (Binary::Sub, Const(a), Const(b)) => constant(sub(a, b)),
        (Binary::And, Const(a), Const(b)) => constant(a & b),
        (Binary::Add, Stack(a), Const(b)) | (Binary::Add, Const(b), Stack(a)) => {
            stack(add(a as u64, b))
        }
        (Binary::Sub, Stack(a), Const(b)) => stack(sub(a as u64, b)),
        (Binary::Sub, Stack(a), Stack(b)) => constant(sub(a as u64, b as u64)),
        (Binary::And, Stack(offset), Const(bits)) | (Binary::And, Const(bits), Stack(offset)) => {
            let cleared = !bits & mask;
            // These bits of (entry SP + offset) are known from alignment alone.
            if cleared & !(entry_alignment - 1) != 0 {
                return None;
            }
            stack(offset as u64 & bits)
        }
        _ => return None,
    })
}

#[allow(
    clippy::wildcard_enum_match_arm,
    reason = "unrecognized expressions lose the affine stack fact"
)]
fn result(inst: &Inst, values: &Values, regs: &Registers, abi: &Abi<'_>) -> Option<Fact> {
    use Fact::{Const, Stack};
    let width = inst.results.first()?.width;
    if width.bits() > 64 {
        return None;
    }
    let arg = |i: usize| operand(values, &inst.args[i]);
    let arith = |op, carry| {
        binary(
            op,
            arg(0)?,
            arg(1)?,
            carry,
            width,
            u64::from(abi.stack_alignment),
        )
    };
    match &inst.op {
        Op::Const(bits) => immediate(bits),
        Op::ReadReg(reg, _) if *reg != abi.stack_pointer || width == abi.pointer_width => {
            regs.get(reg).copied()
        }
        Op::Binary(op @ (Binary::Add | Binary::Sub | Binary::And)) => arith(*op, 0),
        Op::Adc | Op::Sbb => {
            let Const(carry) = arg(2)? else { return None };
            let op = if inst.op == Op::Adc {
                Binary::Add
            } else {
                Binary::Sub
            };
            arith(op, carry)
        }
        Op::Unary(op @ (Unary::Neg | Unary::Not)) => {
            let Const(bits) = arg(0)? else { return None };
            let folded = if *op == Unary::Neg {
                bits.wrapping_neg()
            } else {
                !bits
            };
            Some(Const(folded & (u64::MAX >> (64 - width.bits()))))
        }
        Op::Select => match arg(0) {
            Some(Const(0)) => arg(2),
            Some(Const(_)) => arg(1),
            _ => arg(1).filter(|on_true| Some(*on_true) == arg(2)),
        },
        Op::Extract { lo: 0, .. } | Op::Trunc(_) | Op::ZExt(_) | Op::SExt(_)
            if width == abi.pointer_width =>
        {
            // A Stack fact already has pointer width, so only identity casts preserve it.
            arg(0).filter(|fact| matches!(fact, Stack(_)))
        }
        _ => None,
    }
}

struct Inputs {
    regs: Registers,
    params: Vec<Option<Fact>>,
}

impl Inputs {
    fn merge(&mut self, regs: &Registers, params: impl Iterator<Item = Option<Fact>>) -> bool {
        let previous_reg_count = self.regs.len();
        self.regs.retain(|reg, fact| regs.get(reg) == Some(fact));
        let mut changed = self.regs.len() != previous_reg_count;
        for (old, new) in self.params.iter_mut().zip(params) {
            if old.is_some() && *old != new {
                *old = None;
                changed = true;
            }
        }
        changed
    }
}

/// Recover accesses whose address is a single constant displacement from entry SP on all paths.
/// Calls preserve callee-saved registers and apply the ABI's return adjustment to SP
/// at the continuation. Clobbering host effects may change any register.
pub fn recover(f: &Function, abi: &Abi<'_>) -> Result<Frame, String> {
    verify(f)?;
    if abi.pointer_width.bits() > 64 {
        return Err("stack pointer width exceeds 64 bits".into());
    }
    if !abi.stack_alignment.is_power_of_two() {
        return Err("entry stack alignment must be a power of two".into());
    }

    let mut values = definitions(f);
    let mut inputs: Vec<Option<Inputs>> = f.blocks.iter().map(|_| None).collect();
    // Entry has an implicit predecessor even when an IR edge branches back to it.
    inputs[0] = Some(Inputs {
        regs: Registers::from([(abi.stack_pointer, Fact::Stack(0))]),
        params: Vec::new(),
    });
    let mut work = Work {
        queue: VecDeque::new(),
        queued: vec![false; f.blocks.len()],
    };
    work.push(0);
    let mut regs = Registers::new();
    // First visits follow reachable edges, so dominant SSA definitions have already run.
    // After that, a register or SSA fact can only stay exact or become unknown.
    while let Some(index) = work.pop() {
        let Some(input) = &inputs[index] else {
            continue;
        };
        let body = &f.blocks[index];
        regs.clear();
        regs.extend(input.regs.iter().map(|(&id, &fact)| (id, fact)));
        for (param, &fact) in body.params.iter().zip(&input.params) {
            work.define(&mut values, param.id, fact);
        }
        for inst in &body.insts {
            if let Op::WriteReg(reg, width) = inst.op {
                let fact = operand(&values, &inst.args[0]);
                if let Some(fact) = fact
                    && (reg != abi.stack_pointer || width == abi.pointer_width)
                {
                    regs.insert(reg, fact);
                } else {
                    regs.remove(&reg);
                }
            } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                regs.clear();
            } else if let Some(binding) = inst.results.first() {
                let fact = result(inst, &values, &regs, abi);
                work.define(&mut values, binding.id, fact);
            }
        }
        if matches!(body.term, Term::Call { .. }) {
            regs.retain(|reg, _| *reg == abi.stack_pointer || abi.callee_saved.contains(reg));
            if abi.call_return_stack_adjust != 0
                && let Some(sp) = regs.get_mut(&abi.stack_pointer)
            {
                *sp = binary(
                    Binary::Add,
                    *sp,
                    Fact::Const(abi.call_return_stack_adjust.into()),
                    0,
                    abi.pointer_width,
                    abi.stack_alignment.into(),
                )
                .expect("adding a constant to SP");
            }
        }
        // If a fact is lost, the other edge becomes reachable as well. Unknown never deletes an
        // earlier contribution. Edge arguments read the source SSA values in parallel.
        let taken = if let Term::BranchIf { cond, .. } = &body.term
            && let Some(Fact::Const(bits)) = operand(&values, cond)
        {
            Some(usize::from(bits == 0))
        } else {
            None
        };
        for (edge_index, edge) in body.term.edges().enumerate() {
            if taken.is_some_and(|taken| taken != edge_index) {
                continue;
            }
            let dest = edge.block.0 as usize;
            let params = edge.args.iter().map(|arg| operand(&values, arg));
            let changed = if let Some(input) = &mut inputs[dest] {
                input.merge(&regs, params)
            } else {
                inputs[dest] = Some(Inputs {
                    regs: regs.clone(),
                    params: params.collect(),
                });
                true
            };
            if changed {
                work.push(dest);
            }
        }
    }

    // Emit only fixed-point facts, not provisional offsets seen on the first pass through a loop.
    let mut frame = Frame::default();
    for (block, (body, input)) in f.blocks.iter().zip(&inputs).enumerate() {
        if input.is_none() {
            continue;
        }
        for (index, inst) in body.insts.iter().enumerate() {
            let (access, write) = if let Op::ReadMem(a) = inst.op {
                (a, false)
            } else if let Op::WriteMem(a) = inst.op {
                (a, true)
            } else {
                continue;
            };
            let Some(Fact::Stack(offset)) = operand(&values, &inst.args[0]) else {
                continue;
            };
            let width = access.width;
            let slot = frame.slots.entry((offset, width)).or_insert_with(|| Slot {
                offset,
                width,
                kind: if offset < 0 {
                    SlotKind::Local
                } else {
                    SlotKind::Incoming
                },
                reads: Vec::new(),
                writes: Vec::new(),
            });
            let sites = if write {
                &mut slot.writes
            } else {
                &mut slot.reads
            };
            sites.push(Site::Inst(BlockId(block as u32), index));
        }
    }
    Ok(frame)
}
