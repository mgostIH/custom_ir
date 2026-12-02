//! Recover stack accesses as side-table metadata over verified IR.
use std::collections::{BTreeMap, HashMap, VecDeque};

use arch_common::Abi;
use ir_core::{
    ast::*,
    memory::{MemoryContract, RegisterEffect},
    provenance::Site,
    verify::verify,
};

mod webs;
pub use webs::ScopedSlot;

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Frame {
    pub slots: BTreeMap<(i64, Width), Slot>,
    /// Def-use webs for slots that can be tracked without ambiguous aliases.
    pub scoped: Vec<ScopedSlot>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SlotKind {
    Local,
    /// At or above entry SP; may hold arguments or ABI bookkeeping such as a return address.
    Incoming,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SlotLifetime {
    NonEscaping,
    /// May be exposed, overlapped, or clobbered through an untracked address/effect.
    Escaping,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Slot {
    /// Signed byte displacement from the function's entry stack pointer.
    pub offset: i64,
    pub width: Width,
    pub kind: SlotKind,
    pub lifetime: SlotLifetime,
    pub reads: Vec<Site>,
    pub writes: Vec<Site>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Fact {
    Unknown,
    Const(u64),
    Stack(i64),
    /// Stack-derived on at least one path, but no single affine displacement is valid.
    StackUnknown,
}

impl Fact {
    fn stack_derived(self) -> bool {
        matches!(self, Self::Stack(_) | Self::StackUnknown)
    }

    fn exact(self) -> Option<Self> {
        matches!(self, Self::Const(_) | Self::Stack(_)).then_some(self)
    }

    fn join(self, other: Self) -> Self {
        if self == other {
            self
        } else if self.stack_derived() || other.stack_derived() {
            Self::StackUnknown
        } else {
            Self::Unknown
        }
    }
}

type Registers = HashMap<RegId, Fact>;
type Values = HashMap<ValueId, Definition>;

struct Definition {
    block: usize,
    fact: Fact,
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
                    fact: Fact::Unknown,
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

fn operand(values: &Values, arg: &Operand) -> Fact {
    match arg {
        Operand::Imm(bits) => immediate(bits).unwrap_or(Fact::Unknown),
        Operand::Value(id) => values.get(id).map_or(Fact::Unknown, |def| def.fact),
    }
}

fn write_reg(regs: &mut Registers, reg: RegId, width: Width, mut fact: Fact, abi: &Abi<'_>) {
    if reg == abi.stack_pointer && width != abi.pointer_width {
        fact = if fact.stack_derived() {
            Fact::StackUnknown
        } else {
            Fact::Unknown
        };
    }
    if fact == Fact::Unknown {
        regs.remove(&reg);
    } else {
        regs.insert(reg, fact);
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

    fn define(&mut self, values: &mut Values, id: ValueId, fact: Fact) {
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
fn exact_result(inst: &Inst, values: &Values, abi: &Abi<'_>) -> Option<Fact> {
    use Fact::{Const, Stack};
    let width = inst.results.first()?.width;
    if width.bits() > 64 {
        return None;
    }
    let arg = |i: usize| operand(values, &inst.args[i]).exact();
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
        Op::Extract { lo: 0, .. } | Op::Trunc(_) | Op::ZExt(_) | Op::SExt(_)
            if width == abi.pointer_width =>
        {
            // A Stack fact already has pointer width, so only identity casts preserve it.
            arg(0).filter(|fact| matches!(fact, Stack(_)))
        }
        _ => None,
    }
}

fn stack_taint(inst: &Inst, values: &Values) -> Fact {
    if inst
        .args
        .iter()
        .any(|arg| operand(values, arg).stack_derived())
    {
        Fact::StackUnknown
    } else {
        Fact::Unknown
    }
}

fn result(inst: &Inst, values: &Values, regs: &Registers, abi: &Abi<'_>) -> Fact {
    if let Op::ReadReg(reg, width) = inst.op {
        let fact = regs.get(&reg).copied().unwrap_or(Fact::Unknown);
        if reg == abi.stack_pointer && (width != abi.pointer_width || fact == Fact::Unknown) {
            Fact::StackUnknown
        } else {
            fact
        }
    } else if inst.op == Op::Select {
        let arg = |i: usize| operand(values, &inst.args[i]);
        match arg(0) {
            Fact::Const(0) => arg(2),
            Fact::Const(_) => arg(1),
            Fact::Unknown | Fact::Stack(_) | Fact::StackUnknown => arg(1).join(arg(2)),
        }
    } else if inst.op.is_pure() {
        exact_result(inst, values, abi).unwrap_or_else(|| stack_taint(inst, values))
    } else {
        // A load does not derive its payload from its address. Stores of stack-derived
        // values already make the frame ineligible for splitting.
        Fact::Unknown
    }
}

struct Inputs {
    regs: Registers,
    params: Vec<Fact>,
}

impl Inputs {
    fn merge(&mut self, regs: &Registers, params: impl Iterator<Item = Fact>) -> bool {
        let mut changed = false;
        self.regs.retain(|reg, fact| {
            let joined = fact.join(regs.get(reg).copied().unwrap_or(Fact::Unknown));
            changed |= *fact != joined;
            *fact = joined;
            joined != Fact::Unknown
        });
        for (&reg, &fact) in regs {
            if fact.stack_derived()
                && let std::collections::hash_map::Entry::Vacant(slot) = self.regs.entry(reg)
            {
                slot.insert(Fact::StackUnknown);
                changed = true;
            }
        }
        for (old, new) in self.params.iter_mut().zip(params) {
            let joined = old.join(new);
            changed |= *old != joined;
            *old = joined;
        }
        changed
    }
}

fn mark_overlaps(slots: &mut BTreeMap<(i64, Width), Slot>, pointer_width: Width) {
    if slots.len() < 2 {
        return;
    }
    // Work in unsigned residues to avoid signed overflow and detect aliases across either
    // boundary of the guest address space. Split circular byte intervals into linear spans.
    let modulus = 1u128 << pointer_width.bits();
    let mut spans = Vec::with_capacity(slots.len());
    for &key @ (offset, width) in slots.keys() {
        let start = u128::from(offset as u64) % modulus;
        let bytes = u128::from(width.bits() / 8);
        if bytes >= modulus {
            spans.push((0, modulus, key));
        } else {
            let end = start + bytes;
            spans.push((start, end.min(modulus), key));
            if end > modulus {
                spans.push((0, end - modulus, key));
            }
        }
    }
    spans.sort_unstable();
    let mut active = None;
    for (start, end, key) in spans {
        // The span ending last is a witness for any overlap of this span. Any other
        // still-active span already met that witness or a previous span ending later.
        if let Some((previous_end, previous_key)) = active
            && start < previous_end
        {
            slots.get_mut(&key).expect("known slot").lifetime = SlotLifetime::Escaping;
            slots.get_mut(&previous_key).expect("known slot").lifetime = SlotLifetime::Escaping;
        }
        if active.is_none_or(|(previous_end, _)| end > previous_end) {
            active = Some((end, key));
        }
    }
}

fn exposes_stack(body: &Block, values: &Values, input: &Inputs, abi: &Abi<'_>) -> bool {
    let exposes = |arg: &Operand| operand(values, arg).stack_derived();
    let result_exposes = || {
        // Host clobbers are already accounted for when classifying instructions.
        abi.results.iter().any(|reg| {
            body.insts
                .iter()
                .rev()
                .find_map(|inst| {
                    if let Op::WriteReg(written, _) = inst.op
                        && written == *reg
                    {
                        Some(exposes(&inst.args[0]))
                    } else {
                        None
                    }
                })
                .unwrap_or_else(|| input.regs.get(reg).is_some_and(|fact| fact.stack_derived()))
        })
    };
    match &body.term {
        // A call can inspect the register bank and address memory relative to its own SP.
        // Without a callee effect summary, even the absence of an explicit stack argument
        // does not prove that the caller's slots are private across the continuation.
        Term::Call { .. } => true,
        Term::Return(args) => args.iter().any(exposes) || result_exposes(),
        // Machine returns are represented by indirect jumps and expose ABI result registers.
        Term::IndirectJump { context, target } => {
            exposes(context) || exposes(target) || result_exposes()
        }
        Term::BranchIf { cond, .. } => abi.pointer_width == Width::B1 && exposes(cond),
        Term::Jump(_) | Term::TrapExit(_) => false,
    }
}

/// Recover accesses whose address is a single constant displacement from entry SP on all paths.
/// Calls preserve callee-saved registers and apply the ABI's return adjustment to SP
/// at the continuation. Clobbering host effects may change any register.
/// Escaping and potentially aliased slots retain their coarse reads and writes but have no webs.
pub fn recover(f: &Function, abi: &Abi<'_>) -> Result<Frame, String> {
    verify(f)?;
    recover_verified(f, abi)
}

pub(crate) fn recover_verified(f: &Function, abi: &Abi<'_>) -> Result<Frame, String> {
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
    // Charge block visits to initial reachability, at most two losses of precision per
    // input component, or up to three notifications (including first definition) per SSA use.
    let reg_count = f
        .blocks
        .iter()
        .flat_map(|b| &b.insts)
        .filter(|inst| matches!(inst.op, Op::WriteReg(..)))
        .count()
        .saturating_add(1)
        .min(usize::from(u16::MAX) + 1);
    let mut visits_left = f.blocks.iter().fold(0usize, |bound, b| {
        bound
            .saturating_add(1 + 2 * reg_count)
            .saturating_add(b.params.len().saturating_mul(2))
    });
    for def in values.values() {
        visits_left = visits_left.saturating_add(def.users.len().saturating_mul(3));
    }
    // First visits follow reachable edges, so dominant SSA definitions have already run.
    // After that, a register or SSA fact can only lose precision, preserving stack provenance.
    while let Some(index) = work.pop() {
        visits_left = visits_left
            .checked_sub(1)
            .ok_or("stack affine recovery iteration bound exceeded")?;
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
                write_reg(&mut regs, reg, width, operand(&values, &inst.args[0]), abi);
            } else if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                regs.clear();
            } else if let Some(binding) = inst.results.first() {
                let fact = result(inst, &values, &regs, abi);
                work.define(&mut values, binding.id, fact);
                if inst.results.len() > 1 {
                    let taint = stack_taint(inst, &values);
                    for binding in &inst.results[1..] {
                        work.define(&mut values, binding.id, taint);
                    }
                }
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
                .unwrap_or(*sp);
            }
        }
        // If a fact is lost, the other edge becomes reachable as well. Unknown never deletes an
        // earlier contribution. Edge arguments read the source SSA values in parallel.
        let taken = if let Term::BranchIf { cond, .. } = &body.term
            && let Fact::Const(bits) = operand(&values, cond)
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
    let mut escaping = false;
    for (block, (body, input)) in f.blocks.iter().zip(&inputs).enumerate() {
        let Some(input) = input else { continue };
        for (index, inst) in body.insts.iter().enumerate() {
            let (access, write) = if let Op::ReadMem(a) = inst.op {
                (a, false)
            } else if let Op::WriteMem(a) = inst.op {
                (a, true)
            } else {
                // Losing the affine form in an expression exposes an unknown portion
                // of the frame, as does an opaque host effect.
                escaping = escaping
                    || MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber
                    || inst.op.is_pure()
                        && inst
                            .results
                            .first()
                            .is_some_and(|b| values[&b.id].fact == Fact::StackUnknown)
                    || inst.op == Op::Select
                        && abi.pointer_width == Width::B1
                        && operand(&values, &inst.args[0]).stack_derived();
                continue;
            };
            let address = operand(&values, &inst.args[0]);
            // A lost stack address can access any slot. Unknown ordinary reads cannot kill
            // reaching stores, but an ordinary write not proven stack-relative has no
            // frame-disjointness guarantee. Storing an address also exposes the frame.
            escaping = escaping
                || address == Fact::StackUnknown
                || write
                    && (!matches!(address, Fact::Stack(_))
                        || operand(&values, &inst.args[1]).stack_derived());
            let Fact::Stack(offset) = address else {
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
                lifetime: SlotLifetime::NonEscaping,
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
        escaping = escaping || exposes_stack(body, &values, input, abi);
    }
    if escaping {
        // No stack object bounds are known: a published pointer permits addressing
        // other parts of the frame, not just the byte at its recovered offset.
        for slot in frame.slots.values_mut() {
            slot.lifetime = SlotLifetime::Escaping;
        }
    } else {
        mark_overlaps(&mut frame.slots, abi.pointer_width);
    }
    frame.scoped = webs::split(f, &frame.slots)?;
    Ok(frame)
}
