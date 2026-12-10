use super::cfg::{Cfg, index};
use crate::dossier::Input;
use ir_analysis::{effects::Effects, extract::destination};
use ir_core::{
    ast::*,
    memory::RegisterEffect,
    provenance::{Address, Site},
};
use std::collections::{BTreeMap, HashMap, VecDeque};

#[derive(Clone, Copy)]
pub(super) struct Def<'a> {
    pub inst: &'a Inst,
    pub site: Site,
    pub lane: usize,
}

pub(super) struct Values<'a> {
    defs: HashMap<ValueId, Def<'a>>,
    widths: HashMap<ValueId, Width>,
}

impl<'a> Values<'a> {
    pub fn new(body: &'a Function) -> Self {
        let mut widths: HashMap<_, _> = body.params.iter().map(|b| (b.id, b.width)).collect();
        let mut defs = HashMap::new();
        for (n, block) in body.blocks.iter().enumerate() {
            widths.extend(block.params.iter().map(|b| (b.id, b.width)));
            for (i, inst) in block.insts.iter().enumerate() {
                for (lane, binding) in inst.results.iter().enumerate() {
                    widths.insert(binding.id, binding.width);
                    defs.insert(
                        binding.id,
                        Def {
                            inst,
                            site: Site::Inst(BlockId(n as u32), i),
                            lane,
                        },
                    );
                }
            }
        }
        Self { defs, widths }
    }

    pub fn def(&self, arg: &Operand) -> Option<Def<'a>> {
        self.defs.get(&value(arg)?).copied()
    }

    pub fn width(&self, arg: &Operand) -> Width {
        match arg {
            Operand::Imm(bits) => bits.width(),
            Operand::Value(id) => self.widths[id],
        }
    }

    pub fn bits<'b>(&self, arg: &'b Operand) -> Option<&'b Bits>
    where
        'a: 'b,
    {
        match arg {
            Operand::Imm(bits) => Some(bits),
            Operand::Value(_) => {
                let Op::Const(bits) = &self.def(arg)?.inst.op else {
                    return None;
                };
                Some(bits)
            }
        }
    }

    pub fn small(&self, arg: &Operand) -> Option<u64> {
        self.bits(arg)
            .filter(|b| b.width().bits() <= 64)
            .map(Bits::low_u64)
    }

    pub fn zero_side<'b>(&self, a: &'b Operand, b: &'b Operand) -> Option<&'b Operand> {
        if self.small(b) == Some(0) {
            Some(a)
        } else if self.small(a) == Some(0) {
            Some(b)
        } else {
            None
        }
    }

    pub fn base_offset<'b>(&self, arg: &'b Operand) -> Option<(&'b Operand, i64)>
    where
        'a: 'b,
    {
        let Def { inst, lane: 0, .. } = self.def(arg)? else {
            return None;
        };
        let [a, b] = inst.args.as_slice() else {
            return None;
        };
        let signed = |o: &Operand| {
            let bits = self.width(o).bits();
            let shift = 64u16.checked_sub(bits)?;
            Some(((self.small(o)? << shift) as i64) >> shift)
        };
        if inst.op == Op::Binary(Binary::Add) {
            signed(b)
                .map(|k| (a, k))
                .or_else(|| signed(a).map(|k| (b, k)))
        } else if inst.op == Op::Binary(Binary::Sub) {
            signed(b).map(|k| (a, k.wrapping_neg()))
        } else {
            None
        }
    }
}

pub(super) fn value(arg: &Operand) -> Option<ValueId> {
    match arg {
        Operand::Value(id) => Some(*id),
        Operand::Imm(_) => None,
    }
}

pub(super) fn flag(input: &Input<'_>, reg: RegId, width: Width) -> u8 {
    if width != Width::B1 {
        return 0;
    }
    let name = input.supplements.reg_names.and_then(|lookup| lookup(reg));
    // Use the lifter's architectural register names, never positional IDs.
    match (input.isa, name) {
        ("x86", Some("cf")) | ("gba" | "arm" | "thumb", Some("c")) => 1,
        ("x86", Some("zf")) | ("gba" | "arm" | "thumb", Some("z")) => 2,
        ("x86", Some("sf")) | ("gba" | "arm" | "thumb", Some("n")) => 4,
        ("x86", Some("of")) | ("gba" | "arm" | "thumb", Some("v")) => 8,
        ("x86", Some("pf")) => 16,
        ("x86", Some("af")) => 32,
        _ => 0,
    }
}

const ALL_FLAGS: u8 = 63;

#[derive(Clone, Copy, Default)]
struct Transfer {
    reads: u8,
    kills: u8,
}

impl Transfer {
    const OPAQUE: Self = Self { reads: ALL_FLAGS, kills: 0 };

    fn before(self, after: u8) -> u8 {
        self.reads | (after & !self.kills)
    }

    fn then(self, next: Self) -> Self {
        Self { reads: self.before(next.reads), kills: self.kills | next.kills }
    }
}

fn inst_transfer(input: &Input<'_>, inst: &Inst) -> Transfer {
    if let Op::ReadReg(r, w) = inst.op {
        Transfer { reads: flag(input, r, w), kills: 0 }
    } else if let Op::WriteReg(r, w) = inst.op {
        Transfer { reads: 0, kills: flag(input, r, w) }
    } else if input.memory.register_effect(&inst.op) != RegisterEffect::Preserve {
        Transfer::OPAQUE
    } else {
        Transfer::default()
    }
}

fn call_transfer(input: &Input<'_>, effects: &BTreeMap<Address, Effects>, target: Option<Address>) -> Transfer {
    let mask = |regs: &std::collections::BTreeSet<RegId>| {
        regs.iter().fold(0, |m, &r| m | flag(input, r, Width::B1))
    };
    target.and_then(|target| effects.get(&target))
        .filter(|e| e.register_transfer_safe())
        .map_or(Transfer::OPAQUE, |e| Transfer {
            reads: mask(&e.raw_register_inputs) | mask(&e.register_inputs),
            kills: mask(&e.must_write_regs),
        })
}

/// Conservative return-observation masks for the supplied module. Each edge
/// carries only the output flags that can survive to the owner's caller.
pub(super) fn caller_flags(input: &Input<'_>, effects: &BTreeMap<Address, Effects>) -> BTreeMap<Address, u8> {
    let mut masks = BTreeMap::<Address, u8>::new();
    let mut all = 0;
    let mut edges = BTreeMap::<Address, Vec<(Option<Address>, u8)>>::new();
    for (&owner, body) in input.functions {
        if let Some(index) = input.supplements.index {
            let outputs = index.summary(owner).into_iter().flat_map(|row| row.outputs.iter().copied());
            let bits = outputs.chain(index.continuation_reads(owner))
                .fold(0, |m, r| m | flag(input, RegId(r), Width::B1));
            if bits != 0 { *masks.entry(owner).or_default() |= bits; }
        }
        let frame = input.analysis.frames.get(&owner);
        let ranges = input.analysis.ranges.get(&owner);
        let provenance = input.provenance.get(&owner);
        let has_calls = body.blocks.iter().any(|b| matches!(b.term, Term::Call { .. }));
        let mut calls = Vec::new();
        let (mut transfers, mut exits) = (Vec::new(), Vec::new());
        let mut pred = if has_calls { vec![Vec::new(); body.blocks.len()] } else { Vec::new() };
        for (n, b) in body.blocks.iter().enumerate() {
            let id = BlockId(n as u32);
            let (mut transfer, mut exit) = (Transfer::default(), 0);
            match &b.term {
                Term::Return(_) => exit = ALL_FLAGS,
                Term::IndirectJump { .. } if frame.is_some_and(|f| f.machine_returns.contains_key(&id)) => exit = ALL_FLAGS,
                Term::IndirectJump { context, target } => {
                    let constant = |arg: &Operand| match arg {
                        Operand::Imm(bits) if bits.width().bits() <= 64 => Some(bits.low_u64()),
                        Operand::Imm(_) => None,
                        Operand::Value(_) => {
                            let (lo, hi) = ranges?.operand(id, arg)?.unsigned()?;
                            (lo == hi).then_some(lo)
                        }
                    };
                    let target = constant(context).and_then(|c| u32::try_from(c).ok())
                        .zip(constant(target)).map(|(c, pc)| Address { context: ContextId(c), pc });
                    edges.entry(owner).or_default().push((target, ALL_FLAGS));
                    transfer = call_transfer(input, effects, target);
                    exit = ALL_FLAGS;
                }
                Term::Call { continuation, .. } => {
                    let info = input.analysis.calls.get(&(owner, id));
                    let target = destination(&b.term).or_else(|| info.and_then(|c| c.target));
                    transfer = call_transfer(input, effects, target);
                    let continuation_id = continuation.block;
                    let resume = &body.blocks[index(continuation_id)];
                    let linked_tail = resume.insts.is_empty()
                        && matches!(&resume.term, Term::Return(values) if values.is_empty())
                        && provenance.and_then(|p| p.get(&Site::Term(id)))
                            .is_some_and(|bundle| provenance.and_then(|p| p.get(&Site::Term(continuation_id))) == Some(bundle));
                    calls.push((target, index(continuation_id), linked_tail));
                }
                Term::Jump(_) | Term::BranchIf { .. } | Term::TrapExit(_) => {}
            }
            if has_calls {
                for edge in b.term.edges() { pred[index(edge.block)].push(n); }
                transfers.push(b.insts.iter().rev().fold(transfer, |acc, inst| inst_transfer(input, inst).then(acc)));
                exits.push(exit);
            }
        }
        if calls.is_empty() { continue; }

        // Track local reads and values that can reach a return separately.
        // A subsequent call can read a flag and can also definitely kill it.
        let mut live = vec![(0, 0); body.blocks.len()];
        let mut queued = vec![true; live.len()];
        let mut work: VecDeque<_> = (0..live.len()).rev().collect();
        while let Some(n) = work.pop_front() {
            queued[n] = false;
            let (reads, passes) = body.blocks[n].term.edges().fold((0, exits[n]), |(r, p), edge| {
                let (next_reads, next_passes) = live[index(edge.block)];
                (r | next_reads, p | next_passes)
            });
            let transfer = transfers[n];
            let before = (transfer.before(reads), passes & !transfer.kills);
            if before == live[n] { continue; }
            live[n] = before;
            for &p in &pred[n] {
                if !std::mem::replace(&mut queued[p], true) { work.push_back(p); }
            }
        }
        for (target, continuation, linked_tail) in calls {
            let (observed, passes) = if linked_tail { (0, ALL_FLAGS) } else { live[continuation] };
            // Inferred call outputs are possible writes, not evidence that
            // the caller actually observes them.
            if passes != 0 { edges.entry(owner).or_default().push((target, passes)); }
            if observed != 0 {
                if let Some(target) = target { *masks.entry(target).or_default() |= observed; }
                else { all |= observed; }
            }
        }
    }
    let mut work: VecDeque<_> = masks.keys().copied().collect();
    while let Some(owner) = work.pop_front() {
        let bits = masks[&owner] & !all;
        if bits == 0 { continue; }
        for &(target, passes) in edges.get(&owner).into_iter().flatten() {
            let carried = bits & passes;
            if carried == 0 { continue; }
            if let Some(target) = target {
                let mask = masks.entry(target).or_default();
                if carried & !*mask != 0 {
                    *mask |= carried;
                    work.push_back(target);
                }
            } else {
                all |= carried;
            }
        }
    }
    if all != 0 {
        for &entry in input.functions.keys() { *masks.entry(entry).or_default() |= all; }
    }
    masks
}

pub(super) fn flag_writes(
    body: &Function,
    input: &Input<'_>,
    cfg: &Cfg,
    effects: &BTreeMap<Address, Effects>,
    entry: Address,
    observed: u8,
) -> Vec<Vec<bool>> {
    let pass = Transfer::default();
    let abi_return = Transfer {
        reads: input
            .abi
            .all_result_registers()
            .chain(input.abi.callee_saved.iter().copied())
            .fold(observed, |m, r| m | flag(input, r, Width::B1)),
        kills: 0,
    };
    let inst_transfer = |inst: &Inst| inst_transfer(input, inst);
    let terms: Vec<_> = body
        .blocks
        .iter()
        .enumerate()
        .map(|(n, b)| match b.term {
            Term::Jump(_) | Term::BranchIf { .. } => pass,
            Term::Return(_) => abi_return,
            Term::IndirectJump { .. }
                if input.analysis.frames.get(&entry).is_some_and(|frame| {
                    frame.machine_returns.contains_key(&BlockId(n as u32))
                }) =>
            {
                abi_return
            }
            Term::Call { .. } => call_transfer(input, effects, destination(&b.term)
                .or_else(|| input.analysis.calls.get(&(entry, BlockId(n as u32))).and_then(|call| call.target))),
            Term::IndirectJump { .. } | Term::TrapExit(_) => Transfer::OPAQUE,
        })
        .collect();
    let transfers: Vec<_> = body
        .blocks
        .iter()
        .zip(&terms)
        .map(|(b, &term)| {
            b.insts
                .iter()
                .rev()
                .fold(term, |acc, inst| inst_transfer(inst).then(acc))
        })
        .collect();
    let successors = |n: usize, live: &[u8]| {
        body.blocks[n]
            .term
            .edges()
            .fold(0, |m, e| m | live[index(e.block)])
    };
    // Keep an incoming flag when an infinite path can leave it unoverwritten.
    // Only a must-overwrite or a closed ABI exit discharges that obligation.
    let mut live = vec![ALL_FLAGS; body.blocks.len()];
    let mut queued = vec![true; live.len()];
    let mut work: VecDeque<_> = (0..live.len()).rev().collect();
    while let Some(n) = work.pop_front() {
        queued[n] = false;
        let before = transfers[n].before(successors(n, &live));
        if before == live[n] {
            continue;
        }
        live[n] = before;
        for &p in &cfg.pred[n] {
            if !std::mem::replace(&mut queued[p], true) {
                work.push_back(p);
            }
        }
    }
    body.blocks
        .iter()
        .enumerate()
        .map(|(n, b)| {
            let mut after = terms[n].before(successors(n, &live));
            let mut dead = vec![false; b.insts.len()];
            for (i, inst) in b.insts.iter().enumerate().rev() {
                let transfer = inst_transfer(inst);
                dead[i] = transfer.kills != 0 && after & transfer.kills == 0;
                after = transfer.before(after);
            }
            dead
        })
        .collect()
}

/// Count actual SSA uses, then delete only total producers in a dead flag
/// write's backward slice. ReadInput is an ordered, potentially faulting host
/// event even when its ID denotes undefined flags: its statement stays.
pub(super) fn elide_flag_producers(body: &Function, values: &Values<'_>, dead: &mut [Vec<bool>]) {
    let mut uses = HashMap::<_, usize>::new();
    let mut add = |arg: &Operand| {
        if let Some(id) = value(arg) {
            *uses.entry(id).or_default() += 1;
        }
    };
    let mut work = Vec::new();
    for (n, block) in body.blocks.iter().enumerate() {
        for (i, inst) in block.insts.iter().enumerate() {
            if dead[n][i] {
                work.extend(&inst.args);
            } else {
                inst.args.iter().for_each(&mut add);
            }
        }
        block.term.visit_operands(&mut add);
    }
    while let Some(arg) = work.pop() {
        let Some(def) = values.def(arg) else { continue };
        let Site::Inst(block, i) = def.site else {
            unreachable!()
        };
        if dead[index(block)][i]
            || !def.inst.op.is_total_pure()
            || def
                .inst
                .results
                .iter()
                .any(|b| uses.get(&b.id).is_some_and(|&n| n != 0))
        {
            continue;
        }
        dead[index(block)][i] = true;
        for arg in &def.inst.args {
            if let Some(count) = value(arg).and_then(|id| uses.get_mut(&id)) {
                *count -= 1;
            }
        }
        work.extend(&def.inst.args);
    }
}

/// A read's exact reaching register value through a single-predecessor chain.
/// Do not cross a call, host clobber, or join without a register equality proof.
pub(super) fn reaching<'a>(
    input: &Input<'_>,
    body: &'a Function,
    cfg: &Cfg,
    site: Site,
    reg: RegId,
    width: Width,
) -> Option<&'a Operand> {
    let Site::Inst(block, mut end) = site else {
        return None;
    };
    let mut n = index(block);
    for _ in 0..body.blocks.len() {
        for inst in body.blocks[n].insts[..end].iter().rev() {
            if let Op::WriteReg(r, w) = inst.op
                && r == reg
            {
                return (w == width).then(|| &inst.args[0]);
            }
            if input.memory.register_effect(&inst.op) == RegisterEffect::Clobber {
                return None;
            }
        }
        if n == 0 {
            return None;
        }
        let &[p] = cfg.pred[n].as_slice() else {
            return None;
        };
        if matches!(body.blocks[p].term, Term::Call { .. }) {
            return None;
        }
        n = p;
        end = body.blocks[n].insts.len();
    }
    None
}

/// Whether a snapshot read captures the function's entry register value.
pub(super) fn entry_read(
    input: &Input<'_>,
    body: &Function,
    cfg: &Cfg,
    site: Site,
    reg: RegId,
) -> bool {
    let Site::Inst(block, mut end) = site else {
        return false;
    };
    let mut n = index(block);
    for _ in 0..body.blocks.len() {
        if body.blocks[n].insts[..end].iter().any(|inst| {
            matches!(inst.op, Op::WriteReg(r, _) if r == reg)
                || input.memory.register_effect(&inst.op) == RegisterEffect::Clobber
        }) {
            return false;
        }
        if n == 0 {
            return cfg.pred[0].is_empty();
        }
        let &[p] = cfg.pred[n].as_slice() else {
            return false;
        };
        if matches!(body.blocks[p].term, Term::Call { .. }) {
            return false;
        }
        n = p;
        end = body.blocks[n].insts.len();
    }
    false
}

/// Prove a capture remains current at a use along a single-predecessor
/// corridor. Joins and unknown clobbers deliberately fail closed.
pub(super) fn unchanged_between(
    body: &Function,
    cfg: &Cfg,
    from: Site,
    to: Site,
    clobbers: impl Fn(&Op) -> bool,
    call_clobbers: impl Fn(&Term) -> bool,
) -> bool {
    let Site::Inst(start, i) = from else {
        return false;
    };
    let (b, mut end) = match to {
        Site::Inst(b, i) => (b, i),
        Site::Term(b) => (b, body.blocks[index(b)].insts.len()),
    };
    let mut n = index(b);
    for _ in 0..body.blocks.len() {
        let first = if n == index(start) { i + 1 } else { 0 };
        if first > end
            || body.blocks[n].insts[first..end]
                .iter()
                .any(|inst| clobbers(&inst.op))
        {
            return false;
        }
        if n == index(start) {
            return true;
        }
        if n == 0 {
            return false;
        }
        let &[p] = cfg.pred[n].as_slice() else {
            return false;
        };
        if matches!(body.blocks[p].term, Term::Call { .. }) && call_clobbers(&body.blocks[p].term) {
            return false;
        }
        n = p;
        end = body.blocks[n].insts.len();
    }
    false
}

pub(super) fn register_unchanged(
    input: &Input<'_>,
    body: &Function,
    cfg: &Cfg,
    from: Site,
    to: Site,
    reg: RegId,
) -> bool {
    unchanged_between(
        body,
        cfg,
        from,
        to,
        |op| {
            matches!(*op, Op::WriteReg(r, _) if r == reg)
                || input.memory.register_effect(op) == RegisterEffect::Clobber
        },
        |term| {
            !destination(term).is_some_and(|callee| input.analysis.preserves_at_call(callee, reg))
        },
    )
}
