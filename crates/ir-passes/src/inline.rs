//! Inlining one `call` terminator: the callee's blocks join the caller, and the callee's
//! return continues at the call's continuation.
//!
//! A lifted callee returns with an `indirect_jump` to the return address the caller
//! passed it ([`CalleeReturn::Jump`]). Each such exit becomes a branch: to the
//! continuation when the jump goes to that address, otherwise to a new block that keeps
//! the original exit, so a callee that returns elsewhere still leaves the function
//! exactly as before. A callee written against the call convention directly returns with
//! a value-less `ret` ([`CalleeReturn::Ret`]); its `indirect_jump`s leave the function.
use std::collections::{BTreeMap, BTreeSet};

use ir_core::{
    ast::{Binary, Binding, Bits, Block, BlockId, Edge, Function, Inst, Op, Operand, Term, ValueId, Width},
    provenance::Address,
    verify::verify,
};

/// How an inlined callee returns to its caller.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CalleeReturn {
    /// An `indirect_jump` to this return address; the callee has no `ret`.
    Jump(Address),
    /// A `ret` without values; the callee returns nothing.
    Ret,
}

/// An inlined call: the new function and where the old blocks went.
#[derive(Clone, Debug)]
pub struct Inlined {
    pub function: Function,
    /// New index of each callee block.
    pub callee: Vec<BlockId>,
    /// New index of each caller block; `None` for a block that only the callee's return
    /// reached and that a callee without returns leaves unreachable.
    pub caller: Vec<Option<BlockId>>,
}

/// The caller with the `call` terminator of `at` replaced by `callee`'s body. `callee`
/// takes no parameters and returns as `back` says; its `call`s and `trap_exit`s stay as
/// they are.
pub fn inline_call(caller: &Function, at: BlockId, callee: &Function, back: CalleeReturn) -> Result<Inlined, String> {
    let Some(Term::Call { continuation, .. }) = caller.blocks.get(at.0 as usize).map(|b| &b.term) else {
        return Err(format!("bb{} does not end in a call", at.0));
    };
    let continuation = continuation.clone();
    if !callee.params.is_empty() || callee.blocks.first().is_none_or(|entry| !entry.params.is_empty()) {
        return Err(format!("callee @{} takes parameters", callee.name));
    }
    match back {
        CalleeReturn::Jump(_) if callee.blocks.iter().any(|b| matches!(b.term, Term::Return(_))) => {
            return Err(format!("callee @{} returns with ret", callee.name));
        }
        CalleeReturn::Ret if !callee.returns.is_empty() => return Err(format!("callee @{} returns values", callee.name)),
        CalleeReturn::Jump(_) | CalleeReturn::Ret => {}
    }
    // Callee values, then new flags, take the lowest IDs the caller does not use.
    let mut ids = FreeIds { used: value_widths(caller).into_keys().map(|id| id.0).collect(), next: 0 };
    let mut renamed = BTreeMap::new();
    let mut widths = BTreeMap::new();
    for (old, width) in value_widths(callee) {
        let new = ids.take()?;
        renamed.insert(old, new);
        widths.insert(new, width);
    }
    let id = |old: ValueId| renamed.get(&old).copied().ok_or_else(|| format!("undefined value %{}", old.0));
    let mut fresh = |width: Width, out: &mut Vec<Binding>| -> Result<Operand, String> {
        let fresh = ids.take()?;
        out.push(Binding { id: fresh, width });
        Ok(Operand::Value(fresh))
    };
    let base = u32::try_from(caller.blocks.len()).map_err(|_| "too many blocks")?;
    let renumber = |b: BlockId| -> Result<BlockId, String> {
        b.0.checked_add(base).map(BlockId).ok_or_else(|| "too many blocks".to_owned())
    };
    let value = |op: &Operand| -> Result<Operand, String> {
        Ok(match op {
            Operand::Imm(bits) => Operand::Imm(bits.clone()),
            Operand::Value(value) => Operand::Value(id(*value)?),
        })
    };
    let binding = |b: &Binding| -> Result<Binding, String> { Ok(Binding { id: id(b.id)?, width: b.width }) };
    let mut out = caller.clone();
    out.blocks[at.0 as usize].term = Term::Jump(Edge { block: BlockId(base), args: Vec::new() });
    let mut exits = Vec::new();
    let mut map = Vec::with_capacity(callee.blocks.len());
    for (index, block) in callee.blocks.iter().enumerate() {
        map.push(renumber(BlockId(u32::try_from(index).map_err(|_| "too many blocks")?))?);
        let params = block.params.iter().map(binding).collect::<Result<_, _>>()?;
        let mut insts = Vec::with_capacity(block.insts.len() + 3);
        for inst in &block.insts {
            insts.push(Inst {
                results: inst.results.iter().map(binding).collect::<Result<_, _>>()?,
                op: inst.op.clone(),
                args: inst.args.iter().map(value).collect::<Result<_, _>>()?,
            });
        }
        let edge = |e: &Edge| -> Result<Edge, String> {
            Ok(Edge { block: renumber(e.block)?, args: e.args.iter().map(value).collect::<Result<_, _>>()? })
        };
        let term = match &block.term {
            Term::Jump(e) => Term::Jump(edge(e)?),
            Term::BranchIf { cond, yes, no } => Term::BranchIf { cond: value(cond)?, yes: edge(yes)?, no: edge(no)? },
            Term::Call { context, target, continuation } => {
                Term::Call { context: value(context)?, target: value(target)?, continuation: edge(continuation)? }
            }
            Term::TrapExit(reason) => Term::TrapExit(*reason),
            Term::Return(_) => Term::Jump(continuation.clone()),
            Term::IndirectJump { context, target } => {
                let (context, target) = (value(context)?, value(target)?);
                let CalleeReturn::Jump(return_to) = back else {
                    out.blocks.push(Block { params, insts, term: Term::IndirectJump { context, target } });
                    continue;
                };
                let mut equal = |operand: &Operand, expected: u64, insts: &mut Vec<Inst>| -> Result<Operand, String> {
                    let width = operand_width(operand, &widths)?;
                    let mut results = Vec::new();
                    let flag = fresh(Width::B1, &mut results)?;
                    let constant = Bits::from_u64(width, expected);
                    if width.bits() < 64 && expected >> width.bits() != 0 {
                        insts.push(Inst { results, op: Op::Const(Bits::from_u64(Width::B1, 0)), args: Vec::new() });
                    } else {
                        insts.push(Inst { results, op: Op::Binary(Binary::Eq), args: vec![operand.clone(), Operand::Imm(constant)] });
                    }
                    Ok(flag)
                };
                let same_context = equal(&context, u64::from(return_to.context.0), &mut insts)?;
                let same_target = equal(&target, return_to.pc, &mut insts)?;
                let mut results = Vec::new();
                let returns = fresh(Width::B1, &mut results)?;
                insts.push(Inst { results, op: Op::Binary(Binary::And), args: vec![same_context, same_target] });
                let exit = BlockId(base + u32::try_from(callee.blocks.len() + exits.len()).map_err(|_| "too many blocks")?);
                exits.push(Block { params: Vec::new(), insts: Vec::new(), term: Term::IndirectJump { context, target } });
                Term::BranchIf { cond: returns, yes: continuation.clone(), no: Edge { block: exit, args: Vec::new() } }
            }
        };
        out.blocks.push(Block { params, insts, term });
    }
    out.blocks.extend(exits);
    // A callee that never returns leaves caller blocks only its return reached.
    let index = prune(&mut out);
    let callee_blocks = map.iter().map(|b| index[b.0 as usize].ok_or("an inlined callee block is unreachable"))
        .collect::<Result<_, _>>()?;
    verify(&out).map_err(|e| format!("inlining @{} at bb{}: {e}", callee.name, at.0))?;
    Ok(Inlined { function: out, callee: callee_blocks, caller: index[..base as usize].to_vec() })
}

/// Removes the blocks no path from the entry reaches; returns each old block's new index.
fn prune(f: &mut Function) -> Vec<Option<BlockId>> {
    let mut seen = vec![false; f.blocks.len()];
    let mut stack = Vec::new();
    if !f.blocks.is_empty() {
        seen[0] = true;
        stack.push(0);
    }
    while let Some(block) = stack.pop() {
        for edge in f.blocks[block].term.edges() {
            let to = edge.block.0 as usize;
            if to < seen.len() && !seen[to] {
                seen[to] = true;
                stack.push(to);
            }
        }
    }
    let mut kept = 0u32;
    let index: Vec<Option<BlockId>> = seen.iter().map(|&live| live.then(|| {
        kept += 1;
        BlockId(kept - 1)
    })).collect();
    if index.iter().all(Option::is_some) {
        return index;
    }
    let blocks = std::mem::take(&mut f.blocks);
    f.blocks = blocks.into_iter().zip(&index).filter_map(|(mut block, at)| {
        at.as_ref()?;
        for edge in block.term.edges_mut() {
            edge.block = index[edge.block.0 as usize].unwrap_or(edge.block);
        }
        Some(block)
    }).collect();
    index
}

/// Whether `f`'s control-flow graph has no cycle reachable from the entry block.
pub fn is_acyclic(f: &Function) -> bool {
    // 0: unvisited, 1: on the depth-first path, 2: finished.
    let mut state = vec![0u8; f.blocks.len()];
    let mut stack = vec![(0usize, 0usize)];
    if f.blocks.is_empty() {
        return true;
    }
    state[0] = 1;
    while let Some(&mut (block, ref mut next)) = stack.last_mut() {
        let successor = f.blocks[block].term.edges().nth(*next).map(|e| e.block.0 as usize);
        *next += 1;
        match successor {
            Some(to) if to >= f.blocks.len() => return false,
            Some(to) => match state[to] {
                0 => {
                    state[to] = 1;
                    stack.push((to, 0));
                }
                1 => return false,
                _ => {}
            },
            None => {
                state[block] = 2;
                stack.pop();
            }
        }
    }
    true
}

/// Value IDs outside `used`, lowest first.
struct FreeIds {
    used: BTreeSet<u32>,
    next: u64,
}

impl FreeIds {
    fn take(&mut self) -> Result<ValueId, String> {
        while let Ok(id) = u32::try_from(self.next) {
            self.next += 1;
            if !self.used.contains(&id) {
                return Ok(ValueId(id));
            }
        }
        Err("value IDs exhausted".into())
    }
}

fn value_widths(f: &Function) -> BTreeMap<ValueId, Width> {
    let params = f.params.iter().chain(f.blocks.iter().flat_map(|b| &b.params));
    let results = f.blocks.iter().flat_map(|b| &b.insts).flat_map(|i| &i.results);
    params.chain(results).map(|b| (b.id, b.width)).collect()
}

/// The width of an inlined callee operand (`widths` by new value ID).
fn operand_width(op: &Operand, widths: &BTreeMap<ValueId, Width>) -> Result<Width, String> {
    match op {
        Operand::Imm(bits) => Ok(bits.width()),
        Operand::Value(id) => widths.get(id).copied().ok_or_else(|| format!("undefined value %{}", id.0)),
    }
}

/// Checked post-inline continuation discharge.
///
/// Retains `inline_call`'s guarded fallback `IndirectJump` unless exact forward
/// constant propagation (including exact saved-link-register memory round-trips
/// strictly inside `[entry_sp - frame_bytes, entry_sp)` with zero wrap, natural
/// slot alignment, and zero intervening stores, calls, traps, or host events)
/// proves the guard condition is identically `true` on every reaching path.
///
/// Returns `(discharged_guards, block_remap)` so callers can remap provenance.
pub fn discharge_return_guards(
    f: &mut Function,
    private_frame: Option<(ir_core::ast::RegId, u64)>,
) -> Result<(usize, Vec<Option<BlockId>>), String> {
    use ir_core::ast::{Access, RegId, Unary};
    let private_frame = private_frame.filter(|&(_, bytes)| bytes > 0 && bytes <= i64::MAX as u64);
    let private_sp = private_frame.map(|(sp, _)| sp);
    let max_frame = private_frame.map_or(0i64, |(_, bytes)| bytes as i64);

    #[derive(Clone, Default, Eq, PartialEq)]
    struct Facts {
        regs: BTreeMap<RegId, Bits>,
        // Exact address ValueId -> (access, constant written) with no intervening write/call/event.
        slots: BTreeMap<ValueId, (Access, Bits)>,
        // Exact offset relative to entry `private_sp` (negative offsets lie strictly inside private frame).
        sp_regs: BTreeMap<RegId, i64>,
    }

    fn intersect(a: &Facts, b: &Facts) -> Facts {
        Facts {
            regs: a.regs.iter().filter(|&(k, v)| b.regs.get(k) == Some(v)).map(|(&k, v)| (k, v.clone())).collect(),
            slots: a.slots.iter().filter(|&(k, v)| b.slots.get(k) == Some(v)).map(|(&k, v)| (k, v.clone())).collect(),
            sp_regs: a.sp_regs.iter().filter(|&(k, v)| b.sp_regs.get(k) == Some(v)).map(|(&k, &v)| (k, v)).collect(),
        }
    }

    fn eval_op(op: &Op, args: &[Operand], vals: &BTreeMap<ValueId, Bits>, regs: &BTreeMap<RegId, Bits>, slots: &BTreeMap<ValueId, (Access, Bits)>) -> Option<Bits> {
        let get = |o: &Operand| match o {
            Operand::Imm(bits) => Some(bits.clone()),
            Operand::Value(id) => vals.get(id).cloned(),
        };
        let get64 = |o: &Operand| {
            let b = get(o)?;
            (b.width().bits() <= 64).then(|| (b.width(), b.low_u64()))
        };
        match op {
            Op::Const(bits) => Some(bits.clone()),
            Op::ReadReg(r, w) => regs.get(r).filter(|b| b.width() == *w).cloned(),
            Op::ReadMem(access) => {
                let Operand::Value(addr) = args.first()? else { return None };
                let (written, val) = slots.get(addr)?;
                (written == access && val.width() == access.width).then(|| val.clone())
            }
            Op::Extract { lo, width } => {
                let (src_w, v) = get64(args.first()?)?;
                if width.bits() > 64 || lo.checked_add(width.bits()).is_none_or(|end| end > src_w.bits()) {
                    return None;
                }
                let shifted = if *lo >= 64 { 0 } else { v >> *lo };
                Some(Bits::from_u64(*width, shifted))
            }
            Op::ZExt(w) => {
                let (src_w, v) = get64(args.first()?)?;
                (w.bits() <= 64 && w.bits() >= src_w.bits()).then(|| Bits::from_u64(*w, v))
            }
            Op::SExt(w) => {
                let (src_w, v) = get64(args.first()?)?;
                if w.bits() > 64 || w.bits() < src_w.bits() {
                    return None;
                }
                let shift = 64 - u32::from(src_w.bits());
                let signed = ((v << shift) as i64) >> shift;
                Some(Bits::from_u64(*w, signed as u64))
            }
            Op::Trunc(w) => {
                let (src_w, v) = get64(args.first()?)?;
                (w.bits() <= src_w.bits() && w.bits() <= 64).then(|| Bits::from_u64(*w, v))
            }
            Op::Unary(u) => {
                let (w, v) = get64(args.first()?)?;
                match u {
                    Unary::Not => Some(Bits::from_u64(w, !v)),
                    Unary::Neg => Some(Bits::from_u64(w, v.wrapping_neg())),
                    Unary::Ctz | Unary::Clz | Unary::Popcnt => None,
                }
            }
            Op::Binary(b) => {
                let ((lw, l), (rw, r)) = (get64(args.first()?)?, get64(args.get(1)?)?);
                if lw != rw { return None; }
                let w = lw;
                match b {
                    Binary::Add => Some(Bits::from_u64(w, l.wrapping_add(r))),
                    Binary::Sub => Some(Bits::from_u64(w, l.wrapping_sub(r))),
                    Binary::And => Some(Bits::from_u64(w, l & r)),
                    Binary::Or => Some(Bits::from_u64(w, l | r)),
                    Binary::Xor => Some(Bits::from_u64(w, l ^ r)),
                    Binary::Shl => Some(Bits::from_u64(w, if r >= u64::from(w.bits()) { 0 } else { l.wrapping_shl(r as u32) })),
                    Binary::LShr => Some(Bits::from_u64(w, if r >= u64::from(w.bits()) { 0 } else { l.wrapping_shr(r as u32) })),
                    Binary::Eq => Some(Bits::from_u64(Width::B1, u64::from(l == r))),
                    Binary::Ne => Some(Bits::from_u64(Width::B1, u64::from(l != r))),
                    Binary::Mul | Binary::AShr | Binary::UDiv | Binary::URem | Binary::SDiv | Binary::SRem
                    | Binary::Rol | Binary::Ror | Binary::ULt | Binary::ULe | Binary::SLt | Binary::SLe => None,
                }
            }
            Op::Select => {
                let (c, t, e) = (get(args.first()?)?, get(args.get(1)?)?, get(args.get(2)?)?);
                if c.width() != Width::B1 || t.width() != e.width() { return None; }
                Some(if c.low_u64() != 0 { t } else { e })
            }
            Op::WriteReg(..) | Op::WriteMem(..) | Op::LaneMap { .. } | Op::ByteSelect | Op::Concat
            | Op::Adc | Op::Sbb | Op::Fp(_) | Op::ReadInput(..) | Op::Havoc(_) | Op::Observe(_)
            | Op::Trap(_) | Op::Barrier(_) | Op::DeviceRead(..) | Op::DeviceWrite(..) => None,
        }
    }

    let n = f.blocks.len();
    if n == 0 {
        return Ok((0, Vec::new()));
    }
    let mut incoming: Vec<Option<Facts>> = vec![None; n];
    incoming[0] = Some(Facts {
        sp_regs: private_sp.into_iter().map(|sp| (sp, 0i64)).collect(),
        ..Facts::default()
    });
    // Compute predecessors for conservative fixed-point iteration (acyclic backedges stay conservative).
    let mut has_backedge = vec![false; n];
    for (i, b) in f.blocks.iter().enumerate() {
        for e in b.term.edges() {
            let t = e.block.0 as usize;
            if t <= i && t < n {
                has_backedge[t] = true;
            }
        }
    }
    let mut vals = BTreeMap::<ValueId, Bits>::new();
    let mut sp_derived = BTreeMap::<ValueId, i64>::new();
    let mut discharged = Vec::new();
    for idx in 0..n {
        let mut facts = if !has_backedge[idx] && let Some(f_in) = incoming[idx].clone() {
            f_in
        } else {
            Facts::default()
        };
        let b = &f.blocks[idx];
        for inst in &b.insts {
            match &inst.op {
                Op::WriteReg(r, _) => {
                    if let Some(Operand::Value(id)) = inst.args.first()
                        && let Some(&off) = sp_derived.get(id)
                    {
                        facts.sp_regs.insert(*r, off);
                    } else {
                        facts.sp_regs.remove(r);
                    }
                    let v = inst.args.first().and_then(|a| match a {
                        Operand::Imm(bits) => Some(bits.clone()),
                        Operand::Value(id) => vals.get(id).cloned(),
                    });
                    match v {
                        Some(bits) => { facts.regs.insert(*r, bits); }
                        None => { facts.regs.remove(r); }
                    }
                }
                Op::ReadReg(r, w) => {
                    if let [res] = inst.results.as_slice() {
                        if let Some(&off) = facts.sp_regs.get(r) {
                            sp_derived.insert(res.id, off);
                        }
                        if let Some(bits) = eval_op(&inst.op, &inst.args, &vals, &facts.regs, &facts.slots)
                            && bits.width() == *w
                        {
                            vals.insert(res.id, bits);
                        }
                    }
                }
                Op::Binary(Binary::Add | Binary::Sub) => {
                    if let [res] = inst.results.as_slice() {
                        if let (Some(Operand::Value(base)), Some(Operand::Imm(imm))) =
                            (inst.args.first(), inst.args.get(1))
                            && let Some(&base_off) = sp_derived.get(base)
                            && matches!(imm.width(), Width::B32 | Width::B64)
                        {
                            let delta = if imm.width() == Width::B32 {
                                i64::from(imm.low_u64() as i32)
                            } else {
                                imm.low_u64() as i64
                            };
                            let next = if matches!(inst.op, Op::Binary(Binary::Add)) {
                                base_off.checked_add(delta)
                            } else {
                                base_off.checked_sub(delta)
                            };
                            if let Some(off) = next
                                && delta.unsigned_abs() <= max_frame as u64
                                && off >= -max_frame
                                && off <= 0
                            {
                                sp_derived.insert(res.id, off);
                            }
                        }
                        if let Some(bits) = eval_op(&inst.op, &inst.args, &vals, &facts.regs, &facts.slots) {
                            vals.insert(res.id, bits);
                        }
                    }
                }
                Op::WriteMem(access) => {
                    // Soundness: any memory write clears all other tracked slots because
                    // arbitrary pointers may alias. Only an exact private stack address
                    // strictly below `private_sp` with a constant payload is retained.
                    facts.slots.clear();
                    let w_bytes = i64::from(access.width.bits() / 8);
                    if let Some((_, _)) = private_frame
                        && w_bytes > 0
                        && let (Some(Operand::Value(addr)), Some(val_op)) = (inst.args.first(), inst.args.get(1))
                        && let Some(&off) = sp_derived.get(addr)
                        && off >= -max_frame
                        && off.checked_add(w_bytes).is_some_and(|end| end <= 0)
                        && off.rem_euclid(w_bytes) == 0
                    {
                        let val = match val_op {
                            Operand::Imm(bits) => Some(bits.clone()),
                            Operand::Value(id) => vals.get(id).cloned(),
                        };
                        if let Some(bits) = val && bits.width() == access.width {
                            facts.slots.insert(*addr, (*access, bits));
                        }
                    }
                }
                Op::ReadInput(..) | Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Havoc(_) | Op::Trap(_) => {
                    facts.regs.clear();
                    facts.slots.clear();
                    facts.sp_regs.clear();
                }
                Op::Const(_) | Op::ReadMem(_) | Op::Extract { .. } | Op::ZExt(_)
                | Op::SExt(_) | Op::Trunc(_) | Op::Unary(_) | Op::Binary(_) | Op::Select
                | Op::LaneMap { .. } | Op::ByteSelect | Op::Concat | Op::Adc | Op::Sbb | Op::Fp(_)
                | Op::Observe(_) => {
                    if let [res] = inst.results.as_slice()
                        && let Some(bits) = eval_op(&inst.op, &inst.args, &vals, &facts.regs, &facts.slots)
                    {
                        vals.insert(res.id, bits);
                    }
                }
            }
        }
        if let Term::BranchIf { cond, yes, no } = &b.term
            && no.args.is_empty()
            && let Some(target) = f.blocks.get(no.block.0 as usize)
            && target.params.is_empty()
            && target.insts.is_empty()
            && matches!(target.term, Term::IndirectJump { .. })
        {
            let cond_val = match cond {
                Operand::Imm(bits) => Some(bits.clone()),
                Operand::Value(id) => vals.get(id).cloned(),
            };
            if cond_val.is_some_and(|bits| bits.width() == Width::B1 && bits.low_u64() == 1) {
                discharged.push((idx, yes.clone()));
            }
        }
        let out_facts = if matches!(b.term, Term::Call { .. }) {
            Facts::default()
        } else {
            facts
        };
        for e in b.term.edges() {
            let t = e.block.0 as usize;
            if t <= idx || t >= n || has_backedge[t] {
                continue;
            }
            incoming[t] = Some(match &incoming[t] {
                None => out_facts.clone(),
                Some(existing) => intersect(existing, &out_facts),
            });
        }
    }
    let count = discharged.len();
    for (idx, yes) in discharged {
        f.blocks[idx].term = Term::Jump(yes);
    }
    let remap = if count > 0 { prune(f) } else { (0..n).map(|i| Some(BlockId(i as u32))).collect() };
    if count > 0 {
        verify(f).map_err(|e| format!("post-inline guard discharge: {e}"))?;
    }
    Ok((count, remap))
}

#[cfg(test)]
mod tests;
