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

#[cfg(test)]
mod tests;
