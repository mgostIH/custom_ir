//! A nullable phi selects the one tracked generation or literal zero.
//! Follow only the edge which excludes all untracked predecessors, or
//! return the phi directly. Never generalise the other incoming state.
use super::*;
use ir_core::ast::Edge;

pub(super) enum Join<'a> { Continue, NonNull(&'a Edge), Return }

pub(super) fn enter<'a>(f: &'a Function, body: &Body, abi: &Abi<'_>, prev: BlockId,
    edge: &Edge, state: &mut State) -> Option<Join<'a>> {
    let id = edge.block;
    if id == BlockId(0) { return None; }
    let b = &f.blocks[id.0 as usize];
    let predecessors = &body.blocks[id.0 as usize].predecessors;
    if predecessors.as_slice() == [prev] {
        if b.params.iter().any(|p| state.values.contains_key(&p.id)) { return None; }
        for (p, arg) in b.params.iter().zip(&edge.args) {
            if let Some(v) = state.value(arg) { state.values.insert(p.id, v); }
        }
        return Some(Join::Continue);
    }
    let [param] = b.params.as_slice() else { return None };
    if param.width != abi.pointer_width || state.value(edge.args.first()?) != Some(Value::Pointer(0))
        || state.slot.is_some() || !predecessors.contains(&prev) { return None; }
    for &p in predecessors {
        let term = &f.blocks[p.0 as usize].term;
        for incoming in term.edges().filter(|e| e.block == id && taken(term, e)) {
            if !std::ptr::eq(incoming, edge) && !matches!(incoming.args.as_slice(), [Operand::Imm(k)] if k.low_u64() == 0) {
                return None;
            }
        }
    }
    state.values.insert(param.id, Value::Pointer(0));
    let phi = |v: &Operand| matches!(v, Operand::Value(id) if *id == param.id);
    if body.exits.contains(&id) {
        let reg = *abi.results.first()?;
        let write = b.insts.iter().rev().find(|i| matches!(i.op, Op::WriteReg(r, _) if r == reg))?;
        if !matches!(write.op, Op::WriteReg(_, w) if w == abi.pointer_width) || !phi(&write.args[0]) { return None; }
        state.object.origin.nullable = true;
        return Some(Join::Return);
    }
    let Term::BranchIf { cond: Operand::Value(v), yes, no } = &b.term else { return None };
    if yes.block == no.block { return None; }
    let cmp = b.insts.iter().find(|i| i.results.first().is_some_and(|r| r.id == *v))?;
    if !matches!(cmp.args.as_slice(), [a, Operand::Imm(z)] if phi(a) && z.low_u64() == 0) { return None; }
    if matches!(cmp.op, Op::Binary(Binary::Ne)) { Some(Join::NonNull(yes)) }
    else if matches!(cmp.op, Op::Binary(Binary::Eq)) { Some(Join::NonNull(no)) }
    else { None }
}
