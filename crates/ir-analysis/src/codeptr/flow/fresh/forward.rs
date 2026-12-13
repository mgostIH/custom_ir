//! A symbolic extent is an equation on an input, not a byte bound. Only
//! instantiate it when the outer call supplies a checked concrete size.
use super::*;

#[derive(Clone, Copy)]
pub struct Forwarded {
    pub(super) allocator: Address,
    pub(super) size: RegId,
    pub(super) result: RegId,
    pub(super) nullable: bool,
    pub(super) depth: u8,
    pub(super) conditions: Conditions,
}

#[derive(Clone, Copy, Eq, PartialEq, Ord, PartialOrd)]
enum CopyFrom { Register(At, RegId), Value(ValueId) }

// Close the copy equations together: a loop-carried parameter may come
// from a saved register which was itself assigned from that parameter.
// Every path to an external definition must end at the same entry port.
fn entry_size(trace: &Local<'_>, body: &Body, at: BlockId, register: RegId,
    preserves: &impl Fn(Address, RegId) -> bool, conditions: &mut Conditions) -> Option<RegId> {
    let mut pending = vec![CopyFrom::Register(At::end(at), register)];
    let mut seen = BTreeSet::new();
    let mut input = None;
    let width = trace.abi.pointer_width;
    let mut fuel = 4096usize;
    while let Some(node) = pending.pop() {
        if !seen.insert(node) { continue; }
        fuel = fuel.checked_sub(1)?;
        match node {
            CopyFrom::Register(At { block, index }, reg) => {
                let insts = &trace.f.blocks[block.0 as usize].insts;
                let mut defined = false;
                for inst in insts[..index.min(insts.len())].iter().rev() {
                    fuel = fuel.checked_sub(1)?;
                    if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { return None; }
                    if let Op::WriteReg(r, w) = inst.op && r == reg {
                        let [Operand::Value(v)] = inst.args.as_slice() else { return None };
                        if w != width { return None; }
                        pending.push(CopyFrom::Value(*v));
                        defined = true;
                        break;
                    }
                }
                if defined { continue; }
                let pred = &body.blocks[block.0 as usize].predecessors;
                if block == BlockId(0) {
                    if !pred.is_empty() || !trace.abi.args.contains(&reg) || input.replace(reg).is_some_and(|r| r != reg) { return None; }
                } else {
                    if pred.is_empty() { return None; }
                    for &p in pred {
                        if matches!(trace.f.blocks[p.0 as usize].term, Term::Call { .. }) {
                            if !trace.abi.callee_saved.contains(&reg) || trace.abi.results.contains(&reg)
                                || !preserves(body.blocks[p.0 as usize].callee?, reg) { return None; }
                            conditions.open_call_preservation = true;
                        }
                        pending.push(CopyFrom::Register(At::end(p), reg));
                    }
                }
            }
            CopyFrom::Value(v) => {
                if let Some(&(block, index)) = trace.defs.get(&v) {
                    let inst = &trace.f.blocks[block.0 as usize].insts[index];
                    let Op::ReadReg(reg, w) = inst.op else { return None };
                    if w != width { return None; }
                    pending.push(CopyFrom::Register(At { block, index }, reg));
                } else {
                    let params = trace.params.get_or_init(|| trace.f.blocks.iter().enumerate().flat_map(|(n, b)| {
                        b.params.iter().enumerate().map(move |(i, v)| (v.id, (BlockId(n as u32), i)))
                    }).collect());
                    let &(block, index) = params.get(&v)?;
                    if block == BlockId(0) || trace.f.blocks[block.0 as usize].params[index].width != width { return None; }
                    for &p in &body.blocks[block.0 as usize].predecessors {
                        let term = &trace.f.blocks[p.0 as usize].term;
                        for edge in term.edges().filter(|e| e.block == block && taken(term, e)) {
                            let Operand::Value(id) = edge.args[index] else { return None };
                            pending.push(CopyFrom::Value(id));
                        }
                    }
                }
            }
        }
    }
    input
}

// A retry may be reached only on an explicit zero result. The success
// continuation is the sole normal exit, has no other predecessors and
// neither aliases nor changes the result. A failure callback precedes
// the next generation, but must preserve every live size dependency.
pub(super) fn prove(trace: &Local<'_>, body: &Body, id: BlockId, callee: Address, source: Source,
    preserves: &impl Fn(Address, RegId) -> bool) -> Option<Forwarded> {
    let mut forwarded = match source {
        Source::Declared(Allocation::Allocate { result, bytes, count: None, nullable, exclusive: true, .. }) => Forwarded {
            conditions: Conditions::default(),
            allocator: callee, result: RegId(result), size: RegId(bytes), nullable, depth: 0,
        },
        Source::Forwarded(summary) => summary,
        Source::Declared(_) | Source::Factory(_) => return None,
    };
    let [exit] = body.exits.as_slice() else { return None };
    let reg = forwarded.result;
    if Some(&reg) != trace.abi.results.first() || forwarded.depth >= 8 { return None; }
    let Term::Call { continuation, .. } = &trace.f.blocks[id.0 as usize].term else { return None };
    let next = continuation.block;
    if body.blocks[next.0 as usize].predecessors != [id] || next == BlockId(0) || *exit == BlockId(0) { return None; }
    if next != *exit {
        let check = &trace.f.blocks[next.0 as usize];
        let Term::BranchIf { cond, yes, no } = &check.term else { return None };
        if yes.block == no.block || !check.params.is_empty() || body.blocks[exit.0 as usize].predecessors != [next] { return None; }
        if check.insts.iter().any(|i| !i.op.is_total_pure() && !matches!(i.op, Op::ReadReg(..) | Op::ReadInput(..))) { return None; }
        let cmp = trace.defining(cond)?;
        let success = if cmp.op == Op::Binary(Binary::Eq) { no }
            else if cmp.op == Op::Binary(Binary::Ne) { yes } else { return None };
        if success.block != *exit { return None; }
        let [v, Operand::Imm(z)] = cmp.args.as_slice() else { return None };
        if z.width() != trace.abi.pointer_width || z.low_u64() != 0 { return None; }
        let Operand::Value(value) = v else { return None };
        if trace.defs.get(value)?.0 != next || !matches!(trace.defining(v)?.op, Op::ReadReg(r, w) if r == reg && w == z.width()) { return None; }
        forwarded.nullable = false;
    }
    let returning = &trace.f.blocks[exit.0 as usize];
    // Do not export implicit aliases in flag values, register copies, stack
    // cells or a second return port. No values from the check may be reused.
    if !returning.params.is_empty() || !matches!(returning.term, Term::Return(_) | Term::IndirectJump { .. }) { return None; }
    let local = |v: &Operand| match v { Operand::Imm(_) => true, Operand::Value(v) => trace.defs.get(v).is_some_and(|(b, _)| b == exit) };
    for i in &returning.insts {
        if !i.args.iter().all(local) || matches!(i.op, Op::WriteReg(r, _) | Op::ReadReg(r, _) if r == reg)
            || !(i.op.is_total_pure() || matches!(i.op, Op::ReadReg(..) | Op::ReadMem(_) | Op::WriteReg(..))) { return None; }
    }
    let mut internal = true;
    returning.term.visit_operands(|arg| internal &= local(arg));
    if !internal || body.blocks.iter().enumerate().any(|(i, b)| b.unresolved_tail
        || matches!(trace.f.blocks[i].term, Term::IndirectJump { .. }) && i != exit.0 as usize) { return None; }
    forwarded.conditions.stack_frame |= body.assumes_private_frame;
    forwarded.size = entry_size(trace, body, id, forwarded.size, preserves, &mut forwarded.conditions)?;
    forwarded.depth += 1;
    Some(forwarded)
}
