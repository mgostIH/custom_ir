//! Dynamic store-to-load forwarding after cloning. SSA names are only valid
//! along a dominating trace; they never enter a polyvariant memo key. Stop at
//! joins (including loop headers), calls and opaque effects. Keep every access.
use super::*;

#[derive(Clone, Default)]
struct Trace {
    regs: BTreeMap<RegId, Operand>,
    slots: BTreeMap<Frame, (Access, Operand)>,
}

impl Scope {
    fn substitute(&self, arg: &mut Operand) {
        if let Operand::Value(id) = arg && let Some(value) = self.vars.get(id) { *arg = value.clone(); }
    }
}

/// Number of forwarded slots and whether the traversal ran out of fuel.
pub(super) fn forward(f: &mut Function, sp: RegId, abi: Option<LeafAbi<'_>>, observation: &ObservationContract, steps: &mut usize) -> (usize, bool) {
    if spend(steps, f.blocks.len()).is_none() { return (0, true); }
    let mut incoming = vec![0; f.blocks.len()];
    for block in &f.blocks {
        for edge in block.term.edges() { incoming[edge.block.0 as usize] += 1; }
    }
    if incoming[0] != 0 { return (0, false); }
    let mut scope = Scope::default();
    scope.defined.extend(f.params.iter().map(|p| p.id));
    let mut pending = vec![(0, Trace::default())];
    let mut forwarded = 0;
    'blocks: while let Some((index, mut trace)) = pending.pop() {
        let block = &mut f.blocks[index];
        for inst in &mut block.insts {
            if spend(steps, 1 + inst.args.len()).is_none() { return (forwarded, true); }
            for arg in &mut inst.args { scope.substitute(arg); }
            // Copies can transport opaque register saves. Never introduce
            // an SSA equality through one: an identity rewrite could erase
            // the first arithmetic use, which must reject an opaque value.
            if inst.op.is_total_pure() && inst.args.iter().all(|arg| scope.non_opaque(arg)) {
                scope.defined.extend(inst.results.iter().map(|r| r.id));
            }
            match inst.op {
                // Replay consumes the guarded architectural value, not a
                // preceding write's possibly undefined SSA carrier.
                Op::Observe(ObservationOp::WriteStatus(slot)) => {
                    let reg = observation.layout().and_then(|l| l.carrier(slot)).expect("verified slot");
                    trace.regs.remove(&reg);
                }
                Op::Observe(_) => (),
                Op::ReadReg(reg, _) if observation.layout().is_some_and(|l| l.slot(reg).is_some()) => (),
                Op::ReadReg(reg, width) => {
                    let id = inst.results[0].id;
                    if let Some(value) = trace.regs.get(&reg) {
                        if scope.non_opaque(value) { scope.vars.insert(id, value.clone()); }
                    } else {
                        if reg == sp && matches!(width, Width::B32 | Width::B64) { scope.frames.insert(id, Frame::entry(width)); }
                        else if abi.is_some_and(|abi| abi.arguments.contains(&reg) || width.bits() < abi.min_token_width.bits()) {
                            scope.defined.insert(id);
                        }
                        trace.regs.insert(reg, Operand::Value(id));
                    }
                }
                Op::WriteReg(reg, _) => { trace.regs.insert(reg, inst.args[0].clone()); }
                Op::WriteMem(access) => {
                    let Some(offset) = scope.frame(&inst.args[0]) else { trace.slots.clear(); continue };
                    let len = u64::from(access.width.bits() / 8);
                    if spend(steps, trace.slots.len()).is_none() { return (forwarded, true); }
                    // Modular distances catch both directions of overlap, even
                    // across offset zero or when the actual base is unaligned.
                    trace.slots.retain(|&start, (old, _)| start.same_base(offset) && start.distance(offset) >= len
                        && offset.distance(start) >= u64::from(old.width.bits() / 8));
                    if scope.non_opaque(&inst.args[1]) {
                        trace.slots.insert(offset, (access, inst.args[1].clone()));
                    }
                }
                Op::ReadMem(access) => {
                    if abi.is_some_and(|abi| access.width.bits() < abi.min_token_width.bits()) {
                        scope.defined.insert(inst.results[0].id);
                    }
                    if let Some(offset) = scope.frame(&inst.args[0])
                        && let Some((old, value)) = trace.slots.get(&offset)
                        && old.width == access.width && old.endian == access.endian
                    {
                        scope.vars.insert(inst.results[0].id, value.clone());
                        forwarded += 1;
                    }
                }
                Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_) => continue 'blocks,
                Op::Binary(_) | Op::Adc | Op::Sbb | Op::Trunc(_) | Op::SExt(_) | Op::Extract { .. } => {
                    if let Some(offset) = scope.relative(&inst.op, &inst.args) { scope.frames.insert(inst.results[0].id, offset); }
                }
                Op::Const(_) | Op::Unary(_) | Op::Select | Op::Concat | Op::ZExt(_)
                | Op::LaneMap { .. } | Op::ByteSelect | Op::Fp(_)
                | Op::ReadInput(..) | Op::Havoc(_) => (),
            }
        }
        if matches!(block.term, Term::Call { .. }) { continue; }
        let mut edges = f.blocks[index].term.edges().filter(|edge| incoming[edge.block.0 as usize] == 1).peekable();
        let mut trace = Some(trace);
        while let Some(edge) = edges.next() {
            let dest = edge.block.0 as usize;
            if spend(steps, 1 + edge.args.len()).is_none() { return (forwarded, true); }
            for (param, arg) in f.blocks[dest].params.iter().zip(&edge.args) {
                let mut value = arg.clone();
                scope.substitute(&mut value);
                scope.vars.insert(param.id, value);
            }
            let next = if edges.peek().is_some() {
                let t = trace.as_ref().expect("branch trace");
                if spend(steps, t.slots.len() + t.regs.len()).is_none() { return (forwarded, true); }
                t.clone()
            } else { trace.take().expect("final edge") };
            pending.push((dest, next));
        }
    }
    for block in &mut f.blocks {
        if spend(steps, 1 + block.insts.len()).is_none() { return (forwarded, true); }
        for inst in &mut block.insts {
            if spend(steps, inst.args.len()).is_none() { return (forwarded, true); }
            for arg in &mut inst.args { scope.substitute(arg); }
        }
        block.term.visit_operands_mut(|arg| scope.substitute(arg));
    }
    (forwarded, false)
}
