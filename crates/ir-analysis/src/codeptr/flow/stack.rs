//! Stack isolation is point-sensitive. A later escape cannot retroactively
//! affect an already captured load. Backedges, however, carry the escape.
use super::*;

impl Stack {
    // Propagate stack taint independently of exact offsets. A join with
    // a non-stack value is still a possible stack alias.
    pub(super) fn escapes(&mut self, trace: &Local<'_>, order: &[BlockId]) -> Option<()> {
        let mut derived = BTreeSet::new();
        let mut fuel = 1usize << 19;
        loop {
            let mut changed = false;
            for &id in order {
                let i = id.0 as usize;
                let body = &trace.f.blocks[i];
                fuel = fuel.checked_sub(body.insts.len() + 1)?;
                for (index, inst) in body.insts.iter().enumerate() {
                    let tainted = |op: &Operand| matches!(op, Operand::Value(v) if derived.contains(v));
                    if matches!(inst.op, Op::ReadReg(r, _) if r == trace.abi.stack_pointer)
                        || (inst.op.is_pure() && inst.args.iter().any(tainted)) {
                        derived.extend(inst.results.iter().filter(|v| v.width.bits() > 1).map(|v| v.id));
                    } else if matches!(inst.op, Op::WriteReg(r, _) if r != trace.abi.stack_pointer) && tainted(&inst.args[0])
                        || matches!(inst.op, Op::WriteMem(_)) && tainted(&inst.args[1])
                        || matches!(inst.op, Op::DeviceWrite(..)) && inst.args.iter().any(tainted) {
                        self.exposed[i] = self.exposed[i].min(index);
                    }
                }
                if let Term::Call { target, context, .. } = &body.term &&
                    [target, context].iter().any(|arg| matches!(arg, Operand::Value(v) if derived.contains(v))) {
                    self.exposed[i] = self.exposed[i].min(body.insts.len());
                }
                for edge in body.term.edges().filter(|edge| taken(&body.term, edge)) {
                    let dest = &trace.f.blocks[edge.block.0 as usize];
                    fuel = fuel.checked_sub(edge.args.len())?;
                    for (param, arg) in dest.params.iter().zip(&edge.args) {
                        if matches!(arg, Operand::Value(v) if derived.contains(v)) {
                            changed |= derived.insert(param.id);
                        }
                    }
                }
            }
            if !changed { break; }
        }
        let mut pending: Vec<_> = order.iter().copied().filter(|id| self.exposed[id.0 as usize] != usize::MAX).collect();
        while let Some(id) = pending.pop() {
            let term = &trace.f.blocks[id.0 as usize].term;
            for edge in term.edges().filter(|e| taken(term, e)) {
                let first = &mut self.exposed[edge.block.0 as usize];
                if *first != 0 { *first = 0; pending.push(edge.block); }
            }
        }
        Some(())
    }
}

impl Slice<'_, '_> {
    // Require one reaching definition. A call may reuse bytes below the
    // continuation's frame floor, even if no address was passed explicitly.
    pub(super) fn reload(&mut self, mut at: At, region: Interval, depth: u8, nullable: bool) -> Option<Path> {
        let stack = self.stack?;
        let trace = self.trace;
        let cell = Object::Root(Root::Stack(region));
        for _ in 0..MAX_TRACE_STEPS {
            let i = at.block.0 as usize;
            let insts = &trace.f.blocks[i].insts;
            for (index, inst) in insts[..at.index.min(insts.len())].iter().enumerate().rev() {
                self.spend(1)?;
                if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber { return None; }
                let Op::WriteMem(access) = inst.op else { continue };
                self.loss = Some((Blocker::UnknownAddressStore, At { index, ..at }));
                let write = stack.interval(trace, &inst.args[0], access.width)?;
                if !region.overlaps(write) { continue; }
                if !cell.replaces(write) || access.width != trace.abi.pointer_width || access.endian != Endian::Little {
                    return None;
                }
                self.loss = None;
                let mut value = self.operand(&inst.args[1], at.block, depth, nullable)?;
                value.conditions.stack_frame = true;
                return Some(value);
            }
            let [prev] = trace.pred[i].as_slice() else {
                self.loss = Some((Blocker::IncompatibleBranchAlternatives, at));
                return None;
            };
            at = At::end(*prev);
            if matches!(trace.f.blocks[prev.0 as usize].term, Term::Call { .. })
                && !matches!(stack.entry[i], Sp::Exact(sp) if region.start() >= sp) {
                self.loss = Some((Blocker::InterveningCallClobber, at));
                return None;
            }
        }
        self.loss = Some((Blocker::BudgetExhausted, at));
        None
    }
}
