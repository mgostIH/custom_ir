//! Stack isolation is point-sensitive. A later escape cannot retroactively
//! affect an already captured load. Backedges, however, carry the escape.
use super::*;

impl Stack {
    // A home alias may outlive the call. Bounded argument accesses can
    // also invalidate reloads, but never before this call's continuation.
    pub(super) fn call_exposures(&mut self, trace: &Local<'_>, order: &[BlockId]) -> Option<()> {
        let abi = trace.abi;
        let mut seeds = BTreeMap::<Interval, Vec<BlockId>>::new();
        for (&(id, _), &region) in &self.bounded {
            let Term::Call { continuation, .. } = &trace.f.blocks[id.0 as usize].term else { return None };
            seeds.entry(region).or_default().push(continuation.block);
        }
        for &id in order {
            if abi.call_stack_home == 0 { break; }
            let body = &trace.f.blocks[id.0 as usize];
            let Term::Call { continuation, .. } = &body.term else { continue };
            let next = continuation.block.0 as usize;
            let Sp::Exact(sp) = self.entry[next] else {
                self.exposed[id.0 as usize] = self.exposed[id.0 as usize].min(body.insts.len());
                self.exposed[next] = 0;
                continue;
            };
            let home = Interval::new(sp, abi.call_stack_home, abi.pointer_width)?;
            seeds.entry(home).or_default().push(continuation.block);
        }
        let mut seen = vec![None; self.outgoing.len()];
        let mut fuel = 1usize << 19;
        for (home, mut pending) in seeds {
            while let Some(id) = pending.pop() {
                fuel = fuel.checked_sub(1)?;
                let i = id.0 as usize;
                if seen[i].replace(home) == Some(home) { continue; }
                self.outgoing[i].extend(home);
                let term = &trace.f.blocks[i].term;
                pending.extend(term.edges().filter(|e| taken(term, e)).map(|e| e.block));
            }
        }
        for set in &mut self.outgoing { set.finish(); }
        Some(())
    }

    // Propagate stack taint independently of exact offsets. A join with
    // a non-stack value is still a possible stack alias.
    pub(super) fn escapes(&mut self, trace: &Local<'_>, order: &[BlockId],
        lookup: &dyn Fn(Address, RegId) -> Option<crate::memory::AccessExtent>) -> Option<()> {
        let mut derived = BTreeSet::new();
        let mut flags = BTreeSet::new();
        let mut fuel = 1usize << 19;
        loop {
            let mut changed = false;
            for &id in order {
                let i = id.0 as usize;
                let body = &trace.f.blocks[i];
                fuel = fuel.checked_sub(body.insts.len() + 1)?;
                let mut borrowed = false;
                for (index, inst) in body.insts.iter().enumerate() {
                    let tainted = |op: &Operand| matches!(op, Operand::Value(v) if derived.contains(v));
                    if matches!(inst.op, Op::ReadReg(r, _) if r == trace.abi.stack_pointer || flags.contains(&r))
                        || (inst.op.is_pure() && inst.args.iter().any(tainted)) {
                        derived.extend(inst.results.iter().map(|v| v.id));
                    } else if let Op::WriteReg(r, w) = inst.op && w.bits() == 1
                        && !trace.abi.is_arg_register(r) && tainted(&inst.args[0]) {
                        // Status registers are not ABI address arguments. A
                        // later read may nevertheless reassemble a pointer.
                        changed |= flags.insert(r);
                    } else if matches!(inst.op, Op::WriteReg(r, _) if r != trace.abi.stack_pointer) && tainted(&inst.args[0])
                        || matches!(inst.op, Op::WriteMem(_)) && tainted(&inst.args[1])
                        || matches!(inst.op, Op::DeviceWrite(..)) && inst.args.iter().any(tainted) {
                        if let Op::WriteReg(reg, width) = inst.op && width == trace.abi.pointer_width
                            && trace.abi.args.contains(&reg) && let Some(callee) = destination(&body.term)
                            && trace.stack_address(&inst.args[0], &self.reads).is_some()
                        {
                            self.requests.insert((callee, reg));
                            if !borrowed && let Some(region) = self.borrow(trace, At { block: id, index }, reg, &inst.args[0], lookup) {
                                borrowed = true;
                                self.bounded.insert((id, reg), region);
                                continue;
                            }
                        }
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
        Some(())
    }

    pub(super) fn propagate(&mut self, trace: &Local<'_>, order: &[BlockId]) {
        let mut pending: Vec<_> = order.iter().copied().filter(|id| self.exposed[id.0 as usize] != usize::MAX).collect();
        while let Some(id) = pending.pop() {
            let term = &trace.f.blocks[id.0 as usize].term;
            for edge in term.edges().filter(|e| taken(term, e)) {
                let first = &mut self.exposed[edge.block.0 as usize];
                if *first != 0 { *first = 0; pending.push(edge.block); }
            }
        }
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
                let Some(write) = stack.interval(trace, &inst.args[0], access.width) else {
                    self.loss = Some((Blocker::UnknownAddressStore, At { index, ..at }));
                    return None;
                };
                if !region.overlaps(write) { continue; }
                if !cell.replaces(write) || access.width != trace.abi.pointer_width || access.endian != Endian::Little {
                    self.loss = Some((Blocker::PartialStackOverwrite, At { index, ..at }));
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
            if matches!(trace.f.blocks[prev.0 as usize].term, Term::Call { .. }) {
                let Sp::Exact(sp) = stack.entry[i] else {
                    self.loss = Some((Blocker::InterveningCallClobber, at));
                    return None;
                };
                // Home exposures (including earlier calls at other depths)
                // were checked at the observation by Stack::private.
                if region.start() < sp {
                    self.loss = Some((Blocker::InterveningCallClobber, at));
                    return None;
                }
            }
        }
        self.loss = Some((Blocker::BudgetExhausted, at));
        None
    }
}
