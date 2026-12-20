//! Stack isolation is point-sensitive. A later escape cannot retroactively
//! affect an already captured load. Backedges, however, carry the escape.
use super::*;

impl Stack {
    // A home alias may outlive the call. Bounded argument accesses can
    // also invalidate reloads, but never before this call's continuation.
    pub(super) fn call_exposures(&mut self, trace: &Local<'_>, order: &[BlockId]) -> Result<(), FactoryRejection> {
        let abi = trace.abi;
        let mut seeds = BTreeMap::<Interval, Vec<BlockId>>::new();
        for (&(id, _), &region) in &self.bounded {
            let Term::Call { continuation, .. } = &trace.f.blocks[id.0 as usize].term else { return Err(FactoryRejection::UntrackedContinuation) };
            seeds.entry(region).or_default().push(continuation.block);
        }
        for &id in order {
            if abi.call_stack_home == 0 { break; }
            let body = &trace.f.blocks[id.0 as usize];
            let Term::Call { continuation, .. } = &body.term else { continue };
            let next = continuation.block.0 as usize;
            let Sp::Exact(sp, false) = self.entry[next] else {
                self.exposed[id.0 as usize] = self.exposed[id.0 as usize].min(body.insts.len());
                self.exposed[next] = 0;
                self.exposure_seed[next].get_or_insert(At::end(id));
                continue;
            };
            let home = Interval::new(sp, abi.call_stack_home, abi.pointer_width).ok_or(FactoryRejection::OutsideFrame)?;
            seeds.entry(home).or_default().push(continuation.block);
        }
        let mut seen = vec![None; self.outgoing.len()];
        let mut fuel = 1usize << 19;
        for (home, mut pending) in seeds {
            while let Some(id) = pending.pop() {
                fuel = fuel.checked_sub(1).ok_or(FactoryRejection::StackHomeFuel)?;
                let i = id.0 as usize;
                if seen[i].replace(home) == Some(home) { continue; }
                self.outgoing[i].extend(home);
                let term = &trace.f.blocks[i].term;
                pending.extend(term.edges().filter(|e| taken(term, e)).map(|e| e.block));
            }
        }
        for set in &mut self.outgoing { set.finish(); }
        Ok(())
    }

    // Propagate stack taint independently of exact offsets. A join with
    // a non-stack value is still a possible stack alias.
    pub(super) fn escapes(&mut self, trace: &Local<'_>, order: &[BlockId],
        lookup: &dyn Fn(Address, RegId) -> Option<crate::memory::AccessExtent>) -> Option<()> {
        let mut derived = BTreeSet::new();
        // Taint flows through register copies independently of the must
        // equations: conflicting coordinates still carry a possible alias.
        // Keep it point-sensitive so saving the incoming FP is not an escape.
        let mut incoming = vec![BTreeSet::new(); self.exposed.len()];
        let mut regs = BTreeSet::new();
        let mut fuel = 1usize << 19;
        loop {
            let mut changed = false;
            for &id in order {
                let i = id.0 as usize;
                let body = &trace.f.blocks[i];
                fuel = fuel.checked_sub(body.insts.len() + 1)?;
                let mut borrowed = false;
                regs.clone_from(&incoming[i]);
                for (index, inst) in body.insts.iter().enumerate() {
                    let tainted = |op: &Operand| matches!(op, Operand::Value(v) if derived.contains(v));
                    if MemoryContract::Normal.register_effect(&inst.op) == RegisterEffect::Clobber {
                        // A callback can retain a live frame alias even if it
                        // overwrites the register before execution resumes.
                        self.exposed[i] = self.exposed[i].min(index);
                        regs.clear();
                    } else if matches!(inst.op, Op::ReadReg(r, _) if r == trace.abi.stack_pointer || regs.contains(&r))
                        || (inst.op.is_pure() && may_derive(inst, |id| derived.contains(id))) {
                        // The caller can supply numeric rather than dominance
                        // order; a cross-block SSA use may precede its def.
                        for value in &inst.results { changed |= derived.insert(value.id); }
                    } else if let Op::WriteReg(r, w) = inst.op && r != trace.abi.stack_pointer
                        && !trace.abi.is_arg_register(r) && (w.bits() == 1 || w == trace.abi.pointer_width) {
                        if tainted(&inst.args[0]) { regs.insert(r); } else { regs.remove(&r); }
                    } else if matches!(inst.op, Op::WriteReg(r, _) if r != trace.abi.stack_pointer) && tainted(&inst.args[0])
                        || matches!(inst.op, Op::WriteMem(_)) && tainted(&inst.args[1])
                        || matches!(inst.op, Op::DeviceWrite(..)) && may_derive(inst, |id| derived.contains(id)) {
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
                    fuel = fuel.checked_sub(edge.args.len() + regs.len())?;
                    let target = &mut incoming[edge.block.0 as usize];
                    for &reg in &regs { changed |= target.insert(reg); }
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
        for &block in &pending {
            let i = block.0 as usize;
            self.exposure_seed[i].get_or_insert(At { block, index: self.exposed[i] });
        }
        while let Some(id) = pending.pop() {
            let term = &trace.f.blocks[id.0 as usize].term;
            for edge in term.edges().filter(|e| taken(term, e)) {
                let first = &mut self.exposed[edge.block.0 as usize];
                if *first != 0 {
                    self.exposure_seed[edge.block.0 as usize] = self.exposure_seed[id.0 as usize];
                    *first = 0;
                    pending.push(edge.block);
                }
            }
        }
    }
}

impl Local<'_> {
    pub(super) fn stack_rejection(&self, stack: Option<&Stack>, sources: &Provenance, at: At) -> StackRejection {
        let i = at.block.0 as usize;
        let interval = self.f.blocks[i].insts.get(at.index).and_then(|inst| {
            let (Op::ReadMem(access) | Op::WriteMem(access)) = inst.op else { return None };
            stack?.coordinate(self, &inst.args[0], access.width).map(|(cell, _)| cell)
        });
        let mut seed = None;
        let reason = if let (Some(s), Some(region)) = (stack, interval)
            && let Some((blocker, reason)) = s.private_failure(self.abi, at, region) {
            if blocker == Blocker::UnknownStackExtent && at.index >= s.exposed[i] && let Some(origin) = s.exposure_seed[i] {
                let site = if origin.index < self.f.blocks[origin.block.0 as usize].insts.len() {
                    Site::Inst(origin.block, origin.index)
                } else { Site::Term(origin.block) };
                if let Some([inst]) = sources.get(&site).map(AsRef::as_ref) { seed = Some(inst.address); }
            }
            reason
        } else {
            // A saved-register root is only evidence that SP-relative recovery
            // could not track it, never a proof that it is a frame pointer.
            let mut base = self.f.blocks[i].insts.get(at.index).and_then(|op| op.args.first());
            let mut reason = FactoryRejection::NoSpBase;
            for _ in 0..16 {
                let Some(inst) = base.and_then(|arg| self.defining(arg)) else { break };
                match (&inst.op, inst.args.as_slice()) {
                    (Op::ReadReg(r, _), _) if *r != self.abi.stack_pointer && self.abi.callee_saved.contains(r) => {
                        reason = FactoryRejection::FpUntracked;
                        break;
                    }
                    (Op::Binary(Binary::Add | Binary::Sub), [p, Operand::Imm(_)])
                    | (Op::Binary(Binary::Add), [Operand::Imm(_), p]) => base = Some(p),
                    _ => break,
                }
            }
            reason
        };
        StackRejection { reason, interval, seed }
    }
}

#[test]
fn copy_home_requires_one_entry_write_on_every_path() -> Result<(),String> {
        for (init,other,backedge,accepted) in [
            ("write_mem[bv64, le, align=8] %home, %arg","","jump merge",true),
            ("","write_mem[bv64, le, align=8] %home, %arg","jump merge",false),
            ("write_mem[bv64, le, align=8] %home, %arg","write_mem[bv64, le, align=8] %home, %alt","jump merge",false),
            ("write_mem[bv64, le, align=8] %home, %arg","","jump entry",false),
        ] {
            let f = ir_core::text::parse(&format!("fn @copy() -> () {{
              entry:
                %arg: bv64 = read_reg[2, bv64]
                %alt: bv64 = read_reg[1, bv64]
                %sp: bv64 = read_reg[4, bv64]
                %home: bv64 = add %sp, 16:bv64
                {init}
                %flag: bv1 = read_reg[19, bv1]
                br_if %flag, left, merge
              left: {other}
                {backedge}
              merge:
                %p: bv64 = read_mem[bv64, le, align=8] %home
                %v: bv64 = read_mem[bv64, le, align=8] %p
                write_mem[bv64, le, align=8] 0x4000:bv64, %v
                ret }}"))?;
            let result = collect(&f,&arch_common::abi::WIN64,FrameContract::AbiPrivateLocals,&Provenance::new(),&|_,_| None);
            assert_eq!(result.is_ok_and(|b| b.copies.values().any(|s| matches!(s,
                CopySource::Parameter { path:Path { base:Base::Entry(RegId(2)),.. },.. }))),accepted);
        }
    Ok(())
}

impl Slice<'_, '_> {
    // A variadic setter can home its register arguments in the entry
    // block and reload them after a switch or a merge. Require the exact
    // same entry definition along every predecessor, including backedges.
    pub(super) fn copy_address(&mut self, input: &Operand, at: At) -> Option<Path> {
        if !self.trace.pred[0].is_empty() { return None; }
        if let Some(path) = self.operand(input, at.block, 24, false) { return Some(path); }
        let trace = self.trace;
        let width = trace.abi.pointer_width;
        let (mut value, mut delta) = (input, 0);
        if let Some(inst) = trace.defining(input)
            && let (Op::Binary(Binary::Add | Binary::Sub), [base, Operand::Imm(k)]) = (&inst.op, inst.args.as_slice()) {
            delta = displaced(0, &inst.op, width, k.low_u64())?;
            value = base;
        }
        let (load, access, addr) = trace.copied_load(value)?;
        let stack = self.stack?;
        let region = stack.interval(trace, addr, width)?;
        if access.width != width || access.endian != Endian::Little || !region.incoming_home(trace.abi)
            || stack.private(trace.abi, load, region).is_err() || region.start() % i64::from(width.bits()/8) != 0 {
            return None;
        }
        let mut pending = vec![load];
        let mut seen = BTreeSet::new();
        let mut source = None;
        'paths: while let Some(point) = pending.pop() {
            if !seen.insert(point) { continue; }
            let i = point.block.0 as usize;
            let block = &trace.f.blocks[i];
            self.spend(1 + point.index.min(block.insts.len()))?;
            for inst in block.insts[..point.index.min(block.insts.len())].iter().rev() {
                let Op::WriteMem(write) = inst.op else { continue };
                let touched = stack.interval(trace, &inst.args[0], write.width)?;
                if !region.overlaps(touched) { continue; }
                if i != 0 || touched != region || write.width != width || write.endian != access.endian { return None; }
                if source.is_some_and(|old| old != &inst.args[1]) { return None; }
                source = Some(&inst.args[1]);
                continue 'paths;
            }
            if trace.pred[i].is_empty() { return None; }
            for &prev in &trace.pred[i] {
                if matches!(trace.f.blocks[prev.0 as usize].term, Term::Call { .. }) { return None; }
                pending.push(At::end(prev));
            }
        }
        let mut path = self.operand(source?, BlockId(0), 24, false)?.shift(delta, width)?;
        path.conditions.stack_frame = true;
        Some(path)
    }

    // Require one reaching definition. A call may reuse bytes below the
    // continuation's frame floor, even if no address was passed explicitly.
    pub(super) fn reload(&mut self, mut at: At, region: Interval, mut saved: bool, depth: u8, nullable: bool) -> Option<Path> {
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
                let Some((write, conditional)) = stack.coordinate(trace, &inst.args[0], access.width) else {
                    self.loss = Some((Blocker::UnknownAddressStore.into(), At { index, ..at }));
                    return None;
                };
                // Even skipping a disjoint write depends on its coordinate.
                saved |= conditional;
                if !region.overlaps(write) { continue; }
                if !cell.replaces(write) || access.width != trace.abi.pointer_width || access.endian != Endian::Little {
                    self.loss = Some((Blocker::PartialStackOverwrite.into(), At { index, ..at }));
                    return None;
                }
                self.loss = None;
                let mut value = self.operand(&inst.args[1], at.block, depth, nullable)?;
                value.conditions.stack_frame = true;
                value.conditions.open_call_preservation |= saved;
                return Some(value);
            }
            let [prev] = trace.pred[i].as_slice() else {
                self.loss = Some((Blocker::IncompatibleBranchAlternatives.into(), at));
                return None;
            };
            at = At::end(*prev);
            if matches!(trace.f.blocks[prev.0 as usize].term, Term::Call { .. }) {
                let Sp::Exact(sp, conditional) = stack.entry[i] else {
                    self.loss = Some((Blocker::InterveningCallClobber.into(), at));
                    return None;
                };
                saved |= conditional;
                // Home exposures (including earlier calls at other depths)
                // were checked at the observation by Stack::private.
                if region.start() < sp {
                    self.loss = Some((Blocker::InterveningCallClobber.into(), at));
                    return None;
                }
            }
        }
        self.loss = Some((SliceFailure::Budget(BudgetKind::StackSearch), at));
        None
    }
}
