//! Solve forwarding equations without treating a backedge as a fresh value.
use super::*;

impl Local<'_> {
    pub(super) fn parameters(&self) -> &BTreeMap<ValueId, (BlockId, usize)> {
        self.params.get_or_init(|| self.f.blocks.iter().enumerate().flat_map(|(n, b)| {
            b.params.iter().enumerate().map(move |(i, v)| (v.id, (BlockId(n as u32), i)))
        }).collect())
    }
}

impl Slice<'_, '_> {
    // Lowered loops may forward a block parameter through a nonvolatile
    // register on a call edge. Treat only a unique, unmodified copy as
    // another equation in the phi closure, never a fresh result.
    fn carried_parameter(&mut self, input: &Operand, params: &BTreeMap<ValueId,(BlockId,usize)>) -> Option<ValueId> {
        let t = self.trace;
        let Operand::Value(id) = input else { return None };
        let &(block, index) = t.defs.get(id)?;
        let Op::ReadReg(r, w) = t.f.blocks[block.0 as usize].insts[index].op else { return None };
        if w != t.abi.pointer_width || !t.abi.callee_saved.contains(&r) { return None; }
        let &[parent] = t.pred[block.0 as usize].as_slice() else { return None };
        let body = &t.f.blocks[parent.0 as usize];
        if !matches!(body.term, Term::Call { .. }) { return None; }
        self.spend(index + body.insts.len())?;
        let defines = |op: &Op| matches!(op, Op::WriteReg(reg, _) if *reg == r)
            || MemoryContract::Normal.register_effect(op) == RegisterEffect::Clobber;
        if t.f.blocks[block.0 as usize].insts[..index].iter().any(|i| defines(&i.op)) { return None; }
        let inst = body.insts.iter().rev().find(|i| defines(&i.op))?;
        let (Op::WriteReg(_, width), [Operand::Value(source)]) = (&inst.op, inst.args.as_slice()) else { return None };
        (*width == w && params.contains_key(source)).then_some(*source)
    }

    /// A finite closure of parameter copies. Every nonrecursive input must
    /// agree. A uniform byte step on the root is permitted for a read only:
    /// its first few iterations supply witnesses, never a may-write bound.
    pub(super) fn parameter(&mut self, root: ValueId, depth: u8, nullable: bool, read: bool) -> Option<Path> {
        let t = self.trace;
        let params = t.parameters();
        let mut pending = [root; 32];
        let (mut cursor, mut count) = (0, 1);
        let mut found = None;
        let mut step = None;
        let mut conditions = Conditions::default();
        while cursor < count {
            let &(at, i) = params.get(&pending[cursor])?;
            cursor += 1;
            if at == BlockId(0) || t.f.blocks[at.0 as usize].params[i].width != t.abi.pointer_width { return None; }
            for &prev in &t.pred[at.0 as usize] {
                self.spend(1)?;
                let term = &t.f.blocks[prev.0 as usize].term;
                for edge in term.edges().filter(|e| e.block == at && taken(term, e)) {
                    let input = &edge.args[i];
                    // A nullable object may be forwarded on the zero arm of
                    // its own guard into a shared failure epilogue. Resolve
                    // that *edge*, never the value on all uses of the phi.
                    if self.guarded_edges && let Term::BranchIf { cond, yes, no } = term
                        && let Some(test) = t.defining(cond)
                        && matches!(test.args.as_slice(), [value, Operand::Imm(z)] if value == input
                            && z.width() == t.abi.pointer_width && z.low_u64() == 0)
                        && matches!(test.op, Op::Binary(Binary::Eq | Binary::Ne))
                        && std::ptr::eq(edge, if matches!(test.op, Op::Binary(Binary::Eq)) { yes } else { no }) {
                        combine(&mut found, Path::new(Base::Static(0)), nullable)?;
                        continue;
                    }
                    let copy = match input {
                        Operand::Value(id) if params.contains_key(id) => Some(*id),
                        _ if self.guarded_edges => self.carried_parameter(input, params).inspect(|_| conditions.open_call_preservation = true),
                        Operand::Value(_) | Operand::Imm(_) => None,
                    };
                    if let Some(id) = copy {
                        if !pending[..count].contains(&id) {
                            let Some(next) = pending.get_mut(count) else {
                                self.loss = Some((SliceFailure::Budget("parameter_queue"), At::end(prev)));
                                return None;
                            };
                            *next = id;
                            count += 1;
                        }
                        continue;
                    }
                    if let Some(delta) = t.advance(root, input) {
                        if !read || step.is_some_and(|s| s != delta) {
                            self.loss = Some((Blocker::LoopCarriedSummary.into(), At::end(at)));
                            return None;
                        }
                        step = Some(delta);
                        continue;
                    }
                    let input = self.operand(input, prev, depth, nullable)?;
                    if combine(&mut found, input, nullable).is_none() {
                        self.loss = Some((Blocker::IncompatibleBranchAlternatives.into(), At::end(at)));
                        return None;
                    }
                }
            }
        }
        let mut result = found?;
        result.conditions.include(conditions);
        if let Some(delta) = step {
            if !matches!(result.base, Base::Load(_)) || result.index.stride != 0 { return None; }
            let stride = u16::try_from(delta.unsigned_abs()).ok()?;
            if stride == 0 || !stride.is_multiple_of(t.abi.pointer_width.bits() / 8) { return None; }
            let last = 15;
            // Normalize descending traversals to the same increasing lattice.
            if delta < 0 { result = result.shift(delta * i64::from(last), t.abi.pointer_width)?; }
            result.index = Subscript { stride, last };
        }
        Some(result)
    }
}

impl Local<'_> {
    fn advance(&self, root: ValueId, value: &Operand) -> Option<i64> {
        let inst = self.defining(value)?;
        let [Operand::Value(base), Operand::Imm(k)] = inst.args.as_slice() else { return None };
        if *base != root || k.width() != self.abi.pointer_width { return None; }
        let shift = 64 - k.width().bits();
        let delta = ((k.low_u64() << shift) as i64) >> shift;
        if matches!(inst.op, Op::Binary(Binary::Add)) { Some(delta) }
        else if matches!(inst.op, Op::Binary(Binary::Sub)) { delta.checked_neg() }
        else { None }
    }
}
