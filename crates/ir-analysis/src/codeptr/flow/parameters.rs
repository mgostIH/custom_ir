//! Solve forwarding equations without treating a backedge as a fresh value.
use super::*;

impl Slice<'_, '_> {
    /// A finite closure of parameter copies. Every nonrecursive input must
    /// agree. A uniform byte step on the root is permitted for a read only:
    /// its first few iterations supply witnesses, never a may-write bound.
    pub(super) fn parameter(&mut self, root: ValueId, depth: u8, nullable: bool, read: bool) -> Option<Path> {
        let t = self.trace;
        let params = t.params.get_or_init(|| t.f.blocks.iter().enumerate().flat_map(|(n, b)| {
            b.params.iter().enumerate().map(move |(i, v)| (v.id, (BlockId(n as u32), i)))
        }).collect());
        let mut pending = [root; 32];
        let (mut cursor, mut count) = (0, 1);
        let mut found = None;
        let mut step = None;
        while cursor < count {
            let &(at, i) = params.get(&pending[cursor])?;
            cursor += 1;
            if at == BlockId(0) || t.f.blocks[at.0 as usize].params[i].width != t.abi.pointer_width { return None; }
            for &prev in &t.pred[at.0 as usize] {
                self.spend(1)?;
                let term = &t.f.blocks[prev.0 as usize].term;
                for edge in term.edges().filter(|e| e.block == at && taken(term, e)) {
                    let input = &edge.args[i];
                    if let Operand::Value(id) = input && params.contains_key(id) {
                        if !pending[..count].contains(id) {
                            *pending.get_mut(count)? = *id;
                            count += 1;
                        }
                        continue;
                    }
                    if let Some(delta) = t.advance(root, input) {
                        if !read || step.is_some_and(|s| s != delta) {
                            self.loss = Some((Blocker::LoopCarriedSummary, At::end(at)));
                            return None;
                        }
                        step = Some(delta);
                        continue;
                    }
                    let input = self.operand(input, prev, depth, nullable)?;
                    if combine(&mut found, input, nullable).is_none() {
                        self.loss = Some((Blocker::IncompatibleBranchAlternatives, At::end(at)));
                        return None;
                    }
                }
            }
        }
        let mut result = found?;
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
