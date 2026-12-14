//! A may-set only for the payload of a static store. Never use alternatives
//! to identify the destination or to establish a must-alias relationship.
use super::*;

impl Local<'_> {
    pub(super) fn alternatives(&self, operand: &Operand, payload: Width, fuel: &mut usize) -> Option<Alternatives> {
        // Unsupported expressions are not evidence. Exhaustion, in
        // contrast, must poison this destination and all following ones.
        macro_rules! charge {
            ($n:expr) => {
                let Some(left) = fuel.checked_sub($n).filter(|&left| left != 0) else {
                    *fuel = 0;
                    return Some(Alternatives::Overflow);
                };
                *fuel = left;
            };
        }
        let mut pending = vec![(operand, false)];
        let mut seen = BTreeSet::new();
        let mut out = Vec::new();
        while let Some((arg, load)) = pending.pop() {
            let width = if load { self.abi.pointer_width } else { payload };
            charge!(1);
            if pending.len() > 64 { return Some(Alternatives::Overflow); }
            let id = match arg {
                Operand::Imm(bits) if bits.width() == width => {
                    let source = if load { CopySource::Memory(bits.low_u64()) } else {
                        if width.bits() > 128 { return None; }
                        let high = bits.as_biguint().and_then(|b| b.iter_u64_digits().nth(1)).unwrap_or_default();
                        CopySource::Literal(u128::from(high) << 64 | u128::from(bits.low_u64()))
                    };
                    if !out.contains(&source) {
                        if out.len() == 16 { return Some(Alternatives::Overflow); }
                        out.push(source);
                    }
                    continue;
                }
                Operand::Imm(_) => return None,
                Operand::Value(id) => *id,
            };
            if !seen.insert((id, load)) { continue; }
            let Some(&(block, i)) = self.defs.get(&id) else {
                let &(block, index) = self.params.get_or_init(|| self.f.blocks.iter().enumerate().flat_map(|(n, b)|
                    b.params.iter().enumerate().map(move |(j, p)| (p.id, (BlockId(n as u32), j)))).collect()).get(&id)?;
                for prev in &self.pred[block.0 as usize] {
                    let term = &self.f.blocks[prev.0 as usize].term;
                    for edge in term.edges().filter(|e| e.block == block && taken(term, e)) {
                        charge!(1);
                        pending.push((edge.args.get(index)?, load));
                    }
                }
                continue;
            };
            let inst = &self.f.blocks[block.0 as usize].insts[i];
            match (&inst.op, load) {
                (Op::ReadReg(r, w), _) if *w == width => {
                    let mut todo = vec![(block, i)];
                    let mut visited = BTreeSet::new();
                    while let Some((b, end)) = todo.pop() {
                        if !visited.insert((b, end)) { continue; }
                        let insts = &self.f.blocks[b.0 as usize].insts;
                        charge!(1 + end.min(insts.len()));
                        if let Some(write) = insts[..end.min(insts.len())].iter().rev().find(|x|
                            matches!(x.op, Op::WriteReg(reg, _) if reg == *r) || MemoryContract::Normal.register_effect(&x.op) == RegisterEffect::Clobber) {
                            if !matches!(write.op, Op::WriteReg(_, w) if w == width) { return None; }
                            pending.push((&write.args[0], load));
                        } else {
                            if b == BlockId(0) { return None; }
                            for &prev in &self.pred[b.0 as usize] {
                                if matches!(self.f.blocks[prev.0 as usize].term, Term::Call { .. }) { return None; }
                                todo.push((prev, usize::MAX));
                            }
                        }
                    }
                }
                (Op::ReadMem(access), false) if access.width == width && access.endian == Endian::Little => pending.push((&inst.args[0], true)),
                (Op::Select, _) => pending.extend(inst.args[1..].iter().map(|arg| (arg, load))),
                _ => return None,
            }
        }
        (!out.is_empty()).then_some(Alternatives::Complete(out))
    }
}
