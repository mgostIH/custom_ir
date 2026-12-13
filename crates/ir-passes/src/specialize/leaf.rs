//! Closed-image transfer. A call stays a call. Its continuation can use only
//! facts common to every normal exit of the exact linked leaf body.
use super::*;

#[derive(Clone)]
struct Path {
    values: HashMap<ValueId, Bits>,
    state: State,
}

impl Path {
    fn get<'a>(&'a self, arg: &'a Operand) -> Option<&'a Bits> {
        match arg { Operand::Imm(bits) => Some(bits), Operand::Value(id) => self.values.get(id) }
    }

    fn edge(&mut self, f: &Function, edge: &Edge) {
        // Parallel assignments, including a possible self edge.
        let values: Vec<_> = edge.args.iter().map(|arg| self.get(arg).cloned()).collect();
        for (binding, value) in f.blocks[edge.block.0 as usize].params.iter().zip(values) {
            if let Some(value) = value { self.values.insert(binding.id, value); }
            else { self.values.remove(&binding.id); }
        }
    }
}

// Verification inspects the whole body, not just the feasible paths explored
// by transfer. Charge from collection lengths before visiting their contents.
pub(super) fn reserve_verification(f: &Function, steps: &mut usize) -> Option<()> {
    spend(steps, 1 + f.params.len() + f.returns.len() + f.blocks.len())?;
    for block in &f.blocks {
        spend(steps, block.params.len() + block.insts.len())?;
        for inst in &block.insts { spend(steps, inst.args.len() + inst.results.len())?; }
        for edge in block.term.edges() { spend(steps, edge.args.len())?; }
        if let Term::Return(args) = &block.term { spend(steps, args.len())?; }
    }
    Some(())
}

pub(super) fn transfer(leaf: &Leaf, state: State, image: &ReadOnlyImage<'_>, steps: &mut usize) -> Option<State> {
    let f = &leaf.function;
    if !f.params.is_empty() || !f.returns.is_empty() { return None; }
    let mut exits: Option<State> = None;
    let mut pending = vec![(BlockId(0), Path { values: HashMap::new(), state })];
    let mut scratch = Vec::new();
    let zero = Bits::from_u64(Width::B1, 0);
    // Reject the whole summary on an unexamined path. A cyclic callee cannot
    // consume all the caller's specialization work.
    let mut remaining = 128usize;
    while let Some((id, mut path)) = pending.pop() {
        remaining = remaining.checked_sub(1)?;
        let block = &f.blocks[id.0 as usize];
        spend(steps, block.insts.len() + 1 + block.params.len())?;
        for inst in &block.insts {
            let mut args = [None; 3];
            if inst.args.len() > args.len() { return None; }
            for (dst, arg) in args.iter_mut().zip(&inst.args) {
                *dst = match arg { Operand::Imm(bits) => Some(bits), Operand::Value(id) => path.values.get(id) };
            }
            if inst.op.is_total_pure() && args[..inst.args.len()].iter().all(Option::is_some) {
                let refs = args.map(|arg| arg.unwrap_or(&zero));
                eval_pure(&inst.op, &refs[..inst.args.len()], &mut scratch).ok()?;
            } else if let Some(value) = path.state.event(&inst.op, &args, image, MemoryContract::Normal, true) {
                scratch.push(value);
            }
            for result in inst.results.iter().rev() {
                if let Some(value) = scratch.pop() { path.values.insert(result.id, value); }
                else { path.values.remove(&result.id); }
            }
        }
        let edge = match &block.term {
            Term::Jump(edge) => edge,
            Term::BranchIf { cond, yes, no } => match path.get(cond) {
                Some(bits) => if bits.low_u64() == 0 { no } else { yes },
                None => {
                    spend(steps, path.values.len() + path.state.cost() + no.args.len())?;
                    let mut other = path.clone();
                    other.edge(f, no);
                    pending.push((no.block, other));
                    yes
                }
            },
            Term::IndirectJump { context, target } => {
                if path.get(context)?.low_u64() != u64::from(leaf.resume.context.0)
                    || path.get(target)?.low_u64() != leaf.resume.pc { return None; }
                if let Some(join) = &mut exits { join.intersect(&path.state); }
                else { exits = Some(path.state); }
                continue;
            }
            Term::TrapExit(_) => continue,
            Term::Call { .. } | Term::Return(_) => return None,
        };
        spend(steps, edge.args.len())?;
        path.edge(f, edge);
        pending.push((edge.block, path));
    }
    exits
}
