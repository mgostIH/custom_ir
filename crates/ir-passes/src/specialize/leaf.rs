//! Explore a bounded tree of leaf paths. Commit none of it unless every
//! normal exit is proved to resume at this particular architectural call site.
use std::collections::VecDeque;
use super::*;

#[derive(Clone, Default)]
struct Path {
    scope: Scope,
    state: State,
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

/// Only register and memory reads can produce opaque tokens. A block
/// parameter may carry one too. Check the caller as well: a leaf need
/// not overwrite a result that is already opaque at the call site.
pub(super) fn copied_results(f: &Function, results: [&[RegId]; 2]) -> std::collections::BTreeSet<RegId> {
    let mut copies = std::collections::BTreeSet::new();
    if results.iter().all(|bank| bank.is_empty()) { return copies; }
    let mut sources = std::collections::HashSet::new();
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        if let Op::WriteReg(reg, _) = inst.op && results.iter().any(|bank| bank.contains(&reg))
            && let Operand::Value(id) = inst.args[0]
        {
            sources.insert(id);
        }
    }
    for inst in f.blocks.iter().flat_map(|b| &b.insts) {
        if sources.is_empty() { return copies; }
        if !matches!(inst.op, Op::ReadReg(..) | Op::ReadMem(_) | Op::Select) {
            for binding in &inst.results { sources.remove(&binding.id); }
        }
    }
    if !sources.is_empty() {
        for inst in f.blocks.iter().flat_map(|b| &b.insts) {
            if let Op::WriteReg(reg, _) = inst.op && results.iter().any(|bank| bank.contains(&reg))
                && let Operand::Value(id) = inst.args[0] && sources.contains(&id)
            {
                copies.insert(reg);
            }
        }
    }
    copies
}

#[derive(Default)]
struct Tree {
    blocks: Vec<Block>,
    provenance: Provenance,
    exits: Vec<(usize, State)>,
    ops: usize,
}

fn jump(block: BlockId) -> Edge { Edge { block, args: Vec::new() } }

impl Builder<'_, '_, '_> {
    fn trace(&mut self, address: Address, leaf: &Leaf, state: State, inline: bool) -> Option<Tree> {
        let f = &leaf.function;
        if !f.params.is_empty() || !f.returns.is_empty() { return None; }
        let mut tree = Tree::default();
        let mut pending = VecDeque::from([(BlockId(0), Path { scope: Scope::default(), state })]);
        let mut remaining = 128usize;
        while let Some((origin, mut path)) = pending.pop_front() {
            let visits = self.leaf_visits.entry((address, origin)).or_default();
            if remaining == 0 || *visits >= self.budget.max_visits_per_block {
                self.stats.budget_hit = true;
                return None;
            }
            *visits += 1;
            remaining -= 1;
            let block = &f.blocks[origin.0 as usize];
            tree.ops += 1 + block.insts.len();
            spend(&mut self.steps, 1 + block.insts.len() + block.params.len())?;
            let index = tree.blocks.len();
            let id = BlockId(u32::try_from(self.blocks.len() + index).ok()?);
            let mut insts = if inline { Vec::with_capacity(block.insts.len()) } else { Vec::new() };
            for (point, inst) in block.insts.iter().enumerate() {
                spend(&mut self.steps, inst.args.len() + inst.results.len())?;
                if let Some(output) = self.instruction(inst, &mut path.scope, Some(&mut path.state)).ok()? && inline {
                    if let Some(bundle) = leaf.provenance.get(&Site::Inst(origin, point)) {
                        tree.provenance.insert(Site::Inst(id, insts.len()), bundle.clone());
                    }
                    insts.push(output);
                }
            }
            let mut term = block.term.clone();
            term.visit_operands_mut(|arg| *arg = self.operand(arg, &path.scope.vars));
            if let Term::BranchIf { cond: Operand::Imm(cond), yes, no } = term {
                term = Term::Jump(if cond.low_u64() == 0 { no } else { yes });
                self.stats.folded_branches += 1;
            }
            match &term {
                Term::Jump(_) | Term::BranchIf { .. } => {
                    let mut paths = Some(path);
                    // FIFO order fixes child IDs before the tree is committed.
                    let mut edges = term.edges_mut().peekable();
                    while let Some(edge) = edges.next() {
                        let child = if edges.peek().is_some() {
                            let path = paths.as_ref()?;
                            spend(&mut self.steps, path.scope.vars.len() + path.scope.frames.len() + path.state.cost())?;
                            path.clone()
                        } else { paths.take()? };
                        let next = id.0.checked_add(1 + u32::try_from(pending.len()).ok()?)?;
                        // Arguments have already been renamed in `term`. Bind them
                        // in parallel without looking up residual IDs as source IDs.
                        let mut child = child;
                        spend(&mut self.steps, edge.args.len())?;
                        for (binding, value) in f.blocks[edge.block.0 as usize].params.iter().zip(edge.args.drain(..)) {
                            child.scope.vars.insert(binding.id, value);
                        }
                        pending.push_back((edge.block, child));
                        edge.block = BlockId(next);
                    }
                }
                Term::IndirectJump { context, target } => {
                    if imm(context)?.low_u64() != u64::from(leaf.resume.context.0) || imm(target)?.low_u64() != leaf.resume.pc { return None; }
                    tree.exits.push((index, path.state));
                }
                Term::TrapExit(_) => (),
                Term::Call { .. } | Term::Return(_) => return None,
            }
            if inline {
                if let Some(bundle) = leaf.provenance.get(&Site::Term(origin)) {
                    tree.provenance.insert(Site::Term(id), bundle.clone());
                }
                tree.blocks.push(Block { params: Vec::new(), insts, term });
            }
        }
        (!tree.exits.is_empty()).then_some(tree)
    }

    #[allow(clippy::too_many_arguments)]
    pub(super) fn link_leaf(&mut self, origin: BlockId, address: Address, leaf: &Leaf, before: State, scope: &Scope,
        term: &mut Term, forks: usize) -> Result<bool, String> {
        let Term::Call { continuation, .. } = term else { unreachable!() };
        let saved = (self.next, self.stats);
        // A later cleanup can turn arithmetic into a copy (e.g. x + 0),
        // eliminating the sandbox's opaque-use check. Require known inputs
        // before removing a machine return, not just a pure result opcode.
        let results = self.policy.closed.result_regs;
        let check_inputs = results.iter().any(|bank| !bank.is_empty());
        let splice = self.policy.closed.inline_leaves
            && self.caller_copies.iter().all(|reg| before.regs.contains_key(reg))
            && !leaf.function.blocks.iter().flat_map(|b| &b.insts).any(|i| {
                matches!(i.op, Op::ReadInput(..))
                    || check_inputs && matches!(i.op, Op::ReadReg(reg, _) if !before.regs.contains_key(&reg))
            })
            && copied_results(&leaf.function, results).is_empty();
        let tree = self.trace(address, leaf, before, splice);
        let inline = splice && tree.as_ref().is_some_and(|tree| {
            tree.ops <= self.budget.max_ops - self.ops && tree.blocks.len() <= self.budget.max_blocks - self.stats.specialized_blocks
        });
        if !inline {
            let hit = self.stats.budget_hit || (splice && tree.is_some());
            (self.next, self.stats) = saved;
            self.stats.budget_hit = hit;
        }
        let Some(tree) = tree else { return Ok(false) };
        let dest = &self.live[continuation.block.0 as usize];
        if spend(&mut self.steps, tree.exits.len().saturating_mul(1 + dest.len() + continuation.args.len())).is_none() {
            (self.next, self.stats) = saved;
            self.stats.budget_hit = true;
            return Ok(false);
        }
        self.stats.summarized_calls += 1;
        if inline {
            self.stats.inlined_calls += 1;
            self.stats.specialized_blocks += tree.blocks.len();
            self.ops += tree.ops;
            let base = self.blocks.len();
            self.provenance.extend(tree.provenance);
            self.blocks.extend(tree.blocks.into_iter().map(|b| (origin, Some(b))));
            for (index, state) in tree.exits {
                let mut edge = continuation.clone();
                self.edge(&mut edge, scope, Some(state), forks)?;
                self.blocks[base + index].1.as_mut().expect("committed leaf").term = Term::Jump(edge);
            }
            *term = Term::Jump(jump(BlockId(base as u32)));
        } else {
            // Preserve a two-way result partition when joining would erase
            // private memory state. Test an actual register, not an ABI guess.
            if let [(_, a), (_, b)] = tree.exits.as_slice() && a.frame != b.frame
                && self.stats.specialized_blocks < self.budget.max_blocks && self.budget.max_ops - self.ops >= 3
                && let Some((reg, value)) = a.regs.iter().find_map(|(&reg, fact)| match (fact, b.regs.get(&reg)) {
                    (Fact::Constant(x), Some(Fact::Constant(y))) if x.width() == y.width() && x != y => Some((reg, x)),
                    _ => None,
                })
            {
                let result = self.binding(value.width())?;
                let cond = self.binding(Width::B1)?;
                let insts = vec![
                    Inst { results: vec![result], op: Op::ReadReg(reg, value.width()), args: vec![] },
                    Inst { results: vec![cond], op: Op::Binary(Binary::Eq), args: vec![Operand::Value(result.id), Operand::Imm(value.clone())] },
                ];
                self.stats.specialized_blocks += 1;
                self.ops += 3;
                let (mut yes, mut no) = (continuation.clone(), continuation.clone());
                self.edge(&mut yes, scope, Some(a.clone()), forks)?;
                self.edge(&mut no, scope, Some(b.clone()), forks)?;
                *continuation = jump(BlockId(u32::try_from(self.blocks.len()).map_err(|_| "too many blocks")?));
                let term = Term::BranchIf { cond: Operand::Value(cond.id), yes, no };
                self.blocks.push((origin, Some(Block { params: vec![], insts, term })));
            } else {
                let mut exits = tree.exits.into_iter();
                let (_, mut join) = exits.next().expect("at least one normal exit");
                for (_, state) in exits { join.intersect(&state); }
                self.edge(continuation, scope, Some(join), forks)?;
            }
        }
        Ok(true)
    }
}
