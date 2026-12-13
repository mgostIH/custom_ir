//! Interpret verified direct callees in a separate SSA and frame namespace.
//! Every reachable path must return the same stamp and register aliases.
use super::*;

impl Walk<'_> {
    pub(super) fn call<'a>(&mut self, id: BlockId, state: &mut State, depth: u8,
        load: &mut impl FnMut(Address) -> Option<(&'a Body, Function)>) -> Option<()> {
        if state.slot.is_some() || depth >= 5 { return None; }
        let callee = self.body.blocks[id.0 as usize].callee?;
        let abi = self.trace.abi;
        let hidden = self.hidden || state.spill.is_some();
        if self.hidden {
            let Term::Call { continuation, .. } = &self.trace.f.blocks[id.0 as usize].term else { return None };
            if !matches!(self.stack.as_ref()?.entry[continuation.block.0 as usize], Sp::Exact(sp) if sp <= 0) { return None; }
        }
        if let Some((cell, _)) = state.spill {
            let Term::Call { continuation, .. } = &self.trace.f.blocks[id.0 as usize].term else { return None };
            let stack = self.stack.as_ref()?;
            let next = continuation.block.0 as usize;
            let Sp::Exact(sp) = stack.entry[next] else { return None };
            if cell.start() < sp || stack.outgoing[next].intersects(cell) { return None; }
        }
        let live = state.registers.values().any(|v| v.alias());
        if depth == 0 && !hidden && !live {
            // Nothing reachable by the callee: only caller SSA carries the
            // generation. Discard tests, since machine flags may change.
            state.registers.clear();
        } else {
            let (body, f) = load(callee)?;
            if body.blocks.is_empty() || f.blocks.len() != body.blocks.len() || body.blocks.len() > 64
                || !body.blocks[0].predecessors.is_empty() { return None; }
            let trace = Local { f: &f, abi, defs: definitions(&f), pred: Vec::new(), params: OnceCell::new() };
            let mut child = Walk { owner: callee, trace, body, stack: None, frame: self.frame, hidden, work: self.work };
            if hidden { child.recover_stack()?; }
            let mut pending = vec![(BlockId(0), State { object: state.object,
                registers: std::mem::take(&mut state.registers), values: BTreeMap::new(), slot: None,
                spill: None, success: state.success })];
            let mut result = None;
            let mut visits = 0usize;
            while let Some((at, mut borrowed)) = pending.pop() {
                visits += 1;
                if visits > 128 { return None; }
                let b = &f.blocks[at.0 as usize];
                if !b.params.is_empty() || body.blocks[at.0 as usize].unresolved_tail { return None; }
                child.block(at, &mut borrowed, None)?;
                if body.exits.contains(&at) {
                    if hidden && b.insts.iter().any(|i| matches!(i.op, Op::WriteReg(r, _) if r == abi.stack_pointer)) {
                        let inst = b.insts.iter().rev().find(|i| matches!(i.op, Op::WriteReg(r, _) if r == abi.stack_pointer))?;
                        let stack = child.stack.as_ref()?;
                        let (base, delta) = child.trace.stack_address(&inst.args[0], &stack.reads)?;
                        let Sp::Exact(sp) = stack.entry[base] else { return None };
                        if sp.checked_add(delta)? != i64::from(abi.call_return_stack_adjust) { return None; }
                    }
                    if borrowed.spill.is_some() { return None; }
                    let returned = (borrowed.object, borrowed.registers);
                    if result.as_ref().is_some_and(|r| r != &returned) { return None; }
                    result = Some(returned);
                    continue;
                }
                match &b.term {
                    Term::Call { continuation, .. } => {
                        child.call(at, &mut borrowed, depth + 1, load)?;
                        pending.push((continuation.block, borrowed));
                    }
                    Term::Jump(e) => pending.push((e.block, borrowed)),
                    Term::BranchIf { yes, no, .. } => {
                        if taken(&b.term, yes) { pending.push((yes.block, borrowed.clone())); }
                        if taken(&b.term, no) { pending.push((no.block, borrowed)); }
                    }
                    Term::Return(_) | Term::TrapExit(_) | Term::IndirectJump { .. } => return None,
                }
            }
            self.work = child.work;
            (state.object, state.registers) = result?;
        }
        if let Some(stamp) = &mut state.object.stamp { stamp.open_call_preservation = true; }
        Some(())
    }
}
