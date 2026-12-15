//! Interpret verified direct callees in a separate SSA and frame namespace.
//! Every reachable path must return the same stamp and register aliases.
use super::*;
use crate::memory::PreservationStep;

/// A normal-return method summary is relative to the incoming generation,
/// slots and register aliases. Conflicting installations or escapes lose the
/// proof; differing scratch copies remain may-aliases, never definite pointers.
struct MethodEffects {
    object: ObjectState,
    registers: BTreeMap<RegId, Value>,
}

impl MethodEffects {
    fn join(&mut self, other: State) -> Option<()> {
        if self.object != other.object { return None; }
        self.registers.retain(|reg, value| {
            if other.registers.get(reg) == Some(value) { return true; }
            if value.alias() { *value = Value::Derived; true } else { false }
        });
        for (reg, value) in other.registers {
            if value.alias() { self.registers.entry(reg).or_insert(Value::Derived); }
        }
        Some(())
    }
}

impl Walk<'_, '_> {
    pub(super) fn call<'a>(&mut self, id: BlockId, state: &mut State, depth: u8,
        load: &mut impl FnMut(Address) -> Result<(&'a Body, Function), &'static str>) -> Option<()> {
        self.point = At::end(id);
        if state.slot.is_some() { return None; }
        let block = &self.body.blocks[id.0 as usize];
        if depth >= 5 { return self.reject("call_depth", block.callee.or(state.method)); }
        let callee = match block.callee {
            Some(target) => target,
            // A virtual call needs the same full effect proof as a direct
            // call. Never interpret an open target as preserving freshness.
            None if block.indirect_call && state.object.origin.fresh_except_escaped_to.is_none() => state.method?,
            None => return None,
        };
        let abi = self.trace.abi;
        let hidden = self.hidden || state.spill.is_some();
        if self.hidden {
            let Term::Call { continuation, .. } = &self.trace.f.blocks[id.0 as usize].term else { return None };
            if !matches!(self.stack.as_ref()?.entry[continuation.block.0 as usize], Sp::Exact(sp, false) if sp <= 0) { return None; }
        }
        if let Some((cell, _)) = state.spill {
            let Term::Call { continuation, .. } = &self.trace.f.blocks[id.0 as usize].term else { return None };
            let stack = self.stack.as_ref()?;
            let next = continuation.block.0 as usize;
            let Sp::Exact(sp, false) = stack.entry[next] else { return None };
            if cell.start() < sp || stack.outgoing[next].intersects(cell) { return None; }
        }
        let live = state.registers.values().any(|v| v.alias());
        let mut inspect = hidden || live || depth != 0;
        if let Some(e) = &mut state.object.origin.fresh_except_escaped_to {
            if !e.derived_access_only_through_load || e.calls.len() == ConfinedEscape::MAX_CALLS { return None; }
            let source = self.body.blocks[id.0 as usize].call_source?;
            let mut basis = (self.env.preservation)(callee, &e.publications)?;
            if inspect && basis == Preservation::DisjointGlobals { basis = Preservation::CheckedElementUses; }
            inspect |= basis != Preservation::DisjointGlobals;
            e.calls.push(PreservationStep { caller: self.owner.into(), block: id.0, source: source.into(),
                callee: callee.into(), regions: e.publications.len() as u8, basis });
        }
        if !inspect {
            // Nothing reachable by the callee: only caller SSA carries the
            // generation. Discard tests, since machine flags may change.
            state.registers.clear();
        } else {
            let (body, f) = match load(callee) {
                Ok(helper) => helper,
                Err(reason) => return self.reject(reason, Some(callee)),
            };
            if body.blocks.is_empty() || f.blocks.len() != body.blocks.len() || body.blocks.len() > 512
                || !body.blocks[0].predecessors.is_empty() { return None; }
            let trace = Local { f: &f, abi, defs: definitions(&f), pred: Vec::new(), params: OnceCell::new() };
            let mut child = Walk { owner: callee, env: self.env, trace, body, stack: None, frame: self.frame, hidden,
                work: self.work, rejection: self.rejection, point: At::end(BlockId(0)) };
            if hidden { child.recover_stack()?; }
            if body.frame_conditions.open_call_preservation { return child.reject("conditional_frame", None); }
            state.object.include(Conditions { stack_frame: hidden || body.frame_conditions.stack_frame, ..Default::default() });
            let mut pending = vec![(BlockId(0), State { object: state.object.clone(), method: None,
                registers: std::mem::take(&mut state.registers), values: BTreeMap::new(), slot: None,
                spill: None, success: state.success })];
            let mut result: Option<MethodEffects> = None;
            let mut visits = 0usize;
            while let Some((at, mut borrowed)) = pending.pop() {
                child.point = At::end(at);
                visits += 1;
                if visits > 1024 { return child.reject("visit_limit", None); }
                let b = &f.blocks[at.0 as usize];
                if !b.params.is_empty() || body.blocks[at.0 as usize].unresolved_tail { return None; }
                child.block(at, &mut borrowed, None).or_else(|| child.reject("unsupported_use", None))?;
                if body.exits.contains(&at) {
                    if hidden && child.stack.as_ref()?.exit_sp(&child.trace, at)? != i64::from(abi.call_return_stack_adjust) {
                        return None;
                    }
                    if borrowed.spill.is_some() { return child.reject("spill_live_at_exit", None); }
                    if let Some(summary) = &mut result { summary.join(borrowed)?; }
                    else { result = Some(MethodEffects { object: borrowed.object, registers: borrowed.registers }); }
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
            let summary = result?;
            state.object = summary.object;
            state.registers = summary.registers;
        }
        state.object.include(Conditions { open_call_preservation: true, ..Default::default() });
        Some(())
    }
}
