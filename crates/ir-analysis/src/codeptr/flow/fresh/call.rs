//! Interpret verified direct callees in a separate SSA and frame namespace.
//! Every reachable path must return the same stamp and register aliases.
use super::*;
use crate::memory::{GlobalSpan, Preservation, PreservationStep};

impl Walk<'_, '_> {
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
        let mut inspect = hidden || live || depth != 0;
        if let Some(e) = &mut state.object.origin.fresh_except_escaped_to {
            let (footprint, frame_only) = (self.env.globals)(callee)?;
            if frame_only && self.frame != FrameContract::AbiPrivateLocals { return None; }
            inspect |= frame_only;
            let bytes = u64::from(state.object.origin.bits / 8);
            if e.calls.len() == ConfinedEscape::MAX_CALLS { return None; }
            for p in &e.publications {
                let range = p.cell..p.cell.checked_add(bytes)?;
                if footprint.reads.iter().chain(&footprint.writes).any(|s|
                    (matches!(s, GlobalSpan::UnboundedRegion { .. }) || !frame_only && *s == GlobalSpan::UnknownGlobal)
                        && s.may_overlap(range.clone())) {
                    return None;
                }
                // A pool write might drain, partially overwrite or replace the
                // publication. Never infer continued ownership from its absence
                // in the read set alone.
                if footprint.may_write(range.clone()) { return None; }
                inspect |= footprint.may_read(range);
            }
            e.calls.push(PreservationStep { caller: self.owner.into(), block: id.0, callee: callee.into(),
                regions: e.publications.len() as u8, basis: if frame_only { Preservation::CheckedFrameUses }
                    else if inspect { Preservation::CheckedElementUses }
                    else { Preservation::DisjointGlobals } });
        }
        if !inspect {
            // Nothing reachable by the callee: only caller SSA carries the
            // generation. Discard tests, since machine flags may change.
            state.registers.clear();
        } else {
            let (body, f) = load(callee)?;
            if body.blocks.is_empty() || f.blocks.len() != body.blocks.len() || body.blocks.len() > 64
                || !body.blocks[0].predecessors.is_empty() { return None; }
            let trace = Local { f: &f, abi, defs: definitions(&f), pred: Vec::new(), params: OnceCell::new() };
            let mut child = Walk { owner: callee, env: self.env, trace, body, stack: None, frame: self.frame, hidden, work: self.work };
            if hidden { child.recover_stack()?; }
            state.object.include(Conditions { stack_frame: hidden || body.assumes_private_frame, ..Default::default() });
            let mut pending = vec![(BlockId(0), State { object: state.object.clone(),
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
                    if hidden && child.stack.as_ref()?.exit_sp(&child.trace, at)? != i64::from(abi.call_return_stack_adjust) {
                        return None;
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
        state.object.include(Conditions { open_call_preservation: true, ..Default::default() });
        Some(())
    }
}
