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
        load: &mut impl FnMut(Address) -> Result<(&'a Body, Function), FactoryRejection>) -> Option<()> {
        self.point = At::end(id);
        if state.slot.is_some() { return None; }
        let block = &self.body.blocks[id.0 as usize];
        if depth >= 5 { return self.reject(FactoryRejection::Budget(BudgetKind::CallDepth), block.callee.or(state.method)); }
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
            if body.frame_conditions.open_call_preservation { return child.reject(FactoryRejection::ConditionalFrame, None); }
            state.object.include(Conditions { stack_frame: hidden || body.frame_conditions.stack_frame, ..Default::default() });
            #[cfg(test)]
            if oracle::ignoring(oracle::Mutant::Argument) && let [first, second, ..] = abi.args
                && state.registers.get(first).is_some_and(|v| v.alias() && state.registers.get(second) == Some(v)) {
                // Unsound: check only the first formal that names this generation.
                state.registers.remove(second);
            }
            let mut pending = vec![(BlockId(0), State { object: state.object.clone(), method: None,
                registers: std::mem::take(&mut state.registers), values: BTreeMap::new(), slot: None,
                spill: None, success: state.success })];
            let mut result: Option<MethodEffects> = None;
            let mut visits = 0usize;
            while let Some((at, mut borrowed)) = pending.pop() {
                child.point = At::end(at);
                visits += 1;
                if visits > 1024 { return child.reject(FactoryRejection::VisitLimit, None); }
                let b = &f.blocks[at.0 as usize];
                if !b.params.is_empty() || body.blocks[at.0 as usize].unresolved_tail { return None; }
                child.block(at, &mut borrowed, None).or_else(|| child.reject(FactoryRejection::UnsupportedUse, None))?;
                if body.exits.contains(&at) {
                    if hidden && child.stack.as_ref()?.exit_sp(&child.trace, at)? != i64::from(abi.call_return_stack_adjust) {
                        return None;
                    }
                    if borrowed.spill.is_some() { return child.reject(FactoryRejection::SpillLiveAtExit, None); }
                    if let Some(summary) = &mut result { summary.join(borrowed)?; }
                    else { result = Some(MethodEffects { object: borrowed.object, registers: borrowed.registers }); }
                    continue;
                }
                match &b.term {
                    Term::Call { continuation, .. } => {
                        #[cfg(test)]
                        if oracle::ignoring(oracle::Mutant::Retirement) && body.blocks[at.0 as usize].indirect_call {
                            // Unsound: an indirect helper can retire the object.
                            pending.push((continuation.block, borrowed));
                            continue;
                        }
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

#[cfg(test)]
mod oracle {
    use super::*;
    use ir_core::{ast::{Bits, ContextId}, provenance::SourceInst, text::parse};
    use ir_eval::{Executable, Exit, Step, memory::Ram};

    #[derive(Clone, Copy, Debug, PartialEq)]
    pub(super) enum Mutant { Argument, Retirement }
    thread_local! { static MUTANT: std::cell::Cell<Option<Mutant>> = const { std::cell::Cell::new(None) }; }
    pub(super) fn ignoring(which: Mutant) -> bool { MUTANT.get() == Some(which) }

    fn address(pc: u64) -> Address { Address { context: ContextId(0), pc } }

    // Run the same verified caller and helpers in both machines. Only the
    // abstract call boundary changes, never the IR, catalog or load callback.
    fn check(mutant: Mutant) -> Result<(), String> {
        let abi = &arch_common::abi::WIN64;
        let (a, b, result) = (abi.args[0].0, abi.args[1].0, abi.results[0].0);
        let caller = parse(&format!("fn @caller() -> () {{
          entry:
            write_reg[{a}, bv64] 8:bv64
            call 0:bv32, 1:bv64, born
          born:
            %p: bv64 = read_reg[{result}, bv64]
            write_mem[bv64, le, align=1] %p, 64:bv64
            write_reg[{a}, bv64] %p
            write_reg[{b}, bv64] %p
            call 0:bv32, 2:bv64, observe
          observe:
            %v: bv64 = read_mem[bv64, le, align=1] %p
            write_reg[{result}, bv64] %v
            ret
        }}"))?;
        let replace = |r| parse(&format!("fn @replace() -> () {{ entry:
            %p: bv64 = read_reg[{r}, bv64]
            write_mem[bv64, le, align=1] %p, 96:bv64
            ret }}"));
        let helper = match mutant {
            Mutant::Argument => replace(b)?,
            Mutant::Retirement => parse(&format!("fn @helper() -> () {{ entry:
                %p: bv64 = read_reg[{a}, bv64]
                %v: bv64 = read_mem[bv64, le, align=1] %p
                %retire: bv64 = read_mem[bv64, le, align=1] %v
                call 0:bv32, %retire, done
              done: ret }}"))?,
        };
        let retire = replace(a)?;
        let mut ram = Ram { bytes: vec![0; 128], ..Ram::default() };
        ram.bytes[64..72].copy_from_slice(&3u64.to_le_bytes());
        let mut machines = vec![Executable::new(&caller)?.start(&[])?];
        while let Some(machine) = machines.last_mut() {
            match machine.step(&mut ram)? {
                Step::Advanced(_) => {}
                Step::Exit(Exit::Return(_)) => { machines.pop(); }
                Step::Exit(Exit::Call(pc)) => match pc.pc {
                    1 => { ram.regs.insert(abi.results[0], Bits::from_u64(Width::B64, 32)); }
                    2 => machines.push(Executable::new(&helper)?.start(&[])?),
                    3 => machines.push(Executable::new(&retire)?.start(&[])?),
                    _ => panic!("unexpected call {pc:?}"),
                },
                other => panic!("unexpected step {other:?}"),
            }
        }
        let observed = ram.regs[&abi.results[0]].low_u64();
        assert_eq!(observed, 96);
        let frame = FrameContract::AbiPrivateLocals;
        let source = Provenance::from([(Site::Inst(BlockId(1), 1), [SourceInst {
            address: address(17), bytes: Box::new([]),
        }].into())]);
        let body = collect(&caller, abi, frame, &source, &|_, _| None).map_err(|e| e.to_string())?;
        let helper_body = collect(&helper, abi, frame, &Provenance::new(), &|_, _| None).map_err(|e| e.to_string())?;
        let retire_body = collect(&retire, abi, frame, &Provenance::new(), &|_, _| None).map_err(|e| e.to_string())?;
        let env = Environment { regions: &[], method: &|table, slot| ((table, slot) == (64, 0)).then_some(address(3)),
            buffer: &|_| false, preservation: &|_, _| None };
        let prove = || analyze(address(16), &caller, &body, abi, frame, &env,
            |pc| (pc == address(1)).then_some(Source::Declared(Allocation::Allocate {
                bytes: a, count: None, result, nullable: false, zeroed: false, exclusive: true,
            })), |_, _| false, |pc| match pc.pc {
                2 => Ok((&helper_body, helper.clone())),
                3 => Ok((&retire_body, retire.clone())),
                _ => Err(FactoryRejection::Unmodeled),
            });
        let load = At { block: BlockId(2), index: 0 };
        assert!(!prove().reads.contains_key(&load));
        MUTANT.set(Some(mutant));
        let weak = prove();
        MUTANT.set(None);
        let stale = weak.reads.get(&load).unwrap_or_else(|| panic!("inactive {mutant:?}: {:?}", weak.rejection));
        assert_eq!(stale.stamps[0].0.table, 64);
        assert_ne!(stale.stamps[0].0.table, observed, "surviving {mutant:?}");
        Ok(())
    }

    #[test]
    fn alias_argument_kills_first_formal_only() -> Result<(), String> { check(Mutant::Argument) }

    #[test]
    fn retirement_kills_unchecked_helper_call() -> Result<(), String> { check(Mutant::Retirement) }
}
