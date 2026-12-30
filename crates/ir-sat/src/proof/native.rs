//! The trusted adapter: one real IR block per step. Cut declarations and
//! ghost updates never participate in machine operand or guard resolution.

use super::{
    Annotation, Arm, Boundary, CheckedInvocation, Clauses, Cut, Edge, Error, Execution, Layout,
    Origin, Phase, PhaseGraph, Procedure, Progress, Slice, State, TerminationStatus, Universal,
    logic::{self, Candidate},
    memory::Permission,
    segment::Check,
};
use crate::{
    footprint::{Commit, Footprint, symbolic},
    word,
};
use ir_core::ast::{self, BlockId, Op, Operand, Term as Exit};
use sat_smt::{Term, Terms};

pub(super) struct Native<'p, 'a> {
    pub(super) plan: &'p Procedure<'a>,
    pub(super) replay_returns: Option<std::cell::RefCell<Vec<Term>>>,
    entry_facts: &'p [Universal],
    phases: Vec<usize>,
    exit: usize,
}

fn edge(target: usize) -> Edge<1> {
    Edge { target, steps: [1] }
}

/// Relate a decoded near return to the original little-endian stack slot.
/// This is a formula, not a rewrite or a license to follow a continuation.
pub(super) fn stack_return(
    s: &mut Terms,
    program: &crate::receipt::Program,
    entry: &State,
    exit: &State,
) -> Result<(Term, Term), Error> {
    let abi = program.stack_abi().ok_or(Error::AbiMismatch)?;
    if abi.pointer_width != ast::Width::B64
        || abi.call_return_stack_adjust != 8
        || !matches!(
            abi.return_address,
            arch_common::ReturnAddress::Stack {
                endian: ast::Endian::Little,
                ..
            }
        )
    {
        return Err(Error::AbiMismatch);
    }
    let (context, target) = exit.transfer.ok_or(Error::AbiMismatch)?;
    let sp = entry.reg(abi.stack_pointer)?;
    let mut slot = s.select(entry.ram, sp);
    let after = s.select(exit.ram, sp);
    let mut intact = s.eq(slot, after);
    for offset in 1..8 {
        let n = s.bv_u64(offset, 64);
        let at = s.bvadd(sp, n);
        let byte = s.select(entry.ram, at);
        slot = s.concat(byte, slot);
        let after = s.select(exit.ram, at);
        let equal = s.eq(byte, after);
        intact = s.and2(intact, equal);
    }
    let adjust = s.bv_u64(u64::from(abi.call_return_stack_adjust), 64);
    let next = s.bvadd(sp, adjust);
    let mode = s.bv_u64(u64::from(program.entry().context.0), 32);
    let context = s.eq(context, mode);
    let token = s.eq(target, slot);
    let popped = s.eq(exit.reg(abi.stack_pointer)?, next);
    let valid = crate::receipt::stack_range_valid(s, sp, u32::from(abi.call_stack_home));
    Ok((s.and(&[valid, intact, context, token, popped]), slot))
}

#[derive(Clone)]
pub(super) struct Live {
    state: State,
    trapped: bool,
}

fn operand(s: &mut Terms, state: &State, arg: &Operand) -> Result<Term, Error> {
    match arg {
        Operand::Imm(bits) => Ok(word::constant(s, bits)),
        Operand::Value(id) => state.value(*id),
    }
}

fn enter(
    s: &mut Terms,
    f: &ast::Function,
    state: &mut State,
    next: &ast::Edge,
) -> Result<(), Error> {
    let args = next
        .args
        .iter()
        .map(|arg| operand(s, state, arg))
        .collect::<Result<Vec<_>, _>>()?;
    for (param, term) in f.blocks[next.block.0 as usize].params.iter().zip(args) {
        state.values.insert(param.id, term);
    }
    Ok(())
}

#[derive(Default)]
struct Step {
    checks: Vec<(Check, Term)>,
    reads: Vec<Term>,
}

impl<'p, 'a> Native<'p, 'a> {
    pub(super) fn correspondence(
        plan: &Procedure<'_>,
        source: super::SourceId,
        proposal: &super::TransitionDescription<'_>,
    ) -> Result<(), Error> {
        if source != super::SourceId::new(plan.program, source.image_namespace) {
            return Err(Error::InvalidTransition);
        }
        let original = super::TransitionDescription::original(plan.program);
        if proposal.subject != original.subject || proposal.edges != original.edges {
            return Err(Error::InvalidTransition);
        }
        Ok(())
    }

    /// Frame-lemma integration point. Prerequisites and ordered read origins
    /// precede any derived consequence; they remain goals of this arm.
    fn record_effects(s: &mut Terms, arm: &mut Arm<Live, 1>, step: &Step) -> Result<(), Error> {
        for (check, term) in &step.checks {
            arm.require_check(s, check.clone(), *term)?;
        }
        for &address in &step.reads {
            arm.read_mem(address);
        }
        Ok(())
    }

    pub fn new(
        plan: &'p Procedure<'a>,
        entry_facts: &'p [Universal],
    ) -> Result<(Self, PhaseGraph<1>), Error> {
        let original = plan.program.original();
        let f = original.function();
        let mut blocks = original.reverse_postorder().to_vec();
        blocks.sort_unstable();
        // Open the checked input contract once, before the first block (even
        // if it is itself a cut). No machine instruction can target this phase.
        let prefix = usize::from(!entry_facts.is_empty());
        let mut phases = vec![usize::MAX; f.blocks.len()];
        for (i, b) in blocks.iter().enumerate() {
            phases[b.0 as usize] = i + prefix;
        }
        if plan
            .points
            .keys()
            .chain(plan.calls.keys())
            .any(|b| phases[b.0 as usize] == usize::MAX)
        {
            return Err(Error::Unsupported(
                "proof annotation outside reachable CFG".into(),
            ));
        }
        let exit = blocks.len() + prefix;
        let mut nodes = Vec::new();
        if prefix != 0 {
            nodes.push(Phase {
                locations: [f.blocks.len()],
                boundary: Boundary::Flow,
                edges: vec![edge(prefix)],
            });
        }
        let mut has_exit = false;
        for id in blocks {
            let index = id.0 as usize;
            let term = &f.blocks[index].term;
            let mut edges = term
                .edges()
                .map(|e| edge(phases[e.block.0 as usize]))
                .collect::<Vec<_>>();
            if edges.is_empty() {
                edges.push(edge(exit));
                has_exit = true;
            }
            let cut = plan.points.get(&id).is_some_and(|p| p.cut);
            let boundary = if cut { Boundary::Cut } else { Boundary::Flow };
            nodes.push(Phase {
                locations: [index],
                boundary,
                edges,
            });
        }
        if has_exit {
            nodes.push(Phase {
                locations: [f.blocks.len()],
                boundary: Boundary::Exit,
                edges: Vec::new(),
            });
        }
        let progress = match plan.termination {
            TerminationStatus::Total => Progress::Ranked,
            TerminationStatus::Partial => Progress::Matched,
        };
        Ok((
            Self {
                plan,
                replay_returns: None,
                entry_facts,
                phases,
                exit,
            },
            PhaseGraph::new(nodes, progress)?,
        ))
    }

    fn transfer(
        &self,
        s: &mut Terms,
        state: &mut State,
        step: &mut Step,
        access: ast::Access,
        address: Term,
        store: Option<Term>,
    ) -> Result<Option<Term>, Error> {
        let permission = Permission {
            address,
            bytes: access.width.bits() / 8,
            write: store.is_some(),
        };
        // Prove validity at the target width before any bv64 permission test.
        let span = s.bv_u64(u64::from(permission.bytes), s.width(address));
        let bytes = Slice::new(s, self.plan.target(), state.ram, address, span)?;
        let aligned = s.aligned(address, u64::from(access.align));
        step.checks.push((
            Check::Named("canonical, aligned, non-wrapping transfer".into()),
            s.and2(bytes.valid(), aligned),
        ));
        let footprint =
            Footprint::new(access, Commit::Uniform(s.tt())).map_err(Error::Footprint)?;
        step.checks.push((
            Check::Permission(permission),
            permission.allowed(s, &self.plan.layout)?,
        ));
        let mut loaded = None;
        for lane in footprint.lanes() {
            let offset = s.bv_u64(lane.offset, s.width(address));
            let at = s.bvadd(address, offset);
            let physical = s.zext(at, 64 - s.width(at));
            if let Some(value) = store {
                let byte = s.extract(value, lane.shift + 7, lane.shift);
                state.ram = s.store(state.ram, physical, byte);
            } else {
                step.reads.push(at);
                if at != physical {
                    step.reads.push(physical);
                }
                let byte = s.select(state.ram, physical);
                loaded = Some(match loaded {
                    None => byte,
                    Some(prior) => match access.endian {
                        ast::Endian::Little => s.concat(byte, prior),
                        ast::Endian::Big => s.concat(prior, byte),
                    },
                });
            }
        }
        Ok(loaded)
    }

    fn instructions(
        &self,
        s: &mut Terms,
        state: &mut State,
        block: &ast::Block,
    ) -> Result<Step, Error> {
        let mut step = Step::default();
        for i in &block.insts {
            let args = i
                .args
                .iter()
                .map(|a| operand(s, state, a))
                .collect::<Result<Vec<_>, _>>()?;
            let results = match &i.op {
                Op::ReadReg(id, _) => vec![state.reg(*id)?],
                Op::WriteReg(id, _) => {
                    state.registers.insert(*id, args[0]);
                    Vec::new()
                }
                Op::ReadMem(access) | Op::WriteMem(access) => self
                    .transfer(s, state, &mut step, *access, args[0], args.get(1).copied())?
                    .into_iter()
                    .collect(),
                Op::Trap(_) => {
                    step.checks
                        .push((Check::Named("trap unreachable".into()), s.ff()));
                    Vec::new()
                }
                Op::Fp(_)
                | Op::Havoc(_)
                | Op::Observe(_)
                | Op::Barrier(_)
                | Op::ReadInput(..)
                | Op::DeviceRead(..)
                | Op::DeviceWrite(..) => {
                    return Err(Error::Unsupported(format!(
                        "unsupported original operation: {:?}",
                        i.op
                    )));
                }
                op @ (Op::Const(_)
                | Op::Unary(_)
                | Op::Binary(_)
                | Op::Adc
                | Op::Sbb
                | Op::Select
                | Op::Extract { .. }
                | Op::Concat
                | Op::ZExt(_)
                | Op::SExt(_)
                | Op::Trunc(_)
                | Op::LaneMap { .. }
                | Op::ByteSelect) => word::lower(s, op, &args).map_err(Error::Unsupported)?,
            };
            state
                .values
                .extend(i.results.iter().map(|p| p.id).zip(results));
        }
        Ok(step)
    }

    fn call(
        &self,
        s: &mut Terms,
        arm: &mut Arm<Live, 1>,
        id: BlockId,
        call: &CheckedInvocation,
        (context, target): (Term, Term),
    ) -> Result<(), Error> {
        let callee = call.callee();
        let c = &callee.0;
        let address = callee.address();
        let ctx = s.bv_u64(u64::from(address.context.0), 32);
        let pc = s.bv_u64(address.pc, 64);
        let ctx_ok = s.eq(context, ctx);
        let target = s.zext(target, 64 - s.width(target));
        let pc_ok = s.eq(target, pc);
        let bound = s.and2(ctx_ok, pc_ok);
        arm.require_named(s, "call target and context", bound)?;
        let input = &arm.live.state;
        let mut pairs = vec![(c.entry.ram, input.ram)];
        for (&reg, &term) in &c.entry.registers {
            pairs.push((term, input.reg(reg)?));
        }
        call.inputs(s, self.plan.points.get(&id), input, &mut pairs)?;
        let ram = input.ram;
        let requires = s.substitute_pairs(&[c.requested.scalar], &pairs)[0];
        arm.require_named(s, "callee requires", requires)?;
        logic::selected_indices(s, &[requires], &mut arm.candidates);
        for fact in c.requested.universals() {
            arm.universals.push(fact.bind(s, &pairs)?);
        }
        for (label, ranges, permitted) in [
            ("callee reads", &c.layout.reads, &self.plan.layout.reads),
            (
                "callee modifies",
                &c.layout.modifies,
                &self.plan.layout.modifies,
            ),
        ] {
            let spans = ranges
                .iter()
                .map(|span| span.bind(s, self.plan.target(), ram, &pairs))
                .collect::<Result<Vec<_>, _>>()?;
            if !spans.is_empty() {
                arm.universals
                    .push(Universal::physical(s, label, |s, byte| {
                        let hit = Layout::covers(s, &spans, byte)?;
                        let allowed = Layout::covers(s, permitted, byte)?;
                        Ok(s.implies(hit, allowed))
                    })?);
            }
        }
        // Inputs are frozen above. Only now allocate the output declarations.
        // Never substitute a local initializer (it can alias a machine input).
        let input = &arm.live.state;
        let mut output = input.fresh(s, "call", &c.written, c.memory);
        if c.exit.transfer.is_some() {
            output.transfer = Some((
                s.declare_bv("call.context", 32),
                s.declare_bv("call.target", 64),
            ));
        }
        let inputs = c.entry.variables(s);
        for (from, to) in c.exit.machine_pairs(&output)? {
            if !inputs.contains(&from) {
                pairs.push((from, to));
            }
        }
        let mut hidden = std::collections::BTreeSet::new();
        for (name, &term) in c.exit.ghosts.slots() {
            if c.witnesses.exports().values().any(|e| e.source == *name) {
                let fresh = s.declare(&format!("call.{}.witness.{name}", id.0), s.sort(term));
                output.ghosts.insert(name.clone(), fresh)?;
                pairs.push((term, fresh));
            } else if !c.witnesses.imports().contains_key(name) {
                hidden.insert(term);
            }
        }
        let mut consequences = c.ensures.bind_visible(s, &pairs, &hidden)?;
        if let Some(machine) = self.plan.program.machine_body() {
            let linked = machine
                .calls
                .get(&id)
                .ok_or(Error::AbiMismatch)?
                .bind(
                    self.plan.program.entry(),
                    self.plan.program.original().function(),
                    id,
                    address,
                )
                .map_err(|_| Error::AbiMismatch)?;
            let resume = linked.continuation.resume;
            if linked.machine_target != address || resume.context != address.context {
                return Err(Error::AbiMismatch);
            }
            let input = &arm.live.state;
            let sp = input.reg(machine.sp)?;
            let modulus = s.bv_u64(u64::from(machine.stack.modulus), 64);
            let residue = s.bv_u64(u64::from(machine.stack.residue), 64);
            let rem = s.bvurem(sp, modulus);
            let aligned = s.eq(rem, residue);
            let valid = crate::receipt::stack_range_valid(s, sp, u32::from(machine.home));
            let (relation, slot) = stack_return(s, &c.program, input, &output)?;
            let pc = s.bv_u64(resume.pc, 64);
            let token = s.eq(slot, pc);
            let stack = s.and(&[valid, aligned, token]);
            arm.require_named(s, "ABI stack and linked continuation token", stack)?;
            // No guessed return. Even a checked callee with `ensures true`
            // is insufficient to justify resuming this caller.
            let mut established = s.tt();
            for (_, fact) in &consequences.facts {
                established = s.and2(established, *fact);
            }
            let returned = s.implies(established, relation);
            arm.require_named(s, "callee proves stack return", returned)?;
        }
        if c.memory {
            let spans = c
                .layout
                .modifies
                .iter()
                .map(|span| span.bind(s, self.plan.target(), ram, &pairs))
                .collect::<Result<Vec<_>, _>>()?;
            consequences.for_all(frame(s, ram, output.ram, &spans)?);
        }
        for fact in &mut consequences.universals {
            fact.qualify_call(id);
        }
        arm.consequences = Some(consequences);
        call.open(&output, &mut arm.live.state)?;
        arm.live.state.registers = output.registers;
        arm.live.state.ram = output.ram;
        Ok(())
    }
}

fn frame(s: &mut Terms, entry: Term, exit: Term, modifies: &[Slice]) -> Result<Universal, Error> {
    Universal::physical(s, Universal::FRAME_LABEL, |s, byte| {
        let allowed = Layout::covers(s, modifies, byte)?;
        Ok(symbolic::frame_at(s, entry, exit, byte, allowed))
    })
}

impl Execution<1> for Native<'_, '_> {
    type Live = Live;

    fn partitioner(&self) -> Option<super::Partitioner> {
        self.plan.partitioner
    }

    fn start(&self, _: &mut Terms, from: Origin, [block]: [usize; 1]) -> Result<Live, Error> {
        let state = match from {
            Origin::Entry => &self.plan.entry,
            Origin::Cut(_) => &self.plan.points[&BlockId(block as u32)].state,
        };
        Ok(Live {
            state: state.clone(),
            trapped: false,
        })
    }

    fn ir_steps(&self, [block]: [usize; 1]) -> u64 {
        self.plan
            .program
            .original()
            .function()
            .blocks
            .get(block)
            .map_or(0, |b| b.insts.len() as u64)
    }

    fn execute(
        &self,
        s: &mut Terms,
        at: Cut<&Live, 1>,
        _: Term,
    ) -> Result<Vec<Arm<Live, 1>>, Error> {
        if at.phase == 0 && !self.entry_facts.is_empty() {
            let mut arm = Arm::new(0, edge(1), s.tt(), at.live.clone());
            arm.consequences = Some(Clauses {
                facts: Vec::new(),
                universals: self.entry_facts.to_vec(),
            });
            return Ok(vec![arm]);
        }
        let f = self.plan.program.original().function();
        let id = BlockId(at.locations[0] as u32);
        let block = &f.blocks[at.locations[0]];
        let before = &at.live.state;
        let mut live = at.live.clone();
        let step = self.instructions(s, &mut live.state, block)?;
        let mut arms = match &block.term {
            Exit::Jump(next) => {
                enter(s, f, &mut live.state, next)?;
                vec![Arm::new(
                    0,
                    edge(self.phases[next.block.0 as usize]),
                    s.tt(),
                    live,
                )]
            }
            Exit::BranchIf { cond, yes, no } => {
                let cond = operand(s, &live.state, cond)?;
                let guard = word::is_set(s, cond);
                let mut other = live.clone();
                enter(s, f, &mut live.state, yes)?;
                enter(s, f, &mut other.state, no)?;
                vec![
                    Arm::new(0, edge(self.phases[yes.block.0 as usize]), guard, live),
                    Arm::new(
                        1,
                        edge(self.phases[no.block.0 as usize]),
                        s.not(guard),
                        other,
                    ),
                ]
            }
            Exit::Call {
                context,
                target,
                continuation,
            } => {
                let callee = self
                    .plan
                    .calls
                    .get(&id)
                    .ok_or_else(|| Error::MissingDependency(format!("call in bb{}", id.0)))?;
                let ctx = operand(s, &live.state, context)?;
                let pc = operand(s, &live.state, target)?;
                let mut arm = Arm::new(
                    0,
                    edge(self.phases[continuation.block.0 as usize]),
                    s.tt(),
                    live,
                );
                self.call(s, &mut arm, id, callee, (ctx, pc))?;
                enter(s, f, &mut arm.live.state, continuation)?;
                vec![arm]
            }
            Exit::Return(values) => {
                live.state.returns = values
                    .iter()
                    .map(|v| operand(s, &live.state, v))
                    .collect::<Result<_, _>>()?;
                // The interner has no read-only lookup. Save literal reuse
                // candidates, never predictions of the interpreter's result.
                if let Some(returns) = &self.replay_returns {
                    returns.borrow_mut().clone_from(&live.state.returns);
                }
                vec![Arm::new(0, edge(self.exit), s.tt(), live)]
            }
            Exit::IndirectJump { context, target } => {
                let target = operand(s, &live.state, target)?;
                let target = s.zext(target, 64 - s.width(target));
                live.state.transfer = Some((operand(s, &live.state, context)?, target));
                vec![Arm::new(0, edge(self.exit), s.tt(), live)]
            }
            Exit::TrapExit(_) => {
                live.trapped = true;
                let mut arm = Arm::new(0, edge(self.exit), s.tt(), live);
                let no = s.ff();
                arm.require_named(s, "trap exit unreachable", no)?;
                vec![arm]
            }
        };
        for arm in &mut arms {
            Self::record_effects(s, arm, &step)?;
            for param in &block.params {
                arm.cursor(before.value(param.id)?);
            }
            if let Some(p) = self.plan.points.get(&id) {
                let pairs = p.state.pairs(before)?;
                for hint in &p.candidates {
                    let term = s.substitute_pairs(&[hint.term()], &pairs)[0];
                    match hint {
                        Candidate::Cursor(_) => arm.cursor(term),
                        Candidate::Explicit(name, _) => arm.instantiate(name, term),
                        Candidate::ReadMem(_) => arm.read_mem(term),
                        Candidate::ReadMap(_) => arm.candidates.push(Candidate::ReadMap(term)),
                    }
                }
                if !p.cut {
                    let obligations = p.clauses.bind(s, &pairs)?;
                    for (name, term) in obligations.facts {
                        arm.require_named(s, name, term)?;
                    }
                    arm.universals.extend(obligations.universals);
                }
                p.apply(s, before, arm.ordinal, &mut arm.live.state)?;
                if !p.equalities.is_empty() {
                    let facts = &mut arm.consequences.get_or_insert_with(Clauses::default).facts;
                    for eq in &p.equalities {
                        let (site, owner) = eq.site();
                        let ram = owner.term(s)?;
                        if site != id || ram != self.plan.entry.ram {
                            return Err(Error::InvalidCut(id.0 as usize));
                        }
                        p.check_owner(s.arena_id(), self.plan.entry.ram, id)?;
                        let term = eq.consequence().term(s)?;
                        let bound = s.substitute_pairs(&[term], &pairs)[0];
                        facts.push(("guarded equality".into(), bound));
                    }
                }
            }
            if !self.entry_facts.is_empty() {
                let mut roots = Vec::with_capacity(arm.violations.len());
                for (_, bad, check) in &arm.violations {
                    roots.push(*bad);
                    if let Check::Permission(permission) = check {
                        permission.trigger_roots(&self.plan.layout, &mut roots);
                    }
                }
                if arm.edge.target == self.exit && !arm.live.trapped {
                    let pairs = self.plan.exit.pairs(&arm.live.state)?;
                    for (_, term) in self.plan.ensures.assertions() {
                        roots.extend(s.substitute_pairs(&[*term], &pairs));
                    }
                }
                // Visit shared selects once, before reach is frozen for all
                // arm goals (including universals and exact permission retries).
                if !roots.is_empty() {
                    logic::selected_indices(s, &roots, &mut arm.candidates);
                }
            }
        }
        Ok(arms)
    }

    fn annotation(&self, s: &mut Terms, at: Cut<&Live, 1>) -> Result<Annotation, Error> {
        let mut annotation = Annotation::assertion(s.tt());
        if at.phase != self.exit {
            let p = &self.plan.points[&BlockId(at.locations[0] as u32)];
            let pairs = p.state.pairs(&at.live.state)?;
            for &r in &p.rank {
                annotation.rank.push(r.bind(s, &pairs)?);
            }
        }
        Ok(annotation)
    }

    fn clauses(&self, s: &mut Terms, at: Cut<&Live, 1>) -> Result<Clauses, Error> {
        if at.live.trapped {
            return Ok(Clauses::default());
        }
        let (template, clauses) = if at.phase == self.exit {
            (&self.plan.exit, &self.plan.ensures)
        } else {
            let point = &self.plan.points[&BlockId(at.locations[0] as u32)];
            (&point.state, &point.clauses)
        };
        let mut out = clauses.bind(s, &template.pairs(&at.live.state)?)?;
        if at.phase != self.exit {
            // Frozen entry inputs remain available at arbitrary cuts. Check
            // the same clauses on incoming edges; call facts are not carried.
            out.universals.extend_from_slice(self.entry_facts);
        }
        let ram = at.live.state.ram;
        if self.plan.entry.ram != ram {
            out.for_all(frame(
                s,
                self.plan.entry.ram,
                ram,
                &self.plan.layout.modifies,
            )?);
        }
        Ok(out)
    }

    fn observe(&self, live: &Live) -> Vec<(String, Term)> {
        let mut terms = Vec::new();
        for (&id, &t) in &live.state.values {
            terms.push((format!("%{}", id.0), t));
        }
        for (name, &t) in live.state.ghosts.slots() {
            terms.push((format!("ghost.{name}"), t));
        }
        terms
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::proof::{
        Direction, LemmaStatement, MachineBindings, MachineSlot, RawExprArena, RawOp, RawSort,
        Solver,
    };
    use arch_common::MachineTarget;
    use ir_core::provenance::Address;

    #[test]
    fn native_execute_appends_guarded_equality_on_cut_and_call_blocks() -> Result<(), Error> {
        let mut raw = RawExprArena::new();
        let mut s = Solver::new();
        let sort = RawSort::bv(64)?;
        let x = crate::proof::TypedParameter {
            declaration: raw.declare("x", sort),
            sort,
        };
        let five = raw.bv(sat_smt::BvVal::from_u64(5, 64));
        let two = raw.bv(sat_smt::BvVal::from_u64(2, 64));
        let guard = raw.apply(RawOp::Eq, &[x.declaration.expr(), five])?;
        let div = raw.apply(RawOp::UDiv, &[x.declaration.expr(), x.declaration.expr()])?;
        let sum = raw.apply(RawOp::Add, &[div, div])?;
        let lemma = LemmaStatement {
            parameters: Box::new([x]),
            premises: Box::new([guard]),
            lhs: sum,
            rhs: two,
        }
        .prove(&raw, &mut s, &[])?;
        let local = crate::proof::TypedParameter {
            declaration: raw.declare("y", sort),
            sort,
        };
        let local_guard = raw.apply(RawOp::Eq, &[local.declaration.expr(), five])?;
        let app = lemma.use_lemma(
            &mut raw,
            &mut s,
            &[(x.declaration, local.declaration.expr())],
            &[local_guard],
            Direction::Forward,
        )?;
        let callee_prog = crate::receipt::Program::supplied(
            Address {
                context: ir_core::ast::ContextId(0),
                pc: 32,
            },
            crate::receipt::MachineKind::X86SysVElf64,
            MachineTarget::X86_SYSV.abi(),
            ir_core::text::parse("fn @noop() -> () { entry: write_reg[0, bv64] 42:bv64\n ret }")
                .map_err(Error::Unsupported)?,
        )
        .map_err(Error::Unsupported)?;
        let mut callee_plan = Procedure::new(&mut s, &callee_prog)?;
        let r0 = callee_plan.exit().reg(ir_core::ast::RegId(0))?;
        let c42 = s.bv_u64(42, 64);
        callee_plan.ensures.assert("callee post", s.eq(r0, c42));
        let callee = callee_plan.check(&mut s, 2)?;
        let caller_prog = crate::receipt::Program::supplied(
            Address {
                context: ir_core::ast::ContextId(0),
                pc: 64,
            },
            crate::receipt::MachineKind::X86SysVElf64,
            MachineTarget::X86_SYSV.abi(),
            ir_core::text::parse(
                "fn @caller() -> () {
                    entry:
                        call 0:bv32, 32:bv64, done
                    done:
                        ret
                }",
            )
            .map_err(Error::Unsupported)?,
        )
        .map_err(Error::Unsupported)?;
        let mut caller = Procedure::new(&mut s, &caller_prog)?;
        caller.call(BlockId(0), &callee)?;
        caller.cut(&mut s, BlockId(0))?;
        let bindings = MachineBindings::from([(
            MachineSlot::Register(ir_core::ast::RegId(1)),
            local.declaration,
        )]);
        let eq = caller.use_lemma(&mut s, &raw, BlockId(0), "five", &app, &bindings)?;
        let _ = eq;
        let (native, graph) = Native::new(&caller, &[])?;
        let phase = native.phases[0];
        let live = native.start(&mut s, Origin::Cut(phase), graph.phases[phase].locations)?;
        let at = Cut {
            phase,
            locations: graph.phases[phase].locations,
            live: &live,
        };
        let path = s.tt();
        let arms = native.execute(&mut s, at, path)?;
        let facts = &arms[0]
            .consequences
            .as_ref()
            .expect("call + guarded equality")
            .facts;
        assert!(facts.iter().any(|(name, _)| name == "callee post"));
        assert!(facts.iter().any(|(name, _)| name == "guarded equality"));
        Ok(())
    }
}
