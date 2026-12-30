//! Templates are constructed once and substituted by the checker. A script
//! cannot supply an executor, invent guards, or change its invariant between
//! initiation and preservation.

use super::{
    AttemptBudget, CheckedInvocation, CheckedSummary, Clauses, ContractPlan, DeclId, Dependencies,
    EntryContract, Error, ExprId, GhostRole, Layout, LiveExpr, Lowering, RawExprArena, RawKind,
    RawSort, Scope, State, TerminationStatus, Unsigned, WitnessEnvironment, Work,
    check::{Accounting, Options, Replay},
    logic::{self, Candidate},
    native::Native,
    replay,
    segment::boolean,
    summary::Summary,
};
use crate::receipt::{Program, abi_key};
use arch_common::MachineTarget;
use ir_core::ast::{self, BlockId, Op, RegId};
use sat_smt::{Solver, Term, Terms};
use std::{
    collections::{BTreeMap, BTreeSet},
    sync::Arc,
};

#[derive(Clone, Debug)]
pub struct Point {
    arena: u64,
    owner: Term,
    block: BlockId,
    pub(super) cut: bool,
    pub(super) state: State,
    pub clauses: Clauses,
    pub rank: Vec<Unsigned>,
    pub(super) candidates: Vec<Candidate>,
    pub(super) updates: BTreeMap<usize, BTreeMap<String, Term>>,
    pub(super) equalities: Vec<super::GuardedEquality>,
}

impl Point {
    // Every entry RAM is a fresh declaration, including for two procedures
    // over the same program in the same solver.
    pub(super) fn check_owner(
        &self,
        arena: u64,
        entry_ram: Term,
        block: BlockId,
    ) -> Result<(), Error> {
        if self.arena != arena || self.owner != entry_ram || self.block != block {
            return Err(Error::InvalidCut(block.0 as usize));
        }
        Ok(())
    }

    pub fn state(&self) -> &State {
        &self.state
    }
    pub fn cursor(&mut self, term: Term) {
        self.candidates.push(Candidate::Cursor(term));
    }
    pub fn instantiate(&mut self, label: impl Into<String>, term: Term) {
        self.candidates
            .push(Candidate::Explicit(label.into(), term));
    }

    /// Parallel assignment on one outgoing ordinal. Omitted slots stutter.
    /// Values refer to block entry, before any instructions on that edge.
    pub fn update(
        &mut self,
        ordinal: usize,
        slot: impl Into<String>,
        expression: Term,
    ) -> Result<(), Error> {
        let name = slot.into();
        self.state.ghosts.require_local(&name)?;
        let updates = self.updates.entry(ordinal).or_default();
        if updates.contains_key(&name) {
            return Err(Error::InvalidGhost(name));
        }
        updates.insert(name, expression);
        Ok(())
    }

    pub(super) fn apply(
        &self,
        s: &mut Terms,
        before: &State,
        ordinal: usize,
        after: &mut State,
    ) -> Result<(), Error> {
        if let Some(updates) = self.updates.get(&ordinal) {
            for name in updates.keys() {
                before.ghosts.require_local(name)?;
            }
            after
                .ghosts
                .update(s, updates, &self.state.pairs(before)?)?;
        }
        Ok(())
    }
}

/// Proof plan over the original verified CFG. `requested` is the caller's
/// domain; `requires` and all layout conditions must follow from it.
pub struct Procedure<'a> {
    arena: u64,
    pub(super) program: &'a Program,
    pub(super) entry: State,
    pub(super) exit: State,
    written: BTreeSet<RegId>,
    memory: bool,
    pub requested: Term,
    pub requires: Term,
    pub layout: Layout,
    pub ensures: Clauses,
    pub termination: TerminationStatus,
    /// Optional scheduling policy. It never participates in VC construction.
    pub partitioner: Option<super::Partitioner>,
    pub(super) points: Arc<BTreeMap<BlockId, Point>>,
    pub(super) calls: BTreeMap<BlockId, CheckedInvocation>,
    pub(super) witnesses: WitnessEnvironment,
    assumptions: BTreeSet<String>,
}

enum Requested<'a> {
    Scalar(Term),
    Structured(&'a ContractPlan),
}

impl<'a> Procedure<'a> {
    pub fn new(s: &mut Terms, program: &'a Program) -> Result<Self, Error> {
        let target = program.machine().target();
        let address = program.entry();
        target
            .pc(address.context, address.pc)
            .map_err(|_| Error::AbiMismatch)?;
        let bank = program
            .machine_body()
            .map(|b| {
                b.registers
                    .iter()
                    .map(|(&id, &w)| (id, w))
                    .collect::<Vec<_>>()
            })
            .unwrap_or_default();
        if program.abi() != abi_key(target.abi(), &bank) {
            return Err(Error::AbiMismatch);
        }
        let entry = State::entry(s, program);
        let mut written = BTreeSet::new();
        let mut memory = false;
        let mut indirect = false;
        let mut returns = false;
        let f = program.original().function();
        for block in &f.blocks {
            for inst in &block.insts {
                if let Op::ReadReg(id, width) | Op::WriteReg(id, width) = inst.op {
                    if target.bank().width(id) != Some(width) || !entry.registers.contains_key(&id)
                    {
                        return Err(Error::AbiMismatch);
                    }
                    if matches!(inst.op, Op::WriteReg(..)) {
                        written.insert(id);
                    }
                }
                memory |= matches!(inst.op, Op::WriteMem(_));
            }
            if matches!(block.term, ast::Term::Call { .. }) {
                written.extend(entry.registers.keys().copied());
                memory = true;
            }
            indirect |= matches!(block.term, ast::Term::IndirectJump { .. });
            returns |= matches!(block.term, ast::Term::Return(_));
        }
        if returns && indirect {
            return Err(Error::Unsupported(
                "mixed return and indirect exit conventions".into(),
            ));
        }
        let mut exit = entry.fresh(s, "exit", &written, memory);
        if indirect {
            exit.transfer = Some((
                s.declare_bv("exit.context", 32),
                s.declare_bv("exit.target", 64),
            ));
        } else {
            exit.returns = f
                .returns
                .iter()
                .enumerate()
                .map(|(i, w)| s.declare_bv(&format!("exit.return{i}"), u32::from(w.bits())))
                .collect();
        }
        let mut assumptions = BTreeSet::from([
            "ordinary flat data RAM (unaliased canonical addresses; no bus mirror folding)".into(),
        ]);
        if program.machine_body().is_some() {
            assumptions.insert("fixed decoded instruction fetch".into());
            if program.specialized() {
                assumptions.insert(format!("specialized lift: {:?}", program.lift_policy()));
            }
        }
        Ok(Self {
            arena: s.arena_id(),
            program,
            entry,
            exit,
            written,
            memory,
            requested: s.tt(),
            requires: s.tt(),
            layout: Layout::default(),
            ensures: Clauses::default(),
            termination: TerminationStatus::Total,
            partitioner: None,
            points: Arc::default(),
            calls: BTreeMap::new(),
            witnesses: WitnessEnvironment::default(),
            assumptions,
        })
    }

    pub fn entry(&self) -> &State {
        &self.entry
    }
    pub fn exit(&self) -> &State {
        &self.exit
    }
    pub fn target(&self) -> MachineTarget {
        self.program.machine().target()
    }
    pub fn program(&self) -> &Program {
        self.program
    }
    pub fn assume_environment(&mut self, description: impl Into<String>) {
        self.assumptions.insert(description.into());
    }

    pub(super) fn arena(&self, s: &Terms) -> Result<(), Error> {
        if self.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        Ok(())
    }

    /// Point is movable through the script API. Check every template before
    /// declaring anything, even when only some continuations see a new slot.
    pub(super) fn preflight_ghost(&self, name: &str) -> Result<(), Error> {
        self.witnesses.unused(self.entry.ghosts(), name)?;
        self.exit.ghosts.vacant(name)?;
        for (&block, point) in self.points.iter() {
            point.check_owner(self.arena, self.entry.ram, block)?;
            point.state.ghosts.vacant(name)?;
        }
        Ok(())
    }

    /// The initializer must be a deterministic expression of entry inputs.
    /// There is no operation to read a ghost as a machine operand.
    pub fn ghost(
        &mut self,
        s: &mut Terms,
        name: impl Into<String>,
        initial: Term,
    ) -> Result<(), Error> {
        self.arena(s)?;
        let name = name.into();
        self.preflight_ghost(&name)?;
        self.entry.initial_ghost(s, name.clone(), initial)?;
        let sort = s.sort(initial);
        self.exit.ghosts.insert_vacant(
            name.clone(),
            s.declare(&format!("exit.ghost.{name}"), sort),
            GhostRole::Local,
        );
        for (block, point) in Arc::make_mut(&mut self.points) {
            point.state.ghosts.insert_vacant(
                name.clone(),
                s.declare(&format!("bb{}.ghost.{name}", block.0), sort),
                GhostRole::Local,
            );
        }
        Ok(())
    }

    /// A flow point can assert facts, instantiate a source universal, or
    /// update ghosts without cutting the induction segment.
    pub fn point(&mut self, s: &mut Terms, block: BlockId) -> Result<&mut Point, Error> {
        self.arena(s)?;
        use std::collections::btree_map::Entry;
        Ok(match Arc::make_mut(&mut self.points).entry(block) {
            Entry::Occupied(p) => {
                p.get().check_owner(self.arena, self.entry.ram, block)?;
                p.into_mut()
            }
            Entry::Vacant(slot) => {
                let mut state =
                    self.entry
                        .fresh(s, &format!("bb{}", block.0), &self.written, self.memory);
                state.ghosts = self.entry.ghosts.fresh(s, &format!("bb{}", block.0));
                self.witnesses
                    .at_point(s, self.program, block, &mut state.ghosts)?;
                state.locals(s, self.program, block, &self.entry)?;
                slot.insert(Point {
                    arena: self.arena,
                    owner: self.entry.ram,
                    block,
                    cut: false,
                    state,
                    clauses: Clauses::default(),
                    rank: Vec::new(),
                    candidates: Vec::new(),
                    updates: BTreeMap::new(),
                    equalities: Vec::new(),
                })
            }
        })
    }

    pub fn cut(&mut self, s: &mut Terms, block: BlockId) -> Result<&mut Point, Error> {
        let point = self.point(s, block)?;
        point.cut = true;
        Ok(point)
    }

    /// Attach a previously issued guarded equality to its originating point.
    /// Rejects foreign arenas, displaced points, and mismatched procedures or blocks.
    pub fn apply_guarded_equality(
        &mut self,
        s: &Terms,
        block: BlockId,
        equality: super::GuardedEquality,
    ) -> Result<(), Error> {
        let (site, owner) = equality.site();
        let owner = owner.term(s)?;
        if site != block || owner != self.entry.ram {
            return Err(Error::InvalidCut(block.0 as usize));
        }
        let point = self.point_existing_checked(s, block)?;
        point.equalities.push(equality);
        Ok(())
    }

    fn point_existing_checked(&mut self, s: &Terms, block: BlockId) -> Result<&mut Point, Error> {
        self.arena(s)?;
        let point = Arc::make_mut(&mut self.points)
            .get_mut(&block)
            .ok_or(Error::InvalidCut(block.0 as usize))?;
        point.check_owner(self.arena, self.entry.ram, block)?;
        Ok(point)
    }

    /// Add (do not assume) the relation for a near return to the entry
    /// stack token, including a nonwrapping slot, post-RET SP and home space.
    /// The caller must still prove that the token denotes its own continuation.
    pub fn ensure_stack_return(&mut self, s: &mut Terms) -> Result<(), Error> {
        self.arena(s)?;
        let (relation, _) = super::native::stack_return(s, self.program, &self.entry, &self.exit)?;
        self.ensures.assert("stack return", relation);
        Ok(())
    }

    /// Bind one real call terminator. The target, context, precondition and
    /// containment of both access sets are proved at the actual call site.
    pub fn call(&mut self, block: BlockId, callee: &CheckedSummary) -> Result<(), Error> {
        self.validate_call(block, callee)?;
        self.calls.insert(block, CheckedInvocation::plain(callee)?);
        Ok(())
    }

    pub(super) fn validate_call(
        &self,
        block: BlockId,
        callee: &CheckedSummary,
    ) -> Result<(), Error> {
        if self.arena != callee.0.arena {
            return Err(Error::InvalidTerm);
        }
        if self.target() != callee.target() {
            return Err(Error::AbiMismatch);
        }
        if self.program.machine_body().is_some() {
            let child = callee.program();
            let body = child.machine_body().ok_or(Error::AbiMismatch)?;
            if !self.program.same_executable_policy(child)
                || child.stack_abi().is_none()
                || callee.exit().transfer.is_none()
            {
                return Err(Error::AbiMismatch);
            }
            for (index, bb) in child.original().function().blocks.iter().enumerate() {
                if matches!(bb.term, ast::Term::IndirectJump { .. })
                    && !body.ordinary_ret(ir_core::provenance::Site::Term(BlockId(index as u32)))
                {
                    return Err(Error::Unsupported("callee has a non-RET transfer".into()));
                }
            }
        } else if callee.exit().transfer.is_some() || callee.program().machine_body().is_some() {
            return Err(Error::AbiMismatch);
        }
        if !matches!(
            self.program
                .original()
                .function()
                .blocks
                .get(block.0 as usize)
                .map(|b| &b.term),
            Some(ast::Term::Call { .. })
        ) || self.calls.contains_key(&block)
            || !callee.entry().values.is_empty()
            || !callee.exit().returns.is_empty()
        {
            return Err(Error::Unsupported(
                "expected a register-call edge and a returning register procedure".into(),
            ));
        }
        Ok(())
    }

    pub(super) fn validate_point(&self, block: BlockId, point: &Point) -> Result<(), Error> {
        point.check_owner(self.arena, self.entry.ram, block)?;
        if !point.cut && !point.rank.is_empty() {
            return Err(Error::InvalidCut(block.0 as usize));
        }
        for name in point.updates.values().flat_map(|updates| updates.keys()) {
            self.entry.ghosts.require_local(name)?;
            point.state.ghosts.require_local(name)?;
        }
        Ok(())
    }

    fn proposal(&self, s: &mut Terms) -> Result<Term, Error> {
        boolean(s, self.requested)?;
        boolean(s, self.requires)?;
        let mut roots = vec![self.requested, self.requires];
        for span in self
            .layout
            .reads
            .iter()
            .chain(&self.layout.modifies)
            .chain(self.layout.disjoint.iter().flat_map(|(a, b)| [a, b]))
        {
            roots.extend([span.base(), span.length()]);
        }
        let entry = self.entry.variables(s);
        logic::validate(s, &roots, Some(&entry))?;
        let mut scope = entry.clone();
        scope.extend(self.exit.variables(s));
        if !self.witnesses.exports().is_empty() {
            for (name, term) in self.exit.ghosts.slots() {
                if !self.witnesses.imports().contains_key(name)
                    && !self.witnesses.exports().values().any(|e| e.source == *name)
                {
                    scope.remove(term);
                }
            }
        }
        self.ensures.validate(s, Some(&scope))?;
        for (&block, p) in self.points.iter() {
            self.validate_point(block, p)?;
            let mut scope = entry.clone();
            scope.extend(p.state.variables(s));
            p.clauses.validate(s, Some(&scope))?;
            roots.clear();
            for r in &p.rank {
                roots.extend(r.roots(s)?);
            }
            roots.extend(p.candidates.iter().map(Candidate::term));
            let n = self.program.original().function().blocks[block.0 as usize]
                .term
                .edges()
                .count()
                .max(1);
            for (&ordinal, updates) in &p.updates {
                if ordinal >= n {
                    return Err(Error::UnexpectedEdge {
                        phase: block.0 as usize,
                        arm: ordinal,
                    });
                }
                for (slot, &term) in updates {
                    if term.index() >= s.len() || s.sort(term) != s.sort(p.state.ghost(slot)?) {
                        return Err(Error::InvalidGhost(slot.clone()));
                    }
                    roots.push(term);
                }
            }
            logic::validate(s, &roots, Some(&scope))?;
        }
        let layout = self.layout.requirements(s, self.target(), self.entry.ram)?;
        let conditions = s.and2(self.requires, layout);
        Ok(s.and2(self.requested, conditions))
    }

    pub fn check(&self, s: &mut Solver, edge_budget: usize) -> Result<CheckedSummary, Error> {
        self.check_requested(s, self.requested, edge_budget)
    }

    pub fn check_with_budget(
        &self,
        s: &mut Solver,
        edge_budget: usize,
        attempt: &mut AttemptBudget,
    ) -> Result<CheckedSummary, Error> {
        self.check_requested_with_budget(s, self.requested, edge_budget, attempt)
    }

    /// Keep a caller-owned domain separate from the proposed script. Both
    /// the script's domain and its extra requirements must be entailed.
    pub fn check_requested(
        &self,
        s: &mut Solver,
        requested: Term,
        edge_budget: usize,
    ) -> Result<CheckedSummary, Error> {
        self.run(
            s,
            Requested::Scalar(requested),
            edge_budget,
            None,
            Accounting::default(),
        )
    }

    /// The independent domain checks share the attempt's cumulative allowance.
    pub fn check_requested_with_budget(
        &self,
        s: &mut Solver,
        requested: Term,
        edge_budget: usize,
        attempt: &mut AttemptBudget,
    ) -> Result<CheckedSummary, Error> {
        self.run(
            s,
            Requested::Scalar(requested),
            edge_budget,
            None,
            Accounting::Attempt(attempt),
        )
    }

    /// Retry a failed obligation's model from the original entry with the
    /// reference interpreter. The replay limit counts instructions and exits.
    pub fn check_with_replay(
        &self,
        s: &mut Solver,
        edge_budget: usize,
        replay_steps: usize,
    ) -> Result<CheckedSummary, Error> {
        self.check_requested_with_replay(s, self.requested, edge_budget, replay_steps)
    }

    /// As [`Self::check_requested`], with diagnostic replay constrained to
    /// the independently requested domain, not the script's proposed domain.
    pub fn check_requested_with_replay(
        &self,
        s: &mut Solver,
        requested: Term,
        edge_budget: usize,
        replay_steps: usize,
    ) -> Result<CheckedSummary, Error> {
        self.run(
            s,
            Requested::Scalar(requested),
            edge_budget,
            Some(replay_steps),
            Accounting::default(),
        )
    }

    /// Diagnostic replay has its own instruction limit; requesting it never
    /// bypasses attempt accounting for the proof or its diagnostic queries.
    pub fn check_requested_with_replay_and_budget(
        &self,
        s: &mut Solver,
        requested: Term,
        edge_budget: usize,
        replay_steps: usize,
        attempt: &mut AttemptBudget,
    ) -> Result<CheckedSummary, Error> {
        self.run(
            s,
            Requested::Scalar(requested),
            edge_budget,
            Some(replay_steps),
            Accounting::Attempt(attempt),
        )
    }

    /// Prove a structured theorem. The seed is used only for inhabitation;
    /// induction and diagnostic replay are over the requested contract.
    pub fn check_contract(
        &self,
        s: &mut Solver,
        contract: &ContractPlan,
        edge_budget: usize,
    ) -> Result<CheckedSummary, Error> {
        self.run(
            s,
            Requested::Structured(contract),
            edge_budget,
            None,
            Accounting::default(),
        )
    }

    pub fn check_contract_with_replay(
        &self,
        s: &mut Solver,
        contract: &ContractPlan,
        edge_budget: usize,
        replay_steps: usize,
    ) -> Result<CheckedSummary, Error> {
        self.run(
            s,
            Requested::Structured(contract),
            edge_budget,
            Some(replay_steps),
            Accounting::default(),
        )
    }

    pub fn check_contract_with_budget(
        &self,
        s: &mut Solver,
        contract: &ContractPlan,
        edge_budget: usize,
        replay_steps: Option<usize>,
        attempt: &mut AttemptBudget,
    ) -> Result<CheckedSummary, Error> {
        self.run(
            s,
            Requested::Structured(contract),
            edge_budget,
            replay_steps,
            Accounting::Attempt(attempt),
        )
    }

    fn run(
        &self,
        s: &mut Solver,
        request: Requested<'_>,
        edge_budget: usize,
        replay_steps: Option<usize>,
        accounting: Accounting<'_>,
    ) -> Result<CheckedSummary, Error> {
        if !s.assertions().is_empty() {
            return Err(Error::AmbientAssertions);
        }
        self.arena(s)?;
        let _subject = super::telemetry::subject(|| super::SourceId::new(self.program, 0));
        let scalar;
        let (requested, structured) = match request {
            Requested::Scalar(term) => {
                logic::validate(s, &[term], Some(&self.entry.variables(s)))?;
                scalar = EntryContract::new(s, LiveExpr::new(s, term))?;
                (&scalar, None)
            }
            Requested::Structured(plan) => (&plan.requested, Some(plan)),
        };
        let address = self.program.entry();
        let name = format!(
            "{}:{}:{:#x}",
            self.target().abi_id(),
            address.context.0,
            address.pc
        );
        let mut children = Vec::new();
        let mut assumptions = self.assumptions.clone();
        let mut identities = BTreeMap::new();
        for invocation in self.calls.values() {
            let callee = invocation.callee();
            callee.require(self.termination, Scope::Conditional)?;
            assumptions.extend(callee.assumptions().iter().cloned());
            if !children
                .iter()
                .any(|c: &CheckedSummary| Arc::ptr_eq(&c.0, &callee.0))
            {
                children.push(callee.clone());
            }
            let mut pending = vec![callee];
            while let Some(node) = pending.pop() {
                if let Some(other) = identities.insert(node.name(), &node.0) {
                    if !Arc::ptr_eq(other, &node.0) {
                        return Err(Error::DuplicateLabel(node.name().into()));
                    }
                } else {
                    pending.extend(node.children());
                }
            }
        }
        let graph = Dependencies::join(&name, &children)?;
        let (mut machine, phases) = Native::new(self, requested.universals())?;
        if replay_steps.is_some() && matches!(accounting, Accounting::Attempt(_)) {
            machine.replay_returns = Some(Default::default());
        }
        // Charge owned payload before cloning templates into the Arc.
        // Shared original bodies and existing callee Arcs are inputs;
        // their handles (and the copied dependency graph) are retained.
        let bytes = || {
            size_of::<CheckedSummary>() + size_of::<Summary>() - size_of::<super::Checked>()
                + name.capacity()
                + self.template_bytes()
                + requested.storage_bytes()
                + structured.map_or(0, |plan| plan.required.storage_bytes())
                + children.capacity() * size_of::<CheckedSummary>()
                + strings_bytes(&assumptions)
                + graph
                    .edges()
                    .iter()
                    .map(|(name, direct)| {
                        size_of::<(String, BTreeSet<String>)>()
                            + name.capacity()
                            + strings_bytes(direct)
                    })
                    .sum::<usize>()
        };
        let induct = |s: &mut Solver, accounting: Accounting<'_>| {
            let replay = |s: &mut Solver,
                          model: &sat_smt::Model,
                          diagnostic: &mut super::Diagnostic,
                          j,
                          fuel: replay::Fuel<'_>| {
                replay::attempt(&machine, s, model, diagnostic, requested, j, fuel)
            };
            let result = phases.check_detailed(
                s,
                requested.scalar,
                &|s| {
                    if structured.is_some() {
                        Ok(requested.scalar)
                    } else {
                        self.proposal(s)
                    }
                },
                &machine,
                edge_budget.saturating_add(usize::from(!requested.universals().is_empty())),
                Options {
                    accounting,
                    layout: Some(&self.layout),
                    replay: replay_steps.map(|steps| (steps, &replay as &Replay<'_>)),
                },
            );
            if replay_steps.is_some()
                && let Err(Error::MissingDependency(name)) = &result
            {
                return Err(replay::missing(name));
            }
            result
        };
        let (checked, required, inhabitation) = accounting.with_retained(bytes, |accounting| {
            if let Some(contract) = structured {
                if let Accounting::Attempt(attempt) = &accounting {
                    let body = self.program.original();
                    attempt.preflight(Work {
                        ir_steps: body
                            .reverse_postorder()
                            .iter()
                            .map(|b| body.function().blocks[b.0 as usize].insts.len() as u64)
                            .sum(),
                        ..Work::default()
                    })?;
                }
                let (checked, required, evidence) = contract.with_checked(
                    s,
                    accounting,
                    &self.entry.variables(s),
                    |s| self.proposal(s),
                    induct,
                )?;
                Ok((checked, required, Some(evidence)))
            } else {
                let checked = induct(s, accounting)?;
                let required = EntryContract::new(s, LiveExpr::new(s, checked.proposed))?;
                Ok((checked, required, None))
            }
        })?;
        Ok(CheckedSummary(Arc::new(Summary {
            arena: self.arena,
            name,
            program: self.program.clone(),
            entry: self.entry.clone(),
            exit: self.exit.clone(),
            written: self.written.clone(),
            memory: self.memory,
            requested: requested.clone(),
            required,
            inhabitation,
            witnesses: self.witnesses.clone(),
            calls: self.calls.clone(),
            points: Arc::clone(&self.points),
            ensures: self.ensures.clone(),
            layout: self.layout.clone(),
            assumptions,
            termination: self.termination,
            graph,
            children,
            checked,
        })))
    }
}

fn strings_bytes(strings: &BTreeSet<String>) -> usize {
    strings.len() * size_of::<String>() + strings.iter().map(String::capacity).sum::<usize>()
}

impl Procedure<'_> {
    fn template_bytes(&self) -> usize {
        let extents = match self.program.origin() {
            crate::receipt::Origin::Machine(body) => size_of_val(&*body.extents),
            crate::receipt::Origin::SuppliedIr { .. } => 0,
        };
        let state_bytes = |state: &State| {
            state.registers.len() * size_of::<(RegId, Term)>()
                + state.values.len() * size_of::<(ast::ValueId, Term)>()
                + state.returns.capacity() * size_of::<Term>()
                + state.ghosts.storage_bytes()
        };
        extents
            + state_bytes(&self.entry)
            + state_bytes(&self.exit)
            + self.witnesses.storage_bytes()
            + self.calls.len() * size_of::<(BlockId, CheckedInvocation)>()
            + self
                .calls
                .values()
                .map(CheckedInvocation::storage_bytes)
                .sum::<usize>()
            + self.written.len() * size_of::<RegId>()
            + self.ensures.facts.capacity() * size_of::<(String, Term)>()
            + self.ensures.universals.capacity() * size_of::<super::Universal>()
            + self
                .ensures
                .facts
                .iter()
                .map(|(name, _)| name.capacity())
                .sum::<usize>()
            + self
                .ensures
                .universals
                .iter()
                .map(super::Universal::storage_bytes)
                .sum::<usize>()
            + self.layout.reads.capacity() * size_of::<super::Slice>()
            + self.layout.modifies.capacity() * size_of::<super::Slice>()
            + self.layout.disjoint.capacity() * size_of::<(super::Slice, super::Slice)>()
    }
}

/// Only genuine boundary locations can bind a declaration. In particular,
/// callers cannot bind a new machine input to a ghost or arbitrary SMT term.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum BoundarySlot {
    Parameter(ast::ValueId),
    EntryRegister(RegId),
    ExitRegister(RegId),
    EntryRam,
    ExitRam,
    Return(usize),
}

impl BoundarySlot {
    fn resolve(self, plan: &Procedure<'_>) -> Result<Term, Error> {
        Ok(match self {
            Self::Parameter(id) => plan.entry.value(id)?,
            Self::EntryRegister(r) => plan.entry.reg(r)?,
            Self::EntryRam => plan.entry.ram(),
            Self::ExitRegister(r) => plan.exit.reg(r)?,
            Self::ExitRam => plan.exit.ram(),
            Self::Return(i) => *plan.exit.returns().get(i).ok_or(Error::InvalidTerm)?,
        })
    }

    fn input(self) -> bool {
        matches!(
            self,
            Self::Parameter(_) | Self::EntryRegister(_) | Self::EntryRam
        )
    }
}

/// Structured annotations remain raw even when a live backend can simplify
/// the entire condition. They are proposals, not checked machine semantics.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RawAnnotation {
    Cut {
        block: BlockId,
        invariant: ExprId,
        rank: Box<[ExprId]>,
    },
    Layout {
        base: ExprId,
        length: ExprId,
        read: bool,
        write: bool,
    },
    Ghost {
        block: BlockId,
        edge: usize,
        target: DeclId,
        value: ExprId,
    },
    Call {
        block: BlockId,
        callee: super::SourceId,
        requires: ExprId,
        ensures: ExprId,
        imports: Box<[ExprId]>,
        exports: Box<[ExprId]>,
    },
    Monitor {
        state: ExprId,
        step: ExprId,
        observation: ExprId,
    },
}

impl RawAnnotation {
    fn roots(&self, out: &mut Vec<ExprId>) {
        match self {
            Self::Cut {
                invariant, rank, ..
            } => {
                out.push(*invariant);
                out.extend_from_slice(rank);
            }
            Self::Layout { base, length, .. } => out.extend([*base, *length]),
            Self::Ghost { target, value, .. } => out.extend([target.expr(), *value]),
            Self::Call {
                requires,
                ensures,
                imports,
                exports,
                ..
            } => {
                out.extend([*requires, *ensures]);
                out.extend_from_slice(imports);
                out.extend_from_slice(exports);
            }
            Self::Monitor {
                state,
                step,
                observation,
            } => out.extend([*state, *step, *observation]),
        }
    }
}

#[derive(Debug)]
pub struct RawProcedurePlan<'a> {
    obligations: super::RawObligationPlan,
    domain: [super::QueryId; 2],
    bindings: Box<[(DeclId, BoundarySlot)]>,
    requested: ExprId,
    requires: ExprId,
    ensures: Box<[(&'a str, ExprId)]>,
    annotations: Vec<(super::ContextId, RawAnnotation)>,
}

impl<'a> RawProcedurePlan<'a> {
    pub fn new(
        mut obligations: super::RawObligationPlan,
        bindings: Box<[(DeclId, BoundarySlot)]>,
        requested: ExprId,
        requires: ExprId,
        ensures: Box<[(&'a str, ExprId)]>,
    ) -> Result<Self, Error> {
        let arena = obligations.arena();
        let raw = arena.expressions();
        let mut bound = BTreeMap::new();
        for &(decl, slot) in &bindings {
            if arena.declaration(decl)?.owner != super::RawOwner::Boundary
                || bound.insert(decl.expr(), slot).is_some()
            {
                return Err(Error::InvalidTerm);
            }
        }
        if arena
            .declarations()
            .filter(|d| d.owner == super::RawOwner::Boundary)
            .count()
            != bound.len()
        {
            return Err(Error::InvalidTerm);
        }
        let roots: Vec<_> = [requested, requires]
            .into_iter()
            .chain(ensures.iter().map(|&(_, x)| x))
            .collect();
        for &root in &roots {
            if raw.sort(root)? != RawSort::Bool {
                return Err(Error::InvalidTerm);
            }
        }
        for (inputs_only, group) in [(true, &roots[..2]), (false, &roots[2..])] {
            for id in super::lemma::scoped_order(raw, group, None)? {
                if let RawKind::Declaration(name) = &raw.node(id)?.kind
                    && !bound
                        .get(&id)
                        .is_some_and(|slot| !inputs_only || slot.input())
                {
                    return Err(Error::UnboundVariable(name.clone()));
                }
            }
        }
        let domain = obligations.domain_queries(requested, requires)?;
        Ok(Self {
            obligations,
            domain,
            bindings,
            requested,
            requires,
            ensures,
            annotations: Vec::new(),
        })
    }

    pub fn domain_queries(&self) -> [super::QueryId; 2] {
        self.domain
    }

    /// Check the exact external statement on the actual original CFG in
    /// addition to the proposed raw proof sequents. The latter cannot replace
    /// any machine obligation, even when every assertion simplifies to false.
    pub fn check<'p>(
        &'p self,
        s: &mut Solver,
        mut plan: Procedure<'_>,
        transition: &'p super::TransitionDescription<'p>,
        covers: &[super::RawCover],
        edge_budget: usize,
        attempt: &mut AttemptBudget,
    ) -> Result<CheckedRawProcedure<'p>, Error> {
        plan.arena(s)?;
        if !s.assertions().is_empty() {
            return Err(Error::AmbientAssertions);
        }
        if super::budget::terms_over_limit(s) {
            return Err(sat_smt::Reason::TermLimit.into());
        }
        if plan.requested != s.tt()
            || plan.requires != s.tt()
            || !plan.ensures.facts.is_empty()
            || !plan.ensures.universals.is_empty()
        {
            return Err(Error::InvalidTerm);
        }
        Native::correspondence(&plan, self.obligations.source(), transition)?;
        self.obligations.complete_cover(covers)?;
        let raw = self.obligations.arena().expressions();
        let order = self.order(raw)?;
        attempt.reserve_nodes(s.len(), order.len())?;
        let bytes = size_of::<CheckedRawProcedure>() - size_of::<CheckedSummary>()
            + Lowering::storage_for(order.len())
            + self.obligations.obligations().len() * size_of::<super::RawEvidence>();
        attempt.with_retained(bytes, |attempt| {
            let prepaid = order.len();
            let before = s.len();
            let lowering = self.lower_order(s, &plan, order)?;
            let extra = s.len().saturating_sub(before).saturating_sub(prepaid);
            if extra > 0 {
                attempt.charge_batch(super::Work {
                    expression_nodes: extra as u64,
                    ..super::Work::default()
                })?;
            }
            super::lemma::reserve(s, attempt, 0)?;
            let raw = self.obligations.discharge_lowered(
                covers,
                &lowering,
                super::RawBindingScope::MachineBound,
                s,
                attempt,
            )?;
            plan.requested = lowering.term(s, self.requested)?;
            plan.requires = lowering.term(s, self.requires)?;
            for &(label, x) in &self.ensures {
                plan.ensures.assert(label, lowering.term(s, x)?);
            }
            let summary = plan.check_with_budget(s, edge_budget, attempt)?;
            super::TransitionEvidence::check(&summary, transition)?;
            Ok(CheckedRawProcedure {
                statement: CheckedStatement {
                    statement: self.statement(),
                    lowering,
                    summary,
                },
                raw,
                transition,
            })
        })
    }

    pub fn obligations(&self) -> &super::RawObligationPlan {
        &self.obligations
    }

    pub fn statement(&self) -> RawStatement<'_> {
        RawStatement {
            expressions: self.obligations.arena().expressions(),
            bindings: &self.bindings,
            requested: self.requested,
            requires: self.requires,
            ensures: &self.ensures,
        }
    }

    pub fn annotations(&self) -> &[(super::ContextId, RawAnnotation)] {
        &self.annotations
    }

    pub fn annotate(
        &mut self,
        context: super::ContextId,
        annotation: RawAnnotation,
    ) -> Result<(), Error> {
        let arena = self.obligations.arena();
        let raw = arena.expressions();
        let mut roots = Vec::new();
        annotation.roots(&mut roots);
        arena.visible(context, &roots, None)?;
        let valid = match &annotation {
            RawAnnotation::Cut {
                invariant, rank, ..
            } => {
                raw.sort(*invariant)? == RawSort::Bool
                    && rank
                        .iter()
                        .all(|&x| matches!(raw.sort(x), Ok(RawSort::Bv(_))))
            }
            RawAnnotation::Layout { base, length, .. } => {
                matches!(raw.sort(*base)?, RawSort::Bv(_))
                    && matches!(raw.sort(*length)?, RawSort::Bv(_))
            }
            RawAnnotation::Ghost { target, value, .. } => {
                arena.declaration(*target)?.owner == super::RawOwner::Ghost
                    && raw.sort(target.expr())? == raw.sort(*value)?
            }
            RawAnnotation::Call {
                requires, ensures, ..
            } => raw.sort(*requires)? == RawSort::Bool && raw.sort(*ensures)? == RawSort::Bool,
            RawAnnotation::Monitor { state, step, .. } => raw.sort(*state)? == raw.sort(*step)?,
        };
        if !valid {
            return Err(Error::InvalidTerm);
        }
        self.annotations.push((context, annotation));
        Ok(())
    }

    /// Resolve boundary slots against this exact original, not arbitrary
    /// solver terms. No theorem follows from this map or a raw SAT answer.
    pub fn lower(&self, s: &mut Terms, plan: &Procedure<'_>) -> Result<Lowering, Error> {
        plan.arena(s)?;
        let source = self.obligations.source();
        if super::SourceId::new(plan.program(), source.image_namespace) != source {
            return Err(Error::InvalidTransition);
        }
        self.lower_order(s, plan, self.order(self.obligations.arena().expressions())?)
    }

    fn lower_order(
        &self,
        s: &mut Terms,
        plan: &Procedure<'_>,
        order: Vec<ExprId>,
    ) -> Result<Lowering, Error> {
        let bindings = self
            .bindings
            .iter()
            .map(|&(id, slot)| Ok((id, slot.resolve(plan)?)))
            .collect::<Result<Vec<_>, Error>>()?;
        self.obligations
            .arena()
            .expressions()
            .lower_bound(s, order, &bindings)
    }

    fn order(&self, raw: &RawExprArena) -> Result<Vec<ExprId>, Error> {
        let mut roots = vec![self.requested, self.requires];
        roots.extend(self.ensures.iter().map(|&(_, x)| x));
        for (_, annotation) in &self.annotations {
            annotation.roots(&mut roots);
        }
        for q in self.obligations.queries() {
            roots.extend_from_slice(q.plan.roots());
        }
        raw.topological(&roots)
    }
}

#[derive(Debug)]
pub struct CheckedRawProcedure<'a> {
    statement: CheckedStatement<'a>,
    raw: super::RawDischarge,
    transition: &'a super::TransitionDescription<'a>,
}

impl CheckedRawProcedure<'_> {
    pub fn checked(&self) -> &CheckedStatement<'_> {
        &self.statement
    }
    pub fn raw(&self) -> &super::RawDischarge {
        &self.raw
    }
    pub fn transition(&self) -> &super::TransitionDescription<'_> {
        self.transition
    }
}

#[derive(Debug)]
pub struct RawStatement<'a> {
    pub expressions: &'a RawExprArena,
    pub bindings: &'a [(DeclId, BoundarySlot)],
    pub requested: ExprId,
    pub requires: ExprId,
    pub ensures: &'a [(&'a str, ExprId)],
}

/// Statement and lowering are retained separately. The live checker does
/// not attest an independent proof of the solver's simplifications.
#[derive(Debug)]
pub struct CheckedStatement<'a> {
    statement: RawStatement<'a>,
    lowering: Lowering,
    summary: CheckedSummary,
}

impl CheckedStatement<'_> {
    pub fn statement(&self) -> &RawStatement<'_> {
        &self.statement
    }
    pub fn lowering(&self) -> &Lowering {
        &self.lowering
    }
    pub fn summary(&self) -> &CheckedSummary {
        &self.summary
    }
}

impl<'a> RawStatement<'a> {
    /// Supply the complete external statement before any solver rewriting.
    /// Existing cuts, layouts and calls remain live proof annotations.
    pub fn check(
        self,
        s: &mut Solver,
        mut plan: Procedure<'_>,
        edge_budget: usize,
        attempt: &mut AttemptBudget,
    ) -> Result<CheckedStatement<'a>, Error> {
        plan.arena(s)?;
        if super::budget::terms_over_limit(s) {
            return Err(sat_smt::Reason::TermLimit.into());
        }
        if plan.requested != s.tt()
            || plan.requires != s.tt()
            || !plan.ensures.facts.is_empty()
            || !plan.ensures.universals.is_empty()
        {
            return Err(Error::InvalidTerm);
        }
        let raw = self.expressions;
        let mut bindings = Vec::with_capacity(self.bindings.len());
        let mut scope = BTreeSet::new();
        for &(decl, slot) in self.bindings {
            let term = slot.resolve(&plan)?;
            if slot.input() {
                scope.insert(decl.expr());
            }
            bindings.push((decl, term));
        }
        let mut roots = vec![self.requested, self.requires];
        roots.extend(self.ensures.iter().map(|&(_, root)| root));
        for &root in &roots {
            if raw.sort(root)? != RawSort::Bool {
                return Err(Error::InvalidTerm);
            }
        }
        for group in [&roots[..2], &roots[2..]] {
            for id in raw.topological(group)? {
                match &raw.node(id)?.kind {
                    RawKind::Bound(_) => return Err(Error::IndexCapture),
                    RawKind::Declaration(name) if !scope.contains(&id) => {
                        return Err(Error::UnboundVariable(name.clone()));
                    }
                    RawKind::Bool(_)
                    | RawKind::Bv(_)
                    | RawKind::Declaration(_)
                    | RawKind::Apply(_) => {}
                }
            }
            scope.extend(self.bindings.iter().map(|(d, _)| d.expr()));
        }
        let order = raw.topological(&roots)?;
        attempt.reserve_nodes(s.len(), order.len())?;
        let bytes = size_of::<CheckedStatement>() - size_of::<CheckedSummary>()
            + Lowering::storage_for(order.len());
        attempt.with_retained(bytes, |attempt| {
            let lowering = raw.lower_bound(s, order, &bindings)?;
            plan.requested = lowering.term(s, self.requested)?;
            plan.requires = lowering.term(s, self.requires)?;
            for &(name, root) in self.ensures {
                plan.ensures.assert(name, lowering.term(s, root)?);
            }
            let summary = plan.check_with_budget(s, edge_budget, attempt)?;
            Ok(CheckedStatement {
                statement: self,
                lowering,
                summary,
            })
        })
    }
}
