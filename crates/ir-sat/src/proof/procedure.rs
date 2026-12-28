//! Templates are constructed once and substituted by the checker. A script
//! cannot supply an executor, invent guards, or change its invariant between
//! initiation and preservation.

use super::{
    CheckedSummary, Clauses, Dependencies, Error, Layout, Scope, State, TerminationStatus,
    Unsigned,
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
}

impl Point {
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
        self.state.ghost(&name)?;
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
    pub(super) points: BTreeMap<BlockId, Point>,
    pub(super) calls: BTreeMap<BlockId, CheckedSummary>,
    assumptions: BTreeSet<String>,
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
        let mut assumptions = BTreeSet::new();
        if program.machine_body().is_some() {
            assumptions.insert("fixed decoded instruction fetch; ordinary flat data RAM".into());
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
            points: BTreeMap::new(),
            calls: BTreeMap::new(),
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

    fn arena(&self, s: &Terms) -> Result<(), Error> {
        if self.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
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
        self.entry.initial_ghost(s, name.clone(), initial)?;
        let sort = s.sort(initial);
        self.exit
            .ghosts
            .insert(name.clone(), s.declare(&format!("exit.ghost.{name}"), sort))?;
        for (block, point) in &mut self.points {
            point.state.ghosts.insert(
                name.clone(),
                s.declare(&format!("bb{}.ghost.{name}", block.0), sort),
            )?;
        }
        Ok(())
    }

    /// A flow point can assert facts, instantiate a source universal, or
    /// update ghosts without cutting the induction segment.
    pub fn point(&mut self, s: &mut Terms, block: BlockId) -> Result<&mut Point, Error> {
        self.arena(s)?;
        use std::collections::btree_map::Entry;
        Ok(match self.points.entry(block) {
            Entry::Occupied(p) => p.into_mut(),
            Entry::Vacant(slot) => {
                let mut state =
                    self.entry
                        .fresh(s, &format!("bb{}", block.0), &self.written, self.memory);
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
                })
            }
        })
    }

    pub fn cut(&mut self, s: &mut Terms, block: BlockId) -> Result<&mut Point, Error> {
        let point = self.point(s, block)?;
        point.cut = true;
        Ok(point)
    }

    /// Add (do not assume) the relation for a near return to the entry
    /// stack token. The actual call site must still prove that token denotes
    /// its own linked continuation and that the ABI reservation is valid.
    pub fn ensure_stack_return(&mut self, s: &mut Terms) -> Result<(), Error> {
        self.arena(s)?;
        let (relation, _) = super::native::stack_return(s, self.program, &self.entry, &self.exit)?;
        self.ensures.assert("stack return", relation);
        Ok(())
    }

    /// Bind one real call terminator. The target, context, precondition and
    /// containment of both access sets are proved at the actual call site.
    pub fn call(&mut self, block: BlockId, callee: &CheckedSummary) -> Result<(), Error> {
        if self.arena != callee.0.arena {
            return Err(Error::InvalidTerm);
        }
        if self.target() != callee.target() {
            return Err(Error::AbiMismatch);
        }
        if let crate::receipt::Origin::Machine(parent) = self.program.origin() {
            let child = callee.program();
            let caller = self.program.machine_body().ok_or(Error::AbiMismatch)?;
            let body = child.machine_body().ok_or(Error::AbiMismatch)?;
            if !matches!(child.origin(), crate::receipt::Origin::Machine(origin)
                if origin.image == parent.image)
                || child.lift_policy() != self.program.lift_policy()
                || (
                    caller.base,
                    caller.mapped_start,
                    caller.file_offset,
                    caller.mapped_len,
                ) != (
                    body.base,
                    body.mapped_start,
                    body.file_offset,
                    body.mapped_len,
                )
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
        {
            return Err(Error::Unsupported(
                "expected a register-call edge and a returning register procedure".into(),
            ));
        }
        self.calls.insert(block, callee.clone());
        Ok(())
    }

    fn validate(&self, s: &mut Terms) -> Result<Term, Error> {
        self.arena(s)?;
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
        self.ensures.validate(s, Some(&scope))?;
        for (&block, p) in &self.points {
            if p.arena != self.arena
                || p.owner != self.entry.ram
                || p.block != block
                || (!p.cut && !p.rank.is_empty())
            {
                return Err(Error::InvalidCut(block.0 as usize));
            }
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
        Ok(s.and2(self.requires, layout))
    }

    pub fn check(&self, s: &mut Solver, edge_budget: usize) -> Result<CheckedSummary, Error> {
        self.run(s, self.requested, edge_budget, None)
    }

    /// Keep a caller-owned domain separate from the proposed script. Both
    /// the script's domain and its extra requirements must be entailed.
    pub fn check_requested(
        &self,
        s: &mut Solver,
        requested: Term,
        edge_budget: usize,
    ) -> Result<CheckedSummary, Error> {
        self.run(s, requested, edge_budget, None)
    }

    /// Retry a failed obligation's model from the original entry with the
    /// reference interpreter. The replay limit counts instructions and exits.
    pub fn check_with_replay(
        &self,
        s: &mut Solver,
        edge_budget: usize,
        replay_steps: usize,
    ) -> Result<CheckedSummary, Error> {
        self.run(s, self.requested, edge_budget, Some(replay_steps))
    }

    fn run(
        &self,
        s: &mut Solver,
        requested: Term,
        edge_budget: usize,
        replay_steps: Option<usize>,
    ) -> Result<CheckedSummary, Error> {
        if !s.assertions().is_empty() {
            return Err(Error::AmbientAssertions);
        }
        let conditions = self.validate(s)?;
        boolean(s, requested)?;
        logic::validate(s, &[requested], Some(&self.entry.variables(s)))?;
        let proposed = s.and2(self.requested, conditions);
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
        for callee in self.calls.values() {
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
        let (machine, phases) = Native::new(self)?;
        let checked = if let Some(limit) = replay_steps {
            phases.check_detailed(
                s,
                requested,
                proposed,
                &machine,
                edge_budget,
                Some(&mut |s, model, diagnostic, j| {
                    replay::attempt(self, s, model, diagnostic, j, limit)
                }),
            )?
        } else {
            phases.check_exact(s, requested, proposed, &machine, edge_budget)?
        };
        Ok(CheckedSummary(Arc::new(Summary {
            arena: self.arena,
            name,
            program: self.program.clone(),
            entry: self.entry.clone(),
            exit: self.exit.clone(),
            written: self.written.clone(),
            memory: self.memory,
            requires: requested,
            proposed,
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
