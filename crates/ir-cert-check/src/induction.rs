//! Local, universally quantified phase sequents. The environment is an
//! assertion, not a sampled state: all incoming edges must instantiate it.
//! Multiple predecessors share the one outgoing derivation. A product
//! schedule can stutter one projection, never invent a machine transition.
mod product;
mod symbolic;
use crate::call::{Invocation, Summary};
use crate::error::{ErrorLocation, Result};
use crate::machine::{Block, InstructionDerivation, Operand, Original, Source, Terminator};
use crate::monitor::{Consumption, Point, Reference};
use crate::theorem_v2::{Evidence, Kernel};
use crate::{DeclId, ExprId, Judgment, Op, Ownership, Section, Sort};
pub use product::*;
pub use symbolic::*;

/// Progress grade for a verified procedure induction.
///
/// Note: `Matched` establishes partial agreement (a non-stuttering local step
/// correspondence on taken phases), NOT synchronized progress — a returning
/// implementation and a perpetually looping implementation need not be
/// distinguished. Do not equate `Matched` with the stronger
/// all-components-advance contract in `ir-sat`'s `proof/cut.rs`.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Progress {
    Ranked,
    Matched,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Cell {
    pub address: u64,
    pub read: bool,
    pub write: bool,
}

#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct Environment {
    pub regs: Vec<ExprId>,
    pub memory: Vec<ExprId>,
    pub ghosts: Vec<ExprId>,
    pub ssa: Vec<(u32, ExprId)>,
    pub monitor: Option<Point>,
}

/// The half-open interval is checked in full, in order, never sampled at
/// selected triggers. The list is the pointwise expansion of the assertion.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Universal {
    pub base: u64,
    pub bound: u32,
    pub values: Vec<ExprId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Procedure {
    pub original: Original,
    pub progress: Progress,
    pub registers: Vec<u16>,
    pub cells: Vec<Cell>,
    pub entry: Environment,
    pub domain: Option<ExprId>,
    pub imports: u32,
    pub exports: Vec<u32>,
    pub post_regs: Vec<(u16, ExprId)>,
    pub post_memory: Vec<Universal>,
    pub post_return: Vec<ExprId>,
    pub reference: Option<Reference>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Rank {
    pub major: u32,
    pub measure: ExprId,
    pub minor: u32,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Conclusion {
    Unreachable(Evidence),
    Next {
        phase: u32,
        bindings: Vec<(DeclId, ExprId)>,
        invariant: Option<(ExprId, Evidence)>,
        /// A strict unsigned decrease, or direct lexicographic descent.
        descent: Option<Evidence>,
    },
    Exit(Vec<Evidence>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ArmDerivation {
    pub ordinal: u16,
    pub guard: Option<ExprId>,
    pub target: Option<u32>,
    pub arguments: Vec<ExprId>,
    pub ghosts: Vec<(u32, ExprId)>,
    pub consume: Vec<Consumption>,
    pub call: Option<Invocation>,
    pub conclusion: Conclusion,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct BlockDerivation {
    pub block: u32,
    pub entry_env: Environment,
    pub invariant: Option<ExprId>,
    pub rank: Option<Rank>,
    pub instructions: Vec<InstructionDerivation>,
    pub outgoing: Vec<ArmDerivation>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Induction {
    pub seed: Vec<(DeclId, ExprId)>,
    pub cuts: Vec<u32>,
    pub phases: Vec<BlockDerivation>,
    /// A closed, fully checked functional post-state for callable procedures.
    pub summary: Option<Summary>,
}

impl Environment {
    pub(crate) fn slots(&self) -> impl Iterator<Item = ExprId> + '_ {
        self.regs
            .iter()
            .chain(&self.memory)
            .chain(&self.ghosts)
            .copied()
            .chain(self.ssa.iter().map(|x| x.1))
            .chain(self.monitor.map(|p| p.state))
    }
    fn copy(&self, k: &mut Kernel<'_>) -> Result<Self> {
        fn copy<T: Copy>(v: &[T], k: &mut Kernel<'_>) -> Result<Vec<T>> {
            let mut out = k.budget.reserve(v.len(), k.at)?;
            out.extend_from_slice(v);
            Ok(out)
        }
        Ok(Self {
            regs: copy(&self.regs, k)?,
            memory: copy(&self.memory, k)?,
            ghosts: copy(&self.ghosts, k)?,
            ssa: copy(&self.ssa, k)?,
            monitor: self.monitor,
        })
    }
    fn shape(&self, k: &mut Kernel<'_>, p: &Procedure) -> Result<()> {
        k.budget.charge(
            self.regs.len() + self.memory.len() + self.ghosts.len() + self.ssa.len() + 1,
            k.at,
        )?;
        if self.regs.len() != p.registers.len()
            || self.memory.len() != if k.ram().is_some() { 1 } else { p.cells.len() }
            || self.ghosts.len() != p.entry.ghosts.len()
            || !self.ssa.is_sorted_by(|a, b| a.0 < b.0)
            || self.monitor.is_some() != p.reference.is_some()
        {
            return Err(k.at.invalid("phase environment shape"));
        }
        for (&x, &y) in self.ghosts.iter().zip(&p.entry.ghosts) {
            let sort = k.expr(x)?.sort;
            if !sort.ghost(k.symbolic) || sort != k.expr(y)?.sort {
                return Err(k.at.invalid("ghost sort"));
            }
        }
        for (x, y) in self.regs.iter().zip(&p.entry.regs) {
            if k.width(*x)? != k.width(*y)? {
                return Err(k.at.invalid("state width"));
            }
        }
        if k.ram().is_some() {
            k.check_ram(self.memory[0])?;
        } else {
            for &x in &self.memory {
                if k.width(x)? != 8 {
                    return Err(k.at.invalid("non-byte memory"));
                }
            }
        }
        for &(_, x) in &self.ssa {
            k.width(x)?;
        }
        Ok(())
    }
}

impl Kernel<'_> {
    /// Mutable declarations are phase-universal variables. Compare the image
    /// as-is; recursively substituting inside it would capture the source.
    fn slot(&self, x: ExprId, map: &[(DeclId, ExprId)]) -> Result<ExprId> {
        if let Op::Var(d) = self.expr(x)?.op
            && let Ok(i) = map.binary_search_by_key(&d, |v| v.0)
        {
            return Ok(map[i].1);
        }
        self.fixed(x)?;
        Ok(x)
    }
    fn parameter_alias(&self, x: ExprId, y: ExprId) -> Result<bool> {
        Ok(matches!(self.expr(x)?.op, Op::Var(d)
            if self.expr(y)?.op == Op::Var(d)
                && self.core.declarations.get(d.0 as usize)
                    .is_some_and(|decl| decl.ownership == Ownership::Mutable)))
    }
    fn same_rank(&mut self, x: ExprId, y: ExprId) -> Result<bool> {
        Ok(self.same(x, y)? || self.parameter_alias(x, y)?)
    }
    fn slot_matches(&self, x: ExprId, image: ExprId, map: &Bindings) -> Result<bool> {
        let expected = self.slot(x, map)?;
        // Only d -> Var(d) is an identity. A moving substitution must
        // still supply its exact image, not an alias of its source.
        Ok(expected == image
            || (self.parameter_alias(x, expected)? && self.expr(x)?.op == self.expr(image)?.op))
    }
    pub(crate) fn instance(
        &mut self,
        root: ExprId,
        image: ExprId,
        map: &[(DeclId, ExprId)],
    ) -> Result<()> {
        self.budget.charge(1, self.at)?;
        if map.is_empty() && root == image {
            return self.fixed(root);
        }
        if self.expr(root)?.args.is_empty() {
            self.budget.charge(32, self.at)?;
            return if self.slot_matches(root, image, map)? {
                Ok(())
            } else {
                Err(self.at.invalid("wrong parameter image"))
            };
        }
        let mut pending = Vec::new();
        self.budget.push(&mut pending, (root, image), self.at)?;
        let mut seen = self
            .budget
            .filled(self.core.expressions.len(), None, self.at)?;
        while let Some((a, b)) = pending.pop() {
            self.budget.charge(32, self.at)?;
            let (x, y) = (self.expr(a)?, self.expr(b)?);
            if x.args.is_empty() {
                if !self.slot_matches(a, b, map)? {
                    return Err(self.at.invalid("wrong substitution"));
                }
            } else if let Some(old) = seen[a.0 as usize].replace(b) {
                if old != b {
                    return Err(self.at.invalid("inconsistent shared image"));
                }
            } else {
                if x.op != y.op || x.args.len() != y.args.len() || x.sort != y.sort {
                    return Err(self.at.invalid("changed invariant"));
                }
                for (&c, &d) in x.args.iter().zip(&y.args) {
                    self.budget.push(&mut pending, (c, d), self.at)?;
                }
            }
        }
        Ok(())
    }
    fn preserve(
        &mut self,
        actual: &Environment,
        target: &Environment,
        map: &[(DeclId, ExprId)],
    ) -> Result<()> {
        self.budget.charge(map.len(), self.at)?;
        if !map.is_sorted_by(|a, b| a.0 < b.0) {
            return Err(self.at.invalid("duplicate substitution"));
        }
        for &(d, image) in map {
            let decl = self
                .core
                .declarations
                .get(d.0 as usize)
                .ok_or_else(|| self.at.invalid("unknown parameter"))?;
            if decl.ownership != Ownership::Mutable || decl.sort != self.expr(image)?.sort {
                return Err(self.at.invalid("invalid parameter image"));
            }
        }
        if actual.monitor.map(|x| x.cursor) != target.monitor.map(|x| x.cursor) {
            return Err(self.at.invalid("monitor cursor changed"));
        }
        let left = actual
            .regs
            .iter()
            .chain(&actual.memory)
            .chain(&actual.ghosts)
            .copied()
            .chain(actual.monitor.map(|m| m.state));
        let right = target
            .regs
            .iter()
            .chain(&target.memory)
            .chain(&target.ghosts)
            .copied()
            .chain(target.monitor.map(|m| m.state));
        for (x, y) in left.zip(right) {
            self.budget.charge(32, self.at)?;
            if !self.same(x, self.slot(y, map)?)? {
                return Err(self.at.invalid("successor state mismatch"));
            }
        }
        for &(id, y) in &target.ssa {
            self.budget.charge(64, self.at)?;
            if !self.same(
                self.operand(actual, Operand::Value(id))?,
                self.slot(y, map)?,
            )? {
                return Err(self.at.invalid("successor SSA binding"));
            }
        }
        Ok(())
    }
    fn descend(
        &mut self,
        source: Option<Rank>,
        target: Option<Rank>,
        map: &[(DeclId, ExprId)],
        evidence: Option<Evidence>,
        facts: &[ExprId],
    ) -> Result<()> {
        if source.is_none() && target.is_none() && evidence.is_none() {
            return Ok(());
        }
        let (Some(a), Some(b), Some(proof)) = (source, target, evidence) else {
            return Err(self.at.invalid("missing rank descent"));
        };
        let lower = self.slot(b.measure, map)?;
        if self.width(a.measure)? != self.width(lower)? {
            return Err(self.at.invalid("incompatible ranks"));
        }
        if proof == Evidence::Direct {
            self.budget
                .charge(usize::from(self.width(lower)?).div_ceil(8), self.at)?;
            if b.major < a.major
                || (a.major == b.major
                    && ((self.same(lower, a.measure)? && b.minor < a.minor)
                        || self.literal(lower)?.little_endian().iter().rev().lt(self
                            .literal(a.measure)?
                            .little_endian()
                            .iter()
                            .rev())))
            {
                return Ok(());
            }
        } else if a.major == b.major
            && let Evidence::Core(id) = proof
        {
            let prop = match *self.proof(id)? {
                Judgment::TermEq { lhs, .. } => lhs,
                Judgment::Refutation { formula } => self.negated(formula, facts)?,
                Judgment::CondEq { .. }
                | Judgment::Implies { .. }
                | Judgment::DefExt { .. }
                | Judgment::ProjExt { .. }
                | Judgment::SatPreserving { .. } => {
                    return Err(self.at.invalid("wrong rank judgment"));
                }
            };
            let expr = self.expr(prop)?;
            if expr.op == Op::Ult && expr.args == [lower, a.measure] {
                return self.establish(prop, proof, facts);
            }
        }
        Err(self.at.invalid("rank did not strictly descend"))
    }
}

fn graph(k: &mut Kernel<'_>, p: &Procedure, d: &Induction) -> Result<Vec<bool>> {
    let blocks = &p.original.blocks;
    if blocks.is_empty() || d.phases.is_empty() || d.phases[0].block != 0 {
        return Err(k.at.invalid("missing entry"));
    }
    let mut cut = k.budget.filled(blocks.len(), false, k.at)?;
    for &id in &d.cuts {
        let flag = cut
            .get_mut(id as usize)
            .ok_or_else(|| k.at.invalid("unknown cut"))?;
        if std::mem::replace(flag, true) {
            return Err(k.at.invalid("duplicate cut"));
        }
    }
    // Kahn on the original CFG, deleting only incoming cut edges. A
    // producer cannot turn an omitted back edge into a termination proof.
    let mut incoming = k.budget.filled(blocks.len(), 0usize, k.at)?;
    for b in blocks {
        for edge in b.term.edges() {
            let i = edge.block as usize;
            if i >= blocks.len() {
                return Err(k.at.invalid("original target"));
            }
            if !cut[i] {
                incoming[i] += 1;
            }
        }
    }
    let mut pending = k.budget.reserve(blocks.len(), k.at)?;
    for (i, &count) in incoming.iter().enumerate() {
        if count == 0 {
            pending.push(i);
        }
    }
    let mut visited = 0;
    while let Some(i) = pending.pop() {
        visited += 1;
        for edge in blocks[i].term.edges() {
            let j = edge.block as usize;
            if !cut[j] {
                incoming[j] -= 1;
                if incoming[j] == 0 {
                    pending.push(j);
                }
            }
        }
    }
    if visited != blocks.len() {
        // Fixed-size symbolic leaves can unfold a loop completely. This is
        // not permission to stop at a bound: every original arm must still
        // be discharged and the *entire* derivation graph must be forward.
        // No cyclic hypothesis, induction cut, or product is admitted here.
        k.budget.charge(d.phases.len().saturating_mul(3), k.at)?;
        if !k.symbolic
            || p.progress != Progress::Ranked
            || !d.cuts.is_empty()
            || k.derivation().is_none()
            || k.profile.is_some_and(|s| s.product.is_some())
            || d.phases.iter().enumerate().any(|(i, q)| {
                q.outgoing.len() > 2 || q.outgoing.iter().any(|arm| {
                    matches!(arm.conclusion, Conclusion::Next { phase, .. } if phase as usize <= i)
                })
            })
        {
            return Err(k.at.invalid("uncut original cycle"));
        }
    }
    let mut reached = k.budget.filled(d.phases.len(), false, k.at)?;
    k.budget.push(&mut pending, 0, k.at)?;
    while let Some(i) = pending.pop() {
        let flag = reached
            .get_mut(i)
            .ok_or_else(|| k.at.invalid("unknown phase"))?;
        if std::mem::replace(flag, true) {
            continue;
        }
        let phase = &d.phases[i];
        if phase.block as usize >= blocks.len() || phase.outgoing.len() > 2 {
            return Err(k.at.invalid("phase shape"));
        }
        for arm in &phase.outgoing {
            if let Conclusion::Next { phase, .. } = arm.conclusion {
                k.budget.push(&mut pending, phase as usize, k.at)?;
            }
        }
    }
    if reached.contains(&false) {
        return Err(k.at.invalid("disconnected phase"));
    }
    Ok(cut)
}

fn entry(k: &mut Kernel<'_>, p: &Procedure, d: &Induction) -> Result<()> {
    let e = &p.entry;
    e.shape(k, p)?;
    k.check_machine(p)?;
    if !p.registers.is_sorted_by(|a, b| a < b)
        || !p.cells.is_sorted_by(|a, b| a.address < b.address)
        || p.imports as usize > e.ghosts.len()
        || e.ssa.len() != p.original.parameters.len()
        || !p.original.blocks[0].params.is_empty()
        || p.post_return.len() != p.original.returns.len()
    {
        return Err(k.at.invalid("entry layout or signature"));
    }
    for b in &p.original.parameters {
        k.budget.charge(32, k.at)?;
        if k.width(k.operand(e, Operand::Value(b.id))?)? != b.width {
            return Err(k.at.invalid("entry parameter width"));
        }
    }
    for x in e
        .slots()
        .chain(p.post_regs.iter().map(|x| x.1))
        .chain(p.post_return.iter().copied())
    {
        k.input(x)?;
    }
    k.budget.charge(p.post_memory.len(), k.at)?;
    for u in &p.post_memory {
        k.budget.charge(u.values.len(), k.at)?;
        if u.values.len() != u.bound as usize || u.base.checked_add(u64::from(u.bound)).is_none() {
            return Err(k.at.invalid("universal bound"));
        }
        for &x in &u.values {
            k.input(x)?;
            if k.width(x)? != 8 {
                return Err(k.at.invalid("universal value width"));
            }
        }
    }
    if p.exports
        .iter()
        .any(|&i| i < p.imports || i as usize >= e.ghosts.len())
    {
        return Err(k.at.invalid("invalid ghost export definition"));
    }
    if !symbolic::contract(k, p, d)? {
        if let Some(domain) = p.domain {
            k.input(domain)?;
            if k.expr(domain)?.sort != Sort::Bool
                || k.evaluate(domain, &d.seed)?.little_endian() != [1]
            {
                return Err(k.at.invalid("uninhabited entry contract"));
            }
        } else if !d.seed.is_empty() {
            return Err(k.at.invalid("spurious domain seed"));
        }
    }
    crate::monitor::initial(k, p)?;
    if d.phases[0].entry_env != *e || d.phases[0].invariant.is_some() {
        return Err(k.at.invalid("entry initiation"));
    }
    Ok(())
}

fn exit(
    k: &mut Kernel<'_>,
    p: &Procedure,
    d: &Induction,
    env: &Environment,
    block: &Block,
    proofs: &[Evidence],
    facts: &[ExprId],
) -> Result<()> {
    let mut proofs = proofs.iter().copied();
    let mut next = || {
        proofs.next().ok_or_else(|| {
            ErrorLocation::new(Section::Statement).invalid("missing terminal obligation")
        })
    };
    match &block.term {
        Terminator::Return(values)
            if p.original.abi.is_none() && values.len() == p.post_return.len() =>
        {
            for ((&operand, &x), &w) in values.iter().zip(&p.post_return).zip(&p.original.returns) {
                let a = k.operand(env, operand)?;
                if k.width(a)? != w {
                    return Err(k.at.invalid("return width"));
                }
                k.equal(a, x, next()?, facts)?;
            }
        }
        Terminator::Transfer { context, target } if p.original.returns.is_empty() => {
            if k.ram().is_none() {
                crate::call::returned(k, p, env, *context, *target)?;
            } else if k.spec().is_none() || p.original.abi.is_none() {
                return Err(k.at.invalid("symbolic transfer without checked ABI"));
            }
        }
        Terminator::Jump(_)
        | Terminator::Branch { .. }
        | Terminator::Return(_)
        | Terminator::Transfer { .. }
        | Terminator::Call { .. }
        | Terminator::Trap(_) => return Err(k.at.invalid("trap or nonterminal exit")),
    }
    for &(r, x) in &p.post_regs {
        k.budget.charge(16, k.at)?;
        k.equal(env.regs[k.reg(p, r)?], x, next()?, facts)?;
    }
    k.budget.charge(p.post_memory.len(), k.at)?;
    for u in &p.post_memory {
        for (i, &x) in u.values.iter().enumerate() {
            k.budget.charge(32, k.at)?;
            k.equal(env.memory[k.cell(p, u.base + i as u64)?], x, next()?, facts)?;
        }
    }
    if let Some(post) = k.ram().and_then(|ram| ram.post) {
        k.equal(env.memory[0], post, next()?, facts)?;
    }
    for (i, cell) in p.cells.iter().enumerate() {
        if !cell.write && !k.same(env.memory[i], p.entry.memory[i])? {
            return Err(k.at.invalid("memory frame"));
        }
    }
    if p.reference.is_some() {
        crate::monitor::terminal(k, p, env, next()?, facts)?;
    }
    if proofs.next().is_some() {
        return Err(k.at.invalid("extra terminal proof"));
    }
    if let Some(summary) = &d.summary {
        crate::call::seal(k, p, env, summary)?;
    }
    Ok(())
}

fn source(k: &Kernel<'_>, p: &Procedure, before: &Environment, from: Source) -> Result<ExprId> {
    Ok(match from {
        Source::Ssa(v) => k.operand(before, Operand::Value(v))?,
        Source::Register(r) => before.regs[k.reg(p, r)?],
        Source::Ghost(j) => *before
            .ghosts
            .get(j as usize)
            .ok_or_else(|| k.at.invalid("unknown ghost"))?,
        Source::Literal(x) => k.operand(before, Operand::Immediate(x))?,
    })
}

fn updates(
    k: &mut Kernel<'_>,
    p: &Procedure,
    b: &Block,
    phase: &BlockDerivation,
    arm: &ArmDerivation,
    env: &mut Environment,
) -> Result<()> {
    let before = &phase.entry_env;
    let mut actual = arm.ghosts.iter();
    let mut previous = None;
    for rule in &b.updates {
        k.budget.charge(32, k.at)?;
        if rule.ordinal as usize >= phase.outgoing.len() {
            return Err(k.at.invalid("unknown ghost edge"));
        }
        if rule.ordinal != arm.ordinal {
            continue;
        }
        let i = rule.slot as usize;
        if rule.slot < p.imports || i >= env.ghosts.len() || previous.is_some_and(|old| old >= i) {
            return Err(k.at.invalid("nonlocal or duplicate ghost write"));
        }
        previous = Some(i);
        let value = source(k, p, before, rule.from)?;
        if actual.next() != Some(&(rule.slot, value))
            || k.expr(value)?.sort != k.expr(before.ghosts[i])?.sort
        {
            return Err(k.at.invalid("incorrect ghost delta"));
        }
        env.ghosts[i] = value;
    }
    if let Some(spec) = k.spec() {
        k.budget.charge(spec.updates.len(), k.at)?;
        for rule in spec
            .updates
            .iter()
            .filter(|r| r.block == phase.block && r.ordinal == arm.ordinal)
        {
            let Some(&(slot, image)) = actual.next() else {
                return Err(k.at.invalid("missing ghost expression"));
            };
            if slot != rule.slot
                || k.expr(image)?.sort != k.expr(before.ghosts[slot as usize])?.sort
            {
                return Err(k.at.invalid("wrong ghost update slot or sort"));
            }
            symbolic::update(k, p, before, rule, image)?;
            env.ghosts[slot as usize] = image;
        }
    }
    if actual.next().is_some() {
        return Err(k.at.invalid("undeclared ghost update"));
    }
    Ok(())
}

pub(crate) fn check(
    k: &mut Kernel<'_>,
    subjects: &[Procedure],
    proofs: &[Induction],
    index: usize,
    mut owners: Option<&mut [bool]>,
) -> Result<()> {
    let (p, d) = (&subjects[index], &proofs[index]);
    let cuts = graph(k, p, d)?;
    entry(k, p, d)?;
    for block in &p.original.blocks {
        if let Terminator::Call { site, .. } = &block.term {
            site.check(k, p, index, &block.updates)?;
        }
    }
    let mut exits = 0;
    let trace = k.derivation();
    let mut scopes = k.budget.reserve(d.phases.len(), k.at)?;
    let tuples = trace.is_some_and(|t| t.phases.iter().any(|q| !q.rank.is_empty()));
    // A ranked symbolic segment may have several original blocks. An empty
    // tuple at a non-entry, non-cut phase denotes an in-flight continuation,
    // never a new induction hypothesis. It must have one forward incoming
    // edge, the exact post-state, and no new variables, facts or rank. The
    // sequent (including opened calls) and source rank stay live to the cut.
    // Product scheduling has its own phase scopes; do not mix the rules.
    let continuation = |i: usize| {
        tuples
            && p.progress == Progress::Ranked
            && i != 0
            && !cuts[d.phases[i].block as usize]
            && trace.is_some_and(|t| t.phases[i].rank.is_empty())
    };
    let mut pending = k.budget.reserve(d.phases.len(), k.at)?;
    let mut openings = k.budget.reserve(d.phases.len(), k.at)?;
    for _ in &d.phases {
        pending.push(None);
        openings.push(std::cell::OnceCell::new());
    }
    for (i, phase) in d.phases.iter().enumerate() {
        phase.entry_env.shape(k, p)?;
        if let Some(owners) = &mut owners {
            let info = trace.map(|t| &t.phases[i]);
            if info.is_some_and(|q| {
                (i == 0 && !q.universal.is_empty())
                    || (q.sample.is_some() && !cuts[phase.block as usize])
            }) {
                return Err(k.at.invalid("uninitiated universal or sample outside cut"));
            }
            if continuation(i) {
                let q = info.ok_or_else(|| k.at.invalid("missing continuation"))?;
                if k.profile.is_some_and(|s| s.product.is_some())
                    || phase.invariant.is_some()
                    || phase.rank.is_some()
                    || !q.universal.is_empty()
                    || q.sample.is_some()
                    || q.arms.len() != phase.outgoing.len()
                    || q.stream.is_some() != k.spec().is_some_and(|s| s.stream.is_some())
                {
                    return Err(k.at.invalid("new hypothesis or rank in a continuation"));
                }
                scopes.push(Vec::new());
                continue;
            }
            let pairs = symbolic::phase_scope(k, phase, info)?;
            for &(id, _) in &pairs {
                let claimed = owners
                    .get_mut(id.0 as usize)
                    .ok_or_else(|| k.at.invalid("unknown phase-local declaration"))?;
                if std::mem::replace(claimed, true) {
                    return Err(k.at.invalid("shared phase-local declaration"));
                }
            }
            scopes.push(pairs);
        }
        if (p.progress == Progress::Ranked && !tuples) != phase.rank.is_some() {
            return Err(k.at.invalid("rank definedness"));
        }
        if let Some(r) = phase.rank {
            k.width(r.measure)?;
        }
        if let Some(inv) = phase.invariant
            && k.expr(inv)?.sort != Sort::Bool
        {
            return Err(k.at.invalid("invariant sort"));
        }
    }
    let cursors = k.host_cursors(p, d)?;
    for (phase_index, phase) in d.phases.iter().enumerate() {
        k.at = ErrorLocation::record(Section::Statement, phase_index);
        let block = &p.original.blocks[phase.block as usize];
        if phase.outgoing.len() != block.term.edges().count().max(1) {
            return Err(k.at.invalid("missing original edge"));
        }
        let info = trace.map(|t| &t.phases[phase_index]);
        let pairs = scopes.get(phase_index).map_or(&[][..], Vec::as_slice);
        let (origin, mut source) = if continuation(phase_index) {
            let (origin, mut seq): (usize, Sequent<'_>) = pending[phase_index]
                .take()
                .ok_or_else(|| k.at.invalid("missing continuation edge"))?;
            let q = info.ok_or_else(|| k.at.invalid("missing continuation sequent"))?;
            k.scoped(symbolic::slots(phase, info), &seq.visible, true)?;
            seq.instantiate(k, &q.instances)?;
            (origin, seq)
        } else {
            let source = symbolic::start(k, p, phase, info, pairs)?;
            if let Some(q) = info {
                product::defined(k, &q.rank, &source.facts)?;
            }
            (phase_index, source)
        };
        let mut after = phase.entry_env.copy(k)?;
        k.execute(
            p,
            &mut after,
            block,
            phase,
            cursors.get(phase_index).copied().unwrap_or(0),
            &mut source,
        )?;
        for (i, arm) in phase.outgoing.iter().enumerate() {
            let edge = block.term.edges().nth(i);
            if i != arm.ordinal as usize || arm.target != edge.map(|e| e.block) {
                return Err(k.at.invalid("wrong edge ordinal or target"));
            }
            let mut env = after.copy(k)?;
            let mut seq = source.branch(k)?;
            let extra = info.map(|q| &q.arms[i]);
            let mut blocked = false;
            if let Terminator::Branch { condition, .. } = block.term {
                let cond = k.operand(&env, condition)?;
                if k.width(cond)? != 1 {
                    return Err(k.at.invalid("branch width"));
                }
                if let Some(guard) = arm.guard {
                    let g = k.expr(guard)?;
                    if g.op != Op::Eq
                        || g.args[0] != cond
                        || k.number(g.args[1], 1)? != u64::from(i == 0)
                    {
                        return Err(k.at.invalid("wrong arm guard"));
                    }
                    if owners.is_some() {
                        k.scoped([guard], &seq.visible, true)?;
                    }
                    seq.add(k, guard)?;
                } else {
                    blocked = (k.number(cond, 1)? != 0) != (i == 0);
                }
            } else if arm.guard.is_some() {
                return Err(k.at.invalid("invented guard"));
            }
            if let Some(e) = edge {
                let params = &p.original.blocks[e.block as usize].params;
                if e.args.len() != params.len() || e.args.len() != arm.arguments.len() {
                    return Err(k.at.invalid("argument arity"));
                }
                for ((&arg, &x), &b) in e.args.iter().zip(&arm.arguments).zip(params) {
                    k.budget.charge(32, k.at)?;
                    if k.operand(&after, arg)? != x {
                        return Err(k.at.invalid("successor argument order"));
                    }
                    k.bind(&mut env, b, x)?;
                }
            } else if !arm.arguments.is_empty() {
                return Err(k.at.invalid("terminal edge arguments"));
            }
            if let Conclusion::Unreachable(proof) = arm.conclusion {
                if !arm.consume.is_empty()
                    || arm.call.is_some()
                    || !arm.ghosts.is_empty()
                    || extra.is_some_and(|x| x != &ArmProof::default())
                {
                    return Err(k.at.invalid("effects on excluded edge"));
                }
                if proof == Evidence::Direct && blocked {
                    continue;
                }
                if let Evidence::Core(id) = proof
                    && let Judgment::Refutation { formula } = *k.proof(id)?
                    && (seq.facts.contains(&formula)
                        || (k.expr(formula)?.op == Op::And && k.expr(formula)?.args == seq.facts))
                {
                    continue;
                }
                return Err(k.at.invalid("unproved failure obligation"));
            }
            if blocked {
                return Err(k.at.invalid("false enabled edge"));
            }
            updates(k, p, block, phase, arm, &mut env)?;
            crate::monitor::advance(k, p, &mut env, &arm.consume)?;
            if let Terminator::Call { .. } = block.term {
                let application = arm
                    .call
                    .as_ref()
                    .ok_or_else(|| k.at.invalid("missing call"))?;
                if k.ram().is_some() {
                    let call = extra
                        .and_then(|a| a.call.as_ref())
                        .ok_or_else(|| k.at.invalid("missing relational application"))?;
                    let opened = call.apply(
                        k,
                        &subjects[..index],
                        p,
                        &block.term,
                        phase_index,
                        application,
                        &after,
                        &mut env,
                        &mut seq,
                    )?;
                    openings[phase_index]
                        .set(opened)
                        .map_err(|_| k.at.invalid("duplicate call opening"))?;
                    call.open(
                        k,
                        application.callee as usize,
                        openings[phase_index].get().expect("just installed"),
                        &mut seq,
                    )?;
                } else {
                    if extra.is_some_and(|a| a.call.is_some()) {
                        return Err(k.at.invalid("relational application without array RAM"));
                    }
                    crate::call::apply(
                        k,
                        &subjects[..index],
                        &proofs[..index],
                        p,
                        &block.term,
                        phase_index,
                        application,
                        &after,
                        &mut env,
                        &seq.facts,
                    )?;
                }
            } else if arm.call.is_some() || extra.is_some_and(|a| a.call.is_some()) {
                return Err(k.at.invalid("spurious invocation"));
            }
            if let (Some(t), Some(q), Some(a)) = (trace, info, extra) {
                crate::monitor::stream(k, p, &env, t, q, a, &arm.conclusion, &seq.facts)?;
            }
            match &arm.conclusion {
                Conclusion::Next {
                    phase: to,
                    bindings,
                    invariant,
                    descent,
                } => {
                    let target = &d.phases[*to as usize];
                    if Some(target.block) != arm.target {
                        return Err(k.at.invalid("wrong successor phase"));
                    }
                    if continuation(*to as usize) {
                        let a = extra.ok_or_else(|| k.at.invalid("missing continuation proof"))?;
                        k.budget.charge(
                            env.ssa.len() + env.regs.len() + env.ghosts.len() + env.memory.len(),
                            k.at,
                        )?;
                        if *to as usize <= phase_index
                            || env != target.entry_env
                            || !bindings.is_empty()
                            || invariant.is_some()
                            || descent.is_some()
                            || !a.universal.is_empty()
                            || !a.rank.is_empty()
                            || a.ensures.is_some()
                            || a.returned.is_some()
                            || a.frame.is_some()
                            || pending[*to as usize].is_some()
                        {
                            return Err(k.at.invalid("changed or merged continuation"));
                        }
                        pending[*to as usize] = Some((origin, seq));
                        continue;
                    }
                    k.preserve(&env, &target.entry_env, bindings)?;
                    match (target.invariant, *invariant) {
                        (None, None) => (),
                        (Some(template), Some((image, proof))) => {
                            k.instance(template, image, bindings)?;
                            k.establish(image, proof, &seq.facts)?;
                        }
                        _ => return Err(k.at.invalid("missing preservation obligation")),
                    }
                    if owners.is_some() {
                        if !bindings
                            .iter()
                            .map(|x| x.0)
                            .eq(scopes[*to as usize].iter().map(|x| x.0))
                        {
                            return Err(k.at.invalid("bindings outside successor scope"));
                        }
                        k.scoped(bindings.iter().map(|x| x.1), &seq.visible, true)?;
                    }
                    if let (Some(t), Some(a)) = (trace, extra) {
                        if a.returned.is_some() || a.ensures.is_some() || a.frame.is_some() {
                            return Err(k.at.invalid("terminal evidence on an internal edge"));
                        }
                        let next = &t.phases[*to as usize];
                        seq.prove(k, &next.universal, bindings, &a.universal)?;
                        if tuples {
                            let q = &t.phases[origin];
                            let mut grade = p.progress;
                            if grade == Progress::Ranked
                                && descent.is_none()
                                && !cuts[target.block as usize]
                            {
                                for (x, &y) in q.rank.iter().zip(&a.rank) {
                                    if !k.same_rank(x.value, y)? {
                                        return Err(k.at.invalid("changed in-flight rank"));
                                    }
                                }
                                grade = Progress::Matched;
                            }
                            product::transition(
                                k, &q.rank, &next.rank, &a.rank, bindings, *descent, grade,
                                &seq.facts,
                            )?;
                        } else if !a.rank.is_empty() {
                            return Err(k.at.invalid("unexpected tuple image"));
                        }
                    }
                    if !tuples {
                        k.descend(phase.rank, target.rank, bindings, *descent, &seq.facts)?;
                    }
                }
                Conclusion::Exit(evidence) => {
                    exit(k, p, d, &env, block, evidence, &seq.facts)?;
                    if let Some(a) = extra {
                        crate::call::terminal(k, p, &env, &block.term, a, &mut seq)?;
                    }
                    exits += 1;
                }
                Conclusion::Unreachable(_) => return Err(k.at.invalid("inconsistent failure")),
            }
        }
    }
    if exits == 0 && (k.symbolic || p.progress == Progress::Ranked || d.summary.is_some()) {
        return Err(k.at.invalid("no checked exit"));
    }
    Ok(())
}
