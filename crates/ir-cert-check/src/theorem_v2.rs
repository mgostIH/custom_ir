//! Portable theorems over an externally selected, verified original SSA body.
//! A statement is a prefix of the raw arena. Proof-only expressions may extend
//! it, never change the meaning of an input, literal, reference or observation.
//! The certificate is not an executable invocation or elimination capability.
use crate::error::{ErrorLocation, Result};
use crate::induction::{Induction, Procedure, Progress};
use crate::machine::canonical;
use crate::{
    Certificate, CheckerBudget, CheckerLimits, ContextId, ContextNode, Declaration, Expr, ExprId,
    Judgment, JudgmentChecker, Op, Ownership, ProofId, ProofNode, Section, Sort, TypedDag,
};

pub const PROFILE: &str = "custom-ir-theorem-cert-v2";

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Goal {
    Equation { left: ExprId, right: ExprId },
    Procedure(u32),
    Simulation { left: u32, right: u32 },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Problem {
    pub declarations: Vec<Declaration>,
    pub expressions: Vec<Expr>,
    pub subjects: Vec<Procedure>,
    pub goal: Goal,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Artifact {
    pub problem: Problem,
    pub extension: Vec<Expr>,
    pub contexts: Vec<ContextNode>,
    pub proofs: Vec<ProofNode>,
    pub inductions: Vec<Induction>,
    pub equation: Option<ProofId>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Evidence {
    Direct,
    Core(ProofId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Grade {
    Mathematical,
    SuppliedIr,
    /// Decoding, linking the original CFG to the indicated image/mapping,
    /// ABI selection and immutable instruction fetch are trusted, not proved.
    LiftedIr,
}

#[derive(Debug)]
pub struct Verified {
    grade: Grade,
    symbolic_ram: bool,
    termination: Option<Progress>,
    budget: CheckerBudget,
}

impl Verified {
    pub fn grade(&self) -> Grade {
        self.grade
    }
    pub fn progress(&self) -> Option<Progress> {
        self.termination
    }
    pub fn budget(&self) -> &CheckerBudget {
        &self.budget
    }
    pub fn trusted_assumptions(&self) -> &'static [&'static str] {
        const fn assumptions(ram: &'static str) -> [&'static str; 5] {
            [
                "external verified original SSA",
                ram,
                "image mapping and lossless lifting",
                "fixed decoded instruction fetch",
                "ABI and call/return linkage",
            ]
        }
        const FLAT: [&str; 5] = assumptions("flat byte RAM");
        const ARRAY: [&str; 5] = assumptions("symbolic array RAM");
        let trusted = if self.symbolic_ram { &ARRAY } else { &FLAT };
        match self.grade {
            Grade::Mathematical => &[],
            Grade::SuppliedIr => &trusted[..2],
            Grade::LiftedIr => trusted,
        }
    }
}

pub(crate) struct Kernel<'a> {
    pub core: &'a Certificate,
    pub budget: &'a mut CheckerBudget,
    pub at: ErrorLocation,
    pub prefix: usize,
    pub symbolic: bool,
    pub profile: Option<crate::theorem_v3::Profile<'a>>,
    pub subject: usize,
    pub contract: Option<&'a crate::machine::MachineContract>,
    pub faults: &'a [crate::machine::FaultProof],
    pub events: Vec<bool>,
    // Immutable inputs and the expressions depending only on them.
    immutable: Vec<bool>,
}

impl<'a> Kernel<'a> {
    pub fn expr(&self, x: ExprId) -> Result<&'a Expr> {
        self.core
            .expressions
            .get(x.0 as usize)
            .ok_or_else(|| self.at.malformed("unknown term"))
    }
    pub fn width(&self, x: ExprId) -> Result<u16> {
        if let Sort::Bv(w) = self.expr(x)?.sort {
            return Ok(w.get());
        }
        Err(self.at.invalid("expected a machine bit-vector"))
    }
    pub fn input(&self, x: ExprId) -> Result<()> {
        if x.0 as usize >= self.prefix || !self.immutable[x.0 as usize] {
            return Err(self.at.invalid("statement uses a local or proof-only term"));
        }
        Ok(())
    }
    pub fn fixed(&self, x: ExprId) -> Result<()> {
        if self.immutable.get(x.0 as usize) != Some(&true) {
            return Err(self.at.invalid("non-global term in summary"));
        }
        Ok(())
    }
    pub fn proof(&self, id: ProofId) -> Result<&'a Judgment> {
        self.core
            .proofs
            .get(id.0 as usize)
            .map(|p| &p.conclusion)
            .ok_or_else(|| self.at.invalid("missing local evidence"))
    }
    pub fn literal(&self, x: ExprId) -> Result<&'a crate::CheckedBitVector> {
        let Op::Bits(bits) = &self.expr(x)?.op else {
            return Err(self.at.invalid("expected closed machine word"));
        };
        if !self.symbolic && bits.width().get() > 128 {
            return Err(self.at.invalid("word exceeds finite profile"));
        }
        Ok(bits)
    }
    pub fn number(&self, x: ExprId, width: u16) -> Result<u64> {
        if width > 64 || self.width(x)? != width {
            return Err(self.at.invalid("address or control width"));
        }
        let mut bytes = [0; 8];
        let value = self.literal(x)?.little_endian();
        bytes[..value.len()].copy_from_slice(value);
        Ok(u64::from_le_bytes(bytes))
    }
    pub fn same(&mut self, a: ExprId, b: ExprId) -> Result<bool> {
        let (x, y) = (self.expr(a)?, self.expr(b)?);
        if a == b {
            return Ok(true);
        }
        let Op::Bits(bits) = &x.op else {
            return Ok(false);
        };
        self.budget.charge(bits.little_endian().len(), self.at)?;
        Ok((self.symbolic || bits.width().get() <= 128) && x == y)
    }
    // The core proof is valid in its own lexical context. Only assumptions
    // justified by THIS source invariant, requested domain and arm may escape.
    fn context(&mut self, mut id: ContextId, allowed: &[ExprId]) -> Result<()> {
        while id != ContextId(0) {
            self.budget.charge(1 + allowed.len(), self.at)?;
            let Some(ContextNode::Assume {
                parent,
                proposition,
            }) = self.core.contexts.get(id.0 as usize)
            else {
                return Err(self.at.invalid("unexpected local or witness context"));
            };
            if !allowed.contains(proposition) {
                return Err(self.at.invalid("foreign assumption"));
            }
            id = *parent;
        }
        Ok(())
    }
    pub fn equal(
        &mut self,
        a: ExprId,
        b: ExprId,
        evidence: Evidence,
        allowed: &[ExprId],
    ) -> Result<()> {
        self.budget.charge(1, self.at)?;
        match evidence {
            Evidence::Direct if self.same(a, b)? => return Ok(()),
            Evidence::Direct => (),
            Evidence::Core(p) => {
                if let Judgment::TermEq { ctx, lhs, rhs } = *self.proof(p)?
                    && [lhs, rhs] == [a, b]
                {
                    return self.context(ctx, allowed);
                }
                if let Judgment::Refutation { formula } = *self.proof(p)? {
                    let neg = self.negated(formula, allowed)?;
                    let eq = self.expr(neg)?;
                    if eq.op == Op::Eq && eq.args == [a, b] {
                        return Ok(());
                    }
                }
            }
        }
        Err(self.at.invalid("evidence for a different equation"))
    }
    pub(crate) fn negated(&mut self, formula: ExprId, allowed: &[ExprId]) -> Result<ExprId> {
        let mut f = self.expr(formula)?;
        if f.op == Op::And {
            self.budget
                .charge(f.args.len().saturating_mul(1 + allowed.len()), self.at)?;
            let Some((last, premises)) = f.args.split_last() else {
                return Err(self.at.invalid("empty refutation"));
            };
            if !premises.iter().all(|p| allowed.contains(p)) {
                return Err(self.at.invalid("foreign refutation assumption"));
            }
            f = self.expr(*last)?;
        }
        if f.op != Op::Not {
            return Err(self.at.invalid("expected refuted negation"));
        }
        Ok(f.args[0])
    }
    pub fn establish(&mut self, prop: ExprId, proof: Evidence, allowed: &[ExprId]) -> Result<()> {
        let node = self.expr(prop)?;
        if node.sort != Sort::Bool {
            return Err(self.at.invalid("expected proposition"));
        }
        match proof {
            Evidence::Direct if node.op == Op::Bool(true) || allowed.contains(&prop) => {
                return Ok(());
            }
            Evidence::Direct => (),
            Evidence::Core(id) => {
                if let Judgment::TermEq { ctx, lhs, rhs } = *self.proof(id)?
                    && ((lhs == prop && self.expr(rhs)?.op == Op::Bool(true))
                        || (node.op == Op::Eq && node.args == [lhs, rhs]))
                {
                    return self.context(ctx, allowed);
                }
                if let Judgment::Refutation { formula } = *self.proof(id)?
                    && self.negated(formula, allowed)? == prop
                {
                    return Ok(());
                }
            }
        }
        Err(self.at.invalid("unproved proposition"))
    }
}

/// The caller supplies canonical expected-problem bytes independently. No API
/// derives that authority from the certificate's self-description.
pub fn verify(expected: &[u8], bytes: &[u8], limits: CheckerLimits) -> Result<Verified> {
    let mut budget = CheckerBudget::new(limits);
    let artifact = crate::wire::theorem_v2::decode_expected(expected, bytes, &mut budget)?;
    check(artifact, None, expected.len(), budget)
}

pub(crate) fn check(
    artifact: Artifact,
    symbolic: Option<crate::theorem_v3::Profile<'_>>,
    statement_bytes: usize,
    mut budget: CheckerBudget,
) -> Result<Verified> {
    let Artifact {
        problem,
        extension,
        contexts,
        proofs,
        inductions,
        equation,
    } = artifact;
    let Problem {
        declarations,
        mut expressions,
        subjects,
        goal,
    } = problem;
    let at = ErrorLocation::new(Section::Statement);
    let prefix = expressions.len();
    if !extension.is_empty() {
        let mut all = budget.reserve(
            prefix
                .checked_add(extension.len())
                .ok_or_else(|| at.exceeded("expression count"))?,
            at,
        )?;
        all.append(&mut expressions);
        all.extend(extension);
        expressions = all;
    }
    let core = Certificate {
        declarations,
        expressions,
        contexts,
        proofs,
    };
    if core.proofs.is_empty() {
        TypedDag::check(&core.declarations, &core.expressions, &mut budget)?;
        if core.contexts != [ContextNode::Root] {
            return Err(at.invalid("unproved contexts"));
        }
    } else {
        JudgmentChecker::check_profile(&core, symbolic.as_ref().map(|p| p.lrat), &mut budget)?;
    }
    let mut immutable = budget.reserve(core.expressions.len(), at)?;
    for node in &core.expressions {
        budget.charge(node.args.len(), at)?;
        immutable.push(if let Op::Var(d) = node.op {
            core.declarations[d.0 as usize].ownership == Ownership::ImmutableFormal
        } else {
            node.args.iter().all(|x| immutable[x.0 as usize])
        });
    }
    let mut k = Kernel {
        core: &core,
        budget: &mut budget,
        at,
        prefix,
        symbolic: symbolic.is_some(),
        profile: symbolic,
        subject: 0,
        contract: None,
        faults: symbolic.as_ref().map_or(&[], |p| p.faults),
        events: Vec::new(),
        immutable,
    };
    if subjects.len() != inductions.len() {
        return Err(at.invalid("missing procedure derivation"));
    }
    // A product combines facts from independently checked projections.
    // Their phase variables must be disjoint even without a contract table.
    let mut owners = symbolic
        .filter(|s| !s.derivations.is_empty() || s.product.is_some())
        .map(|_| k.budget.filled(core.declarations.len(), false, at))
        .transpose()?;
    let mut grade = Grade::Mathematical;
    let mut symbolic_ram = false;
    for (i, p) in subjects.iter().enumerate() {
        k.at = ErrorLocation::record(Section::Statement, i);
        if let Some(image) = &p.original.image {
            k.budget.charge(p.cells.len(), k.at)?;
            if image.bytes.is_empty()
                || image
                    .base
                    .checked_add(image.bytes.len() as u64 - 1)
                    .is_none_or(|end| !canonical(end))
                || !canonical(image.base)
                || !canonical(p.original.pc)
                || p.cells.iter().any(|c| !canonical(c.address))
                || p.original.pc < image.base
                || p.original.pc - image.base >= image.bytes.len() as u64
            {
                return Err(k.at.invalid("missing lifting subject or mapping"));
            }
            grade = Grade::LiftedIr;
        } else if grade == Grade::Mathematical {
            grade = Grade::SuppliedIr;
        }
        k.subject = i;
        k.contract = symbolic.as_ref().map(|s| &s.machines[i]);
        symbolic_ram |= k.ram().is_some();
        crate::induction::check(&mut k, &subjects, &inductions, i, owners.as_deref_mut())?;
    }
    if !k.faults.is_empty() {
        return Err(at.invalid("extra transfer safety evidence"));
    }
    let subject = |i: u32| {
        subjects
            .get(i as usize)
            .ok_or_else(|| at.invalid("missing root subject"))
    };
    // A disconnected theorem (in particular, a machine theorem next to
    // an unrelated supplied-IR root) cannot raise the grade of the root.
    let roots = match goal {
        Goal::Equation { .. } => [None, None],
        Goal::Procedure(i) => [Some(i), None],
        Goal::Simulation { left, right } => {
            if left == right {
                return Err(at.invalid("simulation requires distinct subjects"));
            }
            [Some(left), Some(right)]
        }
    };
    let mut used = k.budget.filled(subjects.len(), false, at)?;
    for id in roots.into_iter().flatten() {
        *used
            .get_mut(id as usize)
            .ok_or_else(|| at.invalid("missing composition root"))? = true;
    }
    for (i, d) in inductions.iter().enumerate().rev() {
        if !used[i] {
            return Err(at.invalid("unrelated subject outside theorem closure"));
        }
        k.budget.charge(d.phases.len().saturating_mul(2), at)?;
        for phase in &d.phases {
            for arm in &phase.outgoing {
                if let Some(call) = &arm.call {
                    // apply() already checked strict topological order.
                    used[call.callee as usize] = true;
                }
            }
        }
    }
    if let Some(product) = symbolic.and_then(|s| s.product) {
        let Goal::Simulation { left, right } = goal else {
            return Err(at.invalid("product requires two composition roots"));
        };
        crate::induction::product(
            &mut k,
            [subject(left)?, subject(right)?],
            [&inductions[left as usize], &inductions[right as usize]],
            [left, right].map(|i| symbolic.and_then(|s| s.derivations.get(i as usize))),
            product,
        )?;
    }
    let termination = match (goal, equation) {
        (Goal::Equation { left, right }, Some(id)) if subjects.is_empty() => {
            k.input(left)?;
            k.input(right)?;
            // A raw Boolean VC is the equation F = false. Preserve the
            // original root rather than manufacturing a second negation.
            if !(k.symbolic
                && k.expr(right)?.op == Op::Bool(false)
                && *k.proof(id)? == (Judgment::Refutation { formula: left }))
            {
                k.equal(left, right, Evidence::Core(id), &[])?;
            }
            None
        }
        (Goal::Procedure(i), None) => Some(subject(i)?.progress),
        (Goal::Simulation { left, right }, None) => Some(crate::monitor::composition(
            &mut k,
            &subjects,
            left as usize,
            right as usize,
        )?),
        _ => return Err(at.invalid("wrong final theorem composition")),
    };
    k.at = at;
    crate::call::check_targets(
        &mut k,
        &subjects,
        roots,
        &mut used,
        statement_bytes,
        symbolic.map(|p| p.namespaces),
    )?;
    Ok(Verified {
        grade,
        symbolic_ram,
        termination,
        budget,
    })
}
