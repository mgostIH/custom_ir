//! Logical directions are types of judgments, not flags on a rewrite. In
//! particular, no equality rule consumes a whole-formula SAT reduction.
mod local;
pub mod word;
use crate::context::{ROOT, establishes};
use crate::error::{ErrorLocation, Result, Section};
use crate::{
    Certificate, CheckerBudget, ContextId, ContextNode, ContextTree, DeclId, Expr, ExprId, Op,
    Ownership, Sort, TypedDag,
};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ProofId(pub u32);

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Judgment {
    TermEq {
        ctx: ContextId,
        lhs: ExprId,
        rhs: ExprId,
    },
    CondEq {
        ctx: ContextId,
        guard: ExprId,
        lhs: ExprId,
        rhs: ExprId,
    },
    Implies {
        ctx: ContextId,
        premise: ExprId,
        conclusion: ExprId,
    },
    DefExt {
        from: ExprId,
        to: ExprId,
        fresh: DeclId,
    },
    ProjExt {
        from: ExprId,
        to: ExprId,
        preserved: Vec<DeclId>,
    },
    SatPreserving {
        from: ExprId,
        to: ExprId,
    },
    Refutation {
        formula: ExprId,
    },
}

impl Judgment {
    fn context(&self) -> Option<ContextId> {
        match *self {
            Self::TermEq { ctx, .. } | Self::CondEq { ctx, .. } | Self::Implies { ctx, .. } => {
                Some(ctx)
            }
            Self::DefExt { .. }
            | Self::ProjExt { .. }
            | Self::SatPreserving { .. }
            | Self::Refutation { .. } => None,
        }
    }
}

/// Zero-based occurrence indices, not expression IDs. A complete cover
/// refutes `And(domain, premises..., Or(violations...))`. Each partition's
/// proof must refute that very domain, the selected premises and violations.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Partition {
    pub premises: Vec<u32>,
    pub violations: Vec<u32>,
    pub proof: ProofId,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Rule {
    Assumption(ContextId),
    Weaken(ProofId),
    Refl,
    Sym(ProofId),
    Trans(ProofId, ProofId),
    Congruence(Vec<ProofId>),
    AndIntro(ProofId, ProofId),
    AndElim(ProofId),
    ImpIntro(ProofId),
    ImpElim(ProofId, ProofId),
    CondIntro(ProofId),
    CondElim(ProofId, ProofId),
    Cases(ProofId, ProofId),
    Instantiate {
        proof: ProofId,
        bindings: Vec<(DeclId, ExprId)>,
    },
    ReadOverWrite(ProofId),
    CloseWitness(ProofId),
    Define,
    Project,
    Reduce(ProofId),
    Compose(ProofId, ProofId),
    RefuteFalse,
    Contradiction(ProofId),
    Refute(ProofId, ProofId),
    Affine(crate::gf2::AffineEquality),
    Algebraic(crate::exchange::Algebraic),
    Array(crate::array::ArrayRule),
    BooleanRefutation(crate::circuit::BooleanRefutation),
    WeakenConjuncts(Vec<u32>),
    CompleteCover(Vec<Partition>),
    /// v3: a closed scalar operation, boolean identity or literal RAM read.
    Fold,
    /// v3: prove the ordered, distinct, non-assumed leaves of a conjunction.
    Conjuncts(Vec<ProofId>),
    /// v3: model-preserving replacement using a source conjunct (None)
    /// or a proved equality in exactly this sequent (Some). When the
    /// negative goal is an implication its antecedent is a further fact
    /// of every countermodel. Never grants the converse direction.
    Substitute(Vec<(ExprId, ExprId, Option<ProofId>)>),
    /// v3: a closed proof of `not(a == b)` being impossible implies a == b.
    ByRefutation(ProofId),
    /// v3: open the antecedent of a negated implication in its own sequent.
    Discharge(ProofId),
    /// v3 only. Split precisely the designated outer And, never its children.
    Slr1 {
        split_top_and: bool,
        bytes: Vec<u8>,
    },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProofNode {
    pub conclusion: Judgment,
    pub rule: Rule,
}

pub struct JudgmentChecker<'a> {
    dag: TypedDag<'a>,
    tree: ContextTree<'a>,
    prior: &'a [ProofNode],
    profile: Option<crate::slr1::LratProfile>,
    at: ErrorLocation,
}

impl<'a> JudgmentChecker<'a> {
    /// Check internal derivability only. Use `verify` for external claims.
    pub fn check(certificate: &'a Certificate, budget: &mut CheckerBudget) -> Result<()> {
        Self::check_profile(certificate, None, budget)
    }

    pub(crate) fn check_profile(
        certificate: &'a Certificate,
        profile: Option<crate::slr1::LratProfile>,
        budget: &mut CheckerBudget,
    ) -> Result<()> {
        let at = ErrorLocation::new(Section::Proofs);
        let proofs = &certificate.proofs;
        let root = proofs
            .last()
            .ok_or_else(|| at.malformed("missing proof root"))?;
        if proofs.len() > budget.limits.max_proofs {
            return Err(at.exceeded("proof limit"));
        }
        budget.charge(proofs.len(), at)?;
        let dag = TypedDag::check(&certificate.declarations, &certificate.expressions, budget)?;
        let tree = ContextTree::check(&dag, &certificate.contexts, proofs, budget)?;
        let mut checker = Self {
            dag,
            tree,
            prior: &[],
            profile,
            at,
        };
        for (i, node) in proofs.iter().enumerate() {
            checker.at = ErrorLocation::record(Section::Proofs, i);
            checker.prior = &proofs[..i];
            checker.validate(&node.conclusion, budget)?;
            if !checker.rule(&node.conclusion, &node.rule, budget)? {
                return Err(checker.at.invalid("rule does not justify this conclusion"));
            }
        }
        if root
            .conclusion
            .context()
            .is_some_and(|c| checker.tree.inside_witness(c))
        {
            return Err(checker.at.invalid("root has an open witness"));
        }
        Ok(())
    }

    fn proof(&self, id: ProofId) -> Result<&Judgment> {
        self.prior
            .get(id.0 as usize)
            .map(|p| &p.conclusion)
            .ok_or_else(|| self.at.malformed("forward or self proof reference"))
    }

    fn expr(&self, id: ExprId) -> Result<&Expr> {
        self.dag.expr(id, self.at)
    }

    fn formula(&self, id: ExprId, ctx: ContextId) -> Result<()> {
        self.tree.visible(id, ctx, self.at)?;
        if self.expr(id)?.sort != Sort::Bool {
            return Err(self.at.malformed("expected Boolean formula"));
        }
        Ok(())
    }

    fn validate(&self, judgment: &Judgment, budget: &mut CheckerBudget) -> Result<()> {
        use Judgment::*;
        if let Some(ctx) = judgment.context() {
            self.tree.available(ctx, self.prior.len(), self.at)?;
        }
        match judgment {
            &TermEq { ctx, lhs, rhs } | &CondEq { ctx, lhs, rhs, .. } => {
                if let CondEq { guard, .. } = *judgment {
                    self.formula(guard, ctx)?;
                }
                self.tree.visible(lhs, ctx, self.at)?;
                self.tree.visible(rhs, ctx, self.at)?;
                if self.expr(lhs)?.sort != self.expr(rhs)?.sort {
                    return Err(self.at.malformed("equality sort mismatch"));
                }
            }
            &Implies {
                ctx,
                premise,
                conclusion,
            } => {
                self.formula(premise, ctx)?;
                self.formula(conclusion, ctx)?;
            }
            &DefExt { from, to, fresh } => {
                self.formula(from, ROOT)?;
                // The only non-global occurrence allowed here is the newly
                // bound witness in the LHS of its defining equality.
                let target = self.expr(to)?;
                if !matches!(
                    self.dag.decl(fresh, self.at)?.ownership,
                    Ownership::Auxiliary | Ownership::Witness
                ) || target.op != Op::And
                    || target.args.len() != 2
                    || target.args[0] != from
                {
                    return Err(self.at.invalid("expected fresh definitional extension"));
                }
                let def = self.expr(target.args[1])?;
                if def.op != Op::Eq || self.expr(def.args[0])?.op != Op::Var(fresh) {
                    return Err(self.at.invalid("expected fresh symbol on the left"));
                }
                self.tree.visible(def.args[1], ROOT, self.at)?;
                self.dag
                    .fresh(fresh, [from, def.args[1]], budget, self.at)?;
            }
            ProjExt {
                from,
                to,
                preserved,
            } => {
                self.formula(*from, ROOT)?;
                self.formula(*to, ROOT)?;
                budget.charge(preserved.len(), self.at)?;
                let mut last = None;
                for &d in preserved {
                    if last >= Some(d)
                        || matches!(
                            self.dag.decl(d, self.at)?.ownership,
                            Ownership::Local | Ownership::Witness
                        )
                    {
                        return Err(self
                            .at
                            .invalid("preserved set must be ordered, unique and global"));
                    }
                    last = Some(d);
                }
            }
            &SatPreserving { from, to } => {
                self.formula(from, ROOT)?;
                self.formula(to, ROOT)?;
            }
            &Refutation { formula } => self.formula(formula, ROOT)?,
        }
        Ok(())
    }

    fn equality(&self, id: ProofId, ctx: ContextId) -> Result<[ExprId; 2]> {
        if let Judgment::TermEq {
            ctx: source,
            lhs,
            rhs,
        } = *self.proof(id)?
            && self.tree.is_ancestor(source, ctx)
        {
            return Ok([lhs, rhs]);
        }
        Err(self
            .at
            .invalid("expected an unconditional equality from an ancestor"))
    }

    fn proves(&self, id: ProofId, ctx: ContextId, proposition: ExprId) -> Result<bool> {
        let [lhs, rhs] = self.equality(id, ctx)?;
        establishes(&self.dag, proposition, lhs, rhs, self.at)
    }

    // Discharge exactly one assumption, never a descendant's additional facts.
    fn branch(&self, id: ProofId, ctx: ContextId) -> Result<(ExprId, [ExprId; 2])> {
        if let Judgment::TermEq {
            ctx: child,
            lhs,
            rhs,
        } = *self.proof(id)?
            && let ContextNode::Assume {
                parent,
                proposition,
            } = self.tree.nodes[child.0 as usize]
            && parent == ctx
        {
            return Ok((proposition, [lhs, rhs]));
        }
        Err(self.at.invalid("expected direct assumption branch"))
    }

    fn assumption(
        &self,
        source: ContextId,
        ctx: ContextId,
        lhs: ExprId,
        rhs: ExprId,
    ) -> Result<bool> {
        if !self.tree.is_ancestor(source, ctx) {
            return Err(self.at.invalid("assumption outside lexical scope"));
        }
        let prop = match self.tree.nodes[source.0 as usize] {
            ContextNode::Assume { proposition, .. } | ContextNode::Derived { proposition, .. } => {
                proposition
            }
            ContextNode::OpenWitness { theorem, .. } => {
                // Only the fresh definition, never its arbitrary source formula.
                let Judgment::DefExt { to, .. } = *self.proof(theorem)? else {
                    return Ok(false);
                };
                self.expr(to)?.args[1]
            }
            ContextNode::Root | ContextNode::Introduce { .. } => return Ok(false),
        };
        establishes(&self.dag, prop, lhs, rhs, self.at)
    }

    fn read_over_write(
        &self,
        ctx: ContextId,
        lhs: ExprId,
        rhs: ExprId,
        premise: ProofId,
    ) -> Result<bool> {
        let read = self.expr(lhs)?;
        if read.op != Op::Select {
            return Ok(false);
        }
        let store = self.expr(read.args[0])?;
        if store.op != Op::Store {
            return Ok(false);
        }
        let (array, i, v, j) = (store.args[0], store.args[1], store.args[2], read.args[1]);
        let [a, b] = self.equality(premise, ctx)?;
        if [a, b] == [i, j] {
            return Ok(rhs == v);
        }
        if self.expr(b)?.op != Op::Bool(true) {
            return Ok(false);
        }
        let condition = self.expr(a)?;
        if condition.op == Op::Eq && condition.args == [i, j] {
            return Ok(rhs == v);
        }
        if condition.op != Op::Not {
            return Ok(false);
        }
        let eq = self.expr(condition.args[0])?;
        let miss = self.expr(rhs)?;
        Ok(
            eq.op == Op::Eq
                && eq.args == [i, j]
                && miss.op == Op::Select
                && miss.args == [array, j],
        )
    }

    fn selection(source: &[ExprId], indices: &[u32], actual: &[ExprId]) -> bool {
        indices.len() == actual.len()
            && indices.is_sorted_by(|a, b| a < b)
            && indices
                .iter()
                .zip(actual)
                .all(|(&i, id)| source.get(i as usize) == Some(id))
    }

    fn selected_formula(
        &self,
        source: &[ExprId],
        indices: &[u32],
        actual: ExprId,
        op: Op,
    ) -> Result<bool> {
        let node = self.expr(actual)?;
        Ok(match indices {
            [] => node.op == Op::Bool(op == Op::And),
            [i] => source.get(*i as usize) == Some(&actual),
            _ => node.op == op && Self::selection(source, indices, &node.args),
        })
    }

    fn cover(&self, formula: ExprId, parts: &[Partition], b: &mut CheckerBudget) -> Result<bool> {
        let source = self.expr(formula)?;
        if source.op != Op::And {
            return Ok(false);
        }
        let [domain, premises @ .., bad] = source.args.as_slice() else {
            return Ok(false);
        };
        let violations = self.expr(*bad)?;
        if violations.op != Op::Or {
            return Ok(false);
        }
        let mut covered = b.filled(violations.args.len(), false, self.at)?;
        b.charge(parts.len(), self.at)?;
        for part in parts {
            b.charge(
                part.premises.len().saturating_add(part.violations.len()),
                self.at,
            )?;
            let Judgment::Refutation { formula } = *self.proof(part.proof)? else {
                return Ok(false);
            };
            let sub = self.expr(formula)?;
            let [d, selected @ .., disjunction] = sub.args.as_slice() else {
                return Ok(false);
            };
            if sub.op != Op::And
                || d != domain
                || part.violations.is_empty()
                || !Self::selection(premises, &part.premises, selected)
                || !self.selected_formula(
                    &violations.args,
                    &part.violations,
                    *disjunction,
                    Op::Or,
                )?
            {
                return Ok(false);
            }
            for &i in &part.violations {
                if std::mem::replace(&mut covered[i as usize], true) {
                    return Ok(false);
                }
            }
        }
        Ok(covered.into_iter().all(|v| v))
    }

    fn rule(&self, out: &Judgment, rule: &Rule, budget: &mut CheckerBudget) -> Result<bool> {
        use Judgment::*;
        use Rule::*;
        Ok(match (out, rule) {
            (&TermEq { ctx, lhs, rhs }, &Assumption(source)) => {
                self.assumption(source, ctx, lhs, rhs)?
            }
            (_, &Weaken(p)) => {
                let source = self.proof(p)?;
                match (source, out) {
                    (
                        &TermEq {
                            ctx: a,
                            lhs: x,
                            rhs: y,
                        },
                        &TermEq { ctx, lhs, rhs },
                    ) => self.tree.is_ancestor(a, ctx) && [x, y] == [lhs, rhs],
                    (
                        &CondEq {
                            ctx: a,
                            guard: g,
                            lhs: x,
                            rhs: y,
                        },
                        &CondEq {
                            ctx,
                            guard,
                            lhs,
                            rhs,
                        },
                    ) => self.tree.is_ancestor(a, ctx) && [g, x, y] == [guard, lhs, rhs],
                    (
                        &Implies {
                            ctx: a,
                            premise: x,
                            conclusion: y,
                        },
                        &Implies {
                            ctx,
                            premise,
                            conclusion,
                        },
                    ) => self.tree.is_ancestor(a, ctx) && [x, y] == [premise, conclusion],
                    _ => false,
                }
            }
            (&TermEq { lhs, rhs, .. }, Refl) => lhs == rhs,
            (&TermEq { lhs, rhs, .. }, &ByRefutation(id)) if self.profile.is_some() => {
                let Refutation { formula } = *self.proof(id)? else {
                    return Ok(false);
                };
                let bad = self.expr(formula)?;
                if bad.op != Op::Not {
                    return Ok(false);
                }
                let eq = self.expr(bad.args[0])?;
                eq.op == Op::Eq && eq.args == [lhs, rhs]
            }
            (&Refutation { formula }, &Discharge(id)) if self.profile.is_some() => {
                self.discharge(formula, id, budget)?
            }
            (&SatPreserving { from, to }, Substitute(pairs)) if self.profile.is_some() => {
                self.substitute(from, to, pairs, budget)?
            }
            (&TermEq { lhs, rhs, .. }, Fold) if self.profile.is_some() => {
                self.fold(lhs, rhs, budget)?
            }
            (&Refutation { formula }, Conjuncts(parts)) if self.profile.is_some() => {
                self.conjuncts(formula, parts, budget)?
            }
            (&TermEq { ctx, lhs, rhs }, &Sym(p)) => self.equality(p, ctx)? == [rhs, lhs],
            (&TermEq { ctx, lhs, rhs }, &Trans(p, q)) => {
                let [a, b] = self.equality(p, ctx)?;
                let [c, d] = self.equality(q, ctx)?;
                a == lhs && b == c && d == rhs
            }
            (&TermEq { ctx, lhs, rhs }, Congruence(proofs)) => {
                let (a, b) = (self.expr(lhs)?, self.expr(rhs)?);
                if let Op::Bits(bits) = &a.op {
                    budget.charge(bits.little_endian().len(), self.at)?;
                }
                if a.op != b.op || a.args.len() != b.args.len() || a.args.len() != proofs.len() {
                    return Ok(false);
                }
                budget.charge(a.args.len(), self.at)?;
                for ((&x, &y), &p) in a.args.iter().zip(&b.args).zip(proofs) {
                    if self.equality(p, ctx)? != [x, y] {
                        return Ok(false);
                    }
                }
                true
            }
            (&TermEq { ctx, lhs, rhs }, &AndIntro(p, q)) => {
                let both = self.expr(lhs)?;
                both.op == Op::And
                    && both.args.len() == 2
                    && self.expr(rhs)?.op == Op::Bool(true)
                    && self.proves(p, ctx, both.args[0])?
                    && self.proves(q, ctx, both.args[1])?
            }
            (&TermEq { ctx, lhs, rhs }, &AndElim(p)) => {
                let [a, b] = self.equality(p, ctx)?;
                let both = self.expr(a)?;
                both.op == Op::And
                    && both.args.len() == 2
                    && self.expr(b)?.op == Op::Bool(true)
                    && (establishes(&self.dag, both.args[0], lhs, rhs, self.at)?
                        || establishes(&self.dag, both.args[1], lhs, rhs, self.at)?)
            }
            (
                &Implies {
                    ctx,
                    premise,
                    conclusion,
                },
                &ImpIntro(p),
            ) => {
                let (guard, [lhs, rhs]) = self.branch(p, ctx)?;
                guard == premise && establishes(&self.dag, conclusion, lhs, rhs, self.at)?
            }
            (&TermEq { ctx, lhs, rhs }, &ImpElim(p, q)) => {
                let Implies {
                    ctx: a,
                    premise,
                    conclusion,
                } = *self.proof(p)?
                else {
                    return Ok(false);
                };
                self.tree.is_ancestor(a, ctx)
                    && self.proves(q, ctx, premise)?
                    && establishes(&self.dag, conclusion, lhs, rhs, self.at)?
            }
            (
                &CondEq {
                    ctx,
                    guard,
                    lhs,
                    rhs,
                },
                &CondIntro(p),
            ) => self.branch(p, ctx)? == (guard, [lhs, rhs]),
            (&TermEq { ctx, lhs, rhs }, &CondElim(p, q)) => {
                let CondEq {
                    ctx: a,
                    guard,
                    lhs: x,
                    rhs: y,
                } = *self.proof(p)?
                else {
                    return Ok(false);
                };
                self.tree.is_ancestor(a, ctx)
                    && [lhs, rhs] == [x, y]
                    && self.proves(q, ctx, guard)?
            }
            (&TermEq { ctx, lhs, rhs }, &Cases(p, q)) => {
                let (guard, yes) = self.branch(p, ctx)?;
                let (other, no) = self.branch(q, ctx)?;
                let neg = self.expr(other)?;
                yes == [lhs, rhs] && yes == no && neg.op == Op::Not && neg.args == [guard]
            }
            (&TermEq { lhs, rhs, .. }, Instantiate { proof, bindings }) => {
                // Instantiation of an open assumption would also have to
                // substitute the environment. This profile permits closed facts.
                let source = self.equality(*proof, ROOT)?;
                self.dag
                    .instantiate(source, [lhs, rhs], bindings, budget, self.at)?;
                true
            }
            (&TermEq { ctx, lhs, rhs }, &ReadOverWrite(p)) => {
                self.read_over_write(ctx, lhs, rhs, p)?
            }
            (&TermEq { ctx, lhs, rhs }, &CloseWitness(p)) => {
                let TermEq {
                    ctx: child,
                    lhs: x,
                    rhs: y,
                } = *self.proof(p)?
                else {
                    return Ok(false);
                };
                [lhs, rhs] == [x, y]
                    && matches!(self.tree.nodes[child.0 as usize], ContextNode::OpenWitness { parent, .. } if parent == ctx)
            }
            (DefExt { .. }, Define) => true, // exact fresh definition checked in validate
            (&ProjExt { from, to, .. }, Project) => {
                // Conjunct projection preserves every old symbol, and therefore
                // any explicitly requested subset. The reverse is not a rule.
                let source = self.expr(from)?;
                budget.charge(source.args.len(), self.at)?;
                source.op == Op::And && source.args.contains(&to)
            }
            (&SatPreserving { from, to }, WeakenConjuncts(indices)) => {
                let source = self.expr(from)?;
                budget.charge(indices.len(), self.at)?;
                source.op == Op::And && self.selected_formula(&source.args, indices, to, Op::And)?
            }
            (&Refutation { formula }, CompleteCover(parts)) => {
                self.cover(formula, parts, budget)?
            }
            (&SatPreserving { from, to }, &Reduce(p)) => match *self.proof(p)? {
                Implies {
                    ctx,
                    premise,
                    conclusion,
                } => ctx == ROOT && [premise, conclusion] == [from, to],
                ProjExt { from: a, to: b, .. } => [a, b] == [from, to],
                DefExt {
                    from: a,
                    to: b,
                    fresh,
                } => {
                    [a, b] == [from, to]
                        && self.dag.decl(fresh, self.at)?.ownership == Ownership::Auxiliary
                }
                // Only unconditional, exact Boolean equalities can transport
                // an entire refutation. No conditional rewrite crosses a scope.
                TermEq { ctx, lhs, rhs } => {
                    self.profile.is_some() && ctx == ROOT && [lhs, rhs] == [from, to]
                }
                CondEq { .. } | SatPreserving { .. } | Refutation { .. } => false,
            },
            (&SatPreserving { from, to }, &Compose(p, q)) => {
                let SatPreserving { from: a, to: b } = *self.proof(p)? else {
                    return Ok(false);
                };
                let SatPreserving { from: c, to: d } = *self.proof(q)? else {
                    return Ok(false);
                };
                [a, b, d] == [from, c, to]
            }
            (TermEq { .. } | Refutation { .. }, Affine(proof)) => {
                crate::gf2::equality(&self.dag, out, proof, budget, self.at)?;
                true
            }
            (&Refutation { formula }, Algebraic(proof)) => {
                crate::exchange::check(&self.dag, formula, proof, budget, self.at)?;
                true
            }
            (out, Array(array_rule)) => {
                crate::array::check(&self.dag, self.prior, out, array_rule, budget, self.at)?
            }
            (
                &Refutation { formula },
                Slr1 {
                    split_top_and,
                    bytes,
                },
            ) => {
                let Some(profile) = self.profile else {
                    return Ok(false);
                };
                let frame = crate::circuit::RootFrame::formula(
                    &self.dag,
                    &formula,
                    *split_top_and,
                    self.at,
                )?;
                let cnf = frame.encode(&self.dag, budget, self.at)?;
                crate::slr1::replay(&cnf, bytes, profile, budget, self.at)?;
                true
            }
            (&Refutation { formula }, BooleanRefutation(proof)) if self.profile.is_none() => {
                crate::circuit::check_refutation(&self.dag, formula, proof, budget, self.at)?;
                true
            }
            (&Refutation { formula }, RefuteFalse) => self.expr(formula)?.op == Op::Bool(false),
            (&Refutation { formula }, &Contradiction(p)) => {
                let (assumed, [a, b]) = self.branch(p, ROOT)?;
                assumed == formula
                    && self.expr(a)?.op == Op::Bool(false)
                    && self.expr(b)?.op == Op::Bool(true)
            }
            (&Refutation { formula }, &Refute(p, q)) => {
                let SatPreserving { from, to } = *self.proof(p)? else {
                    return Ok(false);
                };
                from == formula && *self.proof(q)? == Refutation { formula: to }
            }
            _ => false,
        })
    }
}
