//! One-sided array inference rules (§4c.9 Rules 1–7).
//!
//! Pointwise equations (`ReadOverWriteUncond`, `ConstArray`, `ArrayIte`) and
//! guarded implications (`ReadConsistency`, `EqInstantiation`) hold in any
//! lexical context. Model extensions (`Extensionality`, `OneSidedAbstraction`)
//! conclude `SatPreserving` at `ROOT` and therefore cannot be negated or used
//! as pointwise rewrites.
use crate::error::{ErrorLocation, Result};
use crate::{
    CheckerBudget, ContextId, DeclId, ExprId, Judgment, Op, Ownership, ProofId, ProofNode, Sort,
    TypedDag,
};

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ArrayRule {
    /// Rule 1 (unconditional): `select(store(A, i, v), j) = ite(i == j, v, select(A, j))`.
    ReadOverWriteUncond,
    /// Rule 2: `select(const(v), i) = v`.
    ConstArray,
    /// Rule 3: `select(ite(g, A, B), i) = ite(g, select(A, i), select(B, i))`.
    ArrayIte,
    /// Rule 4: `(i == j) => (select(A, i) == select(A, j))`.
    ReadConsistency,
    /// Rule 5: `(A == B) => (select(A, i) == select(B, i))`.
    EqInstantiation,
    /// Rule 6 (model extension): `SAT(from) => SAT(from && (A == B || A[k] != B[k]))`.
    Extensionality {
        left: ExprId,
        right: ExprId,
        fresh: DeclId,
    },
    /// Rule 7 (one-sided abstraction): `SAT(from) => SAT(abstract(from) && &&abstract(retained))`.
    OneSidedAbstraction {
        /// Sorted unique `(original_expr, fresh_auxiliary_decl)` pairs.
        replacements: Vec<(ExprId, DeclId)>,
        /// Prior unconditional `ROOT` `TermEq`/`Implies` proofs retained in `to`.
        retained: Vec<ProofId>,
    },
}

fn is_eq_of(dag: &TypedDag<'_>, expr: ExprId, a: ExprId, b: ExprId, at: ErrorLocation) -> Result<bool> {
    let e = dag.expr(expr, at)?;
    Ok(e.op == Op::Eq && e.args == [a, b])
}

fn is_select_of(
    dag: &TypedDag<'_>,
    expr: ExprId,
    array: ExprId,
    index: ExprId,
    at: ErrorLocation,
) -> Result<bool> {
    let e = dag.expr(expr, at)?;
    Ok(e.op == Op::Select && e.args == [array, index])
}

pub(crate) fn check(
    dag: &TypedDag<'_>,
    prior: &[ProofNode],
    out: &Judgment,
    rule: &ArrayRule,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<bool> {
    match (out, rule) {
        (&Judgment::TermEq { lhs, rhs, .. }, ArrayRule::ReadOverWriteUncond) => {
            let read = dag.expr(lhs, at)?;
            if read.op != Op::Select {
                return Ok(false);
            }
            let store = dag.expr(read.args[0], at)?;
            if store.op != Op::Store {
                return Ok(false);
            }
            let (array, i, v, j) = (store.args[0], store.args[1], store.args[2], read.args[1]);
            let ite = dag.expr(rhs, at)?;
            Ok(ite.op == Op::Ite
                && is_eq_of(dag, ite.args[0], i, j, at)?
                && ite.args[1] == v
                && is_select_of(dag, ite.args[2], array, j, at)?)
        }
        (&Judgment::TermEq { lhs, rhs, .. }, ArrayRule::ConstArray) => {
            let read = dag.expr(lhs, at)?;
            if read.op != Op::Select {
                return Ok(false);
            }
            let base = dag.expr(read.args[0], at)?;
            Ok(base.op == Op::ConstArray && base.args[0] == rhs)
        }
        (&Judgment::TermEq { lhs, rhs, .. }, ArrayRule::ArrayIte) => {
            let read = dag.expr(lhs, at)?;
            if read.op != Op::Select {
                return Ok(false);
            }
            let arr_ite = dag.expr(read.args[0], at)?;
            if arr_ite.op != Op::Ite {
                return Ok(false);
            }
            let (g, a, b, i) = (arr_ite.args[0], arr_ite.args[1], arr_ite.args[2], read.args[1]);
            let out_ite = dag.expr(rhs, at)?;
            Ok(out_ite.op == Op::Ite
                && out_ite.args[0] == g
                && is_select_of(dag, out_ite.args[1], a, i, at)?
                && is_select_of(dag, out_ite.args[2], b, i, at)?)
        }
        (
            &Judgment::Implies {
                premise,
                conclusion,
                ..
            },
            ArrayRule::ReadConsistency,
        ) => {
            let p = dag.expr(premise, at)?;
            let c = dag.expr(conclusion, at)?;
            if p.op != Op::Eq || c.op != Op::Eq {
                return Ok(false);
            }
            let l = dag.expr(c.args[0], at)?;
            let r = dag.expr(c.args[1], at)?;
            Ok(l.op == Op::Select
                && r.op == Op::Select
                && l.args[0] == r.args[0]
                && l.args[1] == p.args[0]
                && r.args[1] == p.args[1])
        }
        (
            &Judgment::Implies {
                premise,
                conclusion,
                ..
            },
            ArrayRule::EqInstantiation,
        ) => {
            let p = dag.expr(premise, at)?;
            let c = dag.expr(conclusion, at)?;
            if p.op != Op::Eq || c.op != Op::Eq {
                return Ok(false);
            }
            if !matches!(dag.expr(p.args[0], at)?.sort, Sort::Array { .. }) {
                return Ok(false);
            }
            let l = dag.expr(c.args[0], at)?;
            let r = dag.expr(c.args[1], at)?;
            Ok(l.op == Op::Select
                && r.op == Op::Select
                && l.args[0] == p.args[0]
                && r.args[0] == p.args[1]
                && l.args[1] == r.args[1])
        }
        (
            &Judgment::SatPreserving { from, to },
            &ArrayRule::Extensionality { left, right, fresh },
        ) => check_extensionality(dag, from, to, left, right, fresh, budget, at),
        (
            &Judgment::SatPreserving { from, to },
            ArrayRule::OneSidedAbstraction {
                replacements,
                retained,
            },
        ) => check_one_sided(dag, prior, from, to, replacements, retained, budget, at),
        _ => Ok(false),
    }
}

#[allow(clippy::too_many_arguments)]
fn check_extensionality(
    dag: &TypedDag<'_>,
    from: ExprId,
    to: ExprId,
    left: ExprId,
    right: ExprId,
    fresh: DeclId,
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<bool> {
    let left_sort = dag.expr(left, at)?.sort;
    let Sort::Array { index, .. } = left_sort else {
        return Ok(false);
    };
    if dag.expr(right, at)?.sort != left_sort {
        return Ok(false);
    }
    let decl = dag.decl(fresh, at)?;
    if decl.ownership != Ownership::Auxiliary || decl.sort != Sort::Bv(index) {
        return Err(at.invalid("extensionality witness must be a fresh auxiliary index"));
    }
    // Check freshness against `from`, `left`, and `right` in one O(|DAG|) pass.
    let mut live = budget.filled(dag.nodes.len(), false, at)?;
    live[from.0 as usize] = true;
    live[left.0 as usize] = true;
    live[right.0 as usize] = true;
    for (i, e) in dag.nodes.iter().enumerate().rev() {
        if live[i] {
            if e.op == Op::Var(fresh) {
                return Err(at.invalid("extensionality witness is not fresh"));
            }
            budget.charge(e.args.len(), at)?;
            for child in &e.args {
                live[child.0 as usize] = true;
            }
        }
    }
    let target = dag.expr(to, at)?;
    if target.op != Op::And || target.args.len() != 2 || target.args[0] != from {
        return Ok(false);
    }
    let disj = dag.expr(target.args[1], at)?;
    if disj.op != Op::Or || !is_eq_of(dag, disj.args[0], left, right, at)? {
        return Ok(false);
    }
    let neq = dag.expr(disj.args[1], at)?;
    if neq.op != Op::Not {
        return Ok(false);
    }
    let sel_eq = dag.expr(neq.args[0], at)?;
    if sel_eq.op != Op::Eq {
        return Ok(false);
    }
    let sel_l = dag.expr(sel_eq.args[0], at)?;
    let sel_r = dag.expr(sel_eq.args[1], at)?;
    Ok(sel_l.op == Op::Select
        && sel_r.op == Op::Select
        && sel_l.args[0] == left
        && sel_r.args[0] == right
        && sel_l.args[1] == sel_r.args[1]
        && dag.expr(sel_l.args[1], at)?.op == Op::Var(fresh))
}

#[derive(Clone, Copy)]
enum Retained {
    Eq(ExprId, ExprId),
    Imp(ExprId, ExprId),
}

/// Checks `to == (((abs(from) && abs(r_0)) && abs(r_1)) ... && abs(r_{k-1}))`
/// where each `r_j` is a prior `ROOT` `TermEq` or `Implies` proof and every
/// fresh auxiliary declaration in `replacements` is disjoint from `from`,
/// every `r_j`, and every replaced expression's sub-DAG.
#[allow(clippy::too_many_arguments)]
fn check_one_sided(
    dag: &TypedDag<'_>,
    prior: &[ProofNode],
    from: ExprId,
    to: ExprId,
    replacements: &[(ExprId, DeclId)],
    retained: &[ProofId],
    budget: &mut CheckerBudget,
    at: ErrorLocation,
) -> Result<bool> {
    budget.charge(replacements.len().saturating_add(retained.len()), at)?;
    let mut is_fresh = budget.filled(dag.declarations.len(), false, at)?;
    let mut replace_map = budget.filled(dag.nodes.len(), None, at)?;
    let mut last_expr: Option<u32> = None;
    for &(orig, decl_id) in replacements {
        if last_expr >= Some(orig.0) {
            return Err(at.invalid("replacements must be sorted by unique expression ID"));
        }
        last_expr = Some(orig.0);
        let decl = dag.decl(decl_id, at)?;
        let expr = dag.expr(orig, at)?;
        if decl.ownership != Ownership::Auxiliary || decl.sort != expr.sort {
            return Err(at.invalid("replacement must target a fresh auxiliary of matching sort"));
        }
        if is_fresh[decl_id.0 as usize] {
            return Err(at.invalid("duplicate fresh auxiliary declaration"));
        }
        is_fresh[decl_id.0 as usize] = true;
        replace_map[orig.0 as usize] = Some(decl_id);
    }

    let mut lemmas = budget.reserve(retained.len(), at)?;
    for &pid in retained {
        let Some(node) = prior.get(pid.0 as usize) else {
            return Err(at.malformed("forward or self proof reference"));
        };
        match node.conclusion {
            Judgment::TermEq {
                ctx: ContextId(0),
                lhs,
                rhs,
            } => lemmas.push(Retained::Eq(lhs, rhs)),
            Judgment::Implies {
                ctx: ContextId(0),
                premise,
                conclusion,
            } => lemmas.push(Retained::Imp(premise, conclusion)),
            Judgment::TermEq { .. }
            | Judgment::CondEq { .. }
            | Judgment::Implies { .. }
            | Judgment::DefExt { .. }
            | Judgment::ProjExt { .. }
            | Judgment::SatPreserving { .. }
            | Judgment::Refutation { .. } => {
                return Err(at.invalid("retained lemma must be an unconditional ROOT fact"));
            }
        }
    }

    // Single O(|DAG|) freshness check across `from`, every retained lemma,
    // and every replaced expression's sub-DAG so `M'(d) = M(orig)` is acyclic.
    let mut live = budget.filled(dag.nodes.len(), false, at)?;
    live[from.0 as usize] = true;
    for &(orig, _) in replacements {
        live[orig.0 as usize] = true;
    }
    for &lemma in &lemmas {
        match lemma {
            Retained::Eq(a, b) | Retained::Imp(a, b) => {
                live[a.0 as usize] = true;
                live[b.0 as usize] = true;
            }
        }
    }
    for (i, e) in dag.nodes.iter().enumerate().rev() {
        if live[i] {
            if let Op::Var(d) = e.op
                && is_fresh[d.0 as usize]
            {
                return Err(at.invalid("abstraction variable is not fresh"));
            }
            budget.charge(e.args.len(), at)?;
            for child in &e.args {
                live[child.0 as usize] = true;
            }
        }
    }

    // Unwind the left-nested conjunction spine of `to`:
    //   spine = [abs(from), abs(r_0), ..., abs(r_{k-1})]
    let mut parts = budget.reserve(lemmas.len() + 1, at)?;
    let mut cur = to;
    for _ in 0..lemmas.len() {
        let node = dag.expr(cur, at)?;
        if node.op != Op::And || node.args.len() != 2 {
            return Ok(false);
        }
        parts.push(node.args[1]);
        cur = node.args[0];
    }
    parts.push(cur);
    parts.reverse();

    // Check every part against `from` / `lemmas` under one shared O(|DAG|) memo.
    let mut images: Vec<Option<ExprId>> = budget.filled(dag.nodes.len(), None, at)?;
    let bind = |images: &mut [Option<ExprId>], old: ExprId, new: ExprId| -> Result<()> {
        if images[old.0 as usize]
            .replace(new)
            .is_some_and(|prev| prev != new)
        {
            return Err(at.invalid("inconsistent abstraction image"));
        }
        Ok(())
    };
    bind(&mut images, from, parts[0])?;
    for (lemma, &part) in lemmas.iter().zip(&parts[1..]) {
        let node = dag.expr(part, at)?;
        let (want_op, a, b) = match *lemma {
            Retained::Eq(a, b) => (Op::Eq, a, b),
            Retained::Imp(a, b) => (Op::Implies, a, b),
        };
        if node.op != want_op {
            return Ok(false);
        }
        bind(&mut images, a, node.args[0])?;
        bind(&mut images, b, node.args[1])?;
    }

    for (i, old) in dag.nodes.iter().enumerate().rev() {
        let Some(image) = images[i] else { continue };
        let new = dag.expr(image, at)?;
        if let Some(fresh_d) = replace_map[i] {
            if new.op != Op::Var(fresh_d) || new.sort != old.sort {
                return Err(at.invalid("replaced expression did not map to its fresh auxiliary"));
            }
            continue;
        }
        if let Op::Bits(bits) = &old.op {
            budget.charge(bits.little_endian().len(), at)?;
        }
        if old.sort != new.sort || old.op != new.op || old.args.len() != new.args.len() {
            return Err(at.invalid("abstraction changed non-replaced syntax"));
        }
        budget.charge(old.args.len(), at)?;
        for (&a, &b) in old.args.iter().zip(&new.args) {
            bind(&mut images, a, b)?;
        }
    }
    Ok(true)
}
