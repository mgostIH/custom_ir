//! Schedule a product of checked original CFG projections. A bit is set only
//! by taking a real arm of that component. Movement accumulates until a cut.
use super::{Bindings, Conclusion, Fact, Induction, Procedure, Progress};
use crate::error::Result;
use crate::theorem_v2::{Evidence, Kernel};
use crate::{ExprId, Judgment, Op, Ownership};

/// A natural expression over unsigned leaves. Subtractions are visited once
/// each in descending DAG order, including in the unused lexicographic tail.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Unsigned {
    pub value: ExprId,
    pub nonnegative: Vec<Fact>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProductGraph {
    pub nodes: Vec<ProductNode>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProductNode {
    /// None denotes an already checked terminal projection.
    pub left: Option<u32>,
    pub right: Option<u32>,
    pub cut: bool,
    /// 1 = left, 2 = right, 3 = both. Zero is terminal only.
    pub movement: u16,
    pub rank: Vec<Unsigned>,
    /// Cartesian product of enabled arms, leftmost component outermost.
    pub edges: Vec<ProductEdge>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProductEdge {
    pub target: u32,
    pub rank: Vec<ExprId>,
    pub descent: Option<Evidence>,
}

pub(super) fn defined(k: &mut Kernel<'_>, rank: &[Unsigned], facts: &[ExprId]) -> Result<()> {
    for component in rank {
        k.width(component.value)?;
        let n = component.value.0 as usize + 1;
        let mut live = k.budget.filled(n, false, k.at)?;
        live[n - 1] = true;
        let mut checks = component.nonnegative.iter();
        for (i, e) in k.core.expressions[..n].iter().enumerate().rev() {
            if !live[i] {
                continue;
            }
            match e.op {
                Op::Var(_) | Op::Bits(_) | Op::Select | Op::Extract { .. } => (),
                Op::ZeroExtend(_) => live[e.args[0].0 as usize] = true,
                Op::Add | Op::Mul | Op::Sub => {
                    let (a, b) = (e.args[0], e.args[1]);
                    let strip = |x| -> Result<_> {
                        let term = k.expr(x)?;
                        Ok(if let Op::ZeroExtend(_) = term.op {
                            term.args[0]
                        } else {
                            x
                        })
                    };
                    let (left, right) = (strip(a)?, strip(b)?);
                    let (x, y) = (k.width(left)?, k.width(right)?);
                    let width = if e.op == Op::Add {
                        x.max(y).checked_add(1)
                    } else if e.op == Op::Mul {
                        x.checked_add(y)
                    } else {
                        Some(x.max(y))
                    };
                    if width != Some(k.width(a)?) {
                        return Err(k.at.invalid("rank arithmetic must widen before evaluation"));
                    }
                    if e.op == Op::Sub {
                        let check = checks
                            .next()
                            .ok_or_else(|| k.at.invalid("missing non-underflow proof"))?;
                        let term = k.expr(check.term)?;
                        if term.op != Op::Ule || term.args != [b, a] {
                            return Err(k.at.invalid("wrong rank definedness"));
                        }
                        k.fact(*check, facts)?;
                    }
                    live[left.0 as usize] = true;
                    live[right.0 as usize] = true;
                }
                Op::Bool(_)
                | Op::Not
                | Op::And
                | Op::Or
                | Op::Xor
                | Op::Implies
                | Op::Eq
                | Op::Ite
                | Op::BvNot
                | Op::Neg
                | Op::BvAnd
                | Op::BvOr
                | Op::BvXor
                | Op::Udiv
                | Op::Urem
                | Op::Sdiv
                | Op::Srem
                | Op::Shl
                | Op::Lshr
                | Op::Ashr
                | Op::Ult
                | Op::Ule
                | Op::Slt
                | Op::Sle
                | Op::Concat
                | Op::SignExtend(_)
                | Op::Store
                | Op::ConstArray => return Err(k.at.invalid("not an unsigned rank expression")),
            }
        }
        if checks.next().is_some() {
            return Err(k.at.invalid("extra rank proof"));
        }
    }
    Ok(())
}

fn extended(k: &Kernel<'_>, x: ExprId, image: ExprId, width: u16) -> Result<bool> {
    let n = k.width(x)?;
    if n == width {
        return Ok(x == image);
    }
    let e = k.expr(image)?;
    Ok(e.op == Op::ZeroExtend(width - n) && e.args == [x])
}

fn lex(
    k: &mut Kernel<'_>,
    before: &[Unsigned],
    after: &[ExprId],
    proof: Evidence,
    facts: &[ExprId],
) -> Result<()> {
    if before.is_empty() || before.len() != after.len() {
        return Err(k.at.invalid("empty or truncated lexicographic rank"));
    }
    let Evidence::Core(id) = proof else {
        for (a, &b) in before.iter().zip(after) {
            if k.same(a.value, b)? {
                continue;
            }
            let x = k.evaluate(a.value, &[])?;
            let y = k.evaluate(b, &[])?;
            let trimmed = |bytes: &[u8]| bytes.iter().rposition(|&b| b != 0).map_or(0, |i| i + 1);
            let (x, y) = (x.little_endian(), y.little_endian());
            k.budget.charge(x.len() + y.len(), k.at)?;
            let (n, m) = (trimmed(x), trimmed(y));
            match m
                .cmp(&n)
                .then_with(|| y[..m].iter().rev().cmp(x[..n].iter().rev()))
            {
                std::cmp::Ordering::Less => return Ok(()),
                std::cmp::Ordering::Equal => (),
                std::cmp::Ordering::Greater => break,
            }
        }
        return Err(k.at.invalid("no strict lexicographic descent"));
    };
    let root = match *k.proof(id)? {
        Judgment::Refutation { formula } => k.negated(formula, facts)?,
        Judgment::TermEq { lhs, .. } => lhs,
        Judgment::CondEq { .. }
        | Judgment::Implies { .. }
        | Judgment::DefExt { .. }
        | Judgment::ProjExt { .. }
        | Judgment::SatPreserving { .. } => return Err(k.at.invalid("wrong rank evidence")),
    };
    let mut prop = root;
    for (i, (a, &b)) in before.iter().zip(after).enumerate() {
        let width = k.width(a.value)?.max(k.width(b)?);
        let (lt, eq) = if i + 1 == before.len() {
            (k.expr(prop)?, None)
        } else {
            let or = k.expr(prop)?;
            if or.op != Op::Or || or.args.len() != 2 {
                return Err(k.at.invalid("missing lexicographic suffix"));
            }
            let and = k.expr(or.args[1])?;
            if and.op != Op::And || and.args.len() != 2 {
                return Err(k.at.invalid("missing lexicographic tie"));
            }
            prop = and.args[1];
            (k.expr(or.args[0])?, Some(k.expr(and.args[0])?))
        };
        if lt.op != Op::Ult
            || !extended(k, b, lt.args[0], width)?
            || !extended(k, a.value, lt.args[1], width)?
            || eq.is_some_and(|e| e.op != Op::Eq || e.args != lt.args)
        {
            return Err(k.at.invalid("wrong lexicographic comparison"));
        }
    }
    k.establish(root, proof, facts)
}

#[allow(clippy::too_many_arguments)]
pub(super) fn transition(
    k: &mut Kernel<'_>,
    before: &[Unsigned],
    after: &[Unsigned],
    image: &[ExprId],
    map: &Bindings,
    proof: Option<Evidence>,
    progress: Progress,
    facts: &[ExprId],
) -> Result<()> {
    if after.len() != image.len() || before.len() != after.len() {
        return Err(k.at.invalid("incompatible rank tuples"));
    }
    for (a, &b) in after.iter().zip(image) {
        k.instance(a.value, b, map)?;
    }
    if let Some(proof) = proof {
        lex(k, before, image, proof, facts)
    } else if progress == Progress::Ranked {
        Err(k.at.invalid("missing cut descent"))
    } else {
        Ok(())
    }
}

fn projection(d: &Induction, id: Option<u32>) -> Result<Option<&super::BlockDerivation>> {
    id.map(|i| {
        d.phases.get(i as usize).ok_or_else(|| {
            crate::error::ErrorLocation::new(crate::Section::Statement)
                .invalid("foreign product phase")
        })
    })
    .transpose()
}

pub(crate) fn product(
    k: &mut Kernel<'_>,
    subjects: [&Procedure; 2],
    proofs: [&Induction; 2],
    graph: &ProductGraph,
) -> Result<()> {
    let nodes = &graph.nodes;
    if nodes.first().map(|n| (n.left, n.right)) != Some((Some(0), Some(0)))
        || subjects[0].progress != subjects[1].progress
    {
        return Err(k.at.invalid("product initiation or grade"));
    }
    let mut incoming = k.budget.filled(nodes.len(), 0usize, k.at)?;
    let mut visited = k.budget.filled(nodes.len(), 0u16, k.at)?;
    let mut work = Vec::new();
    k.budget.push(&mut work, (0usize, 0u16), k.at)?;
    let mut terminal = false;
    while let Some((i, mask)) = work.pop() {
        let node = &nodes[i];
        let first = visited[i] == 0;
        if visited[i] & (1 << mask) != 0 {
            continue;
        }
        visited[i] |= 1 << mask;
        let positions = [node.left, node.right];
        let phase = [
            projection(proofs[0], node.left)?,
            projection(proofs[1], node.right)?,
        ];
        if positions == [None, None] {
            if node.movement != 0 || !node.edges.is_empty() || node.cut || !node.rank.is_empty() {
                return Err(k.at.invalid("nonterminal product exit"));
            }
            terminal = true;
            continue;
        }
        if !(1..=3).contains(&node.movement) {
            return Err(k.at.invalid("empty or unknown product movement"));
        }
        let mut facts = k.budget.reserve(6, k.at)?;
        let mut visible = Vec::new();
        let mut alternatives = [[None; 2]; 2];
        let mut counts = [1usize; 2];
        for side in 0..2 {
            let moves = node.movement & (1 << side) != 0;
            let Some(q) = phase[side] else {
                if moves {
                    return Err(k.at.invalid("finished projection moved"));
                }
                continue;
            };
            facts.extend(subjects[side].domain);
            facts.extend(q.invariant);
            for x in q.entry_env.slots() {
                if let Op::Var(d) = k.expr(x)?.op
                    && k.core.declarations[d.0 as usize].ownership == Ownership::Mutable
                {
                    k.budget.push(&mut visible, d, k.at)?;
                }
            }
            if moves {
                counts[side] = 0;
                for arm in &q.outgoing {
                    if !matches!(arm.conclusion, Conclusion::Unreachable(_)) {
                        alternatives[side][counts[side]] = Some(arm);
                        counts[side] += 1;
                    }
                }
            }
        }
        if node.edges.len() != counts[0] * counts[1] || node.edges.is_empty() {
            return Err(k.at.invalid("missing product branch"));
        }
        k.scoped(node.rank.iter().map(|r| r.value), &visible, true)?;
        defined(k, &node.rank, &facts)?;
        let base = facts.len();
        for (j, edge) in node.edges.iter().enumerate() {
            facts.truncate(base);
            let target = nodes
                .get(edge.target as usize)
                .ok_or_else(|| k.at.invalid("unknown product target"))?;
            let mut next = positions;
            let mut map = Vec::new();
            let selected = [
                alternatives[0][j / counts[1]],
                alternatives[1][j % counts[1]],
            ];
            for (side, arm) in selected.into_iter().enumerate() {
                if let Some(a) = arm {
                    facts.extend(a.guard);
                    match &a.conclusion {
                        Conclusion::Next {
                            phase, bindings, ..
                        } => {
                            next[side] = Some(*phase);
                            for &pair in bindings {
                                k.budget.push(&mut map, pair, k.at)?;
                            }
                        }
                        Conclusion::Exit(_) => next[side] = None,
                        Conclusion::Unreachable(_) => {
                            return Err(k.at.invalid("excluded product edge"));
                        }
                    }
                } else if let Some(q) = phase[side] {
                    for x in q.entry_env.slots() {
                        if let Op::Var(d) = k.expr(x)?.op
                            && k.core.declarations[d.0 as usize].ownership == Ownership::Mutable
                        {
                            k.budget.push(&mut map, (d, x), k.at)?;
                        }
                    }
                }
            }
            if next != [target.left, target.right] {
                return Err(k.at.invalid("changed product projection or moving stutter"));
            }
            let moved = mask | node.movement;
            let total = subjects[0].progress == Progress::Ranked;
            let required = target.cut && (total || moved != 3);
            if next == [None, None] {
                if !edge.rank.is_empty() || edge.descent.is_some() {
                    return Err(k.at.invalid("exit rank"));
                }
            } else {
                let map = k.bindings(map)?;
                let grade = if required {
                    Progress::Ranked
                } else {
                    Progress::Matched
                };
                transition(
                    k,
                    &node.rank,
                    &target.rank,
                    &edge.rank,
                    &map,
                    edge.descent,
                    grade,
                    &facts,
                )?;
                // A flow node carries the source tuple unchanged unless it
                // proves a strict decrease. It cannot reset a cut's rank.
                if !target.cut && edge.descent.is_none() {
                    for (a, &b) in node.rank.iter().zip(&edge.rank) {
                        if !k.same(a.value, b)? {
                            return Err(k.at.invalid("changed in-flight product rank"));
                        }
                    }
                }
            }
            if first && !target.cut {
                incoming[edge.target as usize] += 1;
            }
            k.budget.push(
                &mut work,
                (edge.target as usize, if target.cut { 0 } else { moved }),
                k.at,
            )?;
        }
    }
    if !terminal || visited.contains(&0) {
        return Err(k.at.invalid("disconnected or endless product"));
    }
    // Deleting incoming cut edges must destroy every cycle. Otherwise a
    // scheduler could hide an infinite unilateral stutter between cuts.
    for (i, &n) in incoming.iter().enumerate() {
        if n == 0 {
            k.budget.push(&mut work, (i, 0), k.at)?;
        }
    }
    let mut count = 0;
    while let Some((i, _)) = work.pop() {
        count += 1;
        for edge in &nodes[i].edges {
            let j = edge.target as usize;
            if !nodes[j].cut {
                incoming[j] -= 1;
                if incoming[j] == 0 {
                    k.budget.push(&mut work, (j, 0), k.at)?;
                }
            }
        }
    }
    if count != nodes.len() {
        return Err(k.at.invalid("uncut product cycle"));
    }
    Ok(())
}
