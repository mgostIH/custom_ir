//! Symbolic-only local proof rules. They operate on the checked input DAG;
//! no rewritten term or list of goals is supplied as a new axiom.
use super::*;
use crate::machine::{Operation, word_tag};
use std::collections::BTreeSet;

impl JudgmentChecker<'_> {
    /// A single unconditional equality. Literal computation uses the same
    /// total bit-vector semantics as a closed seed. A RAM read can walk past
    /// a store only for distinct literal indices; a hit uses the last store.
    pub(super) fn fold(&self, x: ExprId, y: ExprId, b: &mut CheckerBudget) -> Result<bool> {
        use Op::*;
        let at = self.at;
        let input = self.expr(x)?;
        let output = self.expr(y)?;
        let a = &input.args;
        b.charge(a.len() + 1, at)?;
        let arg = |i: usize| self.expr(a[i]);
        let bool_out = |v: bool| output.op == Bool(v);
        if a.is_empty() {
            return Ok(false);
        }
        let zero = |i: usize, b: &mut CheckerBudget| -> Result<bool> {
            let Bits(k) = &arg(i)?.op else {
                return Ok(false);
            };
            b.charge(k.little_endian().len(), at)?;
            Ok(k.little_endian().iter().all(|v| *v == 0))
        };
        if matches!(input.op, Sub | BvXor) && a[0] == a[1] {
            let Bits(k) = &output.op else {
                return Ok(false);
            };
            b.charge(k.little_endian().len(), at)?;
            return Ok(k.little_endian().iter().all(|v| *v == 0));
        }
        if input.op == BvAnd && ((zero(0, b)? && y == a[0]) || (zero(1, b)? && y == a[1])) {
            return Ok(true);
        }
        if let Add | BvOr | BvXor = input.op
            && zero(0, b)?
            && a[1] == y
        {
            return Ok(true);
        }
        if let Add | Sub | BvOr | BvXor | Lshr | Ashr | Shl = input.op
            && zero(1, b)?
            && a[0] == y
        {
            return Ok(true);
        }
        if input.op == Implies && arg(0)?.op == Bool(true) {
            return Ok(y == a[1]);
        }
        if input.op == Eq && a[0] == a[1] {
            return Ok(bool_out(true));
        }
        // Splitting the little-endian return token into *all* its lanes
        // avoids a joint eight-address alias search on the restoration VC.
        if input.op == Eq
            && output.op == And
            && output.args.len() == 2
            && arg(0)?.op == Concat
            && arg(1)?.op == Concat
        {
            for (j, &id) in output.args.iter().enumerate() {
                let part = self.expr(id)?;
                if part.op != Eq || part.args != [arg(0)?.args[j], arg(1)?.args[j]] {
                    return Ok(false);
                }
            }
            return Ok(true);
        }
        // Low projection is a ring homomorphism, including when a lift
        // computes flags from a wider result. No high-half rule.
        if matches!(input.op, Extract { low: 0, .. })
            && matches!(output.op, Add | Sub | Mul)
            && arg(0)?.op == output.op
        {
            let mut projected = true;
            for (j, &id) in output.args.iter().enumerate() {
                let part = self.expr(id)?;
                projected &= part.op == input.op && part.args == [arg(0)?.args[j]];
            }
            if projected {
                return Ok(true);
            }
        }
        if input.op == Mul && output.op == Mul && output.args == [a[1], a[0]] {
            return Ok(true);
        }
        if matches!(
            input.op,
            Op::Add
                | Op::Sub
                | Op::Extract { .. }
                | Op::Concat
                | Op::ZeroExtend(_)
                | Op::Shl
                | Op::Lshr
        ) && !(matches!(output.op, Bits(_))
            && matches!(arg(0)?.op, Bits(_))
            && matches!(arg(a.len() - 1)?.op, Bits(_)))
        {
            // Literal computations fall through to scalar::compute below.
            // The public normal forms have hard traversal limits even for
            // exponentially shared trees. Charge the worst case up front.
            b.charge(8192, at)?;
            b.account_bytes(24 << 10, at)?;
            if let Some(sum) = word::sum(self.dag.nodes, x)
                && word::sum(self.dag.nodes, y).as_ref() == Some(&sum)
            {
                return Ok(true);
            }
            // Two 4096-step traversals, at most 128 literal bytes per
            // step, plus the stacks, splitting and run coalescing.
            b.charge(2 << 20, at)?;
            b.account_bytes(256 << 10, at)?;
            if let Some(parts) = word::wiring(self.dag.nodes, x)
                && word::wiring(self.dag.nodes, y).as_ref() == Some(&parts)
            {
                return Ok(true);
            }
        }
        if input.op == Select {
            let Bits(key) = &arg(1)?.op else {
                return Ok(false);
            };
            let mut array = a[0];
            while let Expr {
                op: Store, args, ..
            } = self.expr(array)?
            {
                let Bits(index) = &self.expr(args[1])?.op else {
                    break;
                };
                b.charge(1 + key.little_endian().len(), at)?;
                if key == index {
                    return Ok(y == args[2]);
                }
                array = args[0];
            }
            return Ok(array != a[0] && output.op == Select && output.args == [array, a[1]]);
        }
        if input.op == Ite {
            if let Bool(test) = arg(0)?.op {
                return Ok(y == a[if test { 1 } else { 2 }]);
            }
            return Ok(a[1] == a[2] && y == a[1]);
        }
        if matches!(input.op, And | Or) {
            let unit = input.op == And;
            for &id in a {
                let Bool(v) = self.expr(id)?.op else {
                    return Ok(false);
                };
                if v != unit {
                    return Ok(bool_out(v));
                }
            }
            return Ok(bool_out(unit));
        }
        if let Bool(p) = arg(0)?.op {
            if input.op == Not {
                return Ok(bool_out(!p));
            }
            if a.len() != 2 {
                return Ok(false);
            }
            let Bool(q) = arg(1)?.op else {
                return Ok(false);
            };
            return Ok((input.op == Eq && bool_out(p == q))
                || (input.op == Xor && bool_out(p != q))
                || (input.op == Implies && bool_out(!p || q)));
        }
        let (Bits(x), Bits(y)) = (&arg(0)?.op, &arg(a.len() - 1)?.op) else {
            return Ok(false);
        };
        let op = if let Extract { low, .. } = input.op {
            Operation::Extract(low)
        } else if matches!(input.op, ZeroExtend(_)) {
            Operation::ZeroExtend
        } else if matches!(input.op, SignExtend(_)) {
            Operation::SignExtend
        } else if let Some(code) = word_tag(&input.op) {
            Operation::Word(code)
        } else {
            return Ok(false);
        };
        let w = match input.sort {
            Sort::Bool => 1,
            Sort::Bv(w) => w.get(),
            Sort::Array { .. } => return Ok(false),
        };
        let result = crate::scalar::compute(op, w, x, y, b, at)?;
        Ok(if input.sort == Sort::Bool {
            bool_out(result.little_endian() == [1])
        } else {
            matches!(&output.op,Bits(v) if *v==result)
        })
    }

    /// Countermodels of H and not(g => b) satisfy g, every h in H,
    /// and in particular the consequent of each g => h' in H. Permit
    /// exactly that pointwise opening of H, in its original order.
    pub(super) fn discharge(
        &self,
        from: ExprId,
        id: ProofId,
        b: &mut CheckerBudget,
    ) -> Result<bool> {
        let Judgment::Refutation { formula } = *self.proof(id)? else {
            return Ok(false);
        };
        let before = self.expr(from)?;
        let after = self.expr(formula)?;
        if before.op != Op::And || after.op != Op::And || after.args.len() != before.args.len() + 1
        {
            return Ok(false);
        }
        let Some((&bad, hs)) = before.args.split_last() else {
            return Ok(false);
        };
        let negative = self.expr(bad)?;
        let goal = self.expr(after.args[hs.len() + 1])?;
        if negative.op != Op::Not || goal.op != Op::Not {
            return Ok(false);
        }
        let split = |x: ExprId| -> Result<Option<(ExprId, ExprId)>> {
            let e = self.expr(x)?;
            if e.op == Op::Implies {
                return Ok(Some((e.args[0], e.args[1])));
            }
            if e.op == Op::Or
                && let [a, c] = e.args.as_slice()
            {
                for (u, v) in [(*a, *c), (*c, *a)] {
                    let n = self.expr(u)?;
                    if n.op == Op::Not {
                        return Ok(Some((n.args[0], v)));
                    }
                }
            }
            Ok(None)
        };
        let Some((g, body)) = split(negative.args[0])? else {
            return Ok(false);
        };
        if after.args[hs.len()] != g || goal.args[0] != body {
            return Ok(false);
        }
        b.charge(hs.len().saturating_mul(8), self.at)?;
        for (&prev, &now) in hs.iter().zip(&after.args) {
            if prev != now && split(prev)? != Some((g, now)) {
                return Ok(false);
            }
        }
        Ok(true)
    }
    pub(super) fn substitute(
        &self,
        from: ExprId,
        to: ExprId,
        pairs: &[(ExprId, ExprId, Option<ProofId>)],
        b: &mut CheckerBudget,
    ) -> Result<bool> {
        let at = self.at;
        let f = self.expr(from)?;
        if f.op != Op::And || pairs.is_empty() {
            return Ok(false);
        }
        b.charge(pairs.len().saturating_mul(1 + f.args.len()), at)?;
        if !pairs.is_sorted_by(|p, q| p.0 < q.0) {
            return Ok(false);
        }
        for &(x, y, evidence) in pairs {
            if let Some(id) = evidence {
                let Judgment::Refutation { formula } = *self.proof(id)? else {
                    return Ok(false);
                };
                let Some((&last, hs)) = f.args.split_last() else {
                    return Ok(false);
                };
                let neg = self.expr(last)?;
                if neg.op != Op::Not {
                    return Ok(false);
                }
                let goal = self.expr(neg.args[0])?;
                let proof = self.expr(formula)?;
                if goal.op != Op::Implies
                    || proof.op != Op::And
                    || proof.args.len() != hs.len() + 2
                    || !proof.args.starts_with(hs)
                    || proof.args[hs.len()] != goal.args[0]
                {
                    return Ok(false);
                }
                let bad = self.expr(proof.args[hs.len() + 1])?;
                if bad.op != Op::Not {
                    return Ok(false);
                }
                let eq = self.expr(bad.args[0])?;
                if eq.op != Op::Eq || eq.args != [x, y] {
                    return Ok(false);
                }
            } else if !f.args.iter().any(|id| {
                let p = &self.dag.nodes[id.0 as usize];
                p.op == Op::Eq && (p.args == [x, y] || p.args == [y, x])
            }) {
                return Ok(false);
            }
        }
        let mut todo = vec![];
        let mut seen = BTreeSet::new();
        b.push(&mut todo, (from, to), at)?;
        while let Some((x, y)) = todo.pop() {
            b.charge(96, at)?;
            if x == y || seen.contains(&(x, y)) {
                continue;
            }
            b.account_bytes(128, at)?;
            seen.insert((x, y));
            if let Ok(i) = pairs.binary_search_by_key(&x, |p| p.0)
                && pairs[i].1 == y
            {
                continue;
            }
            let (src, dst) = (self.expr(x)?, self.expr(y)?);
            if let Op::Bits(k) = &src.op {
                b.charge(k.little_endian().len(), at)?;
            }
            if src.op != dst.op || src.sort != dst.sort || src.args.len() != dst.args.len() {
                return Ok(false);
            }
            for (&u, &v) in src.args.iter().zip(&dst.args) {
                b.push(&mut todo, (u, v), at)?;
            }
        }
        Ok(true)
    }
    fn leaves(&self, roots: &[ExprId], b: &mut CheckerBudget) -> Result<BTreeSet<ExprId>> {
        let mut todo = b.reserve(roots.len(), self.at)?;
        todo.extend_from_slice(roots);
        let mut seen = BTreeSet::new();
        let mut result = BTreeSet::new();
        while let Some(x) = todo.pop() {
            b.charge(64, self.at)?;
            if seen.contains(&x) {
                continue;
            }
            b.account_bytes(192, self.at)?;
            seen.insert(x);
            let e = self.expr(x)?;
            if e.op == Op::And {
                for &a in &e.args {
                    b.push(&mut todo, a, self.at)?;
                }
            } else if e.op != Op::Bool(true) {
                result.insert(x);
            }
        }
        Ok(result)
    }
    /// Refute `H ∧ ¬G` by proving *each* distinct conjunct of G, in node
    /// order, using only conjuncts of H. Equal premises and literal true
    /// goals need no proof. A proof is either unconditional or refutes a
    /// subset of those exact premises followed by the negated conjunct.
    pub(super) fn conjuncts(
        &self,
        formula: ExprId,
        ids: &[ProofId],
        b: &mut CheckerBudget,
    ) -> Result<bool> {
        let split = |id| -> Result<Option<(&[ExprId], ExprId)>> {
            let f = self.expr(id)?;
            let (last, premises) = if f.op == Op::And {
                let Some((last, rest)) = f.args.split_last() else {
                    return Ok(None);
                };
                (*last, rest)
            } else {
                (id, &[][..])
            };
            let neg = self.expr(last)?;
            Ok(if neg.op == Op::Not {
                Some((premises, neg.args[0]))
            } else {
                None
            })
        };
        let Some((hs, goal)) = split(formula)? else {
            return Ok(false);
        };
        let hyp = self.leaves(hs, b)?;
        let goals = self.leaves(&[goal], b)?;
        let mut proofs = ids.iter();
        for g in goals.difference(&hyp) {
            let Some(&id) = proofs.next() else {
                return Ok(false);
            };
            if let Judgment::Refutation { formula } = *self.proof(id)? {
                let Some((ps, x)) = split(formula)? else {
                    return Ok(false);
                };
                b.charge(ps.len().saturating_mul(32), self.at)?;
                if x != *g || !ps.iter().all(|p| hyp.contains(p)) {
                    return Ok(false);
                }
            } else if !self.proves(id, ROOT, *g)? {
                return Ok(false);
            }
        }
        Ok(proofs.next().is_none())
    }
}
