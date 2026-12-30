//! Local proof-producing simplification before Path 1. No operation on a
//! symbolic address is decided by sampling. Every changed parent uses a
//! congruence and every changed leaf has an independent `Fold` proof.
use super::*;
use std::collections::BTreeSet;

fn equality(lhs: X, rhs: X) -> J {
    J::TermEq {
        ctx: ContextId(0),
        lhs,
        rhs,
    }
}
impl Dag {
    fn refl(&mut self, x: X) -> ProofId {
        if let Some(&id) = self.reflexive.get(&x) {
            return id;
        }
        let id = self.proof(equality(x, x), Rule::Refl);
        self.reflexive.insert(x, id);
        id
    }
    fn sum(&mut self, w: u16, (mut words, mut c): (Vec<X>, u64)) -> X {
        // Keep a requested additive cut intact even if address generation
        // combined its bias and a later displacement. The checker expands
        // both sides into the full multiset and the constant modulo 2^w.
        if let Some((_, hints)) = self.stores.front()
            && let [raw] = hints.as_slice()
            && let Some(&(atom, _)) = self.folded.get(raw)
            && self.node(atom).op == Op::Add
            && self.width(atom) == w
            && let Some((group, bias)) = k::judgment::word::sum(&self.nodes, atom)
            && !group.is_empty()
            && group.len() <= words.len()
        {
            let mut used = 0;
            for x in &words {
                if group.get(used) == Some(x) {
                    used += 1;
                }
            }
            if used == group.len() {
                used = 0;
                words.retain(|x| {
                    if group.get(used) == Some(x) {
                        used += 1;
                        false
                    } else {
                        true
                    }
                });
                words.push(atom);
                c = c.wrapping_sub(bias) & (u64::MAX >> (64 - w));
            }
        }
        // Keep base+(dynamic offset) as a shared occurrence, including
        // when the original address was built as (base+index)+delta.
        let mut iter = words.into_iter().rev();
        let Some(mut result) = iter.next() else {
            return self.word(w, c);
        };
        for y in iter {
            result = self.app(bv(w), Op::Add, &[result, y]);
        }
        if c != 0 {
            let term = self.word(w, c);
            result = self.app(bv(w), Op::Add, &[result, term]);
        }
        result
    }
    fn fold_one(&mut self, x: X) -> Result<X> {
        use Op::*;
        let node = self.node(x);
        let args = &node.args;
        if args.is_empty() || matches!(node.op, Store | ConstArray) {
            return Ok(x);
        }
        let a = args[0];
        if node.op == Select {
            let Bits(key) = &self.node(args[1]).op else {
                return Ok(x);
            };
            let mut array = a;
            while let Expr {
                op: Store, args, ..
            } = self.node(array)
            {
                let Bits(index) = &self.node(args[1]).op else {
                    break;
                };
                if key == index {
                    return Ok(args[2]);
                }
                array = args[0];
            }
            return Ok(if array == a {
                x
            } else {
                self.app(node.sort, Select, &[array, args[1]])
            });
        }
        if node.op == Implies && self.node(a).op == Bool(true) {
            return Ok(args[1]);
        }
        if node.op == Eq && a == args[1] {
            return Ok(self.bool(true));
        }
        let zero = |i: usize| matches!(&self.node(args[i]).op,Bits(v) if v.little_endian().iter().all(|n|*n==0));
        if matches!(node.op, Sub | BvXor) && a == args[1] {
            return Ok(self.word(self.width(x), 0));
        }
        if node.op == BvAnd {
            if zero(0) {
                return Ok(a);
            }
            if zero(1) {
                return Ok(args[1]);
            }
        }
        if matches!(node.op, Add | BvOr | BvXor) && zero(0) {
            return Ok(args[1]);
        }
        if matches!(node.op, Add | Sub | BvOr | BvXor | Lshr | Ashr | Shl) && zero(1) {
            return Ok(a);
        }
        if node.op == Ite {
            if let Bool(test) = self.node(a).op {
                return Ok(args[if test { 1 } else { 2 }]);
            }
            return Ok(if args[1] == args[2] { args[1] } else { x });
        }
        if args
            .iter()
            .any(|&a| !matches!(self.node(a).op, Bits(_) | Bool(_)))
        {
            if node.op == Eq && self.node(a).op == Concat && self.node(args[1]).op == Concat {
                let (l, r) = (&self.node(a).args, &self.node(args[1]).args);
                if self.node(l[0]).op == Select
                    && self.node(r[0]).op == Select
                    && self.width(l[0]) == self.width(r[0])
                {
                    let pairs = [[l[0], r[0]], [l[1], r[1]]];
                    let terms = pairs.map(|pair| self.prop(Eq, &pair));
                    return Ok(self.and(&terms));
                }
            }
            if node.op == Mul && a > args[1] {
                return Ok(self.app(node.sort, Mul, &[args[1], a]));
            }
            // Do not distribute truncation over a serialized byte or a
            // shifted partial lane. Such wires must reassemble to the
            // original producer word on the next load.
            let low_word = matches!(node.op, Extract { low: 0, .. })
                && self.width(x) >= 16
                && self.width(x).is_power_of_two();
            if low_word
                && matches!(self.node(a).op, Add | Sub | Mul)
                && self.width(a) > self.width(x)
                && self.width(a) <= 64
            {
                let (op, extract, sort) = (self.node(a).op.clone(), node.op.clone(), node.sort);
                let operands = [self.node(a).args[0], self.node(a).args[1]];
                let words = operands.map(|arg| self.app(sort, extract.clone(), &[arg]));
                return Ok(self.app(sort, op, &words));
            }
            if (matches!(node.op, Add | Sub) || low_word)
                && let Some(parts) = k::judgment::word::sum(&self.nodes, x)
            {
                let result = self.sum(self.width(x), parts);
                if result != x {
                    return Ok(result);
                }
            }
            if matches!(
                self.node(x).op,
                Extract { .. } | Concat | ZeroExtend(_) | Shl | Lshr
            ) && let Some(parts) = k::judgment::word::wiring(&self.nodes, x)
            {
                let mut acc = None;
                let mut width = 0;
                for (id, low, len) in parts {
                    let part = if let Some(source) = id {
                        if self.width(source) == len {
                            source
                        } else {
                            self.app(
                                bv(len),
                                Extract {
                                    low,
                                    high: low + len - 1,
                                },
                                &[source],
                            )
                        }
                    } else {
                        self.word(len, 0)
                    };
                    width += len;
                    acc = Some(if let Some(prev) = acc {
                        self.app(bv(width), Concat, &[part, prev])
                    } else {
                        part
                    });
                }
                return acc.ok_or(Error::InvalidTerm);
            }
            return Ok(x);
        }
        let (raw, root, _) = self.compact(x)?;
        let mut s = Terms::new();
        let t = raw.lower(&mut s, &[root])?.term(&s, root)?;
        if let sat_smt::Kind::Bool(v) = s.kind(t) {
            return Ok(self.bool(v));
        }
        if let Some(bits) = s.bv_value(t) {
            return self.literal(self.width(x), bits.to_le_bytes());
        }
        Ok(x)
    }
    pub(super) fn remap(&mut self, x: X, images: &[(X, Option<ProofId>)]) -> (X, Option<ProofId>) {
        if images.iter().all(|i| i.1.is_none()) {
            return (x, None);
        }
        let old = self.node(x);
        let rhs = self.app(
            old.sort,
            old.op.clone(),
            &images.iter().map(|i| i.0).collect::<Vec<_>>(),
        );
        let ids = images
            .iter()
            .map(|&(y, id)| id.unwrap_or_else(|| self.refl(y)))
            .collect();
        (
            rhs,
            Some(self.proof(equality(x, rhs), Rule::Congruence(ids))),
        )
    }
    pub(super) fn normalize(&mut self, root: X) -> Result<(X, Option<ProofId>)> {
        if let Some(&n) = self.folded.get(&root) {
            return Ok(n);
        }
        let mut pending = vec![root];
        while let Some(&x) = pending.last() {
            if self.folded.contains_key(&x) {
                pending.pop();
                continue;
            }
            let n = self.node(x);
            if let Some(y) = n.args.iter().find(|y| !self.folded.contains_key(y)) {
                pending.push(*y);
                continue;
            }
            let args: Vec<_> = n.args.iter().map(|a| self.folded[a]).collect();
            let (y, mut id) = self.remap(x, &args);
            let mut z = self.fold_one(y)?;
            if y != z {
                let mut step = self.proof(equality(y, z), Rule::Fold);
                let split = self.node(y).op == Op::Eq && self.node(z).op == Op::And;
                let projected = matches!(self.node(y).op, Op::Extract { low: 0, .. })
                    && matches!(self.node(z).op, Op::Add | Op::Sub | Op::Mul);
                if split || projected {
                    let (next, tail) = self.normalize(z)?;
                    if let Some(tail) = tail {
                        step = self.proof(equality(y, next), Rule::Trans(step, tail));
                    }
                    z = next;
                }
                id = Some(if let Some(p) = id {
                    self.proof(equality(x, z), Rule::Trans(p, step))
                } else {
                    step
                });
            }
            self.folded.insert(x, (z, id));
            pending.pop();
        }
        Ok(self.folded[&root])
    }
    pub(super) fn leaves(&self, roots: &[X]) -> BTreeSet<X> {
        let mut seen = HashSet::new();
        let mut pending = roots.to_vec();
        let mut result = BTreeSet::new();
        while let Some(x) = pending.pop() {
            if !seen.insert(x) {
                continue;
            }
            let n = self.node(x);
            if n.op == Op::And {
                pending.extend(&n.args)
            } else if n.op != Op::Bool(true) {
                result.insert(x);
            }
        }
        result
    }
    pub(super) fn impossible(&mut self, from: X) -> Result<Option<Evidence>> {
        let (to, change) = self.normalize(from)?;
        if self.node(to).op != Op::Bool(false) {
            return Ok(None);
        }
        let id = self.proof(J::Refutation { formula: to }, Rule::RefuteFalse);
        if let Some(eq) = change {
            let step = self.proof(J::SatPreserving { from, to }, Rule::Reduce(eq));
            return Ok(Some(Evidence::Core(
                self.proof(J::Refutation { formula: from }, Rule::Refute(step, id)),
            )));
        }
        Ok(Some(Evidence::Core(id)))
    }
    pub(super) fn establish(&mut self, goal: X, facts: &[X]) -> Result<Evidence> {
        if self.node(goal).op == Op::Bool(true) || facts.contains(&goal) {
            return Ok(Evidence::Direct);
        }
        let bad = self.prop(Op::Not, &[goal]);
        let mut frame = facts.to_vec();
        frame.push(bad);
        let from = self.and(&frame);
        if let Some(&id) = self.proved.get(&from) {
            return Ok(Evidence::Core(id));
        }
        let image = self.normalize(goal)?;
        let mut mapped = facts
            .iter()
            .map(|&x| self.normalize(x))
            .collect::<Result<Vec<_>>>()?;
        let hypotheses = self.leaves(&mapped.iter().map(|i| i.0).collect::<Vec<_>>());
        let goals = self.leaves(&[image.0]);
        let mut proofs = vec![];
        let leaves: Vec<_> = hypotheses.iter().copied().collect();
        for &x in goals.difference(&hypotheses) {
            let Evidence::Core(p) = self.atom(x, &leaves)? else {
                return Err(Error::InvalidTerm);
            };
            proofs.push(p);
        }
        let neg = self.remap(bad, &[image]);
        mapped.push(neg);
        let (to, change) = if facts.is_empty() {
            neg
        } else {
            self.remap(from, &mapped)
        };
        let checked = self.proof(J::Refutation { formula: to }, Rule::Conjuncts(proofs));
        if let Some(eq) = change {
            let step = self.proof(J::SatPreserving { from, to }, Rule::Reduce(eq));
            return Ok(Evidence::Core(self.proof(
                J::Refutation { formula: from },
                Rule::Refute(step, checked),
            )));
        }
        Ok(Evidence::Core(checked))
    }
}
