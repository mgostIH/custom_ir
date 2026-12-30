//! Positive witnesses, bounded generalization and elimination. Range tests
//! remain inside the body of conditional instances: a trigger is not a proof
//! that an index is in range. No generalized or sampled facts escape.
use super::*;
use sat_smt::{SolveResult, Solver};

#[derive(Clone, Default)]
pub(super) struct Seq {
    pub facts: Vec<X>,
    pub universal: Vec<i::Forall>,
}
/// Total, solver-independent value for one original query declaration.
/// An array is its constant default followed by the listed finite stores.
#[derive(Clone, Debug)]
pub enum WitnessValue {
    Bool(bool),
    Word(BvVal),
    Array {
        default: BvVal,
        entries: BTreeMap<BvVal, BvVal>,
    },
}
impl Dag {
    pub(super) fn concrete(&mut self, sort: Sort, v: &WitnessValue) -> Result<X> {
        let word = |dag: &mut Self, w: NonZeroU16, v: &BvVal| {
            if v.width() != u32::from(w.get()) {
                return Err(Error::InvalidTerm);
            }
            dag.literal(w.get(), v.to_le_bytes())
        };
        match (sort, v) {
            (Sort::Bool, WitnessValue::Bool(b)) => Ok(self.bool(*b)),
            (Sort::Bv(w), WitnessValue::Word(v)) => word(self, w, v),
            (Sort::Array { index, value }, WitnessValue::Array { default, entries }) => {
                let d = word(self, value, default)?;
                let mut data = self.app(sort, Op::ConstArray, &[d]);
                for (key, v) in entries {
                    let k = word(self, index, key)?;
                    let x = word(self, value, v)?;
                    data = self.app(sort, Op::Store, &[data, k, x]);
                }
                Ok(data)
            }
            _ => Err(Error::InvalidTerm),
        }
    }
    pub(super) fn assignment(&mut self, seed: X) -> Result<Vec<(D, X)>> {
        self.model(seed)?
            .into_iter()
            .map(|(d, v)| Ok((d, self.concrete(self.decl[d.0 as usize].sort, &v)?)))
            .collect()
    }
    pub(super) fn model(&self, seed: X) -> Result<Vec<(D, WitnessValue)>> {
        let (raw, root, ids) = self.compact(seed)?;
        let mut s = Solver::new();
        let lowering = raw.lower(&mut s, &[root])?;
        let model = match s.check_sat_assuming(&[lowering.term(&s, root)?]) {
            SolveResult::Sat(m) => m,
            SolveResult::Unknown(r) => return Err(Error::Solver(r)),
            SolveResult::Unsat(_) => return Err(Error::EmptyDomain(p::Origin::Entry)),
        };
        let mut out = Vec::new();
        for ((id, _), x) in raw.nodes().zip(ids) {
            let Op::Var(d) = self.node(x).op else {
                continue;
            };
            let t = lowering.term(&s, id)?;
            let ty = self.node(x).sort;
            let value = match ty {
                Sort::Bool => WitnessValue::Bool(model.eval_bool(&s, t).ok_or(Error::InvalidTerm)?),
                Sort::Bv(_) => WitnessValue::Word(model.eval_bv(&s, t).ok_or(Error::InvalidTerm)?),
                Sort::Array { value, .. } => {
                    let a = model.array(t);
                    WitnessValue::Array {
                        default: a
                            .and_then(|m| m.default.clone())
                            .unwrap_or_else(|| BvVal::from_u64(0, value.get().into())),
                        entries: a.map(|m| m.entries.clone()).unwrap_or_default(),
                    }
                }
            };
            out.push((d, value));
        }
        Ok(out)
    }
    pub(super) fn conditional(&mut self, u: i::Forall) -> i::Forall {
        if self.node(u.guard).op == Op::Bool(true) {
            return u;
        }
        let body = self.prop(Op::Implies, &[u.guard, u.body]);
        i::Forall {
            guard: self.bool(true),
            body,
            ..u
        }
    }
    pub(super) fn universals(
        &mut self,
        s: &Terms,
        list: &[p::Universal],
        map: &HashMap<Term, X>,
    ) -> Result<Vec<i::Forall>> {
        let mut out = Vec::new();
        for u in list {
            let index_sort = dag::sort(s.sort(u.binder()))?;
            let index = self.mutable(index_sort);
            let mut vars = map.clone();
            vars.insert(u.binder(), index);
            let body = self.template(s, u.body(), &vars)?;
            let guard = if let (lo, Some(hi)) = u.bounds() {
                let a = self.template(s, lo, map)?;
                let b = self.template(s, hi, map)?;
                let l = self.prop(Op::Ule, &[a, index]);
                let h = self.prop(Op::Ult, &[index, b]);
                self.and(&[l, h])
            } else {
                self.bool(true)
            };
            out.push(self.conditional(i::Forall {
                index_sort,
                binder: self.id(index),
                guard,
                body,
            }));
        }
        Ok(out)
    }
    pub(super) fn frame(&mut self, entry: X, ram: X, slices: &[m::Slice]) -> Result<i::Forall> {
        let index_sort = bv(64);
        let idx = self.mutable(index_sort);
        let guard = if slices.iter().any(|s| s.write) {
            self.expand(|b| b.frame_guard(idx, slices))?
                .1
                .ok_or(Error::InvalidTerm)?
        } else {
            self.bool(true)
        };
        let post = self.app(bv(8), Op::Select, &[ram, idx]);
        let before = self.app(bv(8), Op::Select, &[entry, idx]);
        let body = self.prop(Op::Eq, &[post, before]);
        Ok(i::Forall {
            index_sort,
            binder: self.id(idx),
            guard,
            body,
        })
    }
    pub(super) fn image(&mut self, u: &i::Forall, map: &[(D, X)]) -> i::Forall {
        i::Forall {
            guard: self.subst(u.guard, map),
            body: self.subst(u.body, map),
            ..*u
        }
    }
    /// A one-pass E-matching policy. An instance may not cause saturation by
    /// adding more triggers. An address `base+i` is inverted modulo BV64;
    /// the original unsigned low/high guards are still present afterwards.
    pub(super) fn instances(
        &mut self,
        seq: &mut Seq,
        roots: &[X],
        indices: &[X],
    ) -> Vec<i::Instance> {
        let mut out = Vec::new();
        if seq.universal.is_empty() {
            return out;
        }
        let mut reads = Vec::new();
        for x in self.reach(roots) {
            let e = self.node(x);
            if e.op == Op::Select {
                // A query of the final memory can miss any prefix of
                // writes. Instantiate the frame of the incoming memory too.
                let mut a = e.args[0];
                loop {
                    reads.push((a, e.args[1]));
                    if self.node(a).op != Op::Store {
                        break;
                    }
                    a = self.node(a).args[0];
                }
            }
        }
        for (premise, u) in seq.universal.iter().enumerate() {
            if self.node(u.guard).op != Op::Bool(true) {
                continue;
            }
            let var = self.vars[u.binder.0 as usize];
            let mut candidates = indices.to_vec();
            for x in self.reach(&[u.body]) {
                let n = self.node(x);
                if n.op != Op::Select {
                    continue;
                }
                let (array, key) = (n.args[0], n.args[1]);
                let e = self.node(key);
                let base = if e.op == Op::Add && e.args[0] == var {
                    Some(e.args[1])
                } else if e.op == Op::Add && e.args[1] == var {
                    Some(e.args[0])
                } else if key == var {
                    None
                } else {
                    continue;
                };
                if base.is_some_and(|x| self.mentions(x, var, &BTreeMap::new())) {
                    continue;
                }
                for &(a, idx) in &reads {
                    if a == array && self.node(idx).sort == u.index_sort {
                        candidates.push(if let Some(base) = base {
                            self.app(u.index_sort, Op::Sub, &[idx, base])
                        } else {
                            idx
                        });
                    }
                }
            }
            candidates.sort_unstable();
            candidates.dedup();
            for index in candidates {
                if self.node(index).sort != u.index_sort {
                    continue;
                }
                let body = self.subst(u.body, &[(u.binder, index)]);
                if seq.facts.contains(&body) {
                    continue;
                }
                let implication = self.prop(Op::Implies, &[u.guard, body]);
                out.push(i::Instance {
                    premise: premise as u32,
                    index,
                    implication,
                    guard: Evidence::Direct,
                });
                seq.facts.extend([implication, u.guard, body]);
            }
        }
        out
    }
    pub(super) fn generalize(
        &mut self,
        seq: &Seq,
        u: &i::Forall,
        map: &[(D, X)],
    ) -> Result<i::Generalization> {
        let eigen = self.fresh(u.index_sort);
        let mut bindings = map.to_vec();
        bindings.push((u.binder, eigen));
        let image = self.image(u, &bindings);
        let guard = image.guard;
        let mut branch = seq.clone();
        branch.facts.push(guard);
        let instances = self.instances(&mut branch, &[guard, image.body], &[eigen]);
        let body = self.fact(image.body, &branch.facts)?;
        Ok(i::Generalization {
            eigen,
            guard,
            instances,
            body,
        })
    }
    pub(super) fn prove_all(
        &mut self,
        seq: &Seq,
        list: &[i::Forall],
        map: &[(D, X)],
    ) -> Result<Vec<i::Generalization>> {
        list.iter()
            .enumerate()
            .map(|(n, u)| {
                self.generalize(seq, u, map)
                    .map_err(|e| invalid(("forall", n, e)))
            })
            .collect()
    }
    pub(super) fn entails(
        &mut self,
        seq: &Seq,
        pred: &i::Predicate,
        map: &[(D, X)],
    ) -> Result<i::Entailment> {
        let goal = self.subst(pred.scalar, map);
        let scalar = self.fact(goal, &seq.facts)?;
        let universal = self.prove_all(seq, &pred.universal, map)?;
        Ok(i::Entailment { scalar, universal })
    }
    pub(super) fn inhabit(
        &mut self,
        domain: X,
        seed: X,
        plan: &i::ContractPlan,
    ) -> Result<i::Inhabitation> {
        let scalar = self.establish(domain, &[seed])?;
        let requested = self.prove_all(
            &Seq {
                facts: vec![seed],
                universal: vec![],
            },
            &plan.requested,
            &[],
        )?;
        let mut seq = Seq {
            facts: vec![domain],
            universal: plan.requested.clone(),
        };
        let instances = self.instances(&mut seq, &[plan.required.scalar], &[]);
        let required = self.entails(&seq, &plan.required, &[])?;
        Ok(i::Inhabitation {
            kind: i::WitnessKind::Entry,
            seed,
            scalar,
            requested,
            instances,
            required,
        })
    }
}
