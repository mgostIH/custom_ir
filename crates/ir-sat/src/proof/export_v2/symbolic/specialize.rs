//! Contextual equalities are only used inside their own sequent. In
//! particular no equality used on one branch enters `Dag::folded` unless
//! an independent, premise-free proof has also been produced for it.
use super::*;

impl Dag {
    fn replace(&mut self, root: X, replacements: &BTreeMap<X, X>) -> X {
        let mut images = HashMap::new();
        for x in self.reach(&[root]) {
            if let Some(&v) = replacements.get(&x) {
                images.insert(x, v);
                continue;
            }
            if self.node(x).args.iter().any(|a| images.contains_key(a)) {
                let mut n = self.node(x).clone();
                for a in &mut n.args {
                    if let Some(&v) = images.get(a) {
                        *a = v
                    }
                }
                images.insert(x, self.intern(n));
            }
        }
        images.get(&root).copied().unwrap_or(root)
    }
    fn reduced(&mut self, from: X, to: X, rule: Rule, proof: ProofId) -> ProofId {
        let reduction = self.proof(J::SatPreserving { from, to }, rule);
        self.proof(
            J::Refutation { formula: from },
            Rule::Refute(reduction, proof),
        )
    }
    /// Replace a cut's local cursor/state by the induction hypothesis. Also
    /// substitute exact literal facts (e.g. immutable input shuffle tables).
    pub(super) fn specialize(&mut self, goal: X, bad: X, facts: &[X]) -> Result<Option<ProofId>> {
        let mut map = BTreeMap::new();
        for &fact in facts {
            let n = self.node(fact);
            if n.op != Op::Eq {
                continue;
            }
            let [a, b] = [n.args[0], n.args[1]];
            let priority = |x: X| {
                let op = &self.node(x).op;
                if matches!(op, Op::Bool(_) | Op::Bits(_)) {
                    0
                } else if let Op::Var(d) = op {
                    if self.decl[d.0 as usize].ownership == Ownership::ImmutableFormal {
                        1
                    } else {
                        3
                    }
                } else {
                    2
                }
            };
            let (x, y) = if (priority(a), a) > (priority(b), b) {
                (a, b)
            } else {
                (b, a)
            };
            if (priority(x) == 3 || priority(y) == 0)
                && !matches!(self.node(x).sort, Sort::Array { .. })
                && !self.mentions(y, x, &map)
            {
                map.entry(x).or_insert(y);
            }
        }
        if map.is_empty() {
            return Ok(None);
        }
        let changed = self.replace(goal, &map);
        if changed == goal {
            return Ok(None);
        }
        let (image, eq) = self.normalize(changed)?;
        let mut frame = facts.to_vec();
        frame.push(bad);
        let from = self.and(&frame);
        let neg = self.prop(Op::Not, &[changed]);
        *frame.last_mut().expect("negative") = neg;
        let middle = self.and(&frame);
        let image_neg = self.prop(Op::Not, &[image]);
        *frame.last_mut().expect("negative") = image_neg;
        let to = self.and(&frame);
        let proof = if self.node(image).op == Op::Bool(true) || self.leaves(facts).contains(&image)
        {
            self.proof(J::Refutation { formula: to }, Rule::Conjuncts(vec![]))
        } else if self.node(image).op == Op::And {
            let Evidence::Core(p) = self.establish(image, facts)? else {
                return Err(Error::InvalidTerm);
            };
            p
        } else if self.node(image).op == Op::Eq
            && let Some(id) = self.affine(self.node(image).args[0], self.node(image).args[1])
        {
            self.proof(J::Refutation { formula: to }, Rule::Conjuncts(vec![id]))
        } else {
            let Evidence::Core(p) = self.residual(image, image_neg, facts)? else {
                return Err(Error::InvalidTerm);
            };
            p
        };
        let proof = if let Some(eq) = eq {
            let negative = self.remap(neg, &[(image, Some(eq))]);
            let mut images: Vec<_> = facts.iter().map(|&x| (x, None)).collect();
            images.push(negative);
            let (_, full) = self.remap(middle, &images);
            self.reduced(
                middle,
                to,
                Rule::Reduce(full.ok_or(Error::InvalidTerm)?),
                proof,
            )
        } else {
            proof
        };
        Ok(Some(self.reduced(
            from,
            middle,
            Rule::Substitute(map.into_iter().map(|(x, y)| (x, y, None)).collect()),
            proof,
        )))
    }
    fn implication(&self, x: X) -> Option<(X, X)> {
        let n = self.node(x);
        if n.op == Op::Implies {
            return Some((n.args[0], n.args[1]));
        }
        if n.op == Op::Or
            && let [a, b] = n.args.as_slice()
        {
            for (u, v) in [(*a, *b), (*b, *a)] {
                let e = self.node(u);
                if e.op == Op::Not {
                    return Some((e.args[0], v));
                }
            }
        }
        None
    }
    /// In a relational call the same guard can frame a large conjunction
    /// in both the callee and the caller. Open it once, so common clauses
    /// and the bounds of individual guarded reads need no rediscovery.
    pub(super) fn discharge(&mut self, goal: X, bad: X, facts: &[X]) -> Result<Option<ProofId>> {
        let Some((guard, body)) = self.implication(goal) else {
            return Ok(None);
        };
        let mut opened = facts.to_vec();
        let mut shared = false;
        for x in &mut opened {
            if let Some((g, b)) = self.implication(*x)
                && g == guard
            {
                *x = b;
                shared = true;
            }
        }
        if !shared {
            return Ok(None);
        }
        // A callee's registers can still be caller-local names for the
        // immutable inputs. Canonicalize both sides of the sequent together;
        // never rewrite a single universal instance in isolation.
        let mut aliases = BTreeMap::new();
        for &fact in facts {
            let eq = self.node(fact);
            if eq.op != Op::Eq {
                continue;
            }
            let [x, y] = [eq.args[0], eq.args[1]];
            for (p, q) in [(x, y), (y, x)] {
                if let (Op::Var(a), Op::Var(b)) = (&self.node(p).op, &self.node(q).op)
                    && self.decl[a.0 as usize].ownership != Ownership::ImmutableFormal
                    && self.decl[b.0 as usize].ownership == Ownership::ImmutableFormal
                {
                    aliases.entry(p).or_insert(q);
                }
            }
        }
        if !aliases.is_empty() {
            let mut frame = facts.to_vec();
            frame.push(bad);
            let from = self.and(&frame);
            let to = self.replace(from, &aliases);
            let args = self.node(to).args.clone();
            let (&neg, hs) = args.split_last().ok_or(Error::InvalidTerm)?;
            let target = self.node(neg).args[0];
            let proof = match self.establish(target, hs)? {
                Evidence::Core(p) => p,
                Evidence::Direct => {
                    self.proof(J::Refutation { formula: to }, Rule::Conjuncts(vec![]))
                }
            };
            let pairs = aliases.into_iter().map(|(x, y)| (x, y, None)).collect();
            return Ok(Some(self.reduced(from, to, Rule::Substitute(pairs), proof)));
        }
        opened.push(guard);
        let id = match self.establish(body, &opened)? {
            Evidence::Core(p) => p,
            Evidence::Direct => {
                opened.push(self.prop(Op::Not, &[body]));
                let formula = self.and(&opened);
                self.proof(J::Refutation { formula }, Rule::Conjuncts(vec![]))
            }
        };
        let mut frame = facts.to_vec();
        frame.push(bad);
        let formula = self.and(&frame);
        Ok(Some(
            self.proof(J::Refutation { formula }, Rule::Discharge(id)),
        ))
    }
    /// Preserve a quantified predicate across stores by proving its exact
    /// observations unchanged. Only the subquery for a read may assume the
    /// range guard; each such subquery is itself fully refuted by SLR1.
    pub(super) fn preserve(&mut self, goal: X, bad: X, facts: &[X]) -> Result<Option<ProofId>> {
        if self.node(goal).op != Op::Implies {
            return Ok(None);
        }
        let guard = self.node(goal).args[0];
        let mut map = BTreeMap::new();
        for x in self.reach(&[self.node(goal).args[1]]) {
            let read = self.node(x);
            if read.op != Op::Select {
                continue;
            }
            let (mut a, key) = (read.args[0], read.args[1]);
            if self.node(a).op != Op::Store {
                continue;
            }
            while self.node(a).op == Op::Store {
                a = self.node(a).args[0]
            }
            let prior = self.app(read.sort, Op::Select, &[a, key]);
            map.insert(x, prior);
        }
        if map.is_empty() {
            return Ok(None);
        }
        let old = self.replace(goal, &map);
        if !facts.contains(&old) {
            return Ok(None);
        }
        let mut pairs = Vec::new();
        let mut guarded = facts.to_vec();
        guarded.push(guard);
        for (x, y) in map {
            let eq = self.prop(Op::Eq, &[x, y]);
            let neq = self.prop(Op::Not, &[eq]);
            let Ok(Evidence::Core(id)) = self.residual(eq, neq, &guarded) else {
                return Ok(None);
            };
            pairs.push((x, y, Some(id)));
        }
        let mut frame = guarded;
        *frame.last_mut().expect("guard") = bad;
        let from = self.and(&frame);
        *frame.last_mut().expect("goal") = self.prop(Op::Not, &[old]);
        let to = self.and(&frame);
        let id = self.proof(J::Refutation { formula: to }, Rule::Conjuncts(vec![]));
        Ok(Some(self.reduced(from, to, Rule::Substitute(pairs), id)))
    }
    /// Preserve a checked byte offset as one arbitrary word when a
    /// relational call changes the memory but not its read coordinates.
    /// The abstraction is applied to *all* occurrences, including bounds.
    pub(super) fn abstract_offsets(
        &mut self,
        goal: X,
        bad: X,
        facts: &[X],
    ) -> Result<Option<ProofId>> {
        let n = self.node(goal);
        if n.op != Op::Eq || !n.args.iter().all(|&x| self.node(x).op == Op::Select) {
            return Ok(None);
        }
        let offsets: HashSet<_> = facts
            .iter()
            .filter_map(|&f| {
                let h = self.node(f);
                if matches!(h.op, Op::Ult | Op::Ule) && self.node(h.args[0]).op == Op::Add {
                    Some(h.args[0])
                } else {
                    None
                }
            })
            .collect();
        if offsets.is_empty() {
            return Ok(None);
        }
        let mut map = BTreeMap::new();
        for x in self.reach(&[goal]) {
            if offsets.contains(&x) && self.node(x).sort == bv(64) {
                map.insert(x, self.fresh(bv(64)));
            }
        }
        if map.is_empty() {
            return Ok(None);
        }
        let mut frame = facts.to_vec();
        frame.push(bad);
        let from = self.and(&frame);
        let to = self.replace(from, &map);
        let images = self.node(to).args.clone();
        let (&neg, hs) = images.split_last().ok_or(Error::InvalidTerm)?;
        let target = self.node(neg).args[0];
        let Ok(Evidence::Core(id)) = self.residual(target, neg, hs) else {
            return Ok(None);
        };
        let replacements = map.into_iter().map(|(x, y)| (x, self.id(y))).collect();
        let rule = Rule::Array(k::array::ArrayRule::OneSidedAbstraction {
            replacements,
            retained: vec![],
        });
        Ok(Some(self.reduced(from, to, rule, id)))
    }
    /// For an annotated store prove its proposed value on *arbitrary*
    /// current operands. Fresh variables are a one-sided abstraction only.
    /// Then rewrite the real, unabstracted word via the refuted equation.
    pub(super) fn store_lemma(&mut self, value: X) -> Result<()> {
        let Some(&(expected, ref operands)) = self.stores.front() else {
            return Ok(());
        };
        if self.node(value).sort != self.node(expected).sort {
            return Err(Error::InvalidTerm);
        }
        // sum() consults this exact head while normalizing each operand.
        for j in 0..operands.len() {
            self.normalize(self.stores[0].1[j])?;
        }
        let (x, prior) = self.normalize(value)?;
        let (y, _) = self.normalize(expected)?;
        let (_, operands) = self
            .stores
            .pop_front()
            .expect("front retained during normalization");
        if x == y {
            return Ok(());
        }
        let goal = self.prop(Op::Eq, &[x, y]);
        let bad = self.prop(Op::Not, &[goal]);
        let reach: HashSet<_> = self.reach(&[bad]).into_iter().collect();
        let mut map = BTreeMap::new();
        for a in operands {
            let (a, _) = self.folded[&a];
            // A packed operand may also occur as individual input bytes
            // (e.g. the high sign bit). Keep that wiring visible.
            if reach.contains(&a)
                && !matches!(self.node(a).op, Op::Concat | Op::Extract { .. })
                && !map.contains_key(&a)
            {
                map.insert(a, self.fresh(self.node(a).sort));
            }
        }
        let abstracted = self.replace(bad, &map);
        let id = self
            .refute(abstracted)
            .map_err(|why| invalid(("store equation", x, y, why)))?;
        let proof = if abstracted == bad {
            id
        } else {
            let replacements = map.into_iter().map(|(x, y)| (x, self.id(y))).collect();
            let rule = Rule::Array(k::array::ArrayRule::OneSidedAbstraction {
                replacements,
                retained: vec![],
            });
            self.reduced(bad, abstracted, rule, id)
        };
        let root = ContextId(0);
        let mut p = self.proof(
            J::TermEq {
                ctx: root,
                lhs: x,
                rhs: y,
            },
            Rule::ByRefutation(proof),
        );
        if let Some(q) = prior {
            p = self.proof(
                J::TermEq {
                    ctx: root,
                    lhs: value,
                    rhs: y,
                },
                Rule::Trans(q, p),
            )
        }
        self.folded.insert(value, (y, Some(p)));
        Ok(())
    }
}
