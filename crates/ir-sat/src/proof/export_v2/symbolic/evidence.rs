use super::*;
use k::array::ArrayRule as A;
use p::array_bridge::{self as bridge, ArrayRule as B};

const ROOT: ContextId = ContextId(0);
impl Dag {
    pub(super) fn proof(&mut self, conclusion: J, rule: Rule) -> ProofId {
        let id = ProofId(self.proofs.len() as u32);
        if let J::Refutation { formula } = conclusion {
            self.proved.insert(formula, id);
        }
        self.proofs.push(ProofNode { conclusion, rule });
        id
    }
    /// Retain the bridge's actual DAG, rather than copying an independent
    /// mathematical packet or accepting any of its CNF as a premise.
    pub(super) fn refute(&mut self, root: X) -> Result<ProofId> {
        if let Some(&id) = self.proved.get(&root) {
            return Ok(id);
        }
        let (raw, formula, back) = self.compact(root)?;
        let proof = bridge::Statement::refutation(raw, formula, self.mode)?.prove(None)?;
        let mut map = HashMap::new();
        for ((id, _), x) in proof.arena().nodes().zip(back) {
            map.insert(id, x);
        }
        let mut roots = vec![proof.residual];
        roots.extend(proof.witnesses.iter().map(|w| w.to));
        roots.extend(proof.lemmas.iter().flat_map(|l| [l.left, l.right]));
        if let Some(a) = &proof.abstraction {
            roots.extend(a.replacements.iter().flat_map(|&(x, y)| [x, y]));
        }
        self.import_raw(proof.arena(), &roots, &mut map, Some(Ownership::Auxiliary))?;
        let mut retained = Vec::new();
        for l in proof.lemmas {
            let (lhs, rhs) = (map[&l.left], map[&l.right]);
            let rule = match l.rule {
                B::ReadOverWrite => A::ReadOverWriteUncond,
                B::Constant => A::ConstArray,
                B::Conditional => A::ArrayIte,
                B::ReadConsistency => A::ReadConsistency,
                B::EqInstantiation => A::EqInstantiation,
            };
            let j = if matches!(rule, A::ReadConsistency | A::EqInstantiation) {
                J::Implies {
                    ctx: ROOT,
                    premise: lhs,
                    conclusion: rhs,
                }
            } else {
                J::TermEq {
                    ctx: ROOT,
                    lhs,
                    rhs,
                }
            };
            retained.push(self.proof(j, Rule::Array(rule)));
        }
        let mut reductions = Vec::new();
        for w in proof.witnesses {
            let (from, to) = (map[&w.from], map[&w.to]);
            let rule = A::Extensionality {
                left: map[&w.left],
                right: map[&w.right],
                fresh: self.id(map[&w.fresh]),
            };
            reductions.push((
                from,
                self.proof(J::SatPreserving { from, to }, Rule::Array(rule)),
            ));
        }
        if let Some(a) = proof.abstraction {
            let (from, to) = (map[&a.from], map[&a.to]);
            let mut replacements: Vec<_> = a
                .replacements
                .iter()
                .map(|(x, y)| (map[x], self.id(map[y])))
                .collect();
            replacements.sort_unstable_by_key(|r| r.0);
            let rule = A::OneSidedAbstraction {
                replacements,
                retained,
            };
            reductions.push((
                from,
                self.proof(J::SatPreserving { from, to }, Rule::Array(rule)),
            ));
        }
        let mut id = self.proof(
            J::Refutation {
                formula: map[&proof.residual],
            },
            Rule::Slr1 {
                split_top_and: proof.split_top_and,
                bytes: proof.slr1,
            },
        );
        for (formula, step) in reductions.into_iter().rev() {
            id = self.proof(J::Refutation { formula }, Rule::Refute(step, id));
        }
        Ok(id)
    }
    fn affine_reach(&mut self, roots: [X; 2]) -> Option<(Vec<X>, HashMap<X, X>)> {
        // Reuse the projection tables as the work queue and visited set.
        // Prepay each incoming edge as a possible insertion, allowing for
        // geometric growth and spare hash buckets, including the first four.
        let mut back = Vec::new();
        let mut ids = HashMap::new();
        let mut enqueue = |xs: &[X], back: &mut Vec<X>| {
            let bytes = xs
                .len()
                .checked_mul(4 * (size_of::<X>() + size_of::<(X, X)>() + 1))?;
            self.affine_budget.charge_scratch(xs.len(), bytes).ok()?;
            for &x in xs {
                if ids.insert(x, x).is_none() {
                    back.push(x);
                }
            }
            Some(())
        };
        enqueue(&roots, &mut back)?;
        let mut cursor = 0;
        while let Some(&x) = back.get(cursor) {
            enqueue(&self.nodes[x.0 as usize].args, &mut back)?;
            cursor += 1;
        }
        let n = back.len();
        self.affine_budget
            .charge_scratch(
                n.checked_mul(1 + n.ilog2() as usize)?,
                n.checked_mul(size_of::<Expr>())?,
            )
            .ok()?;
        back.sort_unstable();
        Some((back, ids))
    }
    pub(super) fn affine(&mut self, lhs: X, rhs: X) -> Option<ProofId> {
        // Both type checking and GF(2) scratch are indexed by the DAG.
        // Project to this pair, then return every bit to its original ID.
        let (back, mut ids) = self.affine_reach([lhs, rhs])?;
        let mut nodes = Vec::with_capacity(back.len());
        let mut declarations = vec![];
        for &x in &back {
            let src = &self.nodes[x.0 as usize];
            let payload = if let Op::Bits(bits) = &src.op {
                bits.little_endian().len()
            } else {
                0
            };
            let bytes = size_of_val(src.args.as_slice()).checked_add(payload)?;
            self.affine_budget
                .charge_scratch(1 + src.args.len() + payload, bytes)
                .ok()?;
            let mut node = src.clone();
            for a in &mut node.args {
                *a = ids[a];
            }
            if let Op::Var(d) = node.op {
                let decl = &self.decl[d.0 as usize];
                let len = decl.name.len();
                self.affine_budget
                    .charge_scratch(1 + len, 4 * size_of::<Declaration>() + len)
                    .ok()?;
                node.op = Op::Var(D(declarations.len() as u32));
                declarations.push(decl.clone());
            }
            ids.insert(x, X(nodes.len() as u32));
            nodes.push(node);
        }
        let dag = k::TypedDag::check(&declarations, &nodes, &mut self.affine_budget).ok()?;
        let mut affine =
            k::gf2::propose_equality(&dag, ids[&lhs], ids[&rhs], &mut self.affine_budget).ok()?;
        affine.left = lhs;
        affine.right = rhs;
        for bit in affine
            .demanded_roots
            .iter_mut()
            .chain(&mut affine.shared_atoms)
        {
            bit.expr = back[bit.expr.0 as usize];
        }
        Some(self.proof(
            J::TermEq {
                ctx: ROOT,
                lhs,
                rhs,
            },
            Rule::Affine(affine),
        ))
    }
    pub(super) fn equal(&mut self, lhs: X, rhs: X, facts: &[X]) -> Result<Evidence> {
        if lhs == rhs {
            return Ok(Evidence::Direct);
        }
        let eq = self.prop(Op::Eq, &[lhs, rhs]);
        self.establish(eq, facts)
    }
    pub(super) fn fact(&mut self, term: X, facts: &[X]) -> Result<i::Fact> {
        Ok(i::Fact {
            term,
            evidence: self.establish(term, facts)?,
        })
    }
    pub(super) fn atom(&mut self, goal: X, facts: &[X]) -> Result<Evidence> {
        if self.node(goal).op == Op::Eq {
            let (lhs, rhs) = (self.node(goal).args[0], self.node(goal).args[1]);
            if lhs == rhs {
                return Ok(Evidence::Core(self.proof(
                    J::TermEq {
                        ctx: ROOT,
                        lhs,
                        rhs,
                    },
                    Rule::Refl,
                )));
            }
            if self
                .reach(&[lhs, rhs])
                .iter()
                .any(|&x| matches!(self.node(x).op, Op::BvXor | Op::Xor))
                && let Some(id) = self.affine(lhs, rhs)
            {
                return Ok(Evidence::Core(id));
            }
        }
        let bad = self.prop(Op::Not, &[goal]);
        if let Some(proof) = self.preserve(goal, bad, facts)? {
            return Ok(Evidence::Core(proof));
        }
        if let Some(proof) = self.discharge(goal, bad, facts)? {
            return Ok(Evidence::Core(proof));
        }
        if let Some(proof) = self.abstract_offsets(goal, bad, facts)? {
            return Ok(Evidence::Core(proof));
        }
        if let Some(proof) = self.specialize(goal, bad, facts)? {
            return Ok(Evidence::Core(proof));
        }
        self.residual(goal, bad, facts)
    }
    /// Propose a smaller set of occurrences for large composed RAM
    /// sequents. The live solver is an untrusted *slicer*, never evidence.
    /// Keep a group on SAT or Unknown. A canonical refutation of the chosen
    /// slice, plus WeakenConjuncts, is still mandatory.
    fn trim(&self, from: X, frame: &[X]) -> Result<Vec<u32>> {
        let (raw, root, ids) = self.compact(from)?;
        if ids
            .iter()
            .filter(|&&id| self.node(id).op == Op::Store)
            .take(4)
            .count()
            < 4
        {
            return Ok(vec![]);
        }
        let mut s = sat_smt::Solver::new();
        s.set_tick_limit(Some(8_000_000));
        let lower = raw.lower(&mut s, &[root])?;
        let terms: HashMap<_, _> = raw.nodes().zip(ids).map(|((id, _), x)| (x, id)).collect();
        let data = frame
            .iter()
            .map(|x| lower.term(&s, terms[x]))
            .collect::<Result<Vec<_>>>()?;
        let mut indices: Vec<_> = (0..frame.len() as u32).collect();
        let mut pending = vec![(0, frame.len() - 1)];
        let mut tests = 0;
        let mut trial = Vec::with_capacity(data.len());
        while let Some((lo, hi)) = pending.pop() {
            if lo >= hi || tests >= 48 {
                break;
            }
            tests += 1;
            trial.clear();
            trial.extend(
                indices.iter().filter_map(|&i| {
                    (!(lo..hi).contains(&(i as usize))).then_some(data[i as usize])
                }),
            );
            if matches!(s.check_sat_assuming(&trial), sat_smt::SolveResult::Unsat(_)) {
                indices.retain(|&i| !(lo..hi).contains(&(i as usize)));
            } else if hi - lo > 1 {
                let mid = lo + (hi - lo) / 2;
                pending.extend([(lo, mid), (mid, hi)]);
            }
        }
        Ok(indices)
    }
    pub(super) fn residual(&mut self, goal: X, bad: X, facts: &[X]) -> Result<Evidence> {
        // Slicing retains occurrence indices, including repeated hypotheses.
        // Unsat suffices on a subset; a failed reduced query never gives a
        // verdict on the root. Reconstruct the full frame in that case.
        let mut frame = facts.to_vec();
        frame.push(bad);
        let from = self.and(&frame);
        let live: HashSet<_> = self
            .reach(&[goal])
            .into_iter()
            .filter(|&x| matches!(self.node(x).op, Op::Var(_)))
            .collect();
        let mut selected = Vec::new();
        let mut cone = Vec::new();
        let mut lane = Vec::new();
        let reads = &self.node(goal).args;
        let single =
            self.node(goal).op == Op::Eq && reads.iter().all(|&x| self.node(x).op == Op::Select);
        for (idx, &x) in facts.iter().enumerate() {
            if self.node(x).op == Op::Bool(true) {
                continue;
            }
            let vars = self.reach(&[x]);
            if single
                && vars
                    .iter()
                    .all(|&v| self.node(v).op != Op::Select || reads.contains(&v))
            {
                lane.push(idx as u32);
            }
            if vars.iter().any(|v| live.contains(v)) {
                selected.push(idx as u32);
                if vars
                    .iter()
                    .all(|v| !matches!(self.node(*v).op, Op::Var(_)) || live.contains(v))
                {
                    cone.push(idx as u32);
                }
            }
        }
        selected.push(facts.len() as u32);
        if cone.len() + 1 < selected.len() {
            cone.push(facts.len() as u32)
        } else {
            cone.clear()
        }
        // A read across a call needs the guard's slice bases and lengths
        // as well as both RAMs and the index. Keep the guard cone before
        // trying unrelated register and layout facts from the same lane.
        let mut guarded = Vec::new();
        if !lane.is_empty() {
            let mut support = HashSet::new();
            for &i in &lane {
                let f = self.node(facts[i as usize]);
                if f.op == Op::Implies {
                    let body = self.node(f.args[1]);
                    if body.op == Op::Eq
                        && (body.args == *reads || body.args == [reads[1], reads[0]])
                    {
                        support.extend(self.reach(&[facts[i as usize]]));
                    }
                }
            }
            if !support.is_empty() {
                guarded.extend(lane.iter().copied().filter(|&i| {
                    self.reach(&[facts[i as usize]])
                        .iter()
                        .all(|v| !matches!(self.node(*v).op, Op::Var(_)) || support.contains(v))
                }));
                if guarded.len() < lane.len() {
                    guarded.push(facts.len() as u32);
                } else {
                    guarded.clear();
                }
            }
            lane.push(facts.len() as u32);
        }
        let mut failed = vec![];
        for attempt in 0..5 {
            let selected = match attempt {
                0 => std::mem::take(&mut cone),
                4 => std::mem::take(&mut selected),
                3 => std::mem::take(&mut lane),
                2 => std::mem::take(&mut guarded),
                1 if facts.len() >= 24
                    && live
                        .iter()
                        .any(|&v| matches!(self.node(v).sort, Sort::Array { .. })) =>
                {
                    let Ok(slice) = self.trim(from, &frame) else {
                        continue;
                    };
                    slice
                }
                _ => continue,
            };
            if selected.is_empty() || selected.len() == frame.len() {
                continue;
            }
            let kept: Vec<_> = selected.iter().map(|&i| frame[i as usize]).collect();
            let to = self.and(&kept);
            let proof = match self.refute(to) {
                Ok(p) => p,
                Err(e) => {
                    failed.push((attempt, selected.len(), e));
                    continue;
                }
            };
            let weaken = self.proof(
                J::SatPreserving { from, to },
                Rule::WeakenConjuncts(selected),
            );
            return Ok(Evidence::Core(self.proof(
                J::Refutation { formula: from },
                Rule::Refute(weaken, proof),
            )));
        }
        self.refute(from).map(Evidence::Core).map_err(|e| {
            invalid((
                "goal",
                goal,
                self.node(goal),
                "slices",
                failed,
                "full",
                frame.len(),
                e,
            ))
        })
    }
}

/// Only expression positions change. Row, exchange and coefficient indices
/// still address their original lists; declaration IDs live in the DAG.
fn remap_algebraic(
    proof: &mut k::exchange::Algebraic,
    expr: impl Fn(&mut X) -> Result<()>,
) -> Result<()> {
    use k::exchange::{Contradiction, Derivation, RowOrigin, WordFact};
    let origin = |o: &mut RowOrigin| {
        if let RowOrigin::Input { expr: id, .. } = o {
            expr(id)?;
        }
        Ok(())
    };
    let gf2 = |s: &mut k::gf2::Gf2System| {
        for bit in &mut s.columns {
            expr(&mut bit.expr)?;
        }
        s.rows
            .iter_mut()
            .try_for_each(|row| origin(&mut row.origin))
    };
    let modular = |s: &mut k::modular::ModSystem| {
        for atom in &mut s.columns {
            expr(&mut atom.expr)?;
        }
        for row in &mut s.rows {
            origin(&mut row.origin)?;
            for step in &mut row.steps {
                expr(&mut step.expr)?;
                if let Some([a, b]) = &mut step.carry_sum {
                    expr(a)?;
                    expr(b)?;
                }
            }
        }
        Ok(())
    };
    for exchange in &mut proof.exchanges {
        match &mut exchange.fact {
            WordFact::Constant { term, .. } => expr(term)?,
            WordFact::Equal { left, right, .. } => {
                expr(left)?;
                expr(right)?;
            }
        }
        match &mut exchange.derivation {
            Derivation::Gf2 { system, .. } => gf2(system)?,
            Derivation::Modular { system, .. } => modular(system)?,
        }
    }
    match &mut proof.contradiction {
        Contradiction::Gf2 { system, .. } => gf2(system),
        Contradiction::Modular { system, .. } => modular(system),
    }
}

/// Evidence addresses the caller's raw DAG. Only expressions reachable
/// from the two sides can be referenced in the compact statement.
pub fn equation(
    raw: &RawExprArena,
    left: p::ExprId,
    right: p::ExprId,
    mode: LratProfile,
    algebraic: Option<k::exchange::Algebraic>,
) -> Result<Packet> {
    let mut dag = Dag::new(mode);
    let mut map = HashMap::new();
    let roots = raw.topological(&[left, right])?;
    dag.import_raw(raw, &roots, &mut map, Some(Ownership::ImmutableFormal))?;
    let lhs = *map.get(&left).ok_or(Error::InvalidTerm)?;
    let rhs = *map.get(&right).ok_or(Error::InvalidTerm)?;
    let statement = dag.mathematical(lhs, rhs)?;
    let proof = if let Some(mut a) = algebraic {
        if dag.node(rhs).op != Op::Bool(false) {
            return Err(Error::InvalidTerm);
        }
        remap_algebraic(&mut a, |id| {
            let pos = roots
                .binary_search_by_key(&id.0, |raw| raw.index())
                .map_err(|_| Error::InvalidTerm)?;
            *id = map[&roots[pos]];
            Ok(())
        })?;
        dag.proof(J::Refutation { formula: lhs }, Rule::Algebraic(a))
    } else if let Some(proof) = dag.affine(lhs, rhs) {
        proof
    } else {
        let eq = dag.prop(Op::Eq, &[lhs, rhs]);
        let bad = dag.prop(Op::Not, &[eq]);
        dag.refute(bad)?
    };
    dag.package(statement, vec![], vec![], Some(proof))
}

#[test]
fn exhausted_affine_budget_stops_before_root_access() {
    let mut dag = Dag::new(LratProfile::RupOnly);
    for (max_work, max_allocated_bytes) in [(0, usize::MAX), (usize::MAX, 0)] {
        dag.affine_budget = CheckerBudget::new(CheckerLimits {
            max_work,
            max_allocated_bytes,
            ..CheckerLimits::default()
        });
        // The empty arena deliberately has no root to visit or clone.
        assert!(dag.affine(X(0), X(1)).is_none());
        assert_eq!(dag.affine_budget.allocated_bytes(), 0);
    }
}

/// A raw batch is mathematical only. Sampled witnesses are carried under
/// their original grade; they cannot be consumed as an entry contract.
#[derive(Debug)]
pub enum RawPacket {
    Refutation(p::QueryId, Packet),
    /// Proves `query[assignment] == true`, not an open or universally
    /// quantified equation. Bind to the original plan with `check_instance`
    /// and replay the mathematical packet as separate checks.
    Witness {
        query: p::QueryId,
        kind: p::WitnessKind,
        assignment: Vec<(p::DeclId, WitnessValue)>,
        packet: Packet,
    },
}
impl RawPacket {
    /// Rebuild the exact concrete LHS from the caller's original roots.
    /// No solver or proof bytes participate in this comparison.
    pub fn check_instance(&self, plan: &p::RawObligationPlan, mode: LratProfile) -> Result<()> {
        let Self::Witness {
            query,
            kind,
            assignment,
            packet,
        } = self
        else {
            return Err(Error::InvalidContext);
        };
        let mut dag = Dag::new(mode);
        let lhs = dag.instance(plan, *query, *kind, assignment)?;
        let yes = dag.bool(true);
        if dag.mathematical(lhs, yes)?.expected != packet.expected {
            return Err(Error::InvalidContext);
        }
        Ok(())
    }
}
impl Dag {
    fn instance(
        &mut self,
        plan: &p::RawObligationPlan,
        query: p::QueryId,
        kind: p::WitnessKind,
        assignment: &[(p::DeclId, WitnessValue)],
    ) -> Result<X> {
        let q = &plan.get_query(query)?.plan;
        if !matches!(q.purpose(),p::QueryPurpose::Witness{kind:k,..} if *k==kind) {
            return Err(Error::InvalidContext);
        }
        let raw = plan.arena().expressions();
        let needed = raw.topological(q.roots())?;
        let mut map = HashMap::new();
        for (decl, v) in assignment {
            let id = decl.expr();
            if needed.binary_search(&id).is_err()
                || !matches!(raw.node(id)?.kind, RawKind::Declaration(_))
                || map.contains_key(&id)
            {
                return Err(Error::InvalidContext);
            }
            map.insert(
                id,
                self.concrete(dag::sort(raw.sort(id)?.solver_sort())?, v)?,
            );
        }
        // Unbound declarations fail import: the valuation must be total.
        self.import_raw(raw, q.roots(), &mut map, None)?;
        Ok(self.and(&q.roots().iter().map(|x| map[x]).collect::<Vec<_>>()))
    }
}

/// Rebuild the winning partition, not a heuristic's failed proposal. Each
/// root carries its own exact ordered premise and violation occurrences.
pub fn obligations(
    plan: &p::RawObligationPlan,
    covers: &[p::RawCover],
    discharge: &p::RawDischarge,
    mode: LratProfile,
) -> Result<Vec<RawPacket>> {
    if discharge.source() != plan.source()
        || discharge.binding_scope() != p::RawBindingScope::Independent
    {
        return Err(Error::InvalidContext);
    }
    plan.complete_cover(covers)?;
    let mut evidence = discharge.evidence().iter().peekable();
    let mut result = Vec::new();
    for cover in covers {
        let root = plan.get_query(cover.root)?;
        let mut dag = Dag::new(mode);
        let mut map = HashMap::new();
        let assertions: Vec<_> = root
            .plan
            .obligations()
            .iter()
            .map(|id| plan.obligations()[id.index()].goal.assertion)
            .collect();
        let mut roots = root.plan.roots().to_vec();
        roots.extend(&assertions);
        dag.import_raw(
            plan.arena().expressions(),
            &roots,
            &mut map,
            Some(Ownership::ImmutableFormal),
        )?;
        if let p::QueryPurpose::Witness { kind, .. } = root.plan.purpose() {
            if !matches!(evidence.next(),Some(p::RawEvidence::Witness(id,k)) if *id==cover.root && k==kind)
            {
                return Err(Error::InvalidContext);
            }
            let query = dag.and(&root.plan.roots().iter().map(|x| map[x]).collect::<Vec<_>>());
            let mut model: HashMap<_, _> = dag.model(query)?.into_iter().collect();
            let mut assignment = vec![];
            for d in plan.arena().declarations() {
                if let Some(&x) = map.get(&d.id.expr())
                    && let Some(v) = model.remove(&dag.id(x))
                {
                    assignment.push((d.id, v));
                }
            }
            let mut dag = Dag::new(mode);
            let closed = dag.instance(plan, root.id, *kind, &assignment)?;
            let yes = dag.bool(true);
            let statement = dag.mathematical(closed, yes)?;
            let eq = dag.prop(Op::Eq, &[closed, yes]);
            let neg = dag.prop(Op::Not, &[eq]);
            let proof = dag.refute(neg)?;
            result.push(RawPacket::Witness {
                query: root.id,
                kind: *kind,
                assignment,
                packet: dag.package(statement, vec![], vec![], Some(proof))?,
            });
            continue;
        }
        let domain = dag.and(&root.plan.fixed().iter().map(|x| map[x]).collect::<Vec<_>>());
        let formula = |dag: &mut Dag, q: &p::RawQuery| {
            let mut frame = vec![domain];
            frame.extend(q.plan.occurrences().iter().map(|(_, x)| map[x]));
            let bad: Vec<_> = q
                .plan
                .obligations()
                .iter()
                .map(|id| map[&plan.obligations()[id.index()].goal.assertion])
                .collect();
            frame.push(if bad.len() == 1 {
                bad[0]
            } else {
                dag.prop(Op::Or, &bad)
            });
            dag.and(&frame)
        };
        let full = formula(&mut dag, root);
        let no = dag.bool(false);
        let statement = dag.mathematical(full, no)?;
        let parts = if matches!(evidence.peek(),Some(p::RawEvidence::Refutation(id,_)) if *id==root.id)
        {
            std::slice::from_ref(&root.id)
        } else {
            &cover.partitions
        };
        let mut partitions = Vec::new();
        for &id in parts {
            if !matches!(evidence.next(),Some(p::RawEvidence::Refutation(q,_)) if *q==id) {
                return Err(Error::InvalidContext);
            }
            let part = plan.get_query(id)?;
            let selected = formula(&mut dag, part);
            let proof = dag.refute(selected)?;
            let premises = part
                .premises
                .iter()
                .map(|p| {
                    root.premises
                        .iter()
                        .position(|x| x == p)
                        .expect("validated subset") as u32
                })
                .collect();
            let violations = part
                .plan
                .obligations()
                .iter()
                .map(|p| {
                    root.plan
                        .obligations()
                        .iter()
                        .position(|x| x == p)
                        .expect("validated cover") as u32
                })
                .collect();
            partitions.push(k::judgment::Partition {
                premises,
                violations,
                proof,
            });
        }
        let proof = if assertions.len() > 1 {
            dag.proof(
                J::Refutation { formula: full },
                Rule::CompleteCover(partitions),
            )
        } else {
            let part = partitions.remove(0);
            let J::Refutation { formula: to } = dag.proofs[part.proof.0 as usize].conclusion else {
                return Err(Error::InvalidContext);
            };
            if to == full {
                part.proof
            } else {
                let indices = std::iter::once(0)
                    .chain(part.premises.iter().map(|x| x + 1))
                    .chain([root.premises.len() as u32 + 1])
                    .collect();
                let step = dag.proof(
                    J::SatPreserving { from: full, to },
                    Rule::WeakenConjuncts(indices),
                );
                dag.proof(
                    J::Refutation { formula: full },
                    Rule::Refute(step, part.proof),
                )
            }
        };
        result.push(RawPacket::Refutation(
            root.id,
            dag.package(statement, vec![], vec![], Some(proof))?,
        ));
    }
    if evidence.next().is_some() {
        return Err(Error::InvalidContext);
    }
    Ok(result)
}
