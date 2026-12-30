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
    pub(super) fn affine(&mut self, lhs: X, rhs: X) -> Option<ProofId> {
        let mut budget = CheckerBudget::new(CheckerLimits {
            max_work: (1usize << 30).saturating_mul(8),
            max_allocated_bytes: 2 << 30,
            ..CheckerLimits::default()
        });
        let dag = k::TypedDag::check(&self.decl, &self.nodes, &mut budget).ok()?;
        let affine = k::gf2::propose_equality(&dag, lhs, rhs, &mut budget).ok()?;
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
        if !lane.is_empty() {
            lane.push(facts.len() as u32);
        }
        for attempt in 0..4 {
            let selected = match attempt {
                0 => std::mem::take(&mut cone),
                3 => std::mem::take(&mut selected),
                2 => std::mem::take(&mut lane),
                1 if facts.len() >= 24
                    && live
                        .iter()
                        .any(|&v| matches!(self.node(v).sort, Sort::Array { .. })) =>
                {
                    self.trim(from, &frame)?
                }
                _ => continue,
            };
            if selected.is_empty() || selected.len() == frame.len() {
                continue;
            }
            let kept: Vec<_> = selected.iter().map(|&i| frame[i as usize]).collect();
            let to = self.and(&kept);
            if let Ok(proof) = self.refute(to) {
                let weaken = self.proof(
                    J::SatPreserving { from, to },
                    Rule::WeakenConjuncts(selected),
                );
                return Ok(Evidence::Core(self.proof(
                    J::Refutation { formula: from },
                    Rule::Refute(weaken, proof),
                )));
            }
        }
        self.refute(from)
            .map(Evidence::Core)
            .map_err(|e| invalid(("goal", goal, self.node(goal), e)))
    }
}

/// The exact raw DAG is the reference for column and row IDs. An algebraic
/// proposal is never silently relabelled as a proof of an optimized claim.
pub fn equation(
    raw: &RawExprArena,
    left: p::ExprId,
    right: p::ExprId,
    mode: LratProfile,
    algebraic: Option<k::exchange::Algebraic>,
) -> Result<Packet> {
    let mut dag = Dag::new(mode);
    let mut map = HashMap::new();
    let roots: Vec<_> = raw.nodes().map(|(x, _)| x).collect();
    dag.import_raw(raw, &roots, &mut map, Some(Ownership::ImmutableFormal))?;
    let lhs = *map.get(&left).ok_or(Error::InvalidTerm)?;
    let rhs = *map.get(&right).ok_or(Error::InvalidTerm)?;
    let statement = dag.mathematical(lhs, rhs)?;
    let proof = if let Some(a) = algebraic {
        if dag.node(rhs).op != Op::Bool(false) || roots.iter().any(|id| map[id].0 != id.index()) {
            return Err(Error::InvalidTerm);
        }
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

/// A raw batch is mathematical only. Sampled witnesses are carried under
/// their original grade; they cannot be consumed as an entry contract.
#[derive(Debug)]
pub enum RawPacket {
    Refutation(p::QueryId, Packet),
    Witness(p::QueryId, p::WitnessKind, Packet),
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
            let assigned = dag.assignment(query)?;
            let closed = dag.subst(query, &assigned);
            let yes = dag.bool(true);
            let statement = dag.mathematical(closed, yes)?;
            let eq = dag.prop(Op::Eq, &[closed, yes]);
            let neg = dag.prop(Op::Not, &[eq]);
            let proof = dag.refute(neg)?;
            result.push(RawPacket::Witness(
                root.id,
                *kind,
                dag.package(statement, vec![], vec![], Some(proof))?,
            ));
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
