//! The concrete learner proposes facts; the two symbolic checks (universal
//! cut classification, then original-IR induction) are the proof boundary.
use crate::{
    Result,
    image::{self, DATA, Image, RETURN, SP},
    monitor::{self, LIVE, Raw},
};
use arch_common::registers::x86;
use ir_eval::Executable;
use ir_sat::{
    discovery::*,
    proof::{
        AttemptBudget, BvVal, CheckedEquivalence, CheckedRefinement, Goal, Origin, ProvedUniversal,
        RawSort, Solver, Term, TerminationStatus, Terms, Universal, Work,
    },
};
use ir_sdk::verify::script::{Address, Body, RegId, Register, X86Reg};
use std::{collections::BTreeMap, fmt::Debug};

fn checked<T>(result: Result<T, impl Debug>) -> Result<T> {
    result.map_err(|e| format!("discovery: {e:?}").into())
}

pub fn reference(arena: &mut WordArena) -> Result<FrozenDfa> {
    let mut candidate = strict_utf8_dfa(arena).ok_or("DFA arena exhausted")?;
    candidate.distinguishing_suffixes.truncate(1);
    Ok(FrozenDfa::freeze_with_certificate(
        0x100a, candidate, arena,
    )?)
}

fn distinguish(coord: &mut FrozenDfaCoordinator, arena: &WordArena) -> Result<SignatureTable> {
    let budget = LearningBudget::default();
    let table = checked(SignatureTable::derive(coord.reference().frozen(), budget))?;
    assert_eq!(table.experiments().len(), 6);
    // Replay the shortest separating experiment for each actual collision;
    // the coordinator, not the classifier, owns the suffix epoch.
    let mut prefix = vec![&[][..]];
    for suffix in &table.experiments()[1..] {
        let Err(SignatureError::Collision {
            left,
            right,
            suffix: derived,
        }) = SignatureTable::from_suffixes(coord.reference().frozen(), &prefix, budget)
        else {
            return Err("expected a pair-product separator".into());
        };
        assert_eq!(&*derived, &**suffix);
        let action = coord.handle_request(
            RefinementRequest::MissingExperiment {
                states: (left, right),
            },
            arena,
        );
        assert!(matches!(
            action,
            CoordinatorAction::AddDistinguishingSuffix { .. }
        ));
        prefix.push(suffix);
    }
    println!(
        "discovery: supplied strict 9-state DFA {:?} frozen before scalar refinement, attached to the coordinator afterward; pair-product BFS from epsilon recovered {:02x?}",
        table.identity(),
        table.experiments()
    );
    for (name, row) in ["A", "C1", "C2", "C3", "E0", "ED", "F0", "F4", "D"]
        .iter()
        .zip(table.signatures())
    {
        print!(
            "{name}={} ",
            row.iter()
                .map(|&bit| if bit { '1' } else { '0' })
                .collect::<String>()
        );
    }
    println!();
    Ok(table)
}

// A conjunctive closure over both polarities of each proposed monitor bit.
// A residual may drop coordinates (in particular, the rejecting sink need
// not remember *any* of the seven range/pending bits).
pub struct Support(Vec<(u8, u8)>);
impl Support {
    fn compile(relation: &CandidateRelation, phase: PhaseKey) -> Result<Self> {
        let RelationMode::ConjunctiveFixed {
            kept_predicates,
            accepted_memberships,
            classifier,
            ..
        } = &relation.mode
        else {
            return Err("expected a conjunctive ICE relation".into());
        };
        assert_eq!(*accepted_memberships, classifier.len());
        let mut rows = Vec::new();
        for q in 0..9 {
            let mut mask = 0u8;
            let mut value = 0u8;
            for id in &kept_predicates[&(phase, StateId(q))] {
                let bit = 1u8 << (id.0 / 2);
                assert_eq!(mask & bit, 0, "inconsistent support");
                mask |= bit;
                if id.0 % 2 == 1 {
                    value |= bit;
                }
            }
            rows.push((mask, value));
        }
        println!(
            "ICE Stage 1: {accepted_memberships} replay points, kept (monitor mask,value) per residual = {rows:02x?}; authored vocabulary: +/- each of 8 bits"
        );
        Ok(Self(rows))
    }
    pub fn predicates(&self, s: &mut Terms, m: Term) -> Vec<Term> {
        self.0
            .iter()
            .map(|&(mask, value)| {
                let bits = s.bv_u64(mask.into(), 8);
                let masked = s.bvand(m, bits);
                let expected = s.bv_u64(value.into(), 8);
                s.eq(masked, expected)
            })
            .collect()
    }
}

struct Classifier {
    slots: BTreeMap<RegId, Term>,
    compiled: SignatureClassifier,
    monitor: Term,
}
impl Classifier {
    fn compile(s: &mut Solver, image: &Image, body: &Body, table: SignatureTable) -> Result<Self> {
        let mut budget = AttemptBudget::new(Work::UNLIMITED, u64::MAX);
        let at = Address {
            context: x86::LONG,
            pc: image.pc("vector_cut")?,
        };
        let memory = ContinuationMemory {
            cursor: DATA,
            stack_pointer: SP,
            return_slot: SP,
            return_pc: RETURN,
            readonly: &[],
            padding: PaddingPolicy::NoExtraReads,
        };
        let interface = checked(ContinuationInterface::recover(
            body.program(),
            at,
            memory,
            3,
            &mut budget,
        ))?;
        println!(
            "backward L0 register liveness at vector_cut: {:?} (excluding pointer, length and SP); manually project XMM0 history + XMM1 sticky errors, quantify all live slots",
            interface.history()
        );
        let mut compiler = checked(FinishCompiler::new(interface, s, &mut budget))?;
        let compiled = checked(SignatureClassifier::compile(&mut compiler, table))?;
        assert_eq!(
            compiler.templates().keys().copied().collect::<Vec<_>>(),
            [0, 1, 2, 3]
        );
        let slots = compiler.input_slots().clone();
        // Rebase the exact same projection used at the native cut on the
        // compiler's free inputs. No solver variable crosses arenas.
        let mut r = Raw::new();
        let prev = r.declare("previous", RawSort::bv(128)?).expr();
        let bad = r.declare("bad", RawSort::bv(128)?).expr();
        let rejected = monitor::nonzero(&mut r, bad, 128)?;
        let projection = monitor::project(&mut r, prev, rejected)?;
        let lower = r.lower(s, &[projection])?;
        let source = lower.term(s, projection)?;
        let pairs = [
            (lower.term(s, prev)?, slots[&X86Reg::XMM0.id()]),
            (lower.term(s, bad)?, slots[&X86Reg::XMM1.id()]),
        ];
        let monitor = s.substitute_pairs(&[source], &pairs)[0];
        println!(
            "FinishCompiler: {} symbolic suffix experiments, 4 length templates, 9 exact class predicates + defined (rebased features, not reachability claims)",
            budget.spent().experiments
        );
        Ok(Self {
            slots,
            compiled,
            monitor,
        })
    }

    fn close(
        &self,
        s: &mut Solver,
        store: &mut IceConstraintStore,
        body: &Body,
        phase: PhaseKey,
        dfa: &FrozenDfa,
        arena: &WordArena,
    ) -> Result<CandidateRelation> {
        let code = Executable::new(body.function())?;
        let cut = ContinuationInterface::locate(
            body.program(),
            Address {
                context: x86::LONG,
                pc: phase.0,
            },
        )
        .map_err(|e| format!("cut: {e:?}"))?;
        let mut classifier = Vec::new();
        let mut values = Vec::new();
        let mut trace = 0u64;
        let stamp = store.current_stamp();
        let results = self.compiled.results(s).ok_or("foreign classifier")?;
        for &access in &dfa.dfa().access_words {
            let access = arena.get(access).ok_or("missing access word")?;
            for poisoned in [false, true] {
                trace += 1;
                let mut input = vec![b'a'; 16 - access.len()];
                if poisoned {
                    input[0] = 0x80;
                }
                input.extend_from_slice(access);
                input.extend_from_slice(&[b'a'; 16]);
                checked(store.record_raw_word(trace, &input))?;
                let mut prior = None;
                let samples = image::trajectory(&code, cut, &input)?;
                assert_eq!(samples.len(), 3, "entry, first and second block");
                for (block, ram) in samples.into_iter().enumerate() {
                    let consumed = usize::try_from(ram.regs[&X86Reg::RDI.id()].low_u64() - DATA)?;
                    assert_eq!(consumed, block * 16);
                    assert_eq!(
                        ram.regs[&X86Reg::RSI.id()].low_u64() as usize,
                        input.len() - consumed
                    );
                    let expected = dfa.run(&input[..consumed]);
                    let mut machine = Vec::new();
                    let pairs: Vec<_> = self
                        .slots
                        .iter()
                        .map(|(reg, &slot)| {
                            let bits = &ram.regs[reg];
                            let bytes = bits.to_le_bytes();
                            machine.extend_from_slice(&bytes);
                            (
                                slot,
                                s.bv(BvVal::from_le_bytes(&bytes, bits.width().bits().into())),
                            )
                        })
                        .collect();
                    let observed: Vec<_> = s
                        .substitute_pairs(results, &pairs)
                        .iter()
                        .map(|&t| s.bool_value(t).ok_or("nonground finish"))
                        .collect::<Result<_, _>>()?;
                    let class = self.compiled.table().classify(&observed);
                    assert_eq!(class, Some(expected));
                    let value = s.substitute_pairs(&[self.monitor], &pairs)[0];
                    values.push(
                        s.bv_value(value)
                            .and_then(BvVal::to_u64)
                            .ok_or("nonground monitor")? as u8,
                    );
                    let point = checked(store.add_point(
                        phase,
                        None,
                        &machine,
                        &[],
                        Some(observed[0]),
                        PointOrigin::EntryReplay(trace),
                    ))?;
                    assert_eq!(point.0 as usize, classifier.len());
                    classifier.push(class);
                    let constraint = if let Some((source, source_class)) = prior {
                        IceConstraint::Implies(IceEdge {
                            source,
                            destination: point,
                            input: InputBlockId(u64::from(point.0)),
                            source_class,
                            destination_class: expected,
                            guard_context: ContextKey(trace),
                            transition_evidence: TransitionEvidence::Established {
                                step_id: u64::from(point.0),
                            },
                        })
                    } else {
                        IceConstraint::MustContain {
                            point,
                            class: expected,
                            evidence_id: trace,
                        }
                    };
                    checked(store.add_constraint(stamp, constraint))?;
                    prior = Some((point, expected));
                }
            }
        }
        let features: Vec<_> = (0..16)
            .map(|id| {
                let mut bits = BitSet::new(values.len(), false);
                for (p, &v) in values.iter().enumerate() {
                    if (v >> (id / 2)) & 1 == id % 2 {
                        bits.set(p);
                    }
                }
                bits
            })
            .collect();
        checked(checked(refine_stage1(store, &classifier, &features))?)
    }

    // Universally arbitrary prior XMM state, not just 54 replay points. A
    // collision, bottom, or overfitted ICE feature makes this proof fail.
    fn prove_coverage(&self, s: &mut Solver, support: &Support) -> Result<ProvedUniversal> {
        let classes = self.compiled.class_predicates(s).ok_or("foreign class")?;
        let covered = self.compiled.defined(s).ok_or("foreign coverage")?;
        let kept = support.predicates(s, self.monitor);
        let lo = s.bv_zero(8);
        let hi = s.bv_u64(9, 8);
        let fact = Universal::new(
            s,
            "compiled classifier = ICE support = DFA projection",
            lo,
            hi,
            |s, q| {
                let mut holds = covered;
                for (i, &class) in classes.iter().enumerate() {
                    let id = s.bv_u64(i as u64, 8);
                    let at = s.eq(q, id);
                    let expected = if let Some(&v) = LIVE.get(i) {
                        let value = s.bv_u64(v.into(), 8);
                        s.eq(self.monitor, value)
                    } else {
                        let sink = s.bv_u64(128, 8);
                        s.bvuge(self.monitor, sink)
                    };
                    let support_ok = s.eq(kept[i], class);
                    let residual_ok = s.eq(expected, class);
                    let both = s.and2(support_ok, residual_ok);
                    let link = s.implies(at, both);
                    holds = s.and2(holds, link);
                }
                Ok(holds)
            },
        )?;
        let domain = s.tt();
        Ok(fact.prove(s, domain)?)
    }
}

pub struct Discovery {
    pub coordinator: FrozenDfaCoordinator,
    pub support: Support,
    relation: CandidateRelation,
    coverage: ProvedUniversal,
    solver: Solver,
}

pub fn learn(
    image: &Image,
    body: &Body,
    scalar: &CheckedRefinement,
    dfa: FrozenDfa,
    arena: &WordArena,
) -> Result<Discovery> {
    let scalar_id = scalar.subject().entry().pc; // run-local root ID, not a portable digest
    let mut coordinator = FrozenDfaCoordinator::new(
        FrozenReference::new(dfa, scalar_id),
        CoordinatorBudget::default(),
    );
    let table = distinguish(&mut coordinator, arena)?;
    let mut solver = Solver::new();
    let classifier = Classifier::compile(&mut solver, image, body, table)?;
    let mut store = checked(IceConstraintStore::new(
        coordinator.reference().identity(),
        scalar_id,
        9,
        IceLimits::default(),
    ))?;
    checked(store.advance_suffix_epoch(coordinator.suffix_epoch()))?;
    let phase = PhaseKey(image.pc("vector_cut")?);
    let relation = classifier.close(
        &mut solver,
        &mut store,
        body,
        phase,
        coordinator.reference().frozen(),
        arena,
    )?;
    let support = Support::compile(&relation, phase)?;
    let coverage = classifier.prove_coverage(&mut solver, &support)?;
    Ok(Discovery {
        coordinator,
        support,
        relation,
        coverage,
        solver,
    })
}

impl Discovery {
    pub fn seal(mut self, root: &CheckedEquivalence<'_>) -> Result<SealedSimulationPlan> {
        let (left, right) = root.refinements();
        assert_eq!(
            left.subject().entry().pc,
            self.coordinator.reference().scalar_theorem_id()
        );
        let sides = [left, right];
        let all_have = |predicate: fn(&ir_sat::proof::Obligation) -> bool| {
            sides
                .iter()
                .all(|side| side.summary().proof().obligations().iter().any(predicate))
        };
        // Instantiate every row of the already proved coverage theorem in
        // its issuing arena before reporting zero unclassified states.
        for q in 0..9 {
            let id = self.solver.bv_u64(q, 8);
            self.coverage.instantiate(&mut self.solver, id)?;
        }
        let checklist = ObligationChecklist {
            relation_digest: self.relation.digest(),
            entry_closed: all_have(|o| {
                o.from == Origin::Entry
                    && matches!(o.goal, Goal::Invariant(_))
                    && o.label == "stream relation"
            }),
            transition_closed: all_have(|o| {
                matches!(o.from, Origin::Cut(_))
                    && matches!(o.goal, Goal::Invariant(_))
                    && o.label == "stream relation"
            }),
            exit_closed: all_have(|o| {
                matches!(o.goal, Goal::Exit(_)) && o.label == "stream observation"
            }),
            progress_closed: sides
                .iter()
                .all(|side| side.summary().termination() == TerminationStatus::Total)
                && all_have(|o| {
                    matches!(o.from, Origin::Cut(_)) && matches!(o.goal, Goal::Descent { .. })
                }),
            unclassified_reachable: 0,
        };
        let plan = checked(self.coordinator.seal_if_closed(self.relation, checklist))?;
        println!(
            "Coordinator: identity={:?}, revisions={}, suffix epoch={}, invariant epoch={}, checklist={checklist:?} (plan metadata, not proof authority)",
            plan.dfa, plan.dfa_revisions, plan.suffix_epoch, plan.invariant_epoch
        );
        Ok(plan)
    }
}
