//! Tests for Track `99C` (`W3-U3`): relational ICE Stages 1–3, bounded
//! grammar widening, epoch invalidation, and Frozen-DFA coordinator rules
//! (§4a.10, §4a.12, §5.18 gates 7–13).

use ir_sat::discovery::{
    BitSet, CandidateDfa, CandidateRelation, ContextKey, CoordinatorAction, CoordinatorBudget,
    CoordinatorComponent, DfaIdentity, DiscoveryBlocker, FeatureKey, FrozenDfa,
    FrozenDfaCoordinator, FrozenReference, GrammarTier, HornConfig, HornConflictKind, HornOutcome,
    HornReason, IceConstraint, IceConstraintStore, IceEdge, IceError, IceLimits, InputBlockId,
    MAX_EXPR_DEPTH, ObligationChecklist, PhaseKey, PointOrigin, PredicateExpr, RefinementConfig,
    RefinementRequest, RelationMode, SealError, Stage1Outcome, StateId, TransitionEvidence,
    VerifiedPairedMismatch, VerifiedScalarReplay, VocabularyCatalog, WideningLimits, WordArena, refine_stage1,
    refine_with_horn_and_widening, solve_horn_partition, strict_utf8_dfa,
};

fn dfa_id(spec: u64, hash: u64) -> DfaIdentity {
    DfaIdentity {
        spec_id: spec,
        content_hash: hash,
    }
}

fn edge(
    source: ir_sat::discovery::PointId,
    destination: ir_sat::discovery::PointId,
    source_class: u32,
    destination_class: u32,
    evidence: TransitionEvidence,
) -> IceConstraint {
    IceConstraint::Implies(IceEdge {
        source,
        destination,
        input: InputBlockId(1),
        source_class: StateId(source_class),
        destination_class: StateId(destination_class),
        guard_context: ContextKey(0),
        transition_evidence: evidence,
    })
}

fn make_frozen_utf8(spec_id: u64) -> (WordArena, FrozenDfa) {
    let mut arena = WordArena::new(32, 4096);
    let dfa = strict_utf8_dfa(&mut arena).expect("strict utf8 dfa");
    let frozen = FrozenDfa::freeze_with_certificate(spec_id, dfa, &arena).expect("freeze utf8");
    (arena, frozen)
}

/// Builds a 1-state accept-all DFA in `arena` (distinct language from strict UTF-8).
fn make_accept_all_frozen(spec_id: u64, arena: &mut WordArena) -> FrozenDfa {
    let empty = arena.empty();
    let dfa = CandidateDfa {
        initial: StateId(0),
        accepting: vec![true],
        transitions: vec![[StateId(0); 256]],
        access_words: vec![empty],
        distinguishing_suffixes: vec![empty],
    };
    FrozenDfa::freeze_with_certificate(spec_id, dfa, arena).expect("freeze accept-all")
}

#[test]
fn stage1_monotone_closure_enlarges_and_triggers_newly_accepted_source() {
    let phase = PhaseKey(1);
    let mut store = IceConstraintStore::new(dfa_id(1, 100), 1, 3, IceLimits::default()).expect("ok");
    let st = store.current_stamp();
    let p0 = store
        .add_point(phase, None, &[0], &[], Some(true), PointOrigin::EntryReplay(1))
        .expect("ok");
    let p1 = store
        .add_point(phase, None, &[1], &[], Some(true), PointOrigin::CutReplay(2))
        .expect("ok");
    let p2 = store
        .add_point(phase, None, &[2], &[], Some(false), PointOrigin::CutReplay(3))
        .expect("ok");

    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            edge(
                p1,
                p2,
                0,
                2,
                TransitionEvidence::Established { step_id: 10 },
            ),
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::Forbidden {
                point: p2,
                class: StateId(2),
                reason: "bad terminal state",
            },
        )
        .expect("ok");

    let classifier = vec![Some(StateId(0)), Some(StateId(0)), Some(StateId(2))];
    let mut f0 = BitSet::new(3, false);
    f0.set(2);
    let mut f1 = BitSet::new(3, false);
    f1.set(0);
    f1.set(1);
    let evals = vec![f0, f1];

    match store.stage1_close(&classifier, &evals).expect("ok") {
        Stage1Outcome::ForbiddenConflict {
            point,
            class,
            derivation,
            ..
        } => {
            assert_eq!(point, p2);
            assert_eq!(class, StateId(2));
            assert!(derivation.len() >= 3);
            assert_eq!(derivation.first().expect("root").point, p0);
            assert_eq!(derivation.last().expect("leaf").point, p2);
            // Compacted parent indices must stay strictly `< i`.
            for (i, step) in derivation.iter().enumerate() {
                if let ir_sat::discovery::ActivationReason::Implication { parent_node, .. } =
                    step.reason
                {
                    assert!(parent_node < i);
                }
            }
        }
        other @ (Stage1Outcome::Closed { .. }
        | Stage1Outcome::ClassifierConflict { .. }
        | Stage1Outcome::ExcludedConflict { .. }
        | Stage1Outcome::BudgetExhausted { .. }) => {
            panic!("expected ForbiddenConflict via enlargement recheck, got {other:?}")
        }
    }
}

#[test]
fn stage1_catches_false_implication_without_must_contain() {
    let phase = PhaseKey(1);
    let mut store = IceConstraintStore::new(dfa_id(1, 101), 1, 2, IceLimits::default()).expect("ok");
    let st = store.current_stamp();
    let p_src = store
        .add_point(phase, None, &[0], &[], None, PointOrigin::CutReplay(1))
        .expect("ok");
    let p_dst = store
        .add_point(phase, None, &[1], &[], None, PointOrigin::CutReplay(2))
        .expect("ok");
    store
        .add_constraint(
            st,
            edge(
                p_src,
                p_dst,
                0,
                0,
                TransitionEvidence::Established { step_id: 1 },
            ),
        )
        .expect("ok");
    let classifier = vec![Some(StateId(0)), Some(StateId(0))];
    // f0 is true at p_src and false at p_dst, so initial K={f0} admits p_src
    // and rejects p_dst; seeding implication sources must fire and drop f0!
    let mut f0 = BitSet::new(2, false);
    f0.set(0);
    match store.stage1_close(&classifier, &[f0]).expect("ok") {
        Stage1Outcome::Closed {
            kept_predicates,
            accepted_memberships,
            ..
        } => {
            assert_eq!(accepted_memberships, 2);
            assert!(kept_predicates[&(phase, StateId(0))].is_empty());
        }
        other @ (Stage1Outcome::ClassifierConflict { .. }
        | Stage1Outcome::ExcludedConflict { .. }
        | Stage1Outcome::ForbiddenConflict { .. }
        | Stage1Outcome::BudgetExhausted { .. }) => {
            panic!("expected Closed after dropping f0, got {other:?}")
        }
    }
}

#[test]
fn stage1_rejects_fixed_classifier_conflict_without_weakening_predicates() {
    let phase = PhaseKey(2);
    let mut store = IceConstraintStore::new(dfa_id(1, 100), 1, 2, IceLimits::default()).expect("ok");
    let st = store.current_stamp();
    let p0 = store
        .add_point(phase, None, &[0x80], &[], Some(false), PointOrigin::EntryReplay(1))
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(1),
                evidence_id: 7,
            },
        )
        .expect("ok");
    let classifier = vec![Some(StateId(0))];
    match refine_stage1(&store, &classifier, &[]).expect("ok") {
        Err(DiscoveryBlocker::ClassifierConflict { point, class, .. }) => {
            assert_eq!(point, p0);
            assert_eq!(class, StateId(1));
        }
        other @ (Ok(_)
        | Err(DiscoveryBlocker::Stage1ForbiddenConflict { .. })
        | Err(DiscoveryBlocker::ExcludedConflict { .. })
        | Err(DiscoveryBlocker::InsufficientVocabulary { .. })
        | Err(DiscoveryBlocker::UnclassifiedReachable { .. })
        | Err(DiscoveryBlocker::BudgetExceeded { .. })) => {
            panic!("expected ClassifierConflict, got {other:?}")
        }
    }
}

#[test]
fn unknown_reachability_transition_stays_guarded_and_never_propagates() {
    let phase = PhaseKey(3);
    let mut store = IceConstraintStore::new(dfa_id(1, 100), 1, 2, IceLimits::default()).expect("ok");
    let st = store.current_stamp();
    let p0 = store
        .add_point(phase, None, &[1], &[], Some(true), PointOrigin::EntryReplay(1))
        .expect("ok");
    let p1 = store
        .add_point(
            phase,
            None,
            &[2],
            &[],
            None,
            PointOrigin::SymbolicOverapproxModel(9),
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            edge(
                p0,
                p1,
                0,
                1,
                TransitionEvidence::GuardedOverapprox { guard_id: 42 },
            ),
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::Forbidden {
                point: p1,
                class: StateId(1),
                reason: "guarded edge must not force forbidden state",
            },
        )
        .expect("ok");

    assert_eq!(store.active_implication_count(), 0);
    assert_eq!(store.guarded_implication_count(), 1);
    let classifier = vec![Some(StateId(0)), Some(StateId(0))];
    let outcome = store.stage1_close(&classifier, &[]).expect("ok");
    assert!(matches!(outcome, Stage1Outcome::Closed { accepted_memberships: 1, .. }));

    let horn = solve_horn_partition(&store, &[], &[], HornConfig::default()).expect("ok");
    assert!(matches!(horn, HornOutcome::Consistent { .. }));
}

#[test]
fn horn_collision_reports_conflicting_points_and_widens_cleanly() {
    let phase = PhaseKey(4);
    let mut store = IceConstraintStore::new(dfa_id(1, 200), 1, 2, IceLimits::default()).expect("ok");
    let st = store.current_stamp();
    let p0 = store
        .add_point(phase, None, &[0x20], &[], Some(true), PointOrigin::EntryReplay(1))
        .expect("ok");
    let p1 = store
        .add_point(phase, None, &[0xC2], &[], Some(false), PointOrigin::EntryReplay(2))
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: p1,
                class: StateId(1),
                evidence_id: 2,
            },
        )
        .expect("ok");

    let horn = solve_horn_partition(&store, &[], &[], HornConfig::default()).expect("ok");
    match horn {
        HornOutcome::Conflict { conflict, .. } => {
            assert!(matches!(
                conflict.kind,
                HornConflictKind::NonFunctionalCollision { .. }
            ));
            assert_eq!(conflict.conflicting_points, vec![p0, p1]);
            assert!(!conflict.same_cell_groups.is_empty());
            assert!(!conflict.derivation.is_empty());
        }
        other @ (HornOutcome::Consistent { .. }
        | HornOutcome::ExcludedConflict { .. }
        | HornOutcome::BudgetExhausted { .. }) => {
            panic!("expected NonFunctionalCollision, got {other:?}")
        }
    }

    let cfg = RefinementConfig {
        horn: HornConfig::default(),
        widening: WideningLimits {
            max_tier: GrammarTier::G2,
            max_slots: 1,
            max_import_bits: 0,
            max_candidates: 256,
            max_reps_per_signature: 2,
            max_combinator_atoms: 8,
        },
        max_feature_additions: 4,
    };
    let rel = refine_with_horn_and_widening(&store, &[], &[0x20], &[(phase, &[0x20], &[])], cfg)
        .expect("ok")
        .expect("should separate with widening");
    assert!(rel.unclassified_is_bottom);
    assert!(matches!(rel.mode, RelationMode::HornPartition { .. }));

    // Unseen reachable state fails coverage explicitly.
    let cfg_strict = RefinementConfig {
        widening: WideningLimits {
            max_tier: GrammarTier::G0,
            max_slots: 1,
            max_import_bits: 0,
            max_candidates: 8,
            max_reps_per_signature: 1,
            max_combinator_atoms: 4,
        },
        ..cfg
    };
    let initial = [PredicateExpr::ByteEq {
        slot: 0,
        value: 0x20,
    }];
    match refine_with_horn_and_widening(
        &store,
        &initial,
        &[0x20],
        &[(PhaseKey(99), &[0x20], &[])],
        cfg_strict,
    )
    .expect("ok")
    {
        Err(DiscoveryBlocker::UnclassifiedReachable { phase: p, .. }) => {
            assert_eq!(p, PhaseKey(99));
        }
        other @ (Ok(_)
        | Err(DiscoveryBlocker::ClassifierConflict { .. })
        | Err(DiscoveryBlocker::Stage1ForbiddenConflict { .. })
        | Err(DiscoveryBlocker::ExcludedConflict { .. })
        | Err(DiscoveryBlocker::InsufficientVocabulary { .. })
        | Err(DiscoveryBlocker::BudgetExceeded { .. })) => {
            panic!("expected UnclassifiedReachable, got {other:?}")
        }
    }
}

#[test]
fn horn_selector_ignores_cross_phase_separators_and_preserves_competing_chain() {
    let phase_a = PhaseKey(1);
    let phase_b = PhaseKey(2);
    let mut store = IceConstraintStore::new(dfa_id(1, 201), 1, 2, IceLimits::default()).expect("ok");
    let st = store.current_stamp();
    let seed = store
        .add_point(phase_a, None, &[0], &[], Some(true), PointOrigin::EntryReplay(1))
        .expect("ok");
    let dst = store
        .add_point(phase_b, None, &[1], &[], Some(false), PointOrigin::CutReplay(2))
        .expect("ok");
    let bad = store
        .add_point(phase_b, None, &[2], &[], Some(false), PointOrigin::CutReplay(3))
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: seed,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            edge(
                seed,
                dst,
                0,
                1,
                TransitionEvidence::Established { step_id: 1 },
            ),
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: bad,
                class: StateId(0),
                evidence_id: 2,
            },
        )
        .expect("ok");

    // With budget = 1 feature addition, ByteEq(0, 0) (which splits phase A vs phase B)
    // must NOT be picked; ByteEq(0, 1) splits dst vs bad inside phase B!
    let cfg = RefinementConfig {
        horn: HornConfig::default(),
        widening: WideningLimits {
            max_tier: GrammarTier::G0,
            max_slots: 1,
            max_import_bits: 0,
            max_candidates: 8,
            max_reps_per_signature: 2,
            max_combinator_atoms: 4,
        },
        max_feature_additions: 1,
    };
    let rel = refine_with_horn_and_widening(&store, &[], &[], &[], cfg)
        .expect("ok")
        .expect("should pick same-cell separator in 1 step");
    assert!(matches!(rel.mode, RelationMode::HornPartition { .. }));

    // Verify compacted parent indices in Horn conflict chains.
    let mut store2 = IceConstraintStore::new(dfa_id(1, 202), 1, 2, IceLimits::default()).expect("ok");
    let st2 = store2.current_stamp();
    let unrelated = store2
        .add_point(phase_a, None, &[9], &[], Some(true), PointOrigin::EntryReplay(1))
        .expect("ok");
    let root = store2
        .add_point(phase_a, None, &[10], &[], Some(true), PointOrigin::EntryReplay(2))
        .expect("ok");
    let mid = store2
        .add_point(phase_b, None, &[11], &[], Some(false), PointOrigin::CutReplay(3))
        .expect("ok");
    store2
        .add_constraint(
            st2,
            IceConstraint::MustContain {
                point: unrelated,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
    store2
        .add_constraint(
            st2,
            IceConstraint::MustContain {
                point: root,
                class: StateId(0),
                evidence_id: 2,
            },
        )
        .expect("ok");
    store2
        .add_constraint(
            st2,
            edge(
                root,
                mid,
                0,
                1,
                TransitionEvidence::Established { step_id: 9 },
            ),
        )
        .expect("ok");
    store2
        .add_constraint(
            st2,
            IceConstraint::Forbidden {
                point: mid,
                class: StateId(1),
                reason: "chain test",
            },
        )
        .expect("ok");
    if let HornOutcome::Conflict { conflict, .. } =
        solve_horn_partition(&store2, &[], &[], HornConfig::default()).expect("ok")
    {
        for (i, step) in conflict.derivation.iter().enumerate() {
            if let HornReason::Implication { parent_node, .. } = step.reason {
                assert!(parent_node < i);
            }
        }
    } else {
        panic!("expected Horn Forbidden conflict");
    }
}

#[test]
fn exhausted_vocabulary_reports_conflicting_points_and_competing_chain() {
    let phase = PhaseKey(5);
    let mut store = IceConstraintStore::new(dfa_id(1, 300), 1, 2, IceLimits::default()).expect("ok");
    let st = store.current_stamp();
    let p0 = store
        .add_point(phase, None, &[0x41], &[], Some(true), PointOrigin::CutReplay(1))
        .expect("ok");
    let p1 = store
        .add_point(phase, None, &[0x41], &[], Some(false), PointOrigin::CutReplay(2))
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: p1,
                class: StateId(1),
                evidence_id: 2,
            },
        )
        .expect("ok");
    let cfg = RefinementConfig {
        widening: WideningLimits {
            max_tier: GrammarTier::G5,
            max_slots: 1,
            max_import_bits: 0,
            max_candidates: 128,
            max_reps_per_signature: 1,
            max_combinator_atoms: 4,
        },
        max_feature_additions: 4,
        horn: HornConfig::default(),
    };
    match refine_with_horn_and_widening(&store, &[], &[0x41], &[], cfg).expect("ok") {
        Err(DiscoveryBlocker::InsufficientVocabulary {
            phase: p,
            conflicting_points,
            implication_chain,
            competing_chain,
            ..
        }) => {
            assert_eq!(p, phase);
            assert_eq!(conflicting_points, vec![p0, p1]);
            assert!(!implication_chain.is_empty());
            assert!(!competing_chain.is_empty());
        }
        other @ (Ok(_)
        | Err(DiscoveryBlocker::ClassifierConflict { .. })
        | Err(DiscoveryBlocker::Stage1ForbiddenConflict { .. })
        | Err(DiscoveryBlocker::ExcludedConflict { .. })
        | Err(DiscoveryBlocker::UnclassifiedReachable { .. })
        | Err(DiscoveryBlocker::BudgetExceeded { .. })) => {
            panic!("expected InsufficientVocabulary, got {other:?}")
        }
    }
}

#[test]
fn grammar_widening_keeps_chronological_order_and_bounds_expression_depth() {
    let phase = PhaseKey(6);
    let mut store = IceConstraintStore::new(dfa_id(1, 400), 1, 2, IceLimits::default()).expect("ok");
    let _p0 = store
        .add_point(phase, None, &[0, 1], &[], None, PointOrigin::EntryReplay(1))
        .expect("ok");
    let limits = WideningLimits {
        max_tier: GrammarTier::G0,
        max_slots: 2,
        max_import_bits: 0,
        max_candidates: 2,
        max_reps_per_signature: 1,
        max_combinator_atoms: 4,
    };
    let mut catalog = VocabularyCatalog::new(limits);
    catalog.populate(store.points(), &[]);
    assert_eq!(catalog.candidates_seen(), 2);

    // Appending [0, 2] must NOT shift earlier `(slot=1, value=1)` past `max_candidates=2`.
    let _p1 = store
        .add_point(phase, None, &[0, 2], &[], None, PointOrigin::EntryReplay(2))
        .expect("ok");
    catalog.rebucket_on_counterexample(store.points(), &[]);
    let retained = catalog.retained_ordered();
    assert!(retained.contains(&PredicateExpr::ByteEq { slot: 1, value: 1 }));

    // Deep caller-supplied boxed expression is rejected iteratively without stack overflow.
    let mut deep = PredicateExpr::ByteZero { slot: 0 };
    for _ in 0..(MAX_EXPR_DEPTH + 4) {
        deep = PredicateExpr::Not(Box::new(deep));
    }
    assert!(deep.depth() > MAX_EXPR_DEPTH);
    let _ = deep.eval_point(&store.points()[0]);
    assert_eq!(
        refine_with_horn_and_widening(
            &store,
            &[deep],
            &[],
            &[],
            RefinementConfig::default(),
        ),
        Err(IceError::ExpressionDepthExceeded)
    );
}

#[test]
fn epoch_invalidation_stamps_trace_conflicts_and_reclamation() {
    assert_eq!(
        IceConstraintStore::new(dfa_id(1, 1), 1, 0, IceLimits::default()).err(),
        Some(IceError::StateOutOfRange(StateId(0)))
    );
    let limits = IceLimits {
        max_constraints: 1,
        ..IceLimits::default()
    };
    let mut store = IceConstraintStore::new(dfa_id(1, 1), 1, 9, limits).expect("ok");
    store.record_raw_word(7, &[0xE0, 0x80]).expect("ok");
    assert_eq!(
        store.record_raw_word(7, &[0xE0, 0x81]),
        Err(IceError::TraceIdConflict(7))
    );
    let p0 = store
        .add_point(
            PhaseKey(1),
            None,
            &[0xE0, 0x80],
            &[],
            Some(false),
            PointOrigin::EntryReplay(7),
        )
        .expect("ok");
    let old_stamp = store.current_stamp();
    store
        .add_constraint(
            old_stamp,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(4),
                evidence_id: 1,
            },
        )
        .expect("ok");
    store.advance_invariant_epoch(2).expect("ok");
    assert_eq!(
        store.add_constraint(
            old_stamp,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(4),
                evidence_id: 2,
            },
        ),
        Err(IceError::StaleEpoch(
            "constraint stamp does not match active store stamp"
        ))
    );
    assert_eq!(
        store.advance_invariant_epoch(2),
        Err(IceError::StaleEpoch("invariant epoch must strictly increase"))
    );
    store.advance_suffix_epoch(3).expect("ok");
    assert_eq!(
        store.advance_suffix_epoch(1),
        Err(IceError::StaleEpoch("suffix epoch must strictly increase"))
    );

    // Revising DFA reclaims storage so max_constraints=1 accepts replacement labels.
    store.revise_dfa(dfa_id(2, 999), 9).expect("ok");
    assert_eq!(store.active_must_count(), 0);
    assert_eq!(store.invalidated_count(), 1);
    assert_eq!(store.points().len(), 1);
    assert_eq!(store.raw_words().get(&7).map(|b| &**b), Some(&[0xE0, 0x80][..]));
    store
        .add_constraint(
            store.current_stamp(),
            IceConstraint::MustContain {
                point: p0,
                class: StateId(0),
                evidence_id: 3,
            },
        )
        .expect("replacement accepted after reclamation");
    assert_eq!(
        store.revise_dfa(dfa_id(1, 1), 9),
        Err(IceError::StaleEpoch("revised DFA identity already used"))
    );
}

#[test]
fn coordinator_enforces_verified_replay_witness_resolution_and_checklist_binding() {
    let (mut arena, frozen) = make_frozen_utf8(42);
    let bad_word = arena.intern(&[0xED, 0xA0, 0x80]).expect("ok");
    let reference = FrozenReference::new(frozen.clone(), 9001);
    let mut coord = FrozenDfaCoordinator::new(reference, CoordinatorBudget::default());

    // Poisoned arbitrary cut state triggers invariant refinement, NOT DFA relearning.
    let a1 = coord.handle_request(
        RefinementRequest::SupportingInvariantFailure {
            obligation_id: 5,
            cut_point: Some(ir_sat::discovery::PointId(0)),
            point_origin: Some(PointOrigin::PoisonedArbitrary(99)),
        },
        &arena,
    );
    assert!(matches!(
        a1,
        CoordinatorAction::RefineInvariant {
            new_invariant_epoch: 1,
            ..
        }
    ));
    assert_eq!(coord.dfa_revisions(), 0);

    // Replace arena-aliased replay test & install_revised_reference without arena param.
    let alt_same_lang = make_frozen_utf8(43).1;
    let alt_accept_all = make_accept_all_frozen(44, &mut arena);
    assert_eq!(
        coord.install_revised_reference(FrozenReference::new(alt_accept_all.clone(), 9002)),
        Err(SealError::UnauthorizedRevision)
    );

    // Unknown word on paired mismatch is rejected cleanly.
    let missing_word = ir_sat::discovery::WordId(9999);
    assert_eq!(
        VerifiedPairedMismatch::from_paired_replay(
            50,
            missing_word,
            &arena,
            |_| false,
            |_| true,
        ),
        Err(SealError::UnknownWitnessWord)
    );
    assert_eq!(coord.open_discrepancy(), None);

    // Genuine entry replay verified against evaluator on bad_word.
    let replay = VerifiedScalarReplay::from_entry_replay(88, bad_word, &arena, |b| {
        b == [0xED, 0xA0, 0x80]
    })
    .expect("ok");
    // Cross-arena WordId aliasing: populate other_arena so `bad_word.0` EXISTS
    // with DIFFERENT bytes (`[0x41]`), exercising the byte-mismatch branch!
    let mut other_arena = WordArena::new(32, 4096);
    for i in 1..=(bad_word.0 as usize) {
        let _ = other_arena.intern(&[0x41, i as u8]).expect("ok");
    }
    assert_ne!(other_arena.get(bad_word), arena.get(bad_word));
    assert!(other_arena.get(bad_word).is_some());
    let alias_action = coord.handle_request(
        RefinementRequest::ScalarLanguageMismatch {
            replay: replay.clone(),
            dfa_accepts: false,
            origin: PointOrigin::EntryReplay(88),
        },
        &other_arena,
    );
    assert!(matches!(alias_action, CoordinatorAction::StopWithBlocker { .. }));
    assert_eq!(coord.dfa_revisions(), 0);

    let a4 = coord.handle_request(
        RefinementRequest::ScalarLanguageMismatch {
            replay: replay.clone(),
            dfa_accepts: false,
            origin: PointOrigin::EntryReplay(88),
        },
        &arena,
    );
    assert_eq!(
        a4,
        CoordinatorAction::ReviseFrozenDfa {
            word: bad_word,
            replay_trace_id: 88,
            new_revision: 1,
        }
    );
    assert!(coord.has_pending_dfa_revision());

    // Replacement with the same strict UTF-8 language fails WitnessUnresolved.
    assert_eq!(
        coord.install_revised_reference(FrozenReference::new(alt_same_lang, 9002)),
        Err(SealError::WitnessUnresolved)
    );
    // Replacement that resolves the witness succeeds.
    coord
        .install_revised_reference(FrozenReference::new(alt_accept_all, 9003))
        .expect("accept-all resolves witness");
    assert!(!coord.has_pending_dfa_revision());

    let rel = CandidateRelation {
        dfa: coord.reference().identity(),
        invariant_epoch: coord.invariant_epoch(),
        suffix_epoch: coord.suffix_epoch(),
        mode: RelationMode::ConjunctiveFixed {
            classifier: vec![Some(StateId(0))],
            feature_evals: vec![BitSet::new(1, true)],
            kept_predicates: Default::default(),
            accepted_memberships: 0,
        },
        unclassified_is_bottom: true,
    };
    let rel_none = CandidateRelation {
        mode: RelationMode::ConjunctiveFixed {
            classifier: vec![None],
            feature_evals: vec![BitSet::new(1, true)],
            kept_predicates: Default::default(),
            accepted_memberships: 0,
        },
        ..rel.clone()
    };
    let rel_false_feat = CandidateRelation {
        mode: RelationMode::ConjunctiveFixed {
            classifier: vec![Some(StateId(0))],
            feature_evals: vec![BitSet::new(1, false)],
            kept_predicates: Default::default(),
            accepted_memberships: 0,
        },
        ..rel.clone()
    };
    assert_ne!(rel.digest(), rel_none.digest());
    assert_ne!(rel.digest(), rel_false_feat.digest());
    let wrong_chk = ObligationChecklist {
        relation_digest: rel.digest().wrapping_add(1),
        entry_closed: true,
        transition_closed: true,
        exit_closed: true,
        progress_closed: true,
        unclassified_reachable: 0,
    };
    assert_eq!(
        coord.seal_if_closed(rel.clone(), wrong_chk),
        Err(SealError::ChecklistMismatch)
    );
    let good_chk = ObligationChecklist {
        relation_digest: rel.digest(),
        ..wrong_chk
    };
    assert!(coord.seal_if_closed(rel.clone(), good_chk).is_ok());

    // Pending revision reserves 1 suffix epoch against MissingExperiment.
    let mut one_suffix = FrozenDfaCoordinator::new(
        FrozenReference::new(frozen.clone(), 2),
        CoordinatorBudget {
            max_suffix_epochs: 1,
            ..CoordinatorBudget::default()
        },
    );
    assert!(matches!(
        one_suffix.handle_request(
            RefinementRequest::ScalarLanguageMismatch {
                replay: replay.clone(),
                dfa_accepts: false,
                origin: PointOrigin::EntryReplay(88),
            },
            &arena,
        ),
        CoordinatorAction::ReviseFrozenDfa { .. }
    ));
    assert!(matches!(
        one_suffix.handle_request(
            RefinementRequest::MissingExperiment {
                states: (StateId(0), StateId(1)),
            },
            &arena,
        ),
        CoordinatorAction::StopWithBlocker { .. }
    ));
    assert_eq!(one_suffix.suffix_epoch(), 0);

    // Epoch cap blocks revision BEFORE marking pending.
    let mut cap_zero = FrozenDfaCoordinator::new(
        FrozenReference::new(frozen, 1),
        CoordinatorBudget {
            max_suffix_epochs: 0,
            ..CoordinatorBudget::default()
        },
    );
    assert!(matches!(
        cap_zero.handle_request(
            RefinementRequest::ScalarLanguageMismatch {
                replay,
                dfa_accepts: false,
                origin: PointOrigin::EntryReplay(88),
            },
            &arena,
        ),
        CoordinatorAction::StopWithBlocker {
            component: CoordinatorComponent::Coordinator,
            ..
        }
    ));
    assert!(!cap_zero.has_pending_dfa_revision());
    assert_eq!(cap_zero.dfa_revisions(), 0);
    assert!(cap_zero.persistent_blocker().is_some());

    // Genuine paired implementation mismatch rejects aliased arena and publishes
    // valid discrepancy without revising the DFA.
    let mismatch = VerifiedPairedMismatch::from_paired_replay(
        77,
        bad_word,
        &arena,
        |_| false,
        |_| true,
    )
    .expect("ok");
    let alias_disc = coord.handle_request(
        RefinementRequest::ImplementationMismatch {
            mismatch: mismatch.clone(),
        },
        &other_arena,
    );
    assert!(matches!(alias_disc, CoordinatorAction::StopWithBlocker { .. }));
    assert_eq!(coord.open_discrepancy(), None);

    let a3 = coord.handle_request(
        RefinementRequest::ImplementationMismatch { mismatch },
        &arena,
    );
    assert_eq!(
        a3,
        CoordinatorAction::PublishDiscrepancy {
            replay_trace_id: 77,
            input_word: bad_word,
            word_bytes: arena.get(bad_word).expect("bytes").into(),
        }
    );
    assert_eq!(
        coord.open_discrepancy(),
        Some((77, bad_word, arena.get(bad_word).expect("bytes")))
    );
    assert_eq!(
        coord.seal_if_closed(rel, good_chk),
        Err(SealError::OpenDiscrepancy(77))
    );
}

#[test]
fn horn_partition_unclassified_cell_and_key_lookup() {
    let phase = PhaseKey(1);
    let mut store = IceConstraintStore::new(dfa_id(1, 5), 1, 2, IceLimits::default()).expect("ok");
    let st = store.current_stamp();
    let p0 = store
        .add_point(phase, None, &[0], &[], Some(true), PointOrigin::EntryReplay(1))
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
    let f0 = BitSet::new(1, false);
    let out = solve_horn_partition(
        &store,
        &[ir_sat::discovery::FeatureId(0)],
        &[f0],
        HornConfig::default(),
    )
    .expect("ok");
    match out {
        HornOutcome::Consistent { partition, .. } => {
            assert_eq!(
                partition.classify_unique(phase, &FeatureKey { bits: vec![false] }),
                Some(StateId(0))
            );
            assert_eq!(
                partition.classify_unique(phase, &FeatureKey { bits: vec![true] }),
                None
            );
            assert_eq!(
                partition.check_reachable_coverage(&[(phase, FeatureKey { bits: vec![true] })]),
                Err(0)
            );
        }
        other @ (HornOutcome::Conflict { .. }
        | HornOutcome::ExcludedConflict { .. }
        | HornOutcome::BudgetExhausted { .. }) => {
            panic!("expected Consistent, got {other:?}")
        }
    }
}

#[test]
fn horn_bystander_point_ignored_and_g1_separator_not_evicted() {
    // Bytes 0 (bystander), 1 (class 0), 2 (class 1) share one cell; budget = 1
    // must pick a separator splitting 1 vs 2, not bystander 0.
    let phase = PhaseKey(20);
    let mut store = IceConstraintStore::new(dfa_id(1, 20), 1, 2, IceLimits::default()).expect("ok");
    let st = store.current_stamp();
    let _bystander = store
        .add_point(phase, None, &[0], &[], None, PointOrigin::CutReplay(1))
        .expect("ok");
    let p1 = store
        .add_point(phase, None, &[1], &[], Some(true), PointOrigin::EntryReplay(2))
        .expect("ok");
    let p2 = store
        .add_point(phase, None, &[2], &[], Some(false), PointOrigin::EntryReplay(3))
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: p1,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: p2,
                class: StateId(1),
                evidence_id: 2,
            },
        )
        .expect("ok");
    let cfg = RefinementConfig {
        horn: HornConfig::default(),
        widening: WideningLimits {
            max_tier: GrammarTier::G0,
            max_slots: 1,
            max_import_bits: 0,
            max_candidates: 8,
            max_reps_per_signature: 1,
            max_combinator_atoms: 4,
        },
        max_feature_additions: 1,
    };
    assert!(
        refine_with_horn_and_widening(&store, &[], &[], &[], cfg)
            .expect("ok")
            .is_ok()
    );

    // G1 mask at position 2 (ByteZero=1, ByteMaskNonZero(0x80)=2) is NOT shifted
    // out when new observed sample bytes are appended (observed equalities trail G1..G5).
    let mut vstore = IceConstraintStore::new(dfa_id(1, 21), 1, 2, IceLimits::default()).expect("ok");
    for (i, b) in [0x01u8, 0x02, 0x80].into_iter().enumerate() {
        let _ = vstore
            .add_point(phase, None, &[b], &[], None, PointOrigin::EntryReplay(i as u64))
            .expect("ok");
    }
    let limits = WideningLimits {
        max_tier: GrammarTier::G1,
        max_slots: 1,
        max_import_bits: 0,
        max_candidates: 2,
        max_reps_per_signature: 1,
        max_combinator_atoms: 4,
    };
    let mut catalog = VocabularyCatalog::new(limits);
    catalog.populate(vstore.points(), &[]);
    let _ = vstore
        .add_point(phase, None, &[0x81], &[], None, PointOrigin::EntryReplay(3))
        .expect("ok");
    catalog.rebucket_on_counterexample(vstore.points(), &[]);
    assert!(
        catalog
            .retained_ordered()
            .contains(&PredicateExpr::ByteMaskNonZero {
                slot: 0,
                mask: 0x80
            })
    );
}

#[test]
fn horn_critical_pair_breaks_source_join_and_duplicate_sample_not_truncated() {
    // One phase: seed [0,0] in q0, edge [0,1](q0)->[1,0](q1), forbid [1,0](q1).
    // Splitting [0,0] vs [0,1] via slot1==0 breaks the source join in 1 step.
    let phase = PhaseKey(21);
    let mut store = IceConstraintStore::new(dfa_id(1, 22), 1, 2, IceLimits::default()).expect("ok");
    let st = store.current_stamp();
    let seed = store
        .add_point(phase, None, &[0, 0], &[], Some(true), PointOrigin::EntryReplay(1))
        .expect("ok");
    let src = store
        .add_point(phase, None, &[0, 1], &[], None, PointOrigin::CutReplay(2))
        .expect("ok");
    let dst = store
        .add_point(phase, None, &[1, 0], &[], Some(false), PointOrigin::CutReplay(3))
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::MustContain {
                point: seed,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            edge(
                src,
                dst,
                0,
                1,
                TransitionEvidence::Established { step_id: 1 },
            ),
        )
        .expect("ok");
    store
        .add_constraint(
            st,
            IceConstraint::Forbidden {
                point: dst,
                class: StateId(1),
                reason: "source join conflict",
            },
        )
        .expect("ok");
    let cfg = RefinementConfig {
        horn: HornConfig::default(),
        widening: WideningLimits {
            max_tier: GrammarTier::G0,
            max_slots: 2,
            max_import_bits: 0,
            max_candidates: 8,
            max_reps_per_signature: 1,
            max_combinator_atoms: 4,
        },
        max_feature_additions: 1,
    };
    assert!(
        refine_with_horn_and_widening(&store, &[], &[], &[], cfg)
            .expect("ok")
            .is_ok()
    );

    // Two identical [42] samples with G0, 1 slot, cap=1 must NOT mark truncated.
    let mut dup = IceConstraintStore::new(dfa_id(1, 23), 1, 2, IceLimits::default()).expect("ok");
    dup.add_point(phase, None, &[42], &[], None, PointOrigin::EntryReplay(1))
        .expect("ok");
    dup.add_point(phase, None, &[42], &[], None, PointOrigin::EntryReplay(2))
        .expect("ok");
    let mut catalog = VocabularyCatalog::new(WideningLimits {
        max_tier: GrammarTier::G0,
        max_slots: 1,
        max_import_bits: 0,
        max_candidates: 1,
        max_reps_per_signature: 1,
        max_combinator_atoms: 4,
    });
    catalog.populate(dup.points(), &[]);
    assert!(!catalog.is_truncated());
    assert_eq!(catalog.candidates_seen(), 1);
}

#[test]
fn coordinator_records_persistent_blocker_on_budget_exhaustion_for_valid_counterexample() {
    let (mut arena, frozen) = make_frozen_utf8(40);
    let bad_word = arena.intern(&[0xc0, 0xaf]).expect("intern");
    let replay = VerifiedScalarReplay::from_entry_replay(55, bad_word, &arena, |_| true)
        .expect("replay");
    let rel = CandidateRelation {
        dfa: {
            let (spec_id, content_hash) = frozen.identity();
            DfaIdentity {
                spec_id,
                content_hash,
            }
        },
        invariant_epoch: 0,
        suffix_epoch: 0,
        mode: RelationMode::ConjunctiveFixed {
            classifier: vec![Some(StateId(0))],
            feature_evals: vec![BitSet::new(1, true)],
            kept_predicates: Default::default(),
            accepted_memberships: 0,
        },
        unclassified_is_bottom: true,
    };
    let chk = ObligationChecklist {
        relation_digest: rel.digest(),
        entry_closed: true,
        transition_closed: true,
        exit_closed: true,
        progress_closed: true,
        unclassified_reachable: 0,
    };

    // Bogus counterexample at max_iterations == 0 must NOT poison sealing.
    let mut iter_cap = FrozenDfaCoordinator::new(
        FrozenReference::new(frozen.clone(), 1),
        CoordinatorBudget {
            max_iterations: 0,
            ..CoordinatorBudget::default()
        },
    );
    assert!(matches!(
        iter_cap.handle_request(
            RefinementRequest::ScalarLanguageMismatch {
                replay: replay.clone(),
                dfa_accepts: false,
                origin: PointOrigin::EntryReplay(999),
            },
            &arena,
        ),
        CoordinatorAction::StopWithBlocker { .. }
    ));
    assert!(iter_cap.seal_if_closed(rel.clone(), chk).is_ok());

    // Valid counterexample at max_iterations == 0 MUST record a persistent blocker.
    assert!(matches!(
        iter_cap.handle_request(
            RefinementRequest::ScalarLanguageMismatch {
                replay: replay.clone(),
                dfa_accepts: false,
                origin: PointOrigin::EntryReplay(55),
            },
            &arena,
        ),
        CoordinatorAction::StopWithBlocker { .. }
    ));
    assert!(matches!(
        iter_cap.seal_if_closed(rel.clone(), chk),
        Err(SealError::PersistentBlocker { .. })
    ));

    // Valid counterexample hitting max_dfa_revisions == 0 MUST block sealing.
    let mut rev_cap = FrozenDfaCoordinator::new(
        FrozenReference::new(frozen, 2),
        CoordinatorBudget {
            max_dfa_revisions: 0,
            ..CoordinatorBudget::default()
        },
    );
    assert!(matches!(
        rev_cap.handle_request(
            RefinementRequest::ScalarLanguageMismatch {
                replay,
                dfa_accepts: false,
                origin: PointOrigin::EntryReplay(55),
            },
            &arena,
        ),
        CoordinatorAction::StopWithBlocker {
            component: CoordinatorComponent::DfaLearner,
            ..
        }
    ));
    assert!(matches!(
        rev_cap.seal_if_closed(rel, chk),
        Err(SealError::PersistentBlocker { .. })
    ));

    // Valid ImplementationMismatch at max_iterations == 0 retains pinned bytes and blocks sealing.
    let mismatch =
        VerifiedPairedMismatch::from_paired_replay(66, bad_word, &arena, |_| false, |_| true)
            .expect("mismatch");
    let (_, frozen2) = make_frozen_utf8(40);
    let mut disc_cap = FrozenDfaCoordinator::new(
        FrozenReference::new(frozen2, 3),
        CoordinatorBudget {
            max_iterations: 0,
            ..CoordinatorBudget::default()
        },
    );
    assert!(matches!(
        disc_cap.handle_request(
            RefinementRequest::ImplementationMismatch { mismatch },
            &arena,
        ),
        CoordinatorAction::StopWithBlocker { .. }
    ));
    assert_eq!(
        disc_cap.open_discrepancy(),
        Some((66, bad_word, arena.get(bad_word).expect("bytes")))
    );
    assert!(matches!(
        disc_cap.seal_if_closed(
            CandidateRelation {
                dfa: disc_cap.reference().identity(),
                invariant_epoch: 0,
                suffix_epoch: 0,
                mode: RelationMode::ConjunctiveFixed {
                    classifier: vec![Some(StateId(0))],
                    feature_evals: vec![BitSet::new(1, true)],
                    kept_predicates: Default::default(),
                    accepted_memberships: 0,
                },
                unclassified_is_bottom: true,
            },
            ObligationChecklist {
                relation_digest: 0,
                entry_closed: true,
                transition_closed: true,
                exit_closed: true,
                progress_closed: true,
                unclassified_reachable: 0,
            },
        ),
        Err(SealError::PersistentBlocker { .. })
    ));
}

#[test]
fn deep_predicate_hash_is_iterative_and_widening_respects_horn_work_limit() {
    use std::hash::{DefaultHasher, Hash, Hasher};

    let mut expr = PredicateExpr::ByteZero { slot: 0 };
    for _ in 0..2000 {
        expr = PredicateExpr::Not(Box::new(expr));
    }
    let mut h1 = DefaultHasher::new();
    expr.hash(&mut h1);
    let mut h2 = DefaultHasher::new();
    expr.hash(&mut h2);
    assert_eq!(h1.finish(), h2.finish());

    let phase = PhaseKey(31);
    let mut store = IceConstraintStore::new(dfa_id(1, 31), 1, 2, IceLimits::default()).expect("ok");
    store
        .add_point(phase, None, &[0x41, 0x42], &[], Some(true), PointOrigin::EntryReplay(1))
        .expect("ok");
    let tight = RefinementConfig {
        horn: HornConfig {
            max_work: 5,
            ..HornConfig::default()
        },
        widening: WideningLimits::default(),
        max_feature_additions: 4,
    };
    assert!(matches!(
        refine_with_horn_and_widening(&store, &[], &[], &[], tight).expect("ok"),
        Err(DiscoveryBlocker::BudgetExceeded {
            component: "ice_vocabulary",
            ..
        })
    ));

    // Empty extra_byte_values must still charge outer max_slots loop.
    let mut empty_cat = VocabularyCatalog::new(WideningLimits {
        max_tier: GrammarTier::G0,
        max_slots: 10,
        max_import_bits: 0,
        max_candidates: 100,
        max_reps_per_signature: 10,
        max_combinator_atoms: 0,
    });
    let mut rem = 5usize;
    assert!(!empty_cat.populate_with_work(&[], &[], &mut rem));
    assert!(empty_cat.work_exhausted());

    // Zero points with large max_reps_per_signature must charge bucket scans.
    let mut dup_cat = VocabularyCatalog::new(WideningLimits {
        max_tier: GrammarTier::G0,
        max_slots: 0,
        max_import_bits: 32,
        max_candidates: 32,
        max_reps_per_signature: 64,
        max_combinator_atoms: 0,
    });
    let mut rem2 = 40usize;
    assert!(!dup_cat.populate_with_work(&[], &[], &mut rem2));
    assert!(dup_cat.work_exhausted());
}

#[test]
fn coordinator_pending_revision_second_witness_and_invalid_non_entry_guard() {
    let (mut arena, frozen) = make_frozen_utf8(45);
    let w1 = arena.intern(&[0xc0, 0xaf]).expect("intern");
    let w2 = arena.intern(&[0xed, 0xa0, 0x80]).expect("intern");
    let alt_w1_only = {
        // Accepts w1 ([0xc0, 0xaf]) and rejects w2 ([0xed, 0xa0, 0x80]).
        let mut trans = vec![[StateId(0); 256]; 4];
        trans[0][0xc0] = StateId(1);
        trans[1][0xaf] = StateId(2);
        trans[0][0xed] = StateId(3);
        let e = arena.empty();
        let dfa = CandidateDfa {
            initial: StateId(0),
            accepting: vec![false, false, true, false],
            transitions: trans,
            access_words: vec![e, arena.intern(&[0xc0]).expect("ok"), w1, arena.intern(&[0xed]).expect("ok")],
            distinguishing_suffixes: vec![e, e, e, e],
        };
        FrozenDfa::freeze_with_certificate(46, dfa, &arena).expect("freeze")
    };
    let r1 = VerifiedScalarReplay::from_entry_replay(1, w1, &arena, |_| true).expect("r1");
    let r2 = VerifiedScalarReplay::from_entry_replay(2, w2, &arena, |_| true).expect("r2");
    let bad_cut = VerifiedScalarReplay::from_entry_replay(3, w1, &arena, |_| false).expect("agree");

    // Invalid non-entry mismatch at iteration cap must NOT poison sealing.
    let mut c_invalid = FrozenDfaCoordinator::new(
        FrozenReference::new(frozen.clone(), 1),
        CoordinatorBudget {
            max_iterations: 0,
            ..CoordinatorBudget::default()
        },
    );
    let _ = c_invalid.handle_request(
        RefinementRequest::ScalarLanguageMismatch {
            replay: bad_cut.clone(),
            dfa_accepts: false,
            origin: PointOrigin::CutReplay(3),
        },
        &arena,
    );
    assert!(c_invalid.persistent_blocker().is_none());

    // Invalid non-entry mismatch during normal run must NOT bump invariant epoch.
    let mut c_norm =
        FrozenDfaCoordinator::new(FrozenReference::new(frozen.clone(), 1), CoordinatorBudget::default());
    let _ = c_norm.handle_request(
        RefinementRequest::ScalarLanguageMismatch {
            replay: bad_cut,
            dfa_accepts: false,
            origin: PointOrigin::CutReplay(3),
        },
        &arena,
    );
    assert_eq!(c_norm.invariant_epoch(), 0);
    assert!(c_norm.persistent_blocker().is_none());

    // Second distinct valid mismatch during pending revision blocks sealing even
    // after installing a replacement that resolves only the first witness.
    let mut coord =
        FrozenDfaCoordinator::new(FrozenReference::new(frozen, 1), CoordinatorBudget::default());
    assert!(matches!(
        coord.handle_request(
            RefinementRequest::ScalarLanguageMismatch {
                replay: r1.clone(),
                dfa_accepts: false,
                origin: PointOrigin::EntryReplay(1),
            },
            &arena,
        ),
        CoordinatorAction::ReviseFrozenDfa { .. }
    ));
    // Idempotent retry of w1 does not poison sealing.
    let _ = coord.handle_request(
        RefinementRequest::ScalarLanguageMismatch {
            replay: r1,
            dfa_accepts: false,
            origin: PointOrigin::EntryReplay(1),
        },
        &arena,
    );
    assert!(coord.persistent_blocker().is_none());

    // Idempotent retry at max_iterations == 1 must NOT poison sealing.
    let (_, frozen_retry) = make_frozen_utf8(47);
    let mut c_retry = FrozenDfaCoordinator::new(
        FrozenReference::new(frozen_retry, 1),
        CoordinatorBudget {
            max_iterations: 1,
            ..CoordinatorBudget::default()
        },
    );
    let r_retry = VerifiedScalarReplay::from_entry_replay(1, w1, &arena, |_| true).expect("r1");
    assert!(matches!(
        c_retry.handle_request(
            RefinementRequest::ScalarLanguageMismatch {
                replay: r_retry.clone(),
                dfa_accepts: false,
                origin: PointOrigin::EntryReplay(1),
            },
            &arena,
        ),
        CoordinatorAction::ReviseFrozenDfa { .. }
    ));
    let _ = c_retry.handle_request(
        RefinementRequest::ScalarLanguageMismatch {
            replay: r_retry,
            dfa_accepts: false,
            origin: PointOrigin::EntryReplay(1),
        },
        &arena,
    );
    assert!(c_retry.persistent_blocker().is_none());

    // Distinct valid mismatch w2 MUST persist blocker.
    assert!(matches!(
        coord.handle_request(
            RefinementRequest::ScalarLanguageMismatch {
                replay: r2,
                dfa_accepts: false,
                origin: PointOrigin::EntryReplay(2),
            },
            &arena,
        ),
        CoordinatorAction::StopWithBlocker { .. }
    ));
    coord
        .install_revised_reference(FrozenReference::new(alt_w1_only, 2))
        .expect("resolves w1");
    let rel = CandidateRelation {
        dfa: coord.reference().identity(),
        invariant_epoch: coord.invariant_epoch(),
        suffix_epoch: coord.suffix_epoch(),
        mode: RelationMode::ConjunctiveFixed {
            classifier: vec![Some(StateId(0))],
            feature_evals: vec![BitSet::new(1, true)],
            kept_predicates: Default::default(),
            accepted_memberships: 0,
        },
        unclassified_is_bottom: true,
    };
    let chk = ObligationChecklist {
        relation_digest: rel.digest(),
        entry_closed: true,
        transition_closed: true,
        exit_closed: true,
        progress_closed: true,
        unclassified_reachable: 0,
    };
    assert!(matches!(
        coord.seal_if_closed(rel, chk),
        Err(SealError::PersistentBlocker { .. })
    ));
}
