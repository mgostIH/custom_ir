use std::collections::BTreeSet;

use ir_sat::{
    compare::{Contract, Side, StreamSchedule},
    discovery::{
        Algebra, BitSet, BlindEngineConfig, BlindEngineContext, BlindEngineStatus,
        CorrelationInput, DfaIdentity, DifferentialProbe, EvidenceKey, ExperimentScope,
        ExportClassification, FeatureColumn, IceConstraint, IceConstraintStore,
        IceHornInput, IceLimits, LawFailure, LearningBudget, MembershipOutcome, ObservationKey,
        PacketGrade, PhaseKey, PointOrigin, PredicateExpr, ProblemId, RefinementConfig,
        RepairCost, ResidualInput, ScheduledProbe, ScopedEvidenceBus, SharingMode,
        StreamObligation, WordWidth,
        blind_engines::{run_advanced_engines, run_scheduler_probes},
        blind_export::{try_export_and_verify_standalone, verify_packet_standalone},
        correlation::DiagnosticFeature,
        dfa::StateId,
        evidence_bus::EvidenceError,
        portfolio::CandidateKey,
        scheduler::{FamilyId, Limit, Progress, Resource, Stage, Stop},
    },
    equiv::RamLimits,
    proof::{
        ExprId, RawExprArena, RawOp, RawSort,
        export_v2::symbolic::{LratProfile, Packet, Standalone, equation},
    },
};
use sat_smt::BvVal;

fn test_scope(problem: u64, domain: u64) -> ExperimentScope {
    ExperimentScope {
        problem: ProblemId(problem),
        entry: 0x1000,
        memory: 1,
        environment: 1,
        domain,
        phase: PhaseKey(0),
        observation: ObservationKey(1),
    }
}

/// Tiny synthetic 3-state byte automaton:
/// state 0 --0x01--> state 1 --0x02--> state 2 (accepting),
/// state 1 --0x01--> state 1, all other bytes --> state 0.
fn synthetic_pair_oracle(word: &[u8]) -> MembershipOutcome {
    let mut state = 0u8;
    for &b in word {
        state = match (state, b) {
            (0, 0x01) | (1, 0x01) => 1,
            (1, 0x02) => 2,
            _ => 0,
        };
    }
    if state == 2 {
        MembershipOutcome::Accepted
    } else {
        MembershipOutcome::Rejected
    }
}

fn tiny_learning_budget() -> LearningBudget {
    LearningBudget {
        max_states: 8,
        max_prefixes: 32,
        max_suffixes: 16,
        max_word_len: 16,
        max_epochs: 32,
        max_membership_cells: 4096,
        max_word_bytes: 64 * 1024,
    }
}

#[test]
fn s0_private_isolates_and_s2_scoped_hits_then_invalidates() {
    let img_a = [0x11u8; 32];
    let img_b = [0x22u8; 32];
    let key_a0 = EvidenceKey::new(img_a, 7, 0);
    let scope_7 = test_scope(10, 7);
    let mut bus = ScopedEvidenceBus::new(key_a0, scope_7, 4096, 1024 * 1024).expect("bus");
    let cex = vec![vec![0x01, 0x02]];

    // S0Private must completely ignore the supplied shared bus.
    let s0_cfg = BlindEngineConfig {
        residual_lstar: true,
        sharing: SharingMode::S0Private,
        max_work_units: 16_384,
        max_queries: 4096,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let mut oracle_calls = 0usize;
    let mut oracle = |w: &[u8]| {
        oracle_calls += 1;
        synthetic_pair_oracle(w)
    };
    let r_s0 = run_advanced_engines(
        &s0_cfg,
        BlindEngineContext {
            key: key_a0,
            scope: scope_7,
            shared_bus: Some(&mut bus),
            residual: Some(ResidualInput {
                oracle: &mut oracle,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert_eq!(r_s0.metrics.evidence_hits, 0);
    assert_eq!(r_s0.metrics.evidence_invalidations, 0);
    assert!(bus.is_empty(), "S0Private must not populate shared bus");
    assert!(oracle_calls > 0);
    assert!(matches!(
        r_s0.status,
        BlindEngineStatus::Incomplete {
            reason: "unverified_candidate",
            ..
        }
    ));

    // S2Scoped call 1 populates the bus with zero hits.
    let s2_cfg = BlindEngineConfig {
        sharing: SharingMode::S2Scoped,
        ..s0_cfg
    };
    let mut calls_1 = 0usize;
    let mut oracle_1 = |w: &[u8]| {
        calls_1 += 1;
        synthetic_pair_oracle(w)
    };
    let r1 = run_advanced_engines(
        &s2_cfg,
        BlindEngineContext {
            key: key_a0,
            scope: scope_7,
            shared_bus: Some(&mut bus),
            residual: Some(ResidualInput {
                oracle: &mut oracle_1,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert_eq!(r1.metrics.evidence_hits, 0);
    assert_eq!(r1.metrics.evidence_invalidations, 0);
    assert!(calls_1 > 0);
    assert!(!bus.is_empty());

    // S2Scoped call 2 with identical (image_hash, domain, epoch, scope) reuses cached records.
    let mut calls_2 = 0usize;
    let mut oracle_2 = |w: &[u8]| {
        calls_2 += 1;
        synthetic_pair_oracle(w)
    };
    let r2 = run_advanced_engines(
        &s2_cfg,
        BlindEngineContext {
            key: key_a0,
            scope: scope_7,
            shared_bus: Some(&mut bus),
            residual: Some(ResidualInput {
                oracle: &mut oracle_2,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert!(r2.metrics.evidence_hits > 0);
    assert_eq!(r2.metrics.evidence_invalidations, 0);
    assert_eq!(calls_2, 0, "matching S2Scoped key should serve all queries from cache");

    // Image hash change must invalidate every cached record and reject reuse.
    let mut calls_3 = 0usize;
    let mut oracle_3 = |w: &[u8]| {
        calls_3 += 1;
        synthetic_pair_oracle(w)
    };
    let r3 = run_advanced_engines(
        &s2_cfg,
        BlindEngineContext {
            key: EvidenceKey::new(img_b, 7, 0),
            scope: scope_7,
            shared_bus: Some(&mut bus),
            residual: Some(ResidualInput {
                oracle: &mut oracle_3,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert!(r3.metrics.evidence_invalidations > 0);
    assert_eq!(r3.metrics.evidence_hits, 0);
    assert!(calls_3 > 0);

    // Domain change must invalidate every cached record and reject cross-domain reuse.
    let mut calls_4 = 0usize;
    let mut oracle_4 = |w: &[u8]| {
        calls_4 += 1;
        synthetic_pair_oracle(w)
    };
    let r4 = run_advanced_engines(
        &s2_cfg,
        BlindEngineContext {
            key: EvidenceKey::new(img_b, 9, 0),
            scope: test_scope(10, 9),
            shared_bus: Some(&mut bus),
            residual: Some(ResidualInput {
                oracle: &mut oracle_4,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert!(r4.metrics.evidence_invalidations > 0);
    assert_eq!(r4.metrics.evidence_hits, 0);
    assert!(calls_4 > 0);

    // Epoch bump must invalidate epoch-bound cached signatures and re-query.
    let mut calls_5 = 0usize;
    let mut oracle_5 = |w: &[u8]| {
        calls_5 += 1;
        synthetic_pair_oracle(w)
    };
    let r5 = run_advanced_engines(
        &s2_cfg,
        BlindEngineContext {
            key: EvidenceKey::new(img_b, 9, 1),
            scope: test_scope(10, 9),
            shared_bus: Some(&mut bus),
            residual: Some(ResidualInput {
                oracle: &mut oracle_5,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert!(r5.metrics.evidence_invalidations > 0);
    assert_eq!(r5.metrics.evidence_hits, 0);
    assert!(calls_5 > 0);

    // Epoch regression must invalidate all records rather than reusing newer entries.
    let dropped_on_regression = bus
        .sync(EvidenceKey::new(img_b, 9, 0), test_scope(10, 9))
        .expect("epoch regression sync");
    assert!(dropped_on_regression > 0);
    assert!(bus.is_empty());

    // Domain mismatch on sync must return Err(WrongScope) without mutating bus key.
    let prev_key = bus.key();
    assert_eq!(
        bus.sync(EvidenceKey::new(img_b, 9, 0), test_scope(10, 42)),
        Err(EvidenceError::WrongScope)
    );
    assert_eq!(bus.key(), prev_key);

    // Scope/key domain mismatch returns cleanly without mutating the bus.
    let mismatch = run_advanced_engines(
        &s2_cfg,
        BlindEngineContext {
            key: EvidenceKey::new(img_b, 9, 0),
            scope: test_scope(10, 42),
            shared_bus: Some(&mut bus),
            residual: None,
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert!(matches!(
        mismatch.status,
        BlindEngineStatus::Incomplete {
            reason: "scope_domain_mismatch",
            ..
        }
    ));
    assert_eq!(mismatch.metrics.failed_attempts, 1);
}

#[test]
fn scheduler_adaptive_respects_quarter_exploration_and_charges_failures() {
    let key = EvidenceKey::new([0x33u8; 32], 1, 0);
    let scope = test_scope(1, 1);

    let mut probes = Vec::new();
    // Family 0 earns high utility from repeated resolved conflicts.
    for i in 0..6u64 {
        probes.push(ScheduledProbe {
            family: FamilyId(0),
            candidate: CandidateKey(i),
            stage: Stage::RefineInvariant,
            complexity: 1,
            cost: 3,
            failed: false,
            progress: Some(Progress::ResolvedConflict(i + 1)),
        });
    }
    // Families 1 and 2 have lower utility and failed attempts that must be charged.
    for fam in [1u32, 2u32] {
        for i in 0..3u64 {
            probes.push(ScheduledProbe {
                family: FamilyId(fam),
                candidate: CandidateKey(100 * u64::from(fam) + i),
                stage: Stage::GenerateProbes,
                complexity: 10,
                cost: 2,
                failed: true,
                progress: None,
            });
        }
    }
    let expected_cost: u64 = probes.iter().map(|p| p.cost).sum();
    let expected_failures = probes.iter().filter(|p| p.failed).count();

    let adaptive_cfg = BlindEngineConfig {
        adaptive_scheduler: true,
        max_work_units: 256,
        max_queries: 64,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let fixed_cfg = BlindEngineConfig {
        adaptive_scheduler: false,
        ..adaptive_cfg
    };

    let (adapt_order, adapt_batches, adapt_metrics, adapt_stop) =
        run_scheduler_probes(&adaptive_cfg, key, scope, &probes);
    let (fixed_order, fixed_batches, fixed_metrics, fixed_stop) =
        run_scheduler_probes(&fixed_cfg, key, scope, &probes);

    assert_eq!(adapt_stop, Stop::Drained);
    assert_eq!(fixed_stop, Stop::Drained);
    assert_eq!(adapt_batches, probes.len());
    assert_eq!(fixed_batches, probes.len());
    assert_eq!(adapt_metrics.work_units, expected_cost);
    assert_eq!(fixed_metrics.work_units, expected_cost);
    assert_eq!(adapt_metrics.failed_attempts, expected_failures);
    assert_eq!(fixed_metrics.failed_attempts, expected_failures);

    // Fixed mode is strict round-robin across families.
    assert_eq!(
        &fixed_order[..6],
        &[
            FamilyId(0),
            FamilyId(1),
            FamilyId(2),
            FamilyId(0),
            FamilyId(1),
            FamilyId(2),
        ]
    );

    // Adaptive mode exploits high-utility Family 0 on non-exploration slots
    // while still exploring other families by the 4th slot (never starving them).
    assert_ne!(adapt_order, fixed_order);
    let non_f0_first_four = adapt_order[..4]
        .iter()
        .filter(|&&f| f != FamilyId(0))
        .count();
    assert!(
        non_f0_first_four >= 1,
        "1/4 exploration reserve must visit another family within first 4 slots: {adapt_order:?}"
    );
    assert!(adapt_order.contains(&FamilyId(1)));
    assert!(adapt_order.contains(&FamilyId(2)));

    // Zero budget returns Stop::Exhausted cleanly without panicking and charges a failure.
    let zero_cfg = BlindEngineConfig {
        max_work_units: 0,
        ..adaptive_cfg
    };
    let (empty, batches, z_metrics, z_stop) = run_scheduler_probes(&zero_cfg, key, scope, &probes);
    assert!(empty.is_empty());
    assert_eq!(batches, 0);
    assert_eq!(z_metrics.failed_attempts, 1);
    assert!(matches!(
        z_stop,
        Stop::Exhausted {
            limit: Limit::Resource(Resource::ConcreteSteps),
            ..
        }
    ));
}

#[test]
fn residual_lstar_respects_budget_and_discovers_suffix() {
    let key = EvidenceKey::new([0x44u8; 32], 3, 0);
    let scope = test_scope(3, 3);
    let cex = vec![vec![0x01, 0x02]];

    // Zero-query budget stops immediately with zero oracle invocations.
    let zero_cfg = BlindEngineConfig {
        residual_lstar: true,
        sharing: SharingMode::S0Private,
        max_work_units: 1024,
        max_queries: 0,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let mut zero_calls = 0usize;
    let mut zero_oracle = |w: &[u8]| {
        zero_calls += 1;
        synthetic_pair_oracle(w)
    };
    let r_zero = run_advanced_engines(
        &zero_cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: Some(ResidualInput {
                oracle: &mut zero_oracle,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert_eq!(zero_calls, 0);
    assert_eq!(r_zero.metrics.failed_attempts, 1);
    assert!(matches!(
        r_zero.status,
        BlindEngineStatus::Incomplete {
            reason: "query_budget_exhausted",
            ..
        }
    ));

    // Tight budget stops cleanly with Incomplete before discovering suffixes.
    let tight_cfg = BlindEngineConfig {
        max_queries: 16,
        ..zero_cfg
    };
    let mut tight_oracle = synthetic_pair_oracle;
    let r_tight = run_advanced_engines(
        &tight_cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: Some(ResidualInput {
                oracle: &mut tight_oracle,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert!(r_tight.metrics.membership_queries <= 16);
    assert!(r_tight.metrics.failed_attempts >= 1);
    assert_eq!(r_tight.discovered_suffixes, 0);
    assert!(matches!(
        r_tight.status,
        BlindEngineStatus::Incomplete {
            reason: "query_budget_exhausted",
            ..
        }
    ));

    // Normal budget discovers the distinguishing suffix [0x02] but never claims ProvedLive.
    let normal_cfg = BlindEngineConfig {
        max_work_units: 16_384,
        max_queries: 4096,
        ..zero_cfg
    };
    let mut normal_oracle = synthetic_pair_oracle;
    let r_ok = run_advanced_engines(
        &normal_cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: Some(ResidualInput {
                oracle: &mut normal_oracle,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert!(r_ok.discovered_suffixes >= 1);
    assert!(r_ok.scheduler_batches >= 1);
    assert!(r_ok.milestones.iter().any(|(m, _)| *m == "residual_lstar_candidate"));
    assert!(matches!(
        r_ok.status,
        BlindEngineStatus::Incomplete {
            reason: "unverified_candidate",
            ..
        }
    ));
}

#[test]
fn ice_horn_refines_and_correlates_without_claiming_proved_live() {
    let dfa = DfaIdentity {
        spec_id: 7,
        content_hash: 0xABCD,
    };
    let domain = 5u64;
    let scope = test_scope(5, domain);
    let key = EvidenceKey::new([0x55u8; 32], domain, 0);
    let mut store = IceConstraintStore::new(
        dfa,
        domain,
        2,
        IceLimits {
            max_work: 4096,
            ..IceLimits::default()
        },
    )
    .expect("store");
    let phase = PhaseKey(0);
    let p0 = store
        .add_point(phase, None, &[0x00, 0x01], &[], Some(true), PointOrigin::EntryReplay(1))
        .expect("p0");
    let p1 = store
        .add_point(phase, None, &[0x00, 0x02], &[], Some(false), PointOrigin::EntryReplay(2))
        .expect("p1");
    let stamp = store.current_stamp();
    store
        .add_constraint(
            stamp,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("c0");
    store
        .add_constraint(
            stamp,
            IceConstraint::MustContain {
                point: p1,
                class: StateId(1),
                evidence_id: 2,
            },
        )
        .expect("c1");

    // Stage 1 classifier matches the two points; initial Horn feature collides on slot 0.
    let classifier = [Some(StateId(0)), Some(StateId(1))];
    let mut f0 = BitSet::new(2, false);
    f0.set(0);
    let mut f1 = BitSet::new(2, false);
    f1.set(1);
    let stage1_evals = [f0, f1];
    let initial_features = [PredicateExpr::ByteZero { slot: 0 }];

    // Real correlation sample using DifferentialProbe and LawFailure.
    let width = WordWidth::new(8).expect("bv8");
    let probe = DifferentialProbe::superposition(Algebra::Gf2, width, 0x01, 0x02);
    let sample = probe.sample(|_| true, |v| v.wrapping_mul(v)).expect("sample");
    let failure = LawFailure::new(scope, CandidateKey(77), sample).expect("failure");
    let col = FeatureColumn::new(
        DiagnosticFeature::BranchArm {
            site: 1,
            ordinal: 0,
        },
        RepairCost {
            expression: 1,
            splits: 1,
            proof: 1,
        },
        &[Some(true), Some(false)],
        16,
    )
    .expect("column");
    let columns = [col];
    let failures = [failure];

    let cfg = BlindEngineConfig {
        ice_horn: true,
        adaptive_scheduler: true,
        sharing: SharingMode::S1Default,
        max_work_units: 65_536,
        max_queries: 128,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let report = run_advanced_engines(
        &cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: None,
            ice_horn: Some(IceHornInput {
                store: &store,
                stage1_classifier: Some(&classifier),
                stage1_feature_evals: &stage1_evals,
                initial_features: &initial_features,
                extra_byte_values: &[0x01, 0x02],
                reachable_states: &[],
                refinement_config: RefinementConfig::default(),
                correlation: Some(CorrelationInput {
                    categories: &[0, 1],
                    columns: &columns,
                    failures: &failures,
                    algebra: Algebra::Gf2,
                    work_limit: 256,
                }),
            }),
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );

    assert!(report.metrics.work_units > 0);
    // Initial Horn collision was charged as a failed attempt before widening resolved it.
    assert!(report.metrics.failed_attempts >= 1);
    assert!(report.learned_predicates >= 2);
    assert!(report.milestones.iter().any(|(m, _)| *m == "ice_stage1_candidate"));
    assert!(report.milestones.iter().any(|(m, _)| *m == "ice_horn_conflict"));
    assert!(report.milestones.iter().any(|(m, _)| *m == "ice_horn_widened_candidate"));
    assert!(
        report
            .milestones
            .iter()
            .any(|(m, _)| *m == "diagnostic_correlation_ranked")
    );
    assert!(
        matches!(
            report.status,
            BlindEngineStatus::Incomplete {
                reason: "unverified_candidate",
                ..
            }
        ),
        "unchecked ICE/Horn candidate must never yield ProvedLive: {:?}",
        report.status
    );
}

#[test]
fn stream_obligation_failure_does_not_claim_proved_live() {
    let scalar = ir_core::text::parse(
        "fn @scalar() -> bv8 {
            entry:
              br_if 0:bv1, head, exit
            head:
              jump head
            exit:
              ret 0:bv8
        }",
    )
    .expect("scalar");
    let wide = ir_core::text::parse(
        "fn @wide() -> bv8 {
            entry:
              br_if 0:bv1, bulk, exit
            bulk:
              br_if 0:bv1, bulk, tail
            tail:
              jump tail
            exit:
              ret 1:bv8
        }",
    )
    .expect("wide");
    let contract = Contract {
        entry_widths: [
            (ir_core::ast::RegId(0), ir_core::ast::Width::B64),
            (ir_core::ast::RegId(1), ir_core::ast::Width::B64),
        ]
        .into(),
        sides: [Side::default(), Side::default()],
        ..Contract::default()
    };
    let schedule = StreamSchedule {
        cursor: ir_core::ast::RegId(0),
        remaining: ir_core::ast::RegId(1),
        carried: BTreeSet::new(),
        width: 2,
    };
    let cfg = BlindEngineConfig {
        max_work_units: 1024,
        max_queries: 16,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let report = run_advanced_engines(
        &cfg,
        BlindEngineContext {
            key: EvidenceKey::new([0x66u8; 32], 1, 0),
            scope: test_scope(6, 1),
            shared_bus: None,
            residual: None,
            ice_horn: None,
            stream_obligation: Some(StreamObligation {
                scalar: &scalar,
                wide: &wide,
                contract: &contract,
                schedule: &schedule,
                limits: RamLimits::default(),
            }),
            scheduled_probes: Vec::new(),
        },
    );
    assert!(matches!(report.status, BlindEngineStatus::Incomplete { .. }));
    assert!(report.metrics.failed_attempts >= 1);
    assert!(report.metrics.work_units > 0);
}

fn tiny_valid_math_packet(mode: LratProfile) -> Packet {
    use ir_cert_check::{
        ExprId as Id,
        exchange::{Algebraic, Contradiction, RowOrigin},
        gf2::{Bit, Gf2Row, Gf2Rule, Gf2System},
    };
    let mut raw = RawExprArena::new();
    let x = raw.declare("x", RawSort::bv(8).expect("bv8")).expr();
    let zero = raw.bv(BvVal::from_u64(0, 8));
    let one = raw.bv(BvVal::from_u64(1, 8));
    let a = raw.apply(RawOp::Eq, &[x, zero]).expect("eq0");
    let b = raw.apply(RawOp::Eq, &[x, one]).expect("eq1");
    let formula = raw.apply(RawOp::And, &[a, b]).expect("and");
    let no = raw.boolean(false);
    let row = |id: ExprId, rhs| Gf2Row {
        origin: RowOrigin::Input {
            expr: Id(id.index()),
            bit: 0,
        },
        rule: Gf2Rule::PositiveWordEquality,
        coefficients: vec![1],
        rhs,
    };
    equation(
        &raw,
        formula,
        no,
        mode,
        Some(Algebraic {
            exchanges: vec![],
            contradiction: Contradiction::Gf2 {
                system: Gf2System {
                    round: 1,
                    columns: vec![Bit {
                        expr: Id(x.index()),
                        bit: 0,
                    }],
                    rows: vec![row(a, false), row(b, true)],
                },
                lambda: vec![3],
            },
        }),
    )
    .expect("valid symbolic packet")
}

#[test]
fn residual_query_exhaustion_does_not_starve_non_query_engines_and_s0_stops_on_exhausted() {
    let dfa = DfaIdentity {
        spec_id: 11,
        content_hash: 0x1234,
    };
    let domain = 8u64;
    let key = EvidenceKey::new([0x77u8; 32], domain, 0);
    let scope = test_scope(8, domain);
    let mut store = IceConstraintStore::new(
        dfa,
        domain,
        2,
        IceLimits {
            max_work: 4096,
            ..IceLimits::default()
        },
    )
    .expect("store");
    let p0 = store
        .add_point(
            PhaseKey(0),
            None,
            &[0x00, 0x01],
            &[],
            Some(true),
            PointOrigin::EntryReplay(1),
        )
        .expect("p0");
    let stamp = store.current_stamp();
    store
        .add_constraint(
            stamp,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("c0");
    let features = [PredicateExpr::ByteZero { slot: 0 }];

    // With max_queries == 0, +R stops cleanly without starving +I or scheduled probes.
    let cfg = BlindEngineConfig {
        residual_lstar: true,
        ice_horn: true,
        adaptive_scheduler: true,
        sharing: SharingMode::S1Default,
        max_work_units: 4096,
        max_queries: 0,
        max_wall_ms: 5_000,
    };
    let mut oracle_calls = 0usize;
    let mut oracle = |w: &[u8]| {
        oracle_calls += 1;
        synthetic_pair_oracle(w)
    };
    let report = run_advanced_engines(
        &cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: Some(ResidualInput {
                oracle: &mut oracle,
                counterexamples: &[],
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: Some(IceHornInput {
                store: &store,
                stage1_classifier: None,
                stage1_feature_evals: &[],
                initial_features: &features,
                extra_byte_values: &[],
                reachable_states: &[],
                refinement_config: RefinementConfig::default(),
                correlation: None,
            }),
            stream_obligation: None,
            scheduled_probes: vec![ScheduledProbe {
                family: FamilyId(0),
                candidate: CandidateKey(9),
                stage: Stage::RefineInvariant,
                complexity: 1,
                cost: 2,
                failed: false,
                progress: None,
            }],
        },
    );
    assert_eq!(oracle_calls, 0);
    assert!(report.metrics.work_units <= cfg.max_work_units);
    assert!(report.scheduler_batches >= 3);
    assert!(
        report
            .milestones
            .iter()
            .any(|(m, _)| *m == "residual_lstar_query_budget_zero")
    );
    assert!(
        report
            .milestones
            .iter()
            .any(|(m, _)| *m == "ice_horn_consistent"),
        "zero query budget for +R must not starve +I: {:?}",
        report.milestones
    );
    assert!(matches!(
        report.status,
        BlindEngineStatus::Incomplete {
            reason: "query_budget_exhausted",
            ..
        }
    ));

    // S0Private runs through shared Scheduler, honors Exhausted early stop, and leaves bus empty.
    let mut bus = ScopedEvidenceBus::new(key, scope, 128, 64 * 1024).expect("bus");
    let s0_cfg = BlindEngineConfig {
        adaptive_scheduler: true,
        sharing: SharingMode::S0Private,
        max_work_units: 16,
        max_queries: 0,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let s0_report = run_advanced_engines(
        &s0_cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: Some(&mut bus),
            residual: None,
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: vec![
                ScheduledProbe {
                    family: FamilyId(0),
                    candidate: CandidateKey(1),
                    stage: Stage::GenerateProbes,
                    complexity: 1,
                    cost: 100, // exceeds max_work_units -> triggers Exhausted early stop
                    failed: false,
                    progress: None,
                },
                ScheduledProbe {
                    family: FamilyId(1),
                    candidate: CandidateKey(2),
                    stage: Stage::GenerateProbes,
                    complexity: 1,
                    cost: 2,
                    failed: false,
                    progress: None,
                },
            ],
        },
    );
    assert!(bus.is_empty());
    assert_eq!(s0_report.scheduler_batches, 1);
    assert!(s0_report.metrics.work_units <= s0_cfg.max_work_units);
    assert!(s0_report.metrics.failed_attempts >= 1);
    assert!(matches!(s0_report.status, BlindEngineStatus::Incomplete { .. }));
}

#[test]
fn blind_export_classifies_only_after_standalone_acceptance() {
    // Unsupported export downgrades cleanly without invoking the checker.
    let unsupported = try_export_and_verify_standalone(
        PacketGrade::Math,
        None,
        1 << 20,
        |_mode| Err(ir_sat::proof::Error::Unsupported("not exportable".into())),
    );
    assert!(matches!(unsupported, ExportClassification::LiveTheoremOnly { .. }));

    // Zero byte budget downgrades cleanly before running export.
    let zero_budget = try_export_and_verify_standalone(
        PacketGrade::Math,
        None,
        0,
        |_mode| panic!("export must not run under zero budget"),
    );
    assert!(matches!(zero_budget, ExportClassification::LiveTheoremOnly { .. }));

    // Empty packet downgrades cleanly.
    let empty = verify_packet_standalone(
        PacketGrade::Math,
        &Packet {
            expected: Vec::new(),
            certificate: Vec::new(),
        },
        None,
        1024,
    );
    assert!(matches!(empty, ExportClassification::LiveTheoremOnly { .. }));

    // Build standalone checker once and reuse across checks.
    let checker = Standalone::build().expect("standalone ir-cert-check");

    // Valid mathematical packet accepted under PacketGrade::Math.
    let raw_pkt = tiny_valid_math_packet(LratProfile::RupOnly);
    let expected_header = (raw_pkt.expected.len() as u64).to_le_bytes();
    let expected_digest = arch_common::sha256::digest_parts([
        expected_header.as_slice(),
        raw_pkt.expected.as_slice(),
        raw_pkt.certificate.as_slice(),
    ]);
    let ok = try_export_and_verify_standalone(
        PacketGrade::Math,
        Some(&checker),
        1 << 20,
        |mode| {
            assert_eq!(mode, LratProfile::RupOnly);
            Ok(tiny_valid_math_packet(mode))
        },
    );
    match ok {
        ExportClassification::PortableMath {
            bytes,
            sha256,
            checker_work,
        } => {
            let expected_len = 8 + raw_pkt.expected.len() + raw_pkt.certificate.len();
            assert_eq!(bytes.len(), expected_len);
            assert_eq!(arch_common::sha256::digest(&bytes), expected_digest);
            assert_eq!(sha256, expected_digest);
            assert_eq!(checker_work, expected_len as u64);
        }
        other @ (ExportClassification::PortableMachine { .. }
        | ExportClassification::LiveTheoremOnly { .. }) => {
            panic!("expected PortableMath, got {other:?}")
        }
    }

    // Budget excluding the 8-byte frame header must downgrade cleanly.
    let short_by_header = verify_packet_standalone(
        PacketGrade::Math,
        &raw_pkt,
        Some(&checker),
        raw_pkt.expected.len() + raw_pkt.certificate.len(),
    );
    assert!(matches!(
        short_by_header,
        ExportClassification::LiveTheoremOnly { .. }
    ));

    // Wrong grade must be rejected by standalone ir-cert-check and downgrade honestly.
    let wrong_grade = try_export_and_verify_standalone(
        PacketGrade::Machine,
        Some(&checker),
        1 << 20,
        |mode| Ok(tiny_valid_math_packet(mode)),
    );
    assert!(matches!(wrong_grade, ExportClassification::LiveTheoremOnly { .. }));

    // Oversized packet relative to budget downgrades honestly.
    let pkt = tiny_valid_math_packet(LratProfile::RupOnly);
    let too_big = verify_packet_standalone(PacketGrade::Math, &pkt, Some(&checker), 4);
    assert!(matches!(too_big, ExportClassification::LiveTheoremOnly { .. }));

    // Corrupted certificate bytes are rejected by standalone ir-cert-check.
    let mut bad_pkt = pkt;
    if let Some(last) = bad_pkt.certificate.last_mut() {
        *last ^= 0xFF;
    }
    let corrupted = verify_packet_standalone(PacketGrade::Math, &bad_pkt, Some(&checker), 1 << 20);
    assert!(matches!(corrupted, ExportClassification::LiveTheoremOnly { .. }));
}

#[test]
fn inadmissible_and_overflowing_probes_do_not_starve_engines_or_panic() {
    let key = EvidenceKey::new([0x88u8; 32], 4, 0);
    let scope = test_scope(4, 4);
    let cfg = BlindEngineConfig {
        residual_lstar: true,
        adaptive_scheduler: false,
        sharing: SharingMode::S0Private,
        max_work_units: 4096,
        max_queries: 4096,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let cex = vec![vec![0x01, 0x02]];
    let mut oracle = synthetic_pair_oracle;
    let report = run_advanced_engines(
        &cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: Some(ResidualInput {
                oracle: &mut oracle,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: vec![
                ScheduledProbe {
                    family: FamilyId(0),
                    candidate: CandidateKey(1),
                    stage: Stage::GenerateProbes,
                    complexity: 1,
                    cost: 4097, // inadmissible under max_work_units = 4096
                    failed: false,
                    progress: None,
                },
                ScheduledProbe {
                    family: FamilyId(16),
                    candidate: CandidateKey(2),
                    stage: Stage::GenerateProbes,
                    complexity: 1,
                    cost: u64::MAX, // overflow guard + distinct from FamilyId(0)
                    failed: false,
                    progress: None,
                },
            ],
        },
    );
    // +R must still discover the suffix rather than being crushed to allowance=1.
    assert!(
        report.discovered_suffixes >= 1,
        "inadmissible probes must not shrink +R allowance: {report:?}"
    );
    assert!(report.metrics.failed_attempts >= 1);
    assert!(report.metrics.work_units <= cfg.max_work_units);
}

#[test]
fn rejected_family_probe_does_not_starve_heavy_engine_and_default_stage1_runs() {
    let key = EvidenceKey::new([0x89u8; 32], 2, 0);
    let scope = test_scope(2, 2);

    // A rejected reserved-bit probe with cost=4096 under cap=4096 must not shrink +R.
    let cfg = BlindEngineConfig {
        residual_lstar: true,
        adaptive_scheduler: false,
        sharing: SharingMode::S0Private,
        max_work_units: 4096,
        max_queries: 4096,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let cex = vec![vec![0x01, 0x02]];
    let mut oracle = synthetic_pair_oracle;
    let r_probe = run_advanced_engines(
        &cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: Some(ResidualInput {
                oracle: &mut oracle,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: vec![
                ScheduledProbe {
                    family: FamilyId(0),
                    candidate: CandidateKey(1),
                    stage: Stage::GenerateProbes,
                    complexity: 1,
                    cost: 2,
                    failed: false,
                    progress: None,
                },
                ScheduledProbe {
                    family: FamilyId(16),
                    candidate: CandidateKey(2),
                    stage: Stage::GenerateProbes,
                    complexity: 1,
                    cost: 2,
                    failed: false,
                    progress: None,
                },
                ScheduledProbe {
                    family: FamilyId(1 << 31),
                    candidate: CandidateKey(3),
                    stage: Stage::GenerateProbes,
                    complexity: 1,
                    cost: 4096,
                    failed: false,
                    progress: None,
                },
            ],
        },
    );
    assert!(r_probe.discovered_suffixes >= 1);
    assert_eq!(r_probe.metrics.failed_attempts, 1);
    assert!(matches!(
        r_probe.status,
        BlindEngineStatus::Incomplete {
            reason: "reserved_family_id",
            ..
        }
    ));

    // Default store.limits().max_work (262_144) > max_work_units (2048) must still enter
    // bounded Stage 1 closure, debit real measured work, and complete cleanly.
    let dfa = DfaIdentity {
        spec_id: 29,
        content_hash: 0x9999,
    };
    let domain = 6u64;
    let mut default_store =
        IceConstraintStore::new(dfa, domain, 2, IceLimits::default()).expect("default store");
    assert_eq!(default_store.limits().max_work, 262_144);
    let p0 = default_store
        .add_point(
            PhaseKey(0),
            None,
            &[0x00, 0x01],
            &[],
            Some(true),
            PointOrigin::EntryReplay(1),
        )
        .expect("p0");
    let stamp = default_store.current_stamp();
    default_store
        .add_constraint(
            stamp,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("c0");
    let s1_cfg = BlindEngineConfig {
        ice_horn: true,
        sharing: SharingMode::S1Default,
        max_work_units: 2048,
        max_queries: 0,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let r_s1 = run_advanced_engines(
        &s1_cfg,
        BlindEngineContext {
            key: EvidenceKey::new([0x93u8; 32], domain, 0),
            scope: test_scope(6, domain),
            shared_bus: None,
            residual: None,
            ice_horn: Some(IceHornInput {
                store: &default_store,
                stage1_classifier: Some(&[Some(StateId(0))]),
                stage1_feature_evals: &[],
                initial_features: &[],
                extra_byte_values: &[],
                reachable_states: &[],
                refinement_config: RefinementConfig::default(),
                correlation: None,
            }),
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert!(
        r_s1.milestones.iter().any(|(m, _)| *m == "ice_stage1_candidate"),
        "default store max_work must run bounded Stage 1 closure: {r_s1:?}"
    );
    assert!(r_s1.metrics.work_units > 1);
    assert!(r_s1.metrics.work_units <= s1_cfg.max_work_units);
}

#[test]
fn ice_stage1_and_widening_budget_exceeded_return_exhausted() {
    let dfa = DfaIdentity {
        spec_id: 21,
        content_hash: 0x5678,
    };
    let domain = 6u64;
    let scope = test_scope(6, domain);
    let key = EvidenceKey::new([0x90u8; 32], domain, 0);

    // Stage 1 under very tight budget enters closure, hits BudgetExceeded, and skips trailing probe.
    let mut big_store = IceConstraintStore::new(dfa, domain, 2, IceLimits::default()).expect("store");
    let p0 = big_store
        .add_point(
            PhaseKey(0),
            None,
            &[0x00, 0x01],
            &[],
            Some(true),
            PointOrigin::EntryReplay(1),
        )
        .expect("p0");
    let stamp = big_store.current_stamp();
    big_store
        .add_constraint(
            stamp,
            IceConstraint::MustContain {
                point: p0,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("c0");
    let small_cfg = BlindEngineConfig {
        ice_horn: true,
        sharing: SharingMode::S1Default,
        max_work_units: 4,
        max_queries: 0,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let r_s1 = run_advanced_engines(
        &small_cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: None,
            ice_horn: Some(IceHornInput {
                store: &big_store,
                stage1_classifier: Some(&[Some(StateId(0))]),
                stage1_feature_evals: &[],
                initial_features: &[],
                extra_byte_values: &[],
                reachable_states: &[],
                refinement_config: RefinementConfig::default(),
                correlation: None,
            }),
            stream_obligation: None,
            scheduled_probes: vec![ScheduledProbe {
                family: FamilyId(0),
                candidate: CandidateKey(9),
                stage: Stage::GenerateProbes,
                complexity: 1,
                cost: 2,
                failed: false,
                progress: None,
            }],
        },
    );
    assert!(matches!(
        r_s1.status,
        BlindEngineStatus::Incomplete {
            reason: "ice_stage1_budget_exhausted",
            ..
        }
    ));
    assert!(r_s1.metrics.failed_attempts >= 1);
    assert_eq!(r_s1.scheduler_batches, 1, "trailing probe must be skipped after Exhausted");

    // Correlation WorkLimit must map to Exhausted rather than Refuted.
    let width = WordWidth::new(8).expect("bv8");
    let probe = DifferentialProbe::superposition(Algebra::Gf2, width, 0x01, 0x02);
    let sample = probe.sample(|_| true, |v| v.wrapping_mul(v)).expect("sample");
    let failure = LawFailure::new(scope, CandidateKey(7), sample).expect("failure");
    let col = FeatureColumn::new(
        DiagnosticFeature::BranchArm {
            site: 1,
            ordinal: 0,
        },
        RepairCost {
            expression: 1,
            splits: 1,
            proof: 1,
        },
        &[Some(true)],
        16,
    )
    .expect("col");
    let cols = [col];
    let fails = [failure];
    let corr_cfg = BlindEngineConfig {
        ice_horn: true,
        sharing: SharingMode::S1Default,
        max_work_units: 128,
        max_queries: 0,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let r_corr = run_advanced_engines(
        &corr_cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: None,
            ice_horn: Some(IceHornInput {
                store: &big_store,
                stage1_classifier: None,
                stage1_feature_evals: &[],
                initial_features: &[],
                extra_byte_values: &[],
                reachable_states: &[],
                refinement_config: RefinementConfig::default(),
                correlation: Some(CorrelationInput {
                    categories: &[0],
                    columns: &cols,
                    failures: &fails,
                    algebra: Algebra::Gf2,
                    work_limit: 0,
                }),
            }),
            stream_obligation: None,
            scheduled_probes: vec![ScheduledProbe {
                family: FamilyId(0),
                candidate: CandidateKey(9),
                stage: Stage::GenerateProbes,
                complexity: 1,
                cost: 2,
                failed: false,
                progress: None,
            }],
        },
    );
    assert!(matches!(
        r_corr.status,
        BlindEngineStatus::Incomplete {
            reason: "correlation_budget_exhausted",
            ..
        }
    ));
    assert_eq!(r_corr.scheduler_batches, 1);

    // Widening BudgetExceeded must return Exhausted rather than falling through as Refuted.
    let mut widen_store = IceConstraintStore::new(
        dfa,
        domain,
        2,
        IceLimits {
            max_work: 1024,
            ..IceLimits::default()
        },
    )
    .expect("widen store");
    let q0 = widen_store
        .add_point(
            PhaseKey(0),
            None,
            &[0x00, 0x01],
            &[],
            Some(true),
            PointOrigin::EntryReplay(1),
        )
        .expect("q0");
    let q1 = widen_store
        .add_point(
            PhaseKey(0),
            None,
            &[0x00, 0x02],
            &[],
            Some(false),
            PointOrigin::EntryReplay(2),
        )
        .expect("q1");
    let ws = widen_store.current_stamp();
    widen_store
        .add_constraint(
            ws,
            IceConstraint::MustContain {
                point: q0,
                class: StateId(0),
                evidence_id: 1,
            },
        )
        .expect("wc0");
    widen_store
        .add_constraint(
            ws,
            IceConstraint::MustContain {
                point: q1,
                class: StateId(1),
                evidence_id: 2,
            },
        )
        .expect("wc1");
    let cfg_w = BlindEngineConfig {
        ice_horn: true,
        sharing: SharingMode::S1Default,
        max_work_units: 128,
        max_queries: 0,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let mut rc = RefinementConfig::default();
    rc.horn.max_work = 64;
    let r_w = run_advanced_engines(
        &cfg_w,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: None,
            ice_horn: Some(IceHornInput {
                store: &widen_store,
                stage1_classifier: None,
                stage1_feature_evals: &[],
                initial_features: &[PredicateExpr::ByteZero { slot: 0 }],
                extra_byte_values: &[0x01, 0x02],
                reachable_states: &[],
                refinement_config: rc,
                correlation: None,
            }),
            stream_obligation: None,
            scheduled_probes: vec![ScheduledProbe {
                family: FamilyId(0),
                candidate: CandidateKey(9),
                stage: Stage::GenerateProbes,
                complexity: 1,
                cost: 2,
                failed: false,
                progress: None,
            }],
        },
    );
    assert!(matches!(
        r_w.status,
        BlindEngineStatus::Incomplete {
            reason: "ice_horn_budget_exhausted",
            ..
        }
    ));
    assert!(r_w.milestones.iter().any(|(m, _)| *m == "ice_horn_budget_exhausted"));
}

#[test]
fn one_state_learner_crossing_wall_deadline_never_finishes() {
    let key = EvidenceKey::new([0x91u8; 32], 5, 0);
    let scope = test_scope(5, 5);
    let mut bus = ScopedEvidenceBus::new(key, scope, 4096, 1024 * 1024).expect("bus");
    let cfg = BlindEngineConfig {
        residual_lstar: true,
        sharing: SharingMode::S2Scoped,
        max_work_units: 4096,
        max_queries: 4096,
        max_wall_ms: 10,
        ..BlindEngineConfig::default()
    };
    let mut calls = 0usize;
    let mut sleep_hit = false;
    let mut slow_oracle = |_w: &[u8]| {
        calls += 1;
        if calls == 257 {
            sleep_hit = true;
            std::thread::sleep(std::time::Duration::from_millis(25));
        }
        MembershipOutcome::Rejected
    };
    let report = run_advanced_engines(
        &cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: Some(&mut bus),
            residual: Some(ResidualInput {
                oracle: &mut slow_oracle,
                counterexamples: &[],
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert!(sleep_hit, "must sleep on final cache miss (query 257)");
    assert!(
        !report
            .milestones
            .iter()
            .any(|(m, _)| *m == "residual_lstar_candidate"),
        "post-deadline 1-state learner must never log residual_lstar_candidate"
    );
    assert!(matches!(
        report.status,
        BlindEngineStatus::Incomplete {
            reason: "wall_budget_exhausted",
            ..
        }
    ));
    assert!(report.metrics.failed_attempts >= 1);
    // Query 257 (`[0xFF]`) crossed the deadline and must not be memoized in the bus.
    let cached_ff = bus.store().view().records().any(|(_, ev)| {
        matches!(
            ev,
            ir_sat::discovery::evidence_bus::Evidence::Word(bytes) if bytes.as_ref() == [0xFF]
        )
    });
    assert!(!cached_ff, "post-deadline oracle answer must not be memoized");
}

#[test]
fn counterexample_query_exhaustion_routes_to_unsupported_not_candidate() {
    let key = EvidenceKey::new([0x94u8; 32], 5, 0);
    let scope = test_scope(5, 5);
    // 1-state all-reject learner issues 257 queries (`ε` + 256 single bytes),
    // leaving 0 queries for the uncached 2-byte counterexample.
    let cfg = BlindEngineConfig {
        residual_lstar: true,
        ice_horn: false,
        adaptive_scheduler: false,
        sharing: SharingMode::S0Private,
        max_work_units: 4096,
        max_queries: 257,
        max_wall_ms: 5_000,
    };
    let cex = vec![vec![0x01, 0x02]];
    let mut reject_all = |_w: &[u8]| MembershipOutcome::Rejected;
    let report = run_advanced_engines(
        &cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: Some(ResidualInput {
                oracle: &mut reject_all,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert_eq!(report.metrics.membership_queries, 257);
    assert_eq!(
        report.metrics.failed_attempts, 1,
        "counterexample Undefined must count as a single terminal failure"
    );
    assert!(
        !report
            .milestones
            .iter()
            .any(|(m, _)| *m == "residual_lstar_candidate"),
        "counterexample Undefined must not log residual_lstar_candidate: {report:?}"
    );
    assert!(matches!(
        report.status,
        BlindEngineStatus::Incomplete {
            reason: "query_budget_exhausted",
            ..
        }
    ));
}

#[test]
fn counterexample_replay_failure_counts_single_failure() {
    use ir_sat::discovery::membership::UndefinedReason;

    let key = EvidenceKey::new([0x95u8; 32], 5, 0);
    let scope = test_scope(5, 5);
    let cfg = BlindEngineConfig {
        residual_lstar: true,
        ice_horn: false,
        adaptive_scheduler: false,
        sharing: SharingMode::S0Private,
        max_work_units: 4096,
        max_queries: 4096,
        max_wall_ms: 5_000,
    };
    let cex = vec![vec![0x01, 0x02]];
    let mut oracle = |w: &[u8]| {
        if w == [0x01, 0x02] {
            MembershipOutcome::Undefined(UndefinedReason::ReplayFailure)
        } else {
            MembershipOutcome::Rejected
        }
    };
    let report = run_advanced_engines(
        &cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: Some(ResidualInput {
                oracle: &mut oracle,
                counterexamples: &cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert_eq!(report.metrics.failed_attempts, 1);
    assert!(
        !report
            .milestones
            .iter()
            .any(|(m, _)| *m == "residual_lstar_candidate")
    );
    assert!(matches!(
        report.status,
        BlindEngineStatus::Incomplete {
            reason: "undefined_membership",
            ..
        }
    ));
}

#[test]
fn empty_counterexamples_stop_at_work_budget_without_spinning() {
    let key = EvidenceKey::new([0x92u8; 32], 5, 0);
    let scope = test_scope(5, 5);
    // A 1-state all-rejecting learner issues exactly 257 distinct oracle queries
    // (`ε` + 256 single-byte extensions), leaving 1 work unit for the first empty cex.
    let cfg = BlindEngineConfig {
        residual_lstar: true,
        sharing: SharingMode::S0Private,
        max_work_units: 258,
        max_queries: 4096,
        max_wall_ms: 5_000,
        ..BlindEngineConfig::default()
    };
    let empty_cex = vec![Vec::new(); 10];
    let mut reject_all = |_w: &[u8]| MembershipOutcome::Rejected;
    let report = run_advanced_engines(
        &cfg,
        BlindEngineContext {
            key,
            scope,
            shared_bus: None,
            residual: Some(ResidualInput {
                oracle: &mut reject_all,
                counterexamples: &empty_cex,
                learning_budget: tiny_learning_budget(),
                continuation: None,
            }),
            ice_horn: None,
            stream_obligation: None,
            scheduled_probes: Vec::new(),
        },
    );
    assert_eq!(report.metrics.work_units, 258);
    // Exactly 1 empty counterexample fit in budget, and the 2nd triggered Exhausted immediately.
    assert_eq!(report.metrics.failed_attempts, 2);
    assert!(matches!(
        report.status,
        BlindEngineStatus::Incomplete {
            reason: "work_budget_exhausted",
            ..
        }
    ));
}
