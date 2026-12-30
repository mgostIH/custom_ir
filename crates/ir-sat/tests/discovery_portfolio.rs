//! W2-D1 adversarial acceptance controls (§5.13).
use std::{cell::Cell, sync::Arc};

use ir_analysis::transition::{
    CutSet, EffectSummary, RecurrentRegion, SiteOrigin, TransitionCandidate,
};
use ir_core::{ast::BlockId, provenance::Site};
use ir_sat::discovery::{
    correlation::{CorrelationError, rank_features, regional_sample, slide_boundary, toggle_carry},
    evidence_bus::{Epochs, EvidenceError, StepRecord},
    fingerprints::{HankelError, Orientation, structured_probes},
    monoid::{
        ActionError, ActionRestrictions, Crc32c, CrcSummary, Decline, DfaAction, FirstDifference,
        Memcmp, PrefixScan,
    },
    portfolio::{ExecutionTrace, ExperimentOrigin, RequiredCheck},
    scheduler::{
        AttemptKey, Disposition, FamilyId, Limit, Pool, Progress, ScheduleError, Stage, Stop,
        WorkId,
    },
    *,
};

fn width() -> WordWidth {
    WordWidth::new(8).expect("8 bits")
}
fn plus_one(x: u128) -> u128 {
    x.wrapping_add(1) & 255
}
fn scope() -> ExperimentScope {
    ExperimentScope {
        problem: ProblemId(1),
        entry: 2,
        memory: 3,
        environment: 4,
        phase: PhaseKey(5),
        domain: 6,
        observation: ObservationKey(7),
    }
}
fn store() -> EvidenceStore {
    EvidenceStore::new(scope(), Epochs::default(), 64, 1 << 20)
}
fn sample(algebra: Algebra, x: u128, y: u128, eval: impl FnMut(u128) -> u128) -> LawSample {
    DifferentialProbe::superposition(algebra, width(), x, y)
        .sample(|_| true, eval)
        .expect("global domain")
}
fn failure(x: u128, y: u128, key: u64) -> LawFailure {
    LawFailure::new(
        scope(),
        CandidateKey(key),
        sample(Algebra::Gf2, x, y, plus_one),
    )
    .expect("carry counterexample")
}
fn word(bytes: &[u8]) -> Evidence {
    Evidence::Word(Arc::from(bytes))
}

#[test]
fn gate_01_carries_falsify_gf_affinity_but_an_offset_alone_does_not() {
    let failed = sample(Algebra::Gf2, 1, 2, plus_one);
    assert_eq!(failed.outputs(), [1, 2, 3, 4]);
    assert_eq!(failed.residual(), 4);
    let candidate = AffineFit::fit(Algebra::Gf2, width(), plus_one);
    assert_ne!(candidate.predict(3), plus_one(3));
    let modular = AffineFit::fit(Algebra::Modular, width(), plus_one);
    assert_eq!(modular.coefficients(), &[1]);
    assert_eq!(modular.offset(), 1);
    for x in 0..=255 {
        assert_eq!(modular.predict(x), plus_one(x));
    }

    // Addition of the high bit really is affine over GF(2), but not linear.
    let high = |x: u128| (x + 128) & 255;
    let affine = AffineFit::fit(Algebra::Gf2, width(), high);
    assert_eq!(affine.offset(), 128);
    assert_eq!(affine.coordinate_map(), None);
    for probe in structured_probes(Algebra::Gf2, width()) {
        assert_eq!(probe.sample(|_| true, high).expect("valid").residual(), 0);
    }
    let local = DifferentialProbe::second_difference(width(), 7, 1, 2);
    assert_eq!(local.points(), [7, 6, 5, 4]);
    assert_ne!(
        local.sample(|_| true, plus_one).expect("sample").residual(),
        0
    );
}

#[test]
fn gate_02_xor_is_gf_affine_not_modular_and_v2_is_truncated() {
    let xor = |x| x ^ 0x35;
    assert_eq!(sample(Algebra::Gf2, 1, 1, xor).residual(), 0);
    let modular = sample(Algebra::Modular, 1, 1, xor);
    assert_eq!(modular.residual(), 4);
    assert_eq!(modular.modular_prefix(), Some(2));
    assert_eq!(
        sample(Algebra::Modular, 255, 1, plus_one).modular_prefix(),
        Some(8)
    );
    assert_eq!(sample(Algebra::Gf2, 1, 2, plus_one).modular_prefix(), None);
    assert_ne!(
        AffineFit::fit(Algebra::Modular, width(), xor).predict(2),
        xor(2)
    );
    let gf = AffineFit::fit(Algebra::Gf2, width(), xor);
    for x in 0..=255 {
        assert_eq!(gf.predict(x), xor(x));
    }
}

#[test]
fn gate_03_one_saturating_input_invalidates_the_global_modular_fit() {
    let sat = |x: u128| (x + 1).min(255);
    let fit = AffineFit::fit(Algebra::Modular, width(), sat);
    for x in 0..255 {
        assert_eq!(fit.predict(x), sat(x));
    }
    assert_ne!(fit.predict(255), sat(255));
    let s = sample(Algebra::Modular, 254, 1, sat);
    assert_eq!(s.probe().points(), [0, 254, 1, 255]);
    assert_eq!(s.residual(), 255);
    let failed = LawFailure::new(scope(), CandidateKey(3), s).expect("rare failure");
    assert!(FailureSignature::of(&failed).touches_extreme);
    assert_eq!(
        DiagnosticFeature::Saturated(12).remedy(Algebra::Modular),
        Remedy::ThresholdPartition
    );
}

#[test]
fn gate_04_basis_fit_recovers_the_direction_of_a_permutation() {
    let calls = Cell::new(0);
    let rotate = |x: u128| {
        calls.set(calls.get() + 1);
        u128::from((x as u8).rotate_left(3))
    };
    let fit = AffineFit::fit(Algebra::Gf2, width(), rotate);
    assert_eq!(calls.get(), 9);
    assert_eq!(fit.coordinate_map(), Some(vec![3, 4, 5, 6, 7, 0, 1, 2]));
    for i in 0..=255 {
        assert_eq!(fit.predict(i), rotate(i));
    }
    assert_eq!(
        AffineFit::fit(Algebra::Gf2, width(), |x| u128::from(x != 0)).coordinate_map(),
        None
    );
    assert_eq!(
        AffineFit::fit(Algebra::Gf2, width(), |x| x ^ (x << 1)).coordinate_map(),
        None
    );
}

#[test]
fn full_width_and_empty_width_do_not_overflow_or_generate_quadratic_work() {
    assert_eq!(WordWidth::new(0), None);
    assert_eq!(WordWidth::new(129), None);
    let w = WordWidth::new(128).expect("full word");
    let f = |x: u128| x.wrapping_mul(u128::MAX).wrapping_add(9);
    let fit = AffineFit::fit(Algebra::Modular, w, f);
    assert_eq!(fit.predict(u128::MAX), 10);
    let all: Vec<_> = structured_probes(Algebra::Modular, w).collect();
    assert!(all.len() < 4 * 128);
    assert_eq!(
        all,
        structured_probes(Algebra::Modular, w).collect::<Vec<_>>()
    );
    assert!(all.iter().any(|p| p.points() == [0, u128::MAX, 1, 0]));
    for p in all {
        assert_eq!(
            p.sample(|_| true, f).expect("sample").modular_prefix(),
            Some(128)
        );
    }
    let one = WordWidth::new(1).expect("one bit");
    assert_eq!(
        AffineFit::fit(Algebra::Gf2, one, |x| x).coordinate_map(),
        Some(vec![0])
    );
}

#[test]
fn gate_05_crc32c_affine_action_composes_at_empty_and_unaligned_splits() {
    let check = Crc32c.summarize(b"123456789").expect("crc");
    assert_eq!(!Crc32c.apply(&check, u32::MAX).expect("apply"), 0xe306_9283);
    for block in [&b""[..], b"a", b"123456789", b"abcdefghABCDEF0123456789"] {
        let report = probe_action(&Crc32c, block, 0x8327_4123, usize::MAX).expect("composes");
        if block.is_empty() {
            assert_eq!(report.splits, 1);
        }
        if block.len() > 17 {
            assert_eq!(report.splits, 8);
        }
    }
    let huge = CrcSummary {
        len: u64::MAX,
        raw_zero: 0,
    };
    assert_eq!(Crc32c.apply(&huge, 0), Ok(0));
    assert_eq!(Crc32c.combine(&huge, &check), Err(Decline::LengthOverflow));
    assert_eq!(
        probe_action(&Crc32c, b"a", 0, 0),
        Err(ActionError::Declined(Decline::WorkLimit))
    );
}

struct Reversed;
impl SummaryAction for Reversed {
    type State = FirstDifference;
    type Summary = FirstDifference;
    type Symbol = (u8, u8);
    fn identity(&self) -> FirstDifference {
        Memcmp.identity()
    }
    fn singleton(&self, x: (u8, u8)) -> Result<FirstDifference, Decline> {
        Memcmp.singleton(x)
    }
    fn summarize(&self, xs: &[(u8, u8)]) -> Result<FirstDifference, Decline> {
        Memcmp.summarize(xs)
    }
    fn step(&self, s: FirstDifference, x: (u8, u8)) -> Result<FirstDifference, Decline> {
        Memcmp.step(s, x)
    }
    fn apply(
        &self,
        s: &FirstDifference,
        incoming: FirstDifference,
    ) -> Result<FirstDifference, Decline> {
        Memcmp.apply(s, incoming)
    }
    fn combine(
        &self,
        a: &FirstDifference,
        b: &FirstDifference,
    ) -> Result<FirstDifference, Decline> {
        Memcmp.combine(b, a)
    }
}

#[test]
fn gate_06_wrong_composition_order_changes_the_first_difference() {
    let block = [(1, 9), (200, 3)];
    let probe = probe_action(&Memcmp, &block, Memcmp.identity(), 10_000).expect("left to right");
    assert_eq!(probe.noncommuting_split, Some(1));
    let error = probe_action(&Reversed, &block, Memcmp.identity(), 10_000);
    assert!(matches!(
        error,
        Err(ActionError::Association(0, 1) | ActionError::Split(1))
    ));
    let exact = Memcmp
        .summarize(&[(1, 1), (255, 255), (3, 9), (0, 3)])
        .expect("first");
    assert_eq!(exact.first, Some((2, 3, 9)));
    assert_eq!(exact.difference(), -6);
    for first in [Some((1, 1, 2)), Some((0, 3, 3))] {
        assert_eq!(
            Memcmp.combine(&FirstDifference { len: 1, first }, &exact),
            Err(Decline::InvalidSummary)
        );
    }
    assert_eq!(
        Memcmp.combine(
            &FirstDifference {
                len: u64::MAX,
                first: None
            },
            &exact
        ),
        Err(Decline::LengthOverflow)
    );
}

#[test]
fn dfa_action_interns_only_observed_transformations_and_rejects_bad_tables() {
    let mut arena = WordArena::new(64, 4096);
    let mut dfa = strict_utf8_dfa(&mut arena).expect("reference");
    assert!(matches!(
        DfaAction::new(&dfa, 8, usize::MAX),
        Err(Decline::StateLimit)
    ));
    let action = DfaAction::new(&dfa, 9, 20).expect("bounded");
    let a = action.summarize(b"A").expect("ascii");
    let b = action.summarize(b"B").expect("ascii");
    assert!(Arc::ptr_eq(&a, &b));
    let pair = [0xc2, 0x80];
    let report = probe_action(&action, &pair, dfa.initial, 100_000).expect("split");
    assert_eq!(report.noncommuting_split, Some(1));
    assert!(action.retained() <= 5);
    let summary = action.summarize(&pair).expect("pair");
    for i in 0..9 {
        let q = StateId(i);
        let expected = dfa.transitions[dfa.transitions[i as usize][0xc2].0 as usize][0x80];
        assert_eq!(action.apply(&summary, q), Ok(expected));
    }
    let small = DfaAction::new(&dfa, 9, 1).expect("one slot");
    small.summarize(&[]).expect("identity");
    assert_eq!(small.summarize(&pair), Err(Decline::TransformationLimit));
    dfa.transitions[0][0] = StateId(u32::MAX);
    assert!(matches!(
        DfaAction::new(&dfa, 9, 1),
        Err(Decline::InvalidSummary)
    ));
}

#[test]
fn bounded_scan_preserves_indexed_effects_not_only_the_final_sum() {
    let scan = PrefixScan { lanes: 4 };
    let pair = scan.summarize(&[3, 7]).expect("first");
    let end = scan.summarize(&[u64::MAX, 2]).expect("last");
    let joined = scan.combine(&pair, &end).expect("combined");
    assert_eq!(scan.apply(&joined, 100), Ok(111));
    assert_eq!(
        (0..5)
            .map(|i| scan.emission(&joined, 100, i))
            .collect::<Vec<_>>(),
        [Some(103), Some(110), Some(109), Some(111), None]
    );
    let report = probe_action(&scan, &[3, 7, u64::MAX, 2], 100, usize::MAX).expect("scan");
    assert_eq!(report.noncommuting_split, Some(1));
    assert_eq!(scan.summarize(&[0; 5]), Err(Decline::UnboundedSummary));
    assert_eq!(
        ActionRestrictions {
            missing_offset: true,
            ..Default::default()
        }
        .check(),
        Err(Decline::MissingOffset)
    );
    assert_eq!(
        ActionRestrictions {
            unmodeled_effects: true,
            ..Default::default()
        }
        .check(),
        Err(Decline::ObservableEffects)
    );
    assert_eq!(
        ActionRestrictions {
            order_sensitive_arithmetic: true,
            ..Default::default()
        }
        .check(),
        Err(Decline::OrderSensitiveArithmetic)
    );
    assert_eq!(
        ActionRestrictions {
            requires_unestablished_domain: true,
            ..Default::default()
        }
        .check(),
        Err(Decline::UnestablishedDomain)
    );
}

#[test]
fn gate_07_piecewise_identities_require_every_point_in_the_effective_region() {
    let high = |x| x >= 128;
    let piecewise = |x| if high(x) { x ^ 7 } else { 42 };
    assert_ne!(sample(Algebra::Gf2, 129, 130, piecewise).residual(), 0);
    assert_eq!(
        regional_sample(Algebra::Gf2, width(), [0, 129, 130], high, |_| panic!(
            "illegal reference"
        )),
        None
    );
    let local = regional_sample(Algebra::Gf2, width(), [128, 129, 130], high, piecewise)
        .expect("same region");
    assert_eq!(local.probe().points(), [128, 129, 130, 131]);
    assert_eq!(local.residual(), 0);
    assert_eq!(
        regional_sample(
            Algebra::Gf2,
            width(),
            [128, 129, 130],
            |x| (128..=130).contains(&x),
            |_| panic!("fourth outside")
        ),
        None
    );
    assert_eq!(
        regional_sample(
            Algebra::Modular,
            width(),
            [128, 255, 129],
            high,
            |_| panic!("wraps across guard")
        ),
        None
    );
    let modular = regional_sample(Algebra::Modular, width(), [160, 150, 155], high, |x| {
        3 * x + 9
    })
    .expect("translated modular");
    assert_eq!(modular.probe().points(), [160, 150, 155, 145]);
    assert_eq!(modular.residual(), 0);
}

fn cache(capacity: usize) -> MembershipCache {
    MembershipCache::new(ProblemId(1), ResetKey(2), ObservationKey(3), capacity)
}
fn membership(b: bool) -> MembershipOutcome {
    if b {
        MembershipOutcome::Accepted
    } else {
        MembershipOutcome::Rejected
    }
}

#[test]
fn gate_08_hankel_and_lstar_share_concatenated_membership_keys() {
    let mut table = ObservationTable::new(cache(8), LearningBudget::default());
    assert!(table.cache.insert(b"", MembershipOutcome::Rejected));
    let mut queries = Vec::new();
    let mut hankel = HankelCache::new(&mut table.cache, 200);
    let one = hankel
        .observe(&[b"", b"x", b"xx"], &[b"", b"x"], |w| {
            queries.push(w.to_vec());
            membership(w.len() == 1)
        })
        .expect("matrix");
    assert_eq!(queries, [b"x".to_vec(), b"xx".to_vec(), b"xxx".to_vec()]);
    assert_eq!(one.rows, [0, 1, 2]);
    assert_eq!(one.columns, [0, 1]);
    assert_eq!(one.binary_rank, 2);
    let again = hankel
        .observe(&[b"", b"x", b"xx"], &[b"", b"x"], |_| panic!("requery"))
        .expect("cached");
    assert_eq!(one, again);
    assert_eq!(table.cache.get(b"x"), Some(MembershipOutcome::Accepted));
    assert_eq!(table.cache.len(), 4);
}

#[test]
fn gate_09_reverse_experiment_executes_new_prefixes_and_splits_equal_columns() {
    let mut backing = cache(32);
    let mut h = HankelCache::new(&mut backing, 1000);
    let language = |w: &[u8]| membership(w == b"xB");
    let suffixes: &[&[u8]] = &[b"A", b"B"];
    let base = h.observe(&[b"", b"y"], suffixes, language).expect("base");
    assert_eq!(base.columns, [0, 0]);
    assert_eq!(base.binary_rank, 0);
    let mut fresh = Vec::new();
    let split = h
        .best_split(
            Orientation::PrependPrefix,
            suffixes,
            &base.columns,
            &[b"y", b"x"],
            |w| {
                fresh.push(w.to_vec());
                language(w)
            },
        )
        .expect("search")
        .expect("witness");
    assert_eq!(fresh, [b"xA".to_vec(), b"xB".to_vec()]);
    assert_eq!(
        (split.experiment, split.witnesses, split.separated_pairs),
        (1, [0, 1], 1)
    );
    let extended = h
        .observe(&[b"", b"y", b"x"], suffixes, |_| {
            panic!("results must be reused")
        })
        .expect("extended");
    assert_eq!(extended.columns, [0, 1]);
    assert_eq!(
        h.best_split(
            Orientation::PrependPrefix,
            suffixes,
            &extended.columns,
            &[b"x"],
            language
        ),
        Ok(None)
    );
    assert_eq!(
        h.best_split(
            Orientation::AppendSuffix,
            suffixes,
            &base.columns,
            &[b"x"],
            language
        ),
        Ok(None)
    );
}

#[test]
fn hankel_limits_undefined_and_empty_matrices_are_not_negative_answers() {
    let mut backing = cache(4);
    let mut h = HankelCache::new(&mut backing, 0);
    assert_eq!(
        h.observe(&[b"a"], &[b"b"], |_| panic!("no budget")),
        Err(HankelError::Work)
    );
    let mut h = HankelCache::new(&mut backing, usize::MAX);
    let empty = h
        .observe(&[], &[b"a", b"b"], |_| panic!("no cells"))
        .expect("empty");
    assert_eq!((empty.binary_rank, empty.columns), (0, vec![0, 0]));
    let reason = UndefinedReason::FaultingRead;
    assert_eq!(
        h.observe(&[b"a"], &[b"b"], |_| MembershipOutcome::Undefined(reason)),
        Err(HankelError::Undefined(reason))
    );
    assert_eq!(
        h.observe(&[b""], &[b"ab"], |_| panic!("undefined was cached")),
        Err(HankelError::Undefined(reason))
    );
    assert_eq!(
        h.best_split(Orientation::AppendSuffix, &[b"a"], &[], &[b""], |_| panic!(
            "shape"
        )),
        Err(HankelError::WrongPartition)
    );
    let mut zero = cache(0);
    assert_eq!(
        HankelCache::new(&mut zero, 20).observe(&[b""], &[b""], |_| MembershipOutcome::Rejected),
        Err(HankelError::CacheFull)
    );
}

fn unit(id: u64, family: u32) -> WorkUnit {
    WorkUnit {
        id: WorkId(id),
        attempt: AttemptKey {
            transition: 1,
            candidate: CandidateKey(id),
            context: ContextKey(1),
            strategy: 1,
            budget_class: 0,
        },
        family: FamilyId(family),
        stage: Stage::ExecuteProbes,
        dependencies: Box::new([]),
        allowance: Work::ZERO
            .with(Resource::ConcreteSteps, 8)
            .with(Resource::RetainedStateBytes, 4096),
        complexity: 0,
    }
}

#[test]
fn gate_10_duplicate_attempts_and_symmetric_evidence_do_not_inflate_utility() {
    let mut db = EvidenceStore::new(scope(), Epochs::default(), 1, 4096);
    let item = Evidence::Failure(Box::new(failure(3, 5, 1)));
    let first = db.insert(item.clone(), Retention::Reusable).expect("first");
    let bytes = db.retained_bytes();
    for _ in 0..1024 {
        let admission = db
            .insert(item.clone(), Retention::Reusable)
            .expect("duplicate");
        assert!(!admission.inserted);
        assert_eq!(first.id, admission.id);
    }
    assert_eq!(db.retained_bytes(), bytes);
    let mut scheduler =
        Scheduler::new(Work::all(u64::MAX), BatchProfile::default()).expect("scheduler");
    for id in 1..=64 {
        let u = unit(id, 1);
        assert_eq!(scheduler.enqueue(u.clone()), Ok(true));
        assert_eq!(
            scheduler.enqueue(WorkUnit {
                id: WorkId(id + 100),
                family: FamilyId(2),
                ..u
            }),
            Ok(false)
        );
    }
    let mut empty = EvidenceStore::new(scope(), Epochs::default(), 1, 4096);
    let report = scheduler.run(&mut empty, 3, |u, _| {
        let (x, y) = if u.id.0 % 2 == 0 { (5, 3) } else { (3, 5) };
        WorkResult {
            evidence: Some((
                Evidence::Failure(Box::new(failure(x, y, u.id.0))),
                Retention::Reusable,
            )),
            disposition: Disposition::Refuted,
            progress: Some(Progress::Distinction(u.id.0)),
            ..WorkResult::finished(Work::ZERO)
        }
    });
    let progress = &report.progress[&FamilyId(1)];
    assert_eq!(report.stop, Stop::Drained);
    assert_eq!(
        (
            progress.reusable_failures,
            progress.eliminated_candidates,
            progress.distinctions
        ),
        (1, 1, 1)
    );
    // The only novelty has left the bounded window; duplicates contribute no reward.
    assert_eq!(progress.utility(0).0, 0);
    assert_eq!(empty.view().len(), 1);
}

#[test]
fn gate_11_cross_theory_reuse_reconstructs_the_missing_modular_execution() {
    let mut db = store();
    for (x, y, sum) in [(3, 5, 8), (255, 3, 2)] {
        let mut f = failure(x, y, 11);
        f.traces = Some(Box::new(std::array::from_fn(|i| ExecutionTrace {
            origin: ExperimentOrigin::CutReplay(i as u64),
            before: Some(i as u64),
            after: None,
            branches: 13,
            accesses: 14,
            choices: 15,
        })));
        let original = f.clone();
        let id = db
            .insert(Evidence::Failure(Box::new(f)), Retention::Reusable)
            .expect("retained")
            .id;
        let mut calls = Vec::new();
        let modular = db
            .view()
            .modular_replay(
                id,
                |_| true,
                |p| {
                    calls.push(p);
                    plus_one(p)
                },
            )
            .expect("replayed");
        assert_eq!(calls, [sum]);
        assert_ne!(x ^ y, sum);
        assert_eq!(modular.probe().points(), [0, x, y, sum]);
        assert_eq!(
            modular.outputs(),
            [1, plus_one(x), plus_one(y), plus_one(sum)]
        );
        assert_eq!(modular.residual(), 0);
        assert_eq!(
            db.view().get(id),
            Some(&Evidence::Failure(Box::new(original)))
        );
        assert_eq!(
            db.view()
                .modular_replay(id, |p| p != sum, |_| panic!("forbidden sum")),
            None
        );
    }
    let gf = db
        .insert(
            Evidence::Failure(Box::new(failure(1, 2, 12))),
            Retention::Reusable,
        )
        .expect("disjoint bits")
        .id;
    assert_eq!(
        db.view()
            .modular_replay(gf, |_| true, |_| panic!("sum is cached"))
            .expect("reuse")
            .residual(),
        0
    );
    assert_eq!(
        LawFailure::new(
            scope(),
            CandidateKey(12),
            sample(Algebra::Modular, 1, 2, plus_one)
        ),
        None
    );
}

fn schedule(workers: usize) -> DiscoveryReport {
    let mut engine = Scheduler::new(
        Work::all(100_000),
        BatchProfile {
            batch_size: 4,
            ..Default::default()
        },
    )
    .expect("profile");
    for id in [33, 22, 11, 44, 55, 66, 77, 88, 99] {
        let mut u = unit(id, if id <= 44 { 1 } else { 2 });
        if id == 99 {
            u.dependencies = Box::from([WorkId(11)]);
        }
        if id == 11 {
            u.attempt.candidate = CandidateKey(100);
        }
        engine.enqueue(u).expect("admitted");
    }
    engine.run(&mut store(), workers, |u, view| {
        // If a worker sees another worker's uncommitted record the costs differ.
        let spent = Work::ZERO.with(Resource::ConcreteSteps, view.len() as u64);
        WorkResult {
            evidence: Some((word(&[u.id.0 as u8]), Retention::Reusable)),
            progress: (u.family == FamilyId(2)).then_some(Progress::ResolvedConflict(u.id.0)),
            ..WorkResult::finished(spent)
        }
    })
}

#[test]
fn gate_12_epochs_are_worker_independent_ordered_adaptive_and_quarter_reserved() {
    let one = schedule(1);
    for workers in [2, 3, 4, 8, usize::MAX] {
        assert_eq!(one, schedule(workers));
    }
    assert_eq!(one.stop, Stop::Drained);
    assert_eq!(
        one.epochs[0].dispatched,
        [WorkId(22), WorkId(33), WorkId(44), WorkId(55)]
    );
    assert_eq!(
        one.epochs[1].dispatched,
        [WorkId(66), WorkId(77), WorkId(88), WorkId(11)]
    );
    assert_eq!(
        one.epochs[1].committed[0],
        (WorkId(11), Disposition::Finished)
    );
    assert_eq!(one.epochs[2].dispatched, [WorkId(99)]);
    assert_eq!(one.ledger.cumulative.get(Resource::ConcreteSteps), 24);
    assert_eq!(one.progress[&FamilyId(2)].resolved_conflicts, 5);
    assert_eq!(one.ledger.reserved(Resource::RetainedStateBytes), 0);
}

#[test]
fn continuation_can_depend_on_a_higher_id_sibling_in_the_same_epoch() {
    for batch_size in [1, 2, 4] {
        for sibling in [Disposition::Finished, Disposition::Unsupported] {
            let profile = BatchProfile {
                batch_size,
                ..Default::default()
            };
            let mut scheduler = Scheduler::new(Work::all(100_000), profile).expect("profile");
            scheduler.enqueue(unit(1, 1)).expect("producer");
            scheduler.enqueue(unit(2, 1)).expect("sibling");
            let report = scheduler.run(&mut store(), 2, |u, _| {
                let mut result = WorkResult::finished(Work::ZERO);
                if u.id == WorkId(1) {
                    result.continuation = Some(WorkUnit {
                        dependencies: Box::from([WorkId(2)]),
                        ..unit(3, 1)
                    });
                } else if u.id == WorkId(2) {
                    result.disposition = sibling;
                }
                result
            });
            let expected = if sibling == Disposition::Finished {
                Stop::Drained
            } else {
                Stop::Blocked(WorkId(3))
            };
            assert_eq!(report.stop, expected);
            let dispatched: Vec<_> = report
                .epochs
                .iter()
                .map(|e| e.dispatched.as_slice())
                .collect();
            let mut batches: Vec<&[WorkId]> = if batch_size == 1 {
                vec![&[WorkId(1)], &[WorkId(2)]]
            } else {
                vec![&[WorkId(1), WorkId(2)]]
            };
            if sibling == Disposition::Finished {
                batches.push(&[WorkId(3)]);
            }
            assert_eq!(dispatched, batches);
        }
    }
}

#[test]
fn gate_13_every_hard_resource_names_the_responsible_dimension_before_dispatch() {
    for r in Resource::ALL {
        let mut engine = Scheduler::new(Work::all(u64::MAX).with(r, 2), BatchProfile::default())
            .expect("budget");
        engine
            .enqueue(WorkUnit {
                allowance: Work::ZERO.with(r, 3),
                ..unit(1, 1)
            })
            .expect("admit");
        let report = engine.run(&mut store(), 2, |_, _| {
            panic!("must reserve before executing")
        });
        assert_eq!(
            report.stop,
            Stop::Exhausted {
                unit: Some(WorkId(1)),
                limit: Limit::Resource(r)
            }
        );
        assert_eq!(report.ledger.cumulative, Work::ZERO);
        assert!(report.epochs.is_empty());
    }
}

fn transition() -> TransitionCandidate {
    let header = BlockId(7);
    TransitionCandidate {
        header,
        region: RecurrentRegion {
            header,
            headers: vec![header],
            body: vec![header],
            latches: vec![header],
            edges: vec![],
            back_edges: vec![],
            normal_exits: vec![],
            abnormal_exits: vec![],
            irreducible: false,
            children: vec![],
            parallel_edge_pairs: 0,
        },
        cuts: CutSet {
            cuts: vec![],
            complete: true,
            residual_cycle: None,
        },
        coordinates: vec![],
        recurrences: vec![],
        effects: EffectSummary::default(),
        max_consumption_width: 1,
        has_unresolved_call: false,
        has_opaque_effect: false,
        irreducible: false,
    }
}

#[test]
fn gate_14_exhaustive_success_still_only_yields_an_unchecked_plan() {
    let family = AffineFamily {
        key: CandidateKey(14),
        width: width(),
        algebra: Algebra::Modular,
        evaluate: plus_one,
    };
    let t = transition();
    let mut db = store();
    db.insert(
        Evidence::Failure(Box::new(failure(3, 5, 1))),
        Retention::Reusable,
    )
    .expect("seed");
    let mut budget = ProbeBudget {
        remaining: usize::MAX,
    };
    let ProposalBatch(proposed) = family.propose(&t, &db.view(), &mut budget);
    let candidate = proposed.expect("compatible").pop().expect("candidate");
    let Proposal {
        key,
        target,
        fit,
        replay,
    } = &candidate;
    assert_eq!(replay.expect("rebuilt").points(), [0, 3, 5, 8]);
    for x in 0..=255 {
        for y in 0..=255 {
            assert_eq!(sample(Algebra::Modular, x, y, plus_one).residual(), 0);
        }
    }
    let ProbeBatch { probes, truncated } = family.falsifiers(&candidate, &mut budget);
    assert!(!truncated);
    assert_eq!(probes.first(), replay.as_ref());
    for p in probes {
        assert_eq!(p.sample(|_| true, plus_one).expect("sample").residual(), 0);
    }
    let ObligationPlan {
        problem,
        candidate: id,
        equation,
        required,
    } = family
        .obligations(&candidate, target)
        .expect("plan, not a proof");
    assert_eq!((&problem, &id, &equation), (target, key, fit));
    assert!(required.contains(&RequiredCheck::CoordinateEquation));
    assert!(required.contains(&RequiredCheck::FrameAndEffects));
    assert!(required.contains(&RequiredCheck::Preservation));
    let different = ExpectedProblem {
        header: BlockId(8),
        ..problem
    };
    assert_eq!(
        family.obligations(&candidate, &different),
        Err(ProposalError::WrongProblem)
    );
    let mut scheduler =
        Scheduler::new(Work::all(10_000), BatchProfile::default()).expect("scheduler");
    scheduler.enqueue(unit(1, 1)).expect("admit");
    // Exhaustive destructuring: no theorem-bearing field or successful proof variant.
    let DiscoveryReport {
        stop,
        epochs,
        ledger,
        progress,
    } = scheduler.run(&mut db, 1, |_, _| WorkResult {
        progress: Some(Progress::ClosedObligation(333)),
        ..WorkResult::finished(Work::ZERO)
    });
    match stop {
        Stop::Drained => assert_eq!(epochs.len(), 1),
        Stop::Blocked(_) | Stop::Exhausted { .. } | Stop::Error(_) => panic!("unexpected stop"),
    }
    assert_eq!(progress[&FamilyId(1)].closed_obligations, 0);
    assert_eq!(ledger.cumulative, Work::ZERO);
}

#[test]
fn fits_reserve_before_evaluation_and_decline_unsupported_transitions() {
    let family = AffineFamily {
        key: CandidateKey(1),
        width: width(),
        algebra: Algebra::Gf2,
        evaluate: |_| panic!("not reserved"),
    };
    let mut t = transition();
    let mut budget = ProbeBudget { remaining: 8 };
    assert_eq!(
        family.propose(&t, &store().view(), &mut budget).0,
        Err(ProposalError::InsufficientBudget)
    );
    assert_eq!(budget.remaining, 8);
    t.has_opaque_effect = true;
    assert_eq!(
        family.propose(&t, &store().view(), &mut budget).0,
        Err(ProposalError::Incompatible(Compatibility::OpaqueEffects))
    );
    t.cuts.complete = false;
    assert_eq!(family.compatible(&t), Compatibility::IncompleteCut);
}

#[test]
fn mismatched_replay_probes_are_declined_before_charging_the_batch() {
    let family = AffineFamily {
        key: CandidateKey(7),
        width: width(),
        algebra: Algebra::Gf2,
        evaluate: plus_one,
    };
    let mut budget = ProbeBudget { remaining: 100 };
    let mut proposal = family
        .propose(&transition(), &store().view(), &mut budget)
        .0
        .expect("compatible")
        .pop()
        .expect("proposal");
    let available = budget.remaining;
    for (algebra, bits) in [(Algebra::Modular, 8), (Algebra::Gf2, 16)] {
        proposal.replay = Some(DifferentialProbe::superposition(
            algebra,
            WordWidth::new(bits).expect("width"),
            1,
            2,
        ));
        let batch = family.falsifiers(&proposal, &mut budget);
        assert!(batch.truncated && batch.probes.is_empty());
        assert_eq!(budget.remaining, available);
    }
}

#[test]
fn scalar_compatibility_checks_the_region_and_full_effect_inventory() {
    let family = AffineFamily {
        key: CandidateKey(8),
        width: width(),
        algebra: Algebra::Gf2,
        evaluate: plus_one,
    };
    let mut t = transition();
    let site = SiteOrigin::from_maps(Site::Inst(t.header, 0), None, None);
    t.effects.input_reads.push(site);
    assert_eq!(family.compatible(&t), Compatibility::OpaqueEffects);
    t.effects.input_reads.clear();
    t.effects.indirect_jumps.push(site);
    assert_eq!(family.compatible(&t), Compatibility::OpaqueEffects);
    t.effects.indirect_jumps.clear();
    t.region.irreducible = true;
    assert_eq!(family.compatible(&t), Compatibility::IncompleteCut);
}

#[test]
fn packed_conflict_reduction_penalizes_complexity_and_preserves_unknowns() {
    let outcomes: Vec<_> = (0..130).map(|i| i % 2).collect();
    let truth: Vec<_> = outcomes.iter().map(|&v| Some(v == 1)).collect();
    let partial: Vec<_> = truth.iter().map(|&v| v.filter(|x| *x)).collect();
    let cheap = DiagnosticFeature::Carry {
        expression: 1,
        bit: 2,
    };
    let expensive = DiagnosticFeature::BranchArm {
        site: 9,
        ordinal: 1,
    };
    let columns = [
        FeatureColumn::new(
            expensive,
            RepairCost {
                expression: u32::MAX,
                splits: u32::MAX,
                proof: u32::MAX,
            },
            &truth,
            130,
        )
        .expect("expensive"),
        FeatureColumn::new(cheap, RepairCost::default(), &truth, 130).expect("cheap"),
        FeatureColumn::new(
            DiagnosticFeature::Lane(2),
            RepairCost::default(),
            &partial,
            130,
        )
        .expect("partial"),
    ];
    let scores = rank_features(&outcomes, &columns, 1000).expect("scores");
    assert_eq!(
        (scores[0].feature, scores[0].gain, scores[0].coverage),
        (cheap, 65 * 65, 130)
    );
    assert_eq!(scores[1].feature, expensive);
    assert_eq!((scores[2].coverage, scores[2].gain), (65, 0));
    assert_eq!(
        rank_features(&outcomes, &columns, 2),
        Err(CorrelationError::WorkLimit)
    );
    assert_eq!(
        rank_features(&[0], &columns, 100),
        Err(CorrelationError::SampleMismatch)
    );
    let ternary = FeatureColumn::new(
        cheap,
        RepairCost::default(),
        &[Some(false), Some(false), Some(true), Some(true), None],
        5,
    )
    .expect("column");
    let three = rank_features(&[0, 1, 1, 2, 0], &[ternary], 100).expect("three outcomes");
    assert_eq!(three[0].gain, 3);
    assert_eq!(rank_features(&[], &[], 0), Ok(vec![]));
}

#[test]
fn translated_diagnostics_use_group_relative_operands_and_include_the_base() {
    // Both probes start at 255 with perturbations 3 and 5. No other point
    // touches either endpoint, and the absolute operands differ by algebra.
    for (algebra, x, y) in [(Algebra::Gf2, 252, 250), (Algebra::Modular, 2, 4)] {
        let p = DifferentialProbe::translated(algebra, width(), 255, x, y);
        let evaluate = |v| u128::from(v == 255);
        let signature = |s| {
            FailureSignature::of(
                &LawFailure::new(scope(), CandidateKey(7), s).expect("base-only failure"),
            )
        };
        let diagnostic = signature(p.sample(|_| true, evaluate).expect("sample"));
        assert!(diagnostic.touches_extreme);
        assert_eq!((diagnostic.carry_into, diagnostic.borrow_into), (14, 248));
        let [off, on] = toggle_carry(p, 2, |_| true, evaluate).expect("control pair");
        assert_eq!(signature(off).carry_into & 4, 0);
        assert_eq!(signature(on).carry_into & 4, 4);
    }
    assert!(!FailureSignature::of(&failure(3, 5, 1)).touches_extreme);
}

#[test]
fn controlled_carry_and_lane_interventions_do_not_move_unrelated_coordinates() {
    let f = failure(3, 5, 1);
    let signature = FailureSignature::of(&f);
    assert_eq!(signature.carry_into, 14);
    assert_eq!(
        DiagnosticFeature::Carry {
            expression: 1,
            bit: 2
        }
        .remedy(Algebra::Gf2),
        Remedy::ModularProbe
    );
    let p = DifferentialProbe::superposition(Algebra::Gf2, width(), 0x40, 0x80);
    let [a, b] = toggle_carry(p, 2, |_| true, plus_one).expect("controlled");
    assert_eq!(a.probe().points(), [0, 0x43, 0x80, 0xc3]);
    assert_eq!(b.probe().points(), [0, 0x43, 0x81, 0xc2]);
    assert_eq!(a.residual(), 0);
    assert_ne!(b.residual(), 0);
    assert_eq!(
        toggle_carry(p, 2, |x| x != 0xc2, |_| panic!("must preflight both")),
        None
    );
    assert_eq!(toggle_carry(p, 8, |_| true, plus_one), None);
    let offsets = [12, 13, 14, 15, 16, 17];
    let mut observed = Vec::new();
    slide_boundary(&[0xc2, 0x80], &offsets, 32, 0, 256, |i, w| {
        observed.push(i);
        assert_eq!(&w[i..i + 2], &[0xc2, 0x80]);
        assert_eq!(w.iter().filter(|&&b| b != 0).count(), 2);
        assert_eq!(w.len(), 32);
    })
    .expect("slide");
    assert_eq!(observed, offsets);
    assert_eq!(
        slide_boundary(&[1], &[0], usize::MAX, 0, usize::MAX, |_, _| panic!(
            "overflow"
        )),
        Err(CorrelationError::WorkLimit)
    );
    assert_eq!(
        slide_boundary(&[1], &[0, 2], 2, 0, 100, |_, _| panic!(
            "no partial experiment"
        )),
        Err(CorrelationError::SampleMismatch)
    );
}

#[test]
fn entry_and_difference_capabilities_require_separate_matching_replays() {
    let mut db = store();
    let model = db
        .insert(
            Evidence::SymbolicModel {
                model: 4,
                input: Arc::from(&b"ok"[..]),
            },
            Retention::Reusable,
        )
        .expect("model")
        .id;
    let miss = db
        .insert(
            Evidence::BoundedMiss { input: model },
            Retention::Disposable,
        )
        .expect("bounded miss")
        .id;
    let cut = db
        .insert(Evidence::SyntheticCut { snapshot: 3 }, Retention::Reusable)
        .expect("cut")
        .id;
    for id in [model, miss, cut] {
        assert!(db.view().entry(id).is_none());
        assert!(db.view().difference(id).is_none());
        assert!(db.view().exclusion(id, 1).is_none());
    }
    let mut arena = WordArena::new(4, 16);
    let ok = arena.intern(b"ok").expect("word");
    let wrong = VerifiedScalarReplay::from_entry_replay(1, arena.empty(), &arena, |_| false)
        .expect("wrong input");
    assert_eq!(
        db.insert(
            Evidence::Entry {
                replay: wrong,
                source: Some(model)
            },
            Retention::Reusable
        ),
        Err(EvidenceError::InvalidDependency)
    );
    let replay =
        VerifiedScalarReplay::from_entry_replay(2, ok, &arena, |w| w == b"ok").expect("matching");
    let reached = db
        .insert(
            Evidence::Entry {
                replay,
                source: Some(model),
            },
            Retention::Pinned,
        )
        .expect("entry")
        .id;
    assert_eq!(db.view().entry(reached).expect("entry").trace_id(), 2);
    assert!(db.view().entry(model).is_none());
    assert!(db.view().difference(reached).is_none());
    let paired = VerifiedPairedMismatch::from_paired_replay(3, ok, &arena, |_| true, |_| false)
        .expect("paired");
    let difference = db
        .insert(Evidence::Paired(paired), Retention::Pinned)
        .expect("difference")
        .id;
    assert_eq!(
        db.view()
            .difference(difference)
            .expect("paired")
            .word_bytes(),
        b"ok"
    );
    let raw = db
        .insert(word(b"ok"), Retention::Reusable)
        .expect("word")
        .id;
    let mut fork = db.fork_scope(
        ExperimentScope {
            memory: 9,
            ..scope()
        },
        Epochs::default(),
    );
    assert_eq!(fork.view().len(), 1);
    assert_eq!(fork.view().get(raw), None);
    assert_eq!(fork.view().get(reached), None);
    assert_eq!(
        fork.insert(
            Evidence::Failure(Box::new(failure(1, 2, 1))),
            Retention::Reusable
        ),
        Err(EvidenceError::WrongScope)
    );
    assert_eq!(
        fork.insert(Evidence::BoundedMiss { input: raw }, Retention::Disposable),
        Err(EvidenceError::InvalidDependency)
    );
}

#[test]
fn retention_preserves_pinned_and_incoming_closure_and_invalidates_only_derivations() {
    let mut db = EvidenceStore::new(scope(), Epochs::default(), 4, usize::MAX);
    let root = db
        .insert(word(b"root"), Retention::Disposable)
        .expect("root")
        .id;
    let signature = db
        .insert(
            Evidence::Signature {
                word: root,
                suffix_epoch: 0,
                values: Arc::from([1]),
            },
            Retention::Disposable,
        )
        .expect("sig")
        .id;
    let pinned = db
        .insert(
            Evidence::Classification {
                source: signature,
                invariant_epoch: 0,
                class: 2,
            },
            Retention::Pinned,
        )
        .expect("pin")
        .id;
    let spare = db
        .insert(word(b"spare"), Retention::Reusable)
        .expect("spare")
        .id;
    let new = db
        .insert(word(b"new"), Retention::Disposable)
        .expect("evict reusable instead of ancestor")
        .id;
    assert!(db.view().get(spare).is_none());
    assert!(db.view().get(root).is_some());
    let bytes = db.retained_bytes();
    assert_eq!(
        db.insert(Evidence::BoundedMiss { input: new }, Retention::Pinned),
        Err(EvidenceError::Records)
    );
    assert_eq!(db.retained_bytes(), bytes);
    assert_eq!(db.view().replay_input(new), Some(&b"new"[..]));
    assert_eq!(
        db.advance(Epochs {
            suffix: 1,
            ..Default::default()
        }),
        Ok(vec![signature, pinned])
    );
    assert_eq!(db.view().replay_input(root), Some(&b"root"[..]));
    assert_eq!(db.advance(Epochs::default()), Err(EvidenceError::Stale));
    assert_eq!(
        db.insert(
            Evidence::Signature {
                word: root,
                suffix_epoch: 0,
                values: Arc::from([])
            },
            Retention::Reusable
        ),
        Err(EvidenceError::Stale)
    );
    assert_eq!(
        db.insert(
            Evidence::Classification {
                source: pinned,
                invariant_epoch: 0,
                class: 2
            },
            Retention::Reusable
        ),
        Err(EvidenceError::InvalidDependency)
    );
    let mut tiny = EvidenceStore::new(scope(), Epochs::default(), 99, word(b"one").bytes());
    tiny.insert(word(b"one"), Retention::Pinned).expect("one");
    assert_eq!(
        tiny.insert(word(b"two"), Retention::Disposable),
        Err(EvidenceError::Bytes)
    );
    let mut zero = EvidenceStore::new(scope(), Epochs::default(), 0, usize::MAX);
    assert_eq!(
        zero.insert(word(b""), Retention::Reusable),
        Err(EvidenceError::Records)
    );
}

#[test]
fn changing_dfa_preserves_raw_guarded_steps_and_rejects_stale_labels() {
    let dfa = DfaIdentity {
        spec_id: 1,
        content_hash: 2,
    };
    let mut db = EvidenceStore::new(
        scope(),
        Epochs {
            dfa: Some(dfa),
            ..Default::default()
        },
        10,
        4096,
    );
    let raw = StepRecord {
        source: PointId(0),
        input: InputBlockId(1),
        destination: PointId(2),
        choices: 7,
        context: ContextKey(3),
        evidence: TransitionEvidence::GuardedOverapprox { guard_id: 4 },
    };
    let step = db
        .insert(Evidence::Transition(raw), Retention::Reusable)
        .expect("raw")
        .id;
    let implication = Evidence::Implication {
        step,
        dfa,
        source: StateId(0),
        destination: StateId(1),
    };
    let label = db
        .insert(implication.clone(), Retention::Pinned)
        .expect("label")
        .id;
    assert_eq!(
        db.view()
            .ice_edge(label)
            .expect("guarded")
            .transition_evidence,
        raw.evidence
    );
    let next = Epochs {
        dfa: Some(DfaIdentity {
            spec_id: 1,
            content_hash: 3,
        }),
        ..Default::default()
    };
    assert_eq!(db.advance(next), Ok(vec![label]));
    assert_eq!(db.view().get(step), Some(&Evidence::Transition(raw)));
    assert_eq!(db.view().ice_edge(label), None);
    assert_eq!(
        db.insert(implication, Retention::Pinned),
        Err(EvidenceError::Stale)
    );
}

#[test]
fn retired_dfa_cannot_return_even_after_an_unlabeled_epoch() {
    let a = DfaIdentity {
        spec_id: 1,
        content_hash: 2,
    };
    let b = DfaIdentity {
        spec_id: 1,
        content_hash: 3,
    };
    let epoch = |dfa| Epochs {
        dfa,
        ..Default::default()
    };
    let mut db = EvidenceStore::new(scope(), epoch(Some(a)), 8, 4096);
    assert_eq!(db.advance(epoch(Some(b))), Ok(vec![]));
    assert_eq!(db.advance(epoch(Some(b))), Ok(vec![]));
    let raw = StepRecord {
        source: PointId(0),
        input: InputBlockId(1),
        destination: PointId(2),
        choices: 3,
        context: ContextKey(4),
        evidence: TransitionEvidence::GuardedOverapprox { guard_id: 5 },
    };
    let step = db
        .insert(Evidence::Transition(raw), Retention::Reusable)
        .expect("step")
        .id;
    let label = db
        .insert(
            Evidence::Implication {
                step,
                dfa: b,
                source: StateId(0),
                destination: StateId(1),
            },
            Retention::Pinned,
        )
        .expect("current DFA")
        .id;
    assert_eq!(db.advance(epoch(Some(a))), Err(EvidenceError::Stale));
    assert!(db.view().ice_edge(label).is_some());
    assert_eq!(db.advance(epoch(None)), Ok(vec![label]));
    for retired in [a, b] {
        assert_eq!(db.advance(epoch(Some(retired))), Err(EvidenceError::Stale));
    }
    assert_eq!(db.view().get(step), Some(&Evidence::Transition(raw)));

    let mut bounded = EvidenceStore::new(scope(), epoch(Some(a)), 1, 4096);
    assert_eq!(bounded.advance(epoch(Some(b))), Ok(vec![]));
    assert_eq!(bounded.advance(epoch(None)), Err(EvidenceError::Records));
    assert_eq!(bounded.advance(epoch(Some(a))), Err(EvidenceError::Stale));
}

#[test]
fn reservations_consume_failed_work_refund_unused_and_release_scratch_memory() {
    let limit = Work::ZERO
        .with(Resource::ConcreteSteps, 11)
        .with(Resource::RetainedStateBytes, 4096);
    let mut engine = Scheduler::new(
        limit,
        BatchProfile {
            batch_size: usize::MAX,
            explore_every: 0,
            ..Default::default()
        },
    )
    .expect("budget");
    for i in 1..=3 {
        engine.enqueue(unit(i, 1)).expect("work");
    }
    let spent = Work::ZERO
        .with(Resource::ConcreteSteps, 3)
        .with(Resource::RetainedStateBytes, 3000);
    let report = engine.run(&mut store(), usize::MAX, |_, _| WorkResult {
        disposition: Disposition::Unsupported,
        ..WorkResult::finished(spent)
    });
    assert_eq!(report.epochs.len(), 2);
    assert_eq!(
        report.stop,
        Stop::Exhausted {
            unit: Some(WorkId(3)),
            limit: Limit::Resource(Resource::ConcreteSteps)
        }
    );
    assert_eq!(report.ledger.cumulative.get(Resource::ConcreteSteps), 6);
    assert_eq!(report.ledger.remaining(Resource::ConcreteSteps), 5);
    assert_eq!(
        report.ledger.cumulative.get(Resource::RetainedStateBytes),
        6000
    );
    assert_eq!(
        (report.ledger.live_bytes, report.ledger.high_water_bytes),
        (0, 3000)
    );
    let mut engine = Scheduler::new(Work::all(100_000), BatchProfile::default()).expect("profile");
    engine.enqueue(unit(1, 1)).expect("work");
    let over = engine.run(&mut store(), 1, |_, _| {
        WorkResult::finished(Work::ZERO.with(Resource::SatGates, 1))
    });
    assert_eq!(
        over.stop,
        Stop::Error(ScheduleError::Overrun(WorkId(1), Resource::SatGates))
    );
    assert_eq!(over.ledger.cumulative.get(Resource::SatGates), 1);
}

#[test]
fn certification_floor_consumes_only_net_growth_not_scratch_duplicates_or_eviction() {
    let memory = Resource::RetainedStateBytes;
    let floor = 4096;
    let free = 32;
    for output in [
        None,
        Some(word(b"old")),
        Some(word(b"new")),
        Some(word(b"larger")),
    ] {
        for requested in [free, free + 1] {
            let mut db = EvidenceStore::new(scope(), Epochs::default(), 1, 4096);
            db.insert(word(b"old"), Retention::Reusable)
                .expect("initial");
            let initial = u64::try_from(db.retained_bytes()).expect("store size");
            let mut profile = BatchProfile::default();
            profile.reserves[Pool::Certification as usize] = Work::ZERO.with(memory, floor);
            let limit = Work::all(100_000).with(memory, initial + floor + free);
            let mut scheduler = Scheduler::new(limit, profile).expect("protected floor");
            scheduler
                .enqueue(WorkUnit {
                    stage: Stage::CheckCertificate,
                    allowance: Work::ZERO.with(memory, floor),
                    ..unit(1, 1)
                })
                .expect("certification");
            scheduler
                .enqueue(WorkUnit {
                    dependencies: Box::from([WorkId(1)]),
                    allowance: Work::ZERO.with(memory, requested),
                    ..unit(2, 2)
                })
                .expect("speculation");
            let report = scheduler.run(&mut db, 1, |u, _| {
                if u.id == WorkId(1) {
                    WorkResult {
                        evidence: output.clone().map(|e| (e, Retention::Reusable)),
                        ..WorkResult::finished(Work::ZERO.with(memory, floor))
                    }
                } else {
                    WorkResult::finished(Work::ZERO)
                }
            });
            let expected = if requested == free {
                Stop::Drained
            } else {
                Stop::Exhausted {
                    unit: Some(WorkId(2)),
                    limit: Limit::Resource(memory),
                }
            };
            assert_eq!(report.stop, expected);
            assert_eq!(report.ledger.cumulative.get(memory), floor);
            assert_eq!(report.ledger.high_water_bytes, initial + floor);
            let retained = output
                .as_ref()
                .map_or(initial, |e| u64::try_from(e.bytes()).expect("size"));
            assert_eq!(report.ledger.live_bytes, retained);
        }
    }
}

#[test]
fn oversized_evidence_is_charged_but_not_published() {
    let memory = Resource::RetainedStateBytes;
    let evidence = word(b"record");
    let size = u64::try_from(evidence.bytes()).expect("record bytes");
    let mut db = store();
    let mut scheduler =
        Scheduler::new(Work::all(10_000), BatchProfile::default()).expect("profile");
    scheduler
        .enqueue(WorkUnit {
            allowance: Work::ZERO.with(memory, size - 1),
            ..unit(1, 1)
        })
        .expect("producer");
    let report = scheduler.run(&mut db, 1, |_, _| WorkResult {
        evidence: Some((evidence.clone(), Retention::Reusable)),
        ..WorkResult::finished(Work::ZERO)
    });
    assert_eq!(
        report.stop,
        Stop::Error(ScheduleError::Overrun(WorkId(1), memory))
    );
    assert_eq!(report.ledger.cumulative.get(memory), size);
    assert_eq!(report.ledger.live_bytes, 0);
    assert!(db.view().is_empty());
}

#[test]
fn stage_floors_protect_certification_and_attempt_limits_terminate_zero_work() {
    let mut profile = BatchProfile::default();
    profile.reserves[Pool::Certification as usize] = Work::ZERO.with(Resource::ConcreteSteps, 8);
    let mut engine = Scheduler::new(Work::all(20_000).with(Resource::ConcreteSteps, 8), profile)
        .expect("certificate reserve");
    engine.enqueue(unit(1, 1)).expect("speculative");
    engine
        .enqueue(WorkUnit {
            stage: Stage::CheckCertificate,
            ..unit(2, 2)
        })
        .expect("checker");
    let report = engine.run(&mut store(), 2, |u, _| WorkResult::finished(u.allowance));
    assert_eq!(report.epochs[0].dispatched, [WorkId(2)]);
    assert_eq!(
        report.stop,
        Stop::Exhausted {
            unit: Some(WorkId(1)),
            limit: Limit::Resource(Resource::ConcreteSteps)
        }
    );
    let mut engine = Scheduler::new(
        Work::all(u64::MAX),
        BatchProfile {
            max_items: 5,
            max_epochs: usize::MAX,
            ..Default::default()
        },
    )
    .expect("bounded");
    engine.enqueue(unit(0, 1)).expect("first");
    let report = engine.run(&mut store(), 1, |u, _| WorkResult {
        continuation: Some(unit(u.id.0 + 1, 1)),
        ..WorkResult::finished(Work::ZERO)
    });
    assert_eq!(report.epochs.len(), 5);
    assert_eq!(
        report.stop,
        Stop::Exhausted {
            unit: Some(WorkId(4)),
            limit: Limit::WorkItems
        }
    );
    let mut engine = Scheduler::new(
        Work::all(u64::MAX),
        BatchProfile {
            max_epochs: 0,
            ..Default::default()
        },
    )
    .expect("zero epochs");
    engine.enqueue(unit(4, 1)).expect("unit");
    assert_eq!(
        engine.run(&mut store(), 1, |_, _| panic!("never")).stop,
        Stop::Exhausted {
            unit: None,
            limit: Limit::Epochs
        }
    );
}

#[test]
fn invalid_profiles_dependencies_and_overflowing_reserves_are_classified() {
    assert!(matches!(
        Scheduler::new(
            Work::ZERO,
            BatchProfile {
                batch_size: 0,
                ..Default::default()
            }
        ),
        Err(ScheduleError::InvalidProfile)
    ));
    let profile = BatchProfile {
        reserves: [Work::all(u64::MAX); 4],
        ..Default::default()
    };
    assert!(matches!(
        Scheduler::new(Work::all(u64::MAX), profile),
        Err(ScheduleError::Limit(Limit::Resource(
            Resource::AnalysisEdges
        )))
    ));
    let mut engine = Scheduler::new(Work::all(u64::MAX), BatchProfile::default()).expect("budget");
    let child = WorkUnit {
        dependencies: Box::from([WorkId(1)]),
        ..unit(2, 1)
    };
    assert_eq!(
        engine.enqueue(child.clone()),
        Err(ScheduleError::MissingDependency(WorkId(1)))
    );
    engine.enqueue(unit(1, 1)).expect("parent");
    engine.enqueue(child).expect("child");
    let report = engine.run(&mut store(), 1, |_, _| WorkResult {
        disposition: Disposition::Unsupported,
        ..WorkResult::finished(Work::ZERO)
    });
    assert_eq!(report.stop, Stop::Blocked(WorkId(2)));
    let empty = Scheduler::new(Work::ZERO, BatchProfile::default()).expect("empty");
    assert_eq!(
        empty
            .run(&mut store(), usize::MAX, |_, _| panic!("empty"))
            .stop,
        Stop::Drained
    );
}
