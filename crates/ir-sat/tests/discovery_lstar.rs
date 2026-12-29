//! Acceptance gates for sibling residual-language `ObservationTable` ($L^*$),
//! strict 9-state UTF-8 reference, pair-product distinguishers, and 3-way
//! reachability (§4a.2–4a.3, §4a.11, §5.14).
use std::collections::BTreeSet;

use ir_sat::discovery::{
    CandidateDfa, FrozenDfa, LearningBudget, LearningOutcome, MembershipCache,
    MembershipOutcome, ObservationKey, ObservationTable, PhaseDomainKey, ProblemId,
    ReachabilityOutcome, ReachabilityQuery, ResetKey, StateId, UndefinedReason, Utf8Reference,
    WordArena, bounded_reachability, canonical_utf8_suffixes, distinguishing_suffix,
    strict_utf8_dfa,
};

fn pair_equivalence(reference: &CandidateDfa, hyp: &CandidateDfa) -> Option<Vec<u8>> {
    use std::collections::VecDeque;
    let mut visited = BTreeSet::new();
    let mut queue = VecDeque::new();
    let start = (reference.initial, hyp.initial);
    visited.insert(start);
    queue.push_back((start, Vec::<u8>::new()));
    while let Some(((r, h), path)) = queue.pop_front() {
        if reference.accepting[r.0 as usize] != hyp.accepting[h.0 as usize] {
            return Some(path);
        }
        for b in 0u8..=255 {
            let nr = reference.transitions[r.0 as usize][usize::from(b)];
            let nh = hyp.transitions[h.0 as usize][usize::from(b)];
            if visited.insert((nr, nh)) {
                let mut next = path.clone();
                next.push(b);
                queue.push_back(((nr, nh), next));
            }
        }
    }
    None
}

#[test]
fn lstar_learns_nine_state_strict_utf8_without_suffix_oracle() {
    let mut ref_arena = WordArena::new(64, 1 << 16);
    let reference = strict_utf8_dfa(&mut ref_arena).expect("utf8 reference");
    assert_eq!(reference.state_count(), 9);

    // Gate 5: §4a.2 6-suffix set yields 9 distinct signatures on the reference.
    let suffixes = canonical_utf8_suffixes(&mut ref_arena).expect("suffixes");
    let mut sigs = BTreeSet::new();
    for &acc in &reference.access_words {
        let prefix = ref_arena.get(acc).expect("access word");
        let sig: Vec<bool> = suffixes
            .iter()
            .map(|&s| {
                let mut full = prefix.to_vec();
                full.extend_from_slice(ref_arena.get(s).expect("suffix"));
                Utf8Reference::accepts_bytes(&full)
            })
            .collect();
        assert!(sigs.insert(sig), "duplicate signature");
    }
    assert_eq!(sigs.len(), 9);

    // Learn from scratch (only `ε` in S and E initially — NO oracle suffix set!).
    let budget = LearningBudget {
        max_states: 64,
        max_prefixes: 256,
        max_suffixes: 32,
        max_word_len: 64,
        max_epochs: 64,
        max_membership_cells: 100_000,
        max_word_bytes: 1 << 20,
    };
    let cache = MembershipCache::new(ProblemId(1), ResetKey(1), ObservationKey(1), budget.max_membership_cells);
    let mut table = ObservationTable::new(cache, budget);
    let mut membership = |w: &[u8]| {
        if Utf8Reference::accepts_bytes(w) {
            MembershipOutcome::Accepted
        } else {
            MembershipOutcome::Rejected
        }
    };
    let mut eq = |hyp: &CandidateDfa| pair_equivalence(&reference, hyp);
    let outcome = table.learn(&mut membership, &mut eq);
    let LearningOutcome::Candidate(learned) = outcome else {
        panic!("expected learned DFA, got {outcome:?}");
    };
    assert_eq!(learned.state_count(), 9);
    // Gate 4: ε stays retained as terminal observation.
    assert_eq!(table.arena.get(learned.distinguishing_suffixes[0]), Some(&[][..]));
    // Gate 2: every state has a valid access word reaching distinct states.
    let mut reached = BTreeSet::new();
    for &wid in &learned.access_words {
        let w = table.arena.get(wid).expect("access word");
        assert!(reached.insert(learned.run(w).expect("valid learned state")));
    }
    assert_eq!(reached.len(), 9);
    // Gate 13: freeze under explicit certificate identifier.
    let frozen = FrozenDfa::freeze_with_certificate(42, learned.clone(), &table.arena).expect("freeze");
    assert_eq!(frozen.spec_id(), 42);
    // Reject malformed access words and missing ε suffix in freeze_with_certificate.
    let mut dup_acc = learned.clone();
    dup_acc.access_words[1] = dup_acc.access_words[0];
    assert!(FrozenDfa::freeze_with_certificate(42, dup_acc, &table.arena).is_err());
    let mut no_eps = learned;
    no_eps.distinguishing_suffixes.clear();
    assert!(FrozenDfa::freeze_with_certificate(42, no_eps, &table.arena).is_err());
    assert!(frozen.accepts(&[]));
    assert!(!frozen.accepts(&[0xC0, 0xAF])); // overlong
    assert!(!frozen.accepts(&[0xED, 0xA0, 0x80])); // surrogate
    assert!(frozen.accepts(&[0xF4, 0x8F, 0xBF, 0xBF])); // U+10FFFF
    assert!(!frozen.accepts(&[0xF4, 0x90, 0x80, 0x80])); // U+110000
    assert!(!frozen.accepts(&[0xE0, 0x80, 0x80])); // truncated/overlong

    // Gate 8: invariant failure increments epoch without mutating learned DFA.
    let before = frozen.clone();
    table.record_invariant_failure();
    assert_eq!(table.invariant_epoch, 1);
    assert_eq!(frozen, before);
}

#[test]
fn undefined_membership_and_three_way_reachability_never_cheat() {
    // Gate 6 & 9: Undefined membership is NEVER treated as rejection.
    let budget = LearningBudget::default();
    let cache = MembershipCache::new(ProblemId(1), ResetKey(1), ObservationKey(1), 64);
    let mut table = ObservationTable::new(cache, budget);
    let mut oracle = |w: &[u8]| {
        if w.is_empty() {
            MembershipOutcome::Accepted
        } else {
            MembershipOutcome::Undefined(UndefinedReason::FuelExhausted)
        }
    };
    let res = table.build_hypothesis(&mut oracle);
    assert!(matches!(
        res,
        LearningOutcome::UndefinedMembership {
            reason: UndefinedReason::FuelExhausted,
            ..
        }
    ));

    // Gate 10, 11, 12: Three-way reachability.
    let key = PhaseDomainKey {
        phase_id: 1,
        domain_id: 2,
        predicate_id: 3,
    };
    let reached = bounded_reachability(
        ReachabilityQuery {
            key,
            invariant_epoch: 0,
            initial: Utf8Reference::A,
            max_steps: 4096,
            max_states: 16,
        },
        |s, b| Some(s.step(b)),
        |s| *s == Utf8Reference::E0,
        None,
    );
    let ReachabilityOutcome::Reachable(w) = reached else {
        panic!("expected E0 reachable");
    };
    assert_eq!(w.path, vec![0xE0]);

    // Exhausting bounded search without an ExclusionProof MUST return Unknown.
    let unknown = bounded_reachability(
        ReachabilityQuery {
            key,
            invariant_epoch: 0,
            initial: Utf8Reference::D,
            max_steps: 512,
            max_states: 16,
        },
        |s, b| Some(s.step(b)),
        |s| *s == Utf8Reference::A,
        None,
    );
    assert!(matches!(unknown, ReachabilityOutcome::Unknown(_)));

    // (Crate-private ExclusionProof constructor is tested inside reachability::tests.)

    // Empty counterexample must stop cleanly instead of spinning `max_epochs`.
    let mut tiny_table = ObservationTable::new(
        MembershipCache::new(ProblemId(2), ResetKey(1), ObservationKey(1), 4096),
        LearningBudget {
            max_states: 2,
            max_prefixes: 64,
            max_suffixes: 8,
            max_word_len: 32,
            max_epochs: 16,
            max_membership_cells: 4096,
            max_word_bytes: 1,
        },
    );
    assert!(matches!(
        tiny_table.add_counterexample(&[]),
        Err(LearningOutcome::BudgetExceeded("empty counterexample"))
    ));
    // Failed counterexample rolls back `WordArena` bytes so `[0x42]` still fits!
    assert!(tiny_table.add_counterexample(&[0x41, 0x42]).is_err());
    assert_eq!(tiny_table.arena.total_bytes(), 0);
    assert!(tiny_table.add_counterexample(&[0x42]).is_ok());

    // Zero prefix/suffix budgets must return BudgetExceeded even on constant-rejecting oracle.
    let mut zero_table = ObservationTable::new(
        MembershipCache::new(ProblemId(3), ResetKey(1), ObservationKey(1), 64),
        LearningBudget {
            max_prefixes: 0,
            max_suffixes: 0,
            ..LearningBudget::default()
        },
    );
    assert!(matches!(
        zero_table.build_hypothesis(&mut |_| MembershipOutcome::Rejected),
        LearningOutcome::BudgetExceeded(_)
    ));

    // Preloaded cache must NOT bypass `max_membership_cells = 0`.
    let mut preloaded = MembershipCache::new(ProblemId(4), ResetKey(1), ObservationKey(1), 512);
    assert!(preloaded.insert(&[], MembershipOutcome::Rejected));
    for b in 0u8..=255 {
        assert!(preloaded.insert(&[b], MembershipOutcome::Rejected));
    }
    let mut zero_cells = ObservationTable::new(
        preloaded,
        LearningBudget {
            max_membership_cells: 0,
            ..LearningBudget::default()
        },
    );
    assert!(matches!(
        zero_cells.build_hypothesis(&mut |_| MembershipOutcome::Rejected),
        LearningOutcome::BudgetExceeded("max_membership_cells limit")
    ));

    // Distinct DFAs produce distinct content_hash even if given the same spec_id.
    let mut a_arena = WordArena::new(32, 4096);
    let dfa_a = strict_utf8_dfa(&mut a_arena).expect("dfa");
    let mut dfa_b = dfa_a.clone();
    dfa_b.accepting[0] = false;
    let fa = FrozenDfa::freeze_with_certificate(42, dfa_a, &a_arena).expect("fa");
    let fb = FrozenDfa::freeze_with_certificate(42, dfa_b, &a_arena).expect("fb");
    assert_ne!(fa.content_hash(), fb.content_hash());

    // Out-of-range transition target in distinguishing_suffix and accepts/run returns None (never panics).
    let mut bad_dfa = strict_utf8_dfa(&mut a_arena).expect("dfa");
    bad_dfa.transitions[0][0] = StateId(99);
    assert!(distinguishing_suffix(&bad_dfa, StateId(0), StateId(1)).is_none());
    assert_eq!(bad_dfa.accepts(&[0]), None);
    assert_eq!(bad_dfa.run(&[0]), None);

    // WordArena refuses oversize append without exceeding `max_word_len`.
    let mut small_arena = WordArena::new(2, 64);
    let a = small_arena.intern(&[0x41, 0x42]).expect("len 2");
    assert!(small_arena.append_byte(a, 0x43).is_none());

    // Pair-product distinguisher separates E0 vs ED cleanly.
    let mut arena = WordArena::new(32, 4096);
    let dfa = strict_utf8_dfa(&mut arena).expect("dfa");
    let suf = distinguishing_suffix(
        &dfa,
        StateId(Utf8Reference::E0 as u32),
        StateId(Utf8Reference::Ed as u32),
    )
    .expect("distinguisher");
    let mut s_e0 = Utf8Reference::E0;
    let mut s_ed = Utf8Reference::Ed;
    for &b in &suf {
        s_e0 = s_e0.step(b);
        s_ed = s_ed.step(b);
    }
    assert_ne!(s_e0 == Utf8Reference::A, s_ed == Utf8Reference::A);
}
