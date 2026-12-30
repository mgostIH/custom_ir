use ir_cert_check::{
    CheckerBudget, CheckerLimits, ErrorKind,
    circuit::CanonicalCnf,
    slr1::{
        self,
        LratProfile::{RupOnly, RupRat},
    },
};

// External SHA-256 known answers for exact DIMACS, not checker-generated.
fn header(cnf: &CanonicalCnf, digest: &str) -> Vec<u8> {
    let mut bytes = b"SLR1".to_vec();
    for i in (0..64).step_by(2) {
        bytes.push(u8::from_str_radix(&digest[i..i + 2], 16).expect("digest"));
    }
    bytes.extend(cnf.num_vars.to_le_bytes());
    bytes.extend((cnf.clauses.len() as u64).to_le_bytes());
    bytes
}
fn simple() -> (CanonicalCnf, Vec<u8>) {
    let cnf = CanonicalCnf {
        num_vars: 1,
        clauses: vec![vec![1], vec![-1]],
    };
    let bytes = header(
        &cnf,
        "ac42a371b5a124286c410ed5dfa2e3be7ee7d5b1feac6f08e7e1715f0c3669a8",
    );
    (cnf, bytes)
}
fn step(bytes: &mut Vec<u8>, tag: u8, id: u64, lits: &[i32], n: u64) {
    bytes.push(tag);
    bytes.extend(id.to_le_bytes());
    if tag != 0 {
        bytes.extend((lits.len() as u64).to_le_bytes());
        for lit in lits {
            bytes.extend(lit.to_le_bytes());
        }
        bytes.extend(n.to_le_bytes());
    }
}
fn empty(bytes: &mut Vec<u8>, id: u64) {
    step(bytes, 1, id, &[], 2);
    bytes.extend(1u64.to_le_bytes());
    bytes.extend(2u64.to_le_bytes());
}
fn budget() -> CheckerBudget {
    CheckerBudget::new(CheckerLimits::default())
}

#[test]
fn rup_only_rejects_vacuous_rat_and_never_reserves_occurrences() {
    let (cnf, mut packet) = simple();
    step(&mut packet, 2, 3, &[2], 0);
    empty(&mut packet, 4);
    assert!(slr1::verify(&cnf, &packet, RupOnly, &mut budget()).is_err());
    let checked = slr1::verify(&cnf, &packet, RupRat, &mut budget()).expect("fresh RAT pivot");
    assert_eq!((checked.original_num_vars, checked.proof_max_var), (1, 2));
    let (_, mut packet) = simple();
    empty(&mut packet, 3);
    let mut b = budget();
    slr1::verify(&cnf, &packet, RupOnly, &mut b).expect("pure RUP");
    let mut tight = CheckerBudget::new(CheckerLimits {
        max_allocated_bytes: b.allocated_bytes(),
        ..CheckerLimits::default()
    });
    assert_eq!(
        slr1::verify(&cnf, &packet, RupRat, &mut tight)
            .expect_err("RAT index costs memory")
            .kind,
        ErrorKind::BudgetExceeded
    );
}

#[test]
fn exact_ascending_active_rat_includes_duplicate_clauses_and_tautologies() {
    let cnf = CanonicalCnf {
        num_vars: 2,
        clauses: vec![
            vec![1],
            vec![-1],
            vec![-2, 1],
            vec![-2, 1],
            vec![-2, 2, 1],
            vec![-2, -2, 1],
        ],
    };
    let proof = |ids: &[u64]| {
        let mut bytes = header(
            &cnf,
            "3794261ace6940f16d045bc1493e43e75906bb3c826f5dff80e4d8cac30768af",
        );
        step(&mut bytes, 0, 3, &[], 0);
        step(&mut bytes, 2, 7, &[2], ids.len() as u64);
        for id in ids {
            bytes.extend(id.to_le_bytes());
            bytes.extend(1u64.to_le_bytes());
            bytes.extend(1u64.to_le_bytes());
        }
        empty(&mut bytes, 8);
        bytes
    };
    let mut tight = CheckerBudget::new(CheckerLimits {
        max_rat_occurrences: 3,
        ..CheckerLimits::default()
    });
    slr1::verify(&cnf, &proof(&[4, 5, 6]), RupRat, &mut tight)
        .expect("deleted ID pruned; repeated literal counted once");
    for ids in [&[4, 6][..], &[4, 5, 5], &[5, 4, 6], &[3, 4, 5, 6], &[4, 5]] {
        assert!(slr1::verify(&cnf, &proof(ids), RupRat, &mut budget()).is_err());
    }
}

#[test]
fn original_and_extension_bounds_are_separate_and_literals_are_signed_dimacs() {
    let (cnf, header) = simple();
    let proof = |lits: &[i32]| {
        let mut bytes = header.clone();
        step(&mut bytes, 1, 3, lits, 0);
        empty(&mut bytes, 4);
        bytes
    };
    let valid = proof(&[3, -3]);
    let mut tight = CheckerBudget::new(CheckerLimits {
        max_lrat_vars: 2,
        ..CheckerLimits::default()
    });
    assert_eq!(
        slr1::verify(&cnf, &valid, RupOnly, &mut tight)
            .expect_err("extension limit")
            .kind,
        ErrorKind::BudgetExceeded
    );
    assert_eq!(
        slr1::verify(&cnf, &valid, RupOnly, &mut budget())
            .expect("extension")
            .proof_max_var,
        3
    );
    for lit in [0, i32::MIN] {
        assert!(slr1::verify(&cnf, &proof(&[3, -3, lit]), RupOnly, &mut budget()).is_err());
    }
    let mut wrong = valid;
    wrong[36..40].copy_from_slice(&3u32.to_le_bytes());
    assert!(slr1::verify(&cnf, &wrong, RupOnly, &mut budget()).is_err());
}

#[test]
fn digest_truncation_hostile_counts_and_trailing_steps_fail_closed() {
    let (cnf, mut bytes) = simple();
    empty(&mut bytes, 3);
    for i in 0..bytes.len() {
        assert!(slr1::verify(&cnf, &bytes[..i], RupOnly, &mut budget()).is_err());
    }
    for index in [0, 4, 40, 49, 73] {
        let mut bad = bytes.clone();
        bad[index] ^= 1;
        assert!(slr1::verify(&cnf, &bad, RupOnly, &mut budget()).is_err());
    }
    for index in [49, 57, 65, 73] {
        let mut bad = bytes.clone();
        bad[index..index + 8].fill(255);
        assert!(slr1::verify(&cnf, &bad, RupOnly, &mut budget()).is_err());
    }
    let mut deleted = bytes[..48].to_vec();
    step(&mut deleted, 0, 1, &[], 0);
    empty(&mut deleted, 3);
    assert!(slr1::verify(&cnf, &deleted, RupRat, &mut budget()).is_err());
    step(&mut bytes, 0, 1, &[], 0);
    assert!(slr1::verify(&cnf, &bytes, RupOnly, &mut budget()).is_err());
}

#[test]
fn subproofs_cannot_reset_wire_steps_hints_or_clause_limits() {
    let (cnf, mut bytes) = simple();
    empty(&mut bytes, 3);
    for limits in [
        CheckerLimits {
            max_certificate_bytes: 2 * bytes.len() - 1,
            ..CheckerLimits::default()
        },
        CheckerLimits {
            max_lrat_steps: 1,
            ..CheckerLimits::default()
        },
        CheckerLimits {
            max_lrat_hints: 3,
            ..CheckerLimits::default()
        },
        CheckerLimits {
            max_cnf_clauses: 3,
            ..CheckerLimits::default()
        },
    ] {
        let mut b = CheckerBudget::new(limits);
        slr1::verify(&cnf, &bytes, RupOnly, &mut b).expect("first chunk");
        assert_eq!(b.certificate_bytes(), bytes.len());
        assert_eq!(
            slr1::verify(&cnf, &bytes, RupOnly, &mut b)
                .expect_err("aggregate limit")
                .kind,
            ErrorKind::BudgetExceeded
        );
    }
}
