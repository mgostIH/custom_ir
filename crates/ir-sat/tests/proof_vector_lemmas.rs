#![forbid(unsafe_code)]

use ir_sat::proof::{
    AttemptBudget, BvVal, CheckedSubstitution, Direction, Error, Exhaustion, LemmaStatement, Peaks,
    RawExprArena, RawOp, Solver, Work,
    vector::{CheckedVectorLemmaLibrary, VectorEquation::*},
};

#[test]
fn raw_construction_rejects_spent_or_cancelled_attempts_first() {
    let cancelled = AttemptBudget::new(Work::UNLIMITED, u64::MAX);
    cancelled
        .cancellation()
        .store(true, std::sync::atomic::Ordering::Relaxed);
    for (mut budget, reason) in [
        (cancelled, Exhaustion::Cancelled),
        (
            AttemptBudget::new(Work::UNLIMITED, 0),
            Exhaustion::BudgetExceeded("score"),
        ),
        (
            AttemptBudget::new(
                Work {
                    expression_nodes: 0,
                    ..Work::UNLIMITED
                },
                u64::MAX,
            ),
            Exhaustion::BudgetExceeded("expression_nodes"),
        ),
        (
            AttemptBudget::new(Work::UNLIMITED, u64::MAX).with_peaks(Peaks {
                live_nodes: u64::MAX,
                retained_bytes: 0,
            }),
            Exhaustion::BudgetExceeded("retained_bytes"),
        ),
    ] {
        let mut raw = RawExprArena::new();
        let mut solver = Solver::new();
        let before = solver.len();
        let mut library = CheckedVectorLemmaLibrary::new(&mut raw, &mut solver, &mut budget);
        // The invalid equation would report InvalidTerm after declaring
        // xmm0 if statement construction ran before the budget check.
        for equation in [History { distance: 4 }, NonzeroMask] {
            assert_eq!(
                library.prove(equation).expect_err("spent attempt"),
                Error::Resource(reason)
            );
        }
        assert!(library.into_lemmas().is_empty());
        assert_eq!(budget.spent(), Work::default());
        assert_eq!(solver.len(), before);
    }
}

#[test]
fn failed_proofs_keep_raw_construction_charges() -> Result<(), Error> {
    let equation = History { distance: 2 };
    let mut reference = RawExprArena::new();
    let statement = equation.statement(&mut reference)?;
    let raw_nodes = reference
        .topological(&[statement.lhs, statement.rhs])?
        .len() as u64;

    // Stop immediately after the declarations, then after a complete raw
    // statement but before its SMT lowering. Neither attempt proves a lemma.
    for cap in [statement.parameters.len() as u64, raw_nodes] {
        let mut raw = RawExprArena::new();
        let mut solver = Solver::new();
        let mut budget = AttemptBudget::new(
            Work {
                expression_nodes: cap,
                ..Work::UNLIMITED
            },
            u64::MAX,
        );
        let mut library = CheckedVectorLemmaLibrary::new(&mut raw, &mut solver, &mut budget);
        for _ in 0..2 {
            assert_eq!(
                library.prove(equation).expect_err("no room for lowering"),
                Error::Resource(Exhaustion::BudgetExceeded("expression_nodes"))
            );
        }
        assert!(library.into_lemmas().is_empty());
        assert_eq!(budget.spent().expression_nodes, cap);
    }
    Ok(())
}

fn reject(raw: &RawExprArena, statement: LemmaStatement) {
    assert!(matches!(
        statement.prove(raw, &mut Solver::new(), &[]),
        Err(Error::Refuted { .. })
    ));
}

#[test]
fn shuffle_has_four_control_bits_and_a_zeroing_bit() -> Result<(), Error> {
    let mut raw = RawExprArena::new();
    let mut solver = Solver::new();
    let mut budget = AttemptBudget::new(Work::UNLIMITED, 1_000_000);
    let mut library = CheckedVectorLemmaLibrary::new(&mut raw, &mut solver, &mut budget);
    let table = std::array::from_fn(|i| (i * 13 + 1) as u8);
    let lookup = Pshufb { table, lane: 15 };
    library.prove(lookup)?;
    for (lane, table) in [
        (0, [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 12]),
        (1, [5, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0]),
        (2, [0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 10, 0, 0, 0, 0]),
    ] {
        library.prove(Pshufb { table, lane })?;
    }
    let lemmas = library.into_lemmas();
    let lemma = &lemmas[&lookup];
    let control = lemma.statement().parameters[0].declaration;
    for (selector, expected) in [(0x7d, table[13]), (0x80, 0), (0xff, 0)] {
        let values = raw.bv(BvVal::from_le_bytes(&[selector; 16], 128));
        let result = raw.bv(BvVal::from_u64(expected.into(), 8));
        let use_site = lemma.use_lemma(
            &mut raw,
            &mut solver,
            &[(control, values)],
            &[],
            Direction::Forward,
        )?;
        LemmaStatement {
            parameters: Box::default(),
            premises: Box::default(),
            lhs: use_site.conclusion().0,
            rhs: result,
        }
        .prove(&raw, &mut solver, &[use_site])?;
    }
    let mut no_clear = lemma.statement().clone();
    no_clear.rhs = raw.node(no_clear.rhs)?.args()[2];
    reject(&raw, no_clear);
    assert!(matches!(
        Pshufb { table, lane: 16 }.statement(&mut raw),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn word_shift_must_discard_the_neighbor_nibble() -> Result<(), Error> {
    let mut raw = RawExprArena::new();
    let mut claim = HighNibbles.statement(&mut raw)?;
    claim.clone().prove(&raw, &mut Solver::new(), &[])?;
    let shift = raw.node(claim.lhs)?.args()[0];
    claim.lhs = shift;
    reject(&raw, claim.clone());
    let mut mask = [0x0f; 16];
    mask[14] = 0xff;
    let mask = raw.bv(BvVal::from_le_bytes(&mask, 128));
    claim.lhs = raw.apply(RawOp::BvAnd, &[shift, mask])?;
    reject(&raw, claim);
    Ok(())
}

#[test]
fn constant_alignment_and_cross_block_history() -> Result<(), Error> {
    let mut raw = RawExprArena::new();
    let mut solver = Solver::new();
    let mut budget = AttemptBudget::new(Work::UNLIMITED, 1_000_000);
    let mut library = CheckedVectorLemmaLibrary::new(&mut raw, &mut solver, &mut budget);
    for bytes in [0, 1, 13, 14, 15, 16, 17, 31, 32, 255] {
        library.prove(Palignr { bytes })?;
    }
    for distance in 1..=3 {
        library.prove(History { distance })?;
    }
    let lemmas = library.into_lemmas();
    let mut off_by_one = lemmas[&Palignr { bytes: 15 }].statement().clone();
    let wrong = lemmas[&Palignr { bytes: 14 }].statement();
    let pairs = wrong
        .parameters
        .iter()
        .zip(&off_by_one.parameters)
        .map(|(old, new)| (old.declaration, new.declaration.expr()))
        .collect::<Vec<_>>();
    off_by_one.rhs = CheckedSubstitution::new(&raw, &pairs)?.apply(&mut raw, &[wrong.rhs])?[0];
    reject(&raw, off_by_one);
    assert!(matches!(
        History { distance: 4 }.statement(&mut raw),
        Err(Error::InvalidTerm)
    ));
    Ok(())
}

#[test]
fn saturating_thresholds_are_unsigned() -> Result<(), Error> {
    let mut raw = RawExprArena::new();
    let mut solver = Solver::new();
    let mut budget = AttemptBudget::new(Work::UNLIMITED, 10_000_000);
    let mut library = CheckedVectorLemmaLibrary::new(&mut raw, &mut solver, &mut budget);
    library.prove(Psubusb)?;
    for threshold in [0, 0x7f, 0x80, 0xc1, 0xdf, 0xef, 0xf4, 0xff] {
        library.prove(Above { threshold })?;
    }
    let lemmas = library.into_lemmas();
    let mut wrong = lemmas[&Above { threshold: 0xc1 }].statement().clone();
    let x = wrong.parameters[0].declaration.expr();
    let lo = raw.apply(RawOp::Extract { hi: 7, lo: 0 }, &[x])?;
    let threshold = raw.bv(BvVal::from_u64(0xc1, 8));
    let signed = raw.apply(RawOp::Slt, &[threshold, lo])?;
    let ones = raw.bv(BvVal::from_u64(255, 8));
    let zero = raw.bv(BvVal::zero(8));
    wrong.rhs = raw.apply(RawOp::Ite, &[signed, ones, zero])?;
    wrong.lhs = raw.apply(RawOp::Extract { hi: 7, lo: 0 }, &[wrong.lhs])?;
    reject(&raw, wrong);
    Ok(())
}

#[test]
fn raw_sign_bits_miss_low_bit_errors() -> Result<(), Error> {
    let mut raw = RawExprArena::new();
    let mut solver = Solver::new();
    let raw_signs = Pmovmskb
        .statement(&mut raw)?
        .prove(&raw, &mut solver, &[])?;
    let mut converted = NonzeroMask.statement(&mut raw)?;
    converted.clone().prove(&raw, &mut solver, &[])?;
    // Remove PCMPEQB plus inversion, retaining the very same error vector.
    let x = converted.parameters[0].declaration.expr();
    let pairs = [(raw_signs.statement().parameters[0].declaration, x)];
    converted.lhs = raw_signs
        .use_lemma(&mut raw, &mut solver, &pairs, &[], Direction::Forward)?
        .conclusion()
        .0;
    reject(&raw, converted);
    Ok(())
}

#[test]
fn vector_library_enforces_combined_retained_bytes_across_cached_lemmas() -> Result<(), Error> {
    let mut raw1 = RawExprArena::new();
    let mut solver1 = Solver::new();
    let mut unlimited = AttemptBudget::new(Work::UNLIMITED, u64::MAX);
    let mut measure = CheckedVectorLemmaLibrary::new(&mut raw1, &mut solver1, &mut unlimited);
    measure.prove(History { distance: 1 })?;
    let one = measure.retained_bytes();
    assert!(one > 0);
    measure.prove(History { distance: 2 })?;
    let two = measure.retained_bytes();
    assert!(two > one);

    // Budget fits one cached lemma, but must reject the second live entry.
    let mut raw2 = RawExprArena::new();
    let mut solver2 = Solver::new();
    let mut tight = AttemptBudget::new(Work::UNLIMITED, u64::MAX).with_peaks(Peaks {
        live_nodes: u64::MAX,
        retained_bytes: one,
    });
    let mut lib = CheckedVectorLemmaLibrary::new(&mut raw2, &mut solver2, &mut tight);
    lib.prove(History { distance: 1 })?;
    // Re-reading the cached entry stays within the limit.
    lib.prove(History { distance: 1 })?;
    assert_eq!(
        lib.prove(History { distance: 2 }).expect_err("combined footprint exceeds cap"),
        Error::Resource(Exhaustion::BudgetExceeded("retained_bytes"))
    );
    Ok(())
}
