#![forbid(unsafe_code)]

use ir_sat::proof::{
    AttemptBudget, BvVal, CheckedSubstitution, Direction, Error, LemmaStatement, RawExprArena,
    RawOp, Solver, Work,
    vector::{CheckedVectorLemmaLibrary, VectorEquation::*},
};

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
