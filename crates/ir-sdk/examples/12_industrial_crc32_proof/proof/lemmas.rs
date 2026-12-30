//! Open equations. The only premises supplied to the checker are already
//! checked instances; each statement itself has an empty precondition.
use super::{Result, algebra, projection::*};
use ir_sdk::verify::script::*;
use std::time::Instant;

// Hardware-independent reflected byte recurrence. A sign-extended low bit
// selects either zero or the whole feedback polynomial, without branching.
pub(super) fn byte(
    raw: &mut RawExprArena,
    a: ExprId,
    b: ExprId,
    poly: u32,
) -> Result<ExprId, Error> {
    let input = raw.apply(RawOp::Zext(24), &[b])?;
    let mut x = raw.apply(RawOp::BvXor, &[a, input])?;
    let one = raw.bv(BvVal::from_u64(1, 32));
    let poly = raw.bv(BvVal::from_u64(u64::from(poly), 32));
    for _ in 0..8 {
        let bit = extract(raw, x, 0, 1)?;
        let mask = raw.apply(RawOp::Sext(31), &[bit])?;
        let feedback = raw.apply(RawOp::BvAnd, &[mask, poly])?;
        let shifted = raw.apply(RawOp::LShr, &[x, one])?;
        x = raw.apply(RawOp::BvXor, &[shifted, feedback])?;
    }
    Ok(x)
}

// The CRC32B lift uses a one-bit Select after each logical shift. The
// machine proofs check the original instructions, including the memory read
// and the zeroing EAX write, not just this pure data-path equation.
fn hardware(raw: &mut RawExprArena, a: ExprId, b: ExprId) -> Result<ExprId, Error> {
    let input = raw.apply(RawOp::Zext(24), &[b])?;
    let mut x = raw.apply(RawOp::BvXor, &[a, input])?;
    let one = raw.bv(BvVal::from_u64(1, 32));
    let set = raw.bv(BvVal::from_bool(true));
    let poly = raw.bv(BvVal::from_u64(0x82f6_3b78, 32));
    for _ in 0..8 {
        let bit = extract(raw, x, 0, 1)?;
        let odd = raw.apply(RawOp::Eq, &[bit, set])?;
        let shifted = raw.apply(RawOp::LShr, &[x, one])?;
        let feedback = raw.apply(RawOp::BvXor, &[shifted, poly])?;
        x = raw.apply(RawOp::Ite, &[odd, feedback, shifted])?;
    }
    Ok(x)
}

fn statement(
    raw: &RawExprArena,
    vars: &[DeclId],
    lhs: ExprId,
    rhs: ExprId,
) -> Result<LemmaStatement, Error> {
    let parameters = vars
        .iter()
        .map(|&declaration| {
            Ok(TypedParameter {
                declaration,
                sort: raw.sort(declaration.expr())?,
            })
        })
        .collect::<Result<_, Error>>()?;
    Ok(LemmaStatement {
        parameters,
        premises: Box::default(),
        lhs,
        rhs,
    })
}

pub(super) fn apply(
    s: &mut Solver,
    raw: &mut RawExprArena,
    lemma: &CheckedTermLemma,
    args: &[ExprId],
) -> Result<LemmaApplication> {
    let parameters = &lemma.statement().parameters;
    assert_eq!(parameters.len(), args.len());
    let pairs: Vec<_> = parameters
        .iter()
        .zip(args)
        .map(|(p, &x)| (p.declaration, x))
        .collect();
    Ok(s.instantiate_lemma(raw, lemma, &pairs, &[], Direction::Forward)?)
}

struct Equations<'a> {
    checker: &'a super::Standalone,
    s: &'a mut Solver,
    budget: &'a mut AttemptBudget,
    count: usize,
}

impl Equations<'_> {
    fn prove(
        &mut self,
        raw: &RawExprArena,
        name: &str,
        vars: &[DeclId],
        sides: (ExprId, ExprId),
        deps: &[LemmaApplication],
    ) -> Result<CheckedTermLemma> {
        let goal = statement(raw, vars, sides.0, sides.1)?;
        let before = self.s.stats();
        let start = Instant::now();
        let result = self.s.prove_lemma_with_budget(raw, goal, deps, self.budget);
        let delta = self.s.stats().delta_since(&before);
        let lemma = result.map_err(|e| format!("{name}: {e}; {}", super::work(&delta)))?;
        println!(
            "  {name}: {} instances, {} terms, packed work={}, gates={}, CDCL ticks={}, {:.2?}",
            deps.len(),
            delta.terms,
            delta.gf2_packed_work,
            delta.fresh_gates,
            delta.cdcl_ticks,
            start.elapsed()
        );
        assert_eq!(delta.fresh_gates, 0, "{name}");
        assert_eq!(delta.cdcl_ticks, 0, "{name}");
        let clock = Instant::now();
        let packet = super::symbolic::equation(
            raw,
            sides.0,
            sides.1,
            super::symbolic::LratProfile::RupOnly,
            None,
        )?;
        let elapsed = clock.elapsed();
        let clock = Instant::now();
        self.checker.mathematical(&packet)?;
        println!(
            "  {name} v3r3: {} bytes, export={elapsed:?}, standalone={:?}",
            packet.certificate.len(),
            clock.elapsed()
        );
        self.count += 1;
        Ok(lemma)
    }
}

// The nine independent statements feed two transport corollaries. Only the
// equations needed by the program are instantiated at machine sites.
pub(super) struct Lemmas {
    pub initial: CheckedTermLemma,
    pub bulk: CheckedTermLemma,
    pub collapse: CheckedTermLemma,
    pub hardware: CheckedTermLemma,
    pub count: usize,
}

pub(super) fn prove(
    s: &mut Solver,
    raw: &mut RawExprArena,
    reference: &StreamSpec,
    m: &AffineMap,
    budget: &mut AttemptBudget,
    checker: &super::Standalone,
) -> Result<Lemmas> {
    let start = Instant::now();
    let maps = algebra::Maps::new(m)?;
    println!(
        "  exact columns: T^64, H64, MF=T^64 M, MG=H64, MJ=T^64 in {:.2?}",
        start.elapsed()
    );
    let mut eq = Equations {
        checker,
        s,
        budget,
        count: 0,
    };
    let (a, b, step) = reference.step();
    let data = raw.apply(RawOp::Zext(24), &[b.expr()])?;
    let seeded = raw.apply(RawOp::BvXor, &[a.expr(), data])?;
    let transfer = algebra::transition(1)?.apply_raw(raw, seeded)?;
    let single = eq.prove(raw, "ByteTransfer", &[a, b], (step, transfer), &[])?;
    let lifted = hardware(raw, a.expr(), b.expr())?;
    let hardware = eq.prove(raw, "HardwareByte", &[a, b], (lifted, step), &[])?;

    let block = raw.declare("B", RawSort::bv(512)?);
    let mut steps = Vec::with_capacity(64);
    let mut acc = a.expr();
    for i in 0..64 {
        let octet = extract(raw, block.expr(), i * 8, 8)?;
        let instance = apply(eq.s, raw, &single, &[acc, octet])?;
        acc = instance.conclusion().0;
        steps.push(instance);
    }
    let t64 = maps.t64.apply_raw(raw, a.expr())?;
    let h = maps.h.apply_raw(raw, block.expr())?;
    let advanced = raw.apply(RawOp::BvXor, &[t64, h])?;
    let transfer = eq.prove(raw, "BlockTransfer64", &[a, block], (acc, advanced), &steps)?;

    let x = raw.declare("lane", RawSort::bv(128)?);
    let product = lane(raw, x.expr())?;
    let linear = maps.lane.apply_raw(raw, x.expr())?;
    let lane = eq.prove(raw, "LaneFold", &[x], (product, linear), &[])?;
    let z = raw.declare("z", RawSort::bv(512)?);
    let mut lanes = unpack(raw, z.expr())?;
    let data = unpack(raw, block.expr())?;
    let mut folds = Vec::with_capacity(4);
    for (slot, word) in lanes.iter_mut().zip(data) {
        let instance = apply(eq.s, raw, &lane, &[*slot])?;
        *slot = raw.apply(RawOp::BvXor, &[instance.conclusion().0, word])?;
        folds.push(instance);
    }
    let packed = concat(raw, &lanes)?;
    let fz = maps.f.apply_raw(raw, z.expr())?;
    let gb = concat(raw, &data)?;
    let next = raw.apply(RawOp::BvXor, &[fz, gb])?;
    let pack_fold = eq.prove(raw, "PackFold", &[z, block], (packed, next), &folds)?;

    let mz = project(raw, m, z.expr())?;
    let mf = project(raw, m, fz)?;
    let tm = maps.t64.apply_raw(raw, mz)?;
    let fold = eq.prove(raw, "ProjectionFold", &[z], (mf, tm), &[])?;
    let mg = project(raw, m, gb)?;
    let input = eq.prove(raw, "ProjectionInput", &[block], (mg, h), &[])?;
    let ja = raw.apply(RawOp::Zext(480), &[a.expr()])?;
    let mj = project(raw, m, ja)?;
    let init = eq.prove(raw, "ProjectionInit", &[a], (mj, t64), &[])?;
    let compact = barrett(raw, z.expr())?;
    let collapse = eq.prove(raw, "Collapse", &[z], (compact, mz), &[])?;

    // Keep the machine's four-word representation all the way to the
    // equality. In particular J injects into lane zero, not all four lanes.
    let mut first = data;
    let seed = raw.apply(RawOp::Zext(96), &[a.expr()])?;
    first[0] = raw.apply(RawOp::BvXor, &[first[0], seed])?;
    let first = concat(raw, &first)?;
    let m_first = project(raw, m, first)?;
    let input = apply(eq.s, raw, &input, &[block.expr()])?;
    let init = apply(eq.s, raw, &init, &[a.expr()])?;
    let start = apply(eq.s, raw, &transfer, &[a.expr(), block.expr()])?;
    let initial = eq.prove(
        raw,
        "InitialTransport",
        &[a, block],
        (acc, m_first),
        &[start, init, input.clone()],
    )?;
    let m_next = project(raw, m, packed)?;
    let advance = apply(eq.s, raw, &transfer, &[mz, block.expr()])?;
    let pack = apply(eq.s, raw, &pack_fold, &[z.expr(), block.expr()])?;
    let fold = apply(eq.s, raw, &fold, &[z.expr()])?;
    let bulk = eq.prove(
        raw,
        "BulkTransport",
        &[z, block],
        (advance.conclusion().0, m_next),
        &[advance, pack, fold, input],
    )?;
    Ok(Lemmas {
        initial,
        bulk,
        collapse,
        hardware,
        count: eq.count,
    })
}

pub(super) fn reject_polynomial() -> Result<()> {
    let mut raw = RawExprArena::new();
    let a = raw.declare("a", RawSort::bv(32)?);
    let b = raw.declare("b", RawSort::bv(8)?);
    let ieee = byte(&mut raw, a.expr(), b.expr(), 0xedb8_8320)?;
    let crc32b = hardware(&mut raw, a.expr(), b.expr())?;
    let goal = statement(&raw, &[a, b], ieee, crc32b)?;
    match super::scripts::solver().prove_lemma(&raw, goal, &[]) {
        Err(CheckError::Kernel(Error::Refuted { .. })) => {
            println!("WRONG_POLYNOMIAL: rejected (HardwareByte, IEEE instead of Castagnoli)");
            Ok(())
        }
        Err(e) => Err(e.into()),
        Ok(_) => Err("wrong CRC polynomial admitted".into()),
    }
}
