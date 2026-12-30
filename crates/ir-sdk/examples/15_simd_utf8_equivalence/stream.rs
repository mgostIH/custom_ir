//! One recurrence cut per original ELF, not a length bound. The only
//! operations advancing the two stream ghosts are kernel-owned Consume.
use crate::{
    Result,
    discovery::Support,
    image::{Image, SCALAR, VECTOR},
    lemmas::{self, Lemmas},
    monitor::*,
};
use RawOp::*;
use ir_sdk::verify::script::*;
use std::time::Instant;

// Limits on a segment proof, not iterations or admissible input lengths.
const EDGES: usize = 2048;
pub fn solver() -> Solver {
    let mut s = Solver::new();
    s.set_tick_limit(Some(8_000_000_000));
    s
}

fn bind(r: &mut Raw, slots: &mut MachineBindings, reg: X86Reg, width: u16) -> Result<E, Error> {
    let d = r.declare(format!("local {reg:?}"), RawSort::bv(width)?);
    slots.insert(MachineSlot::Register(reg.id()), d);
    Ok(d.expr())
}

fn scalar_state(r: &mut Raw, slots: &mut MachineBindings) -> R {
    let mut low = |reg| {
        let v = bind(r, slots, reg, 64)?;
        extract(r, v, 0, 8)
    };
    let need = low(X86Reg::RDX)?;
    let lo = low(X86Reg::RCX)?;
    let hi = low(X86Reg::R8)?;
    let bad = low(X86Reg::R9)?;
    let rejected = nonzero(r, bad, 8)?;
    let mut state = flag(r, rejected, 128)?;
    for (v, value, bits) in [
        (need, 1, 1),
        (need, 2, 3),
        (need, 3, 7),
        (lo, 0xa0, 8),
        (hi, 0x9f, 16),
        (lo, 0x90, 32),
        (hi, 0x8f, 64),
    ] {
        let equal = eq(r, v, value)?;
        let field = flag(r, equal, bits)?;
        state = r.apply(BvOr, &[state, field])?;
    }
    Ok(state)
}

fn scalar_bounds(s: &mut Terms, cut: &mut Point<'_>) -> Result<()> {
    let need = cut.state().reg(X86Reg::RDX.id())?;
    let lo = cut.state().reg(X86Reg::RCX.id())?;
    let hi = cut.state().reg(X86Reg::R8.id())?;
    let bad = cut.state().reg(X86Reg::R9.id())?;
    let three = s.bv_u64(3, 64);
    let one = s.bv_u64(1, 64);
    let mut valid = s.ff();
    for (l, h) in [(128, 191), (160, 191), (144, 191), (128, 159), (128, 143)] {
        let low = s.bv_u64(l, 64);
        let high = s.bv_u64(h, 64);
        let a = s.eq(lo, low);
        let b = s.eq(hi, high);
        let pair = s.and2(a, b);
        valid = s.or2(valid, pair);
    }
    cut.assert("bounded continuation count", s.bvule(need, three))?
        .assert("scalar range encoding", valid)?
        .assert("sticky Boolean", s.bvule(bad, one))?;
    Ok(())
}

fn install(
    s: &mut Solver,
    r: &mut Raw,
    plan: &mut ProofPlan<'_>,
    block: BlockId,
    lemma: &CheckedTermLemma,
    args: &[E],
    slots: &MachineBindings,
) -> Result<()> {
    let app = lemmas::apply(s, r, lemma, args)?;
    let used = plan.use_lemma(s, r, block, "UTF-8 transport", &app, slots)?;
    assert_eq!(used.lemma(), lemma.id());
    assert_eq!(used.site().0, block);
    Ok(())
}

fn vector_lemmas(
    s: &mut Solver,
    r: &mut Raw,
    plan: &mut ProofPlan<'_>,
    image: &Image,
    body: &Body,
    lemmas: &Lemmas,
) -> Result<()> {
    let mut slots = MachineBindings::new();
    let prev = bind(r, &mut slots, X86Reg::XMM0, 128)?;
    let bad = bind(r, &mut slots, X86Reg::XMM1, 128)?;
    let x = bind(r, &mut slots, X86Reg::XMM2, 128)?;
    let errors = image.block(body, "vector_errors")?;
    install(s, r, plan, errors, &lemmas.bulk, &[prev, bad, x], &slots)?;
    let sticky = nonzero(r, bad, 128)?;
    let first = lane(r, x, 0)?;
    install(
        s,
        r,
        plan,
        errors,
        &lemmas.one,
        &[prev, sticky, first],
        &slots,
    )?;
    let ascii = bind(r, &mut slots, X86Reg::XMM3, 128)?;
    install(
        s,
        r,
        plan,
        image.block(body, "ascii_mask")?,
        &lemmas.signs,
        &[ascii],
        &slots,
    )?;
    install(
        s,
        r,
        plan,
        image.block(body, "vector_finish")?,
        &lemmas.nonzero,
        &[bad],
        &slots,
    )
}

pub fn refine(
    s: &mut Solver,
    r: &mut Raw,
    spec: &StrictUtf8Spec,
    image: &Image,
    body: &Body,
    vector: Option<(&Lemmas, &Support)>,
) -> Result<CheckedRefinement> {
    let start = Instant::now();
    let stats = s.stats();
    let mut plan = ProofPlan::new(s, body)?;
    let base = plan.entry().reg(X86Reg::RDI.id())?;
    let length = plan.entry().reg(X86Reg::RSI.id())?;
    let sp = plan.entry().reg(X86Reg::RSP.id())?;
    let input = plan.slice(s, base, length)?;
    plan.reads(input).sysv_layout(s, 0, &[])?;
    let mut monitor = spec.monitor();
    let input = monitor.reference.input();
    let (name, head, actions): (_, _, &[(&str, u64)]) = if vector.is_some() {
        (
            VECTOR,
            "vector_cut",
            &[("vector_block", 16), ("vector_byte", 1)],
        )
    } else {
        (SCALAR, "scalar_cut", &[("scalar_byte", 1)])
    };
    let block = image.block(body, head)?;
    let mut slots = MachineBindings::new();
    let ptr = bind(r, &mut slots, X86Reg::RDI, 64)?;
    let remaining = bind(r, &mut slots, X86Reg::RSI, 64)?;
    let cursor = r.apply(Sub, &[input.length, remaining])?;
    let mut cut = plan.cut(s, block)?;
    let n = cut.state().reg(X86Reg::RSI.id())?;
    let p = cut.state().reg(X86Reg::RDI.id())?;
    let current_sp = cut.state().reg(X86Reg::RSP.id())?;
    let used = s.bvsub(length, n);
    let expected = s.bvadd(base, used);
    cut.assert("SP", s.eq(current_sp, sp))?
        .assert("remaining", s.bvule(n, length))?
        .assert("cursor", s.eq(p, expected))?
        .decreases([Unsigned::word(s, n)?]);
    let state = if let Some((_, support)) = vector {
        let prev = bind(r, &mut slots, X86Reg::XMM0, 128)?;
        let bad = bind(r, &mut slots, X86Reg::XMM1, 128)?;
        let sticky = nonzero(r, bad, 128)?;
        let m = project(r, prev, sticky)?;
        // Put ICE's proposed class union on the actual induction cut. The
        // independently checked suffix equivalence is universal in both XMMs.
        let lowered = r.lower(s, &[m])?;
        let prev_pair = (lowered.term(s, prev)?, cut.state().reg(X86Reg::XMM0.id())?);
        let bad_pair = (lowered.term(s, bad)?, cut.state().reg(X86Reg::XMM1.id())?);
        let term = lowered.term(s, m)?;
        let live = s.substitute_pairs(&[term], &[prev_pair, bad_pair])[0];
        let classes = support.predicates(s, live);
        cut.assert("ICE residual coverage", s.or(&classes))?;
        m
    } else {
        scalar_bounds(s, &mut cut)?;
        scalar_state(r, &mut slots)?
    };
    let point = StreamPoint {
        block,
        bindings: slots,
        cursor,
        state,
        consume: None,
    };
    for &(label, count) in actions {
        let consume = Consume::new(reads(r, input.snapshot, ptr, count)?)?;
        monitor.points.push(StreamPoint {
            block: image.block(body, label)?,
            consume: Some(consume),
            ..point.clone()
        });
    }
    monitor.points.push(point);
    if let Some((lemmas, _)) = vector {
        vector_lemmas(s, r, &mut plan, image, body, lemmas)?;
    }
    let mut budget = AttemptBudget::new(Work::UNLIMITED, u64::MAX);
    let proof = plan.check_refinement_with_budget(s, r, monitor, EDGES, &mut budget)?;
    proof
        .summary()
        .require(TerminationStatus::Total, Scope::Conditional)?;
    let counts: Vec<_> = proof
        .consumes()
        .map(|p| p.action().amount().get())
        .collect();
    let delta = s.stats().delta_since(&stats);
    println!(
        "{name} <= StrictUtf8Spec: Total, {} obligations, Consume{counts:?}, gates={}, CDCL ticks={}, {:?}",
        proof.summary().proof().obligations().len(),
        delta.fresh_gates,
        delta.cdcl_ticks,
        start.elapsed()
    );
    Ok(proof)
}

pub fn request(spec: &StrictUtf8Spec, scalar: &Body, vector: &Body) -> EquivalenceProblem {
    EquivalenceProblem {
        left: scalar.subject_key(),
        right: vector.subject_key(),
        reference: spec.reference.clone(),
        domain: spec.domain.clone(),
        observation: spec.observation,
        assumptions: [
            "ordinary flat data RAM (unaliased canonical addresses; no bus mirror folding)"
                .to_string(),
            "fixed decoded instruction fetch".to_string(),
        ]
        .into(),
        callees: Default::default(),
        termination: TerminationRequirement::Total,
    }
}
