//! Premise-free equations instantiated on live XMM operands. The kernel
//! still executes the original instructions; a changed shuffle or MOVD does
//! not silently inherit the pure data-path proof.
use crate::{Result, monitor::*};
use RawOp::*;
use ir_sat::proof::vector::VectorEquation::{self, *};
use ir_sdk::verify::script::*;
use std::collections::BTreeMap;

const H: [u8; 16] = [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 12];
const L: [u8; 16] = [5, 0, 0, 0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0];
const K: [u8; 16] = [0, 0, 0, 0, 0, 0, 0, 0, 5, 9, 10, 10, 0, 0, 0, 0];

type Library = BTreeMap<VectorEquation, CheckedTermLemma>;

pub fn apply(
    s: &mut Solver,
    r: &mut Raw,
    lemma: &CheckedTermLemma,
    args: &[E],
) -> Result<LemmaApplication> {
    let parameters = &lemma.statement().parameters;
    assert_eq!(parameters.len(), args.len());
    let pairs: Vec<_> = parameters
        .iter()
        .zip(args)
        .map(|(p, &x)| (p.declaration, x))
        .collect();
    Ok(s.instantiate_lemma(r, lemma, &pairs, &[], Direction::Forward)?)
}

struct Instances<'a> {
    s: &'a mut Solver,
    r: &'a mut Raw,
    lib: &'a Library,
    deps: Vec<LemmaApplication>,
}
impl Instances<'_> {
    fn lhs(&mut self, lemma: &CheckedTermLemma, args: &[E]) -> Result<E> {
        let app = apply(self.s, self.r, lemma, args)?;
        let left = app.conclusion().0;
        self.deps.push(app);
        Ok(left)
    }
    fn xmm(&mut self, op: VectorEquation, args: &[E]) -> Result<E> {
        self.lhs(&self.lib[&op], args)
    }
    fn lead(&mut self, x: E, threshold: u8) -> Result<E> {
        let above = self.xmm(Above { threshold }, &[x])?;
        let too_high = self.xmm(Above { threshold: 0xf4 }, &[x])?;
        let legal = self.r.apply(BvNot, &[too_high])?;
        let mask = self.r.apply(BvAnd, &[above, legal])?;
        Ok(lane(self.r, mask, 0)?)
    }
    fn prove(self, vars: &[DeclId], lhs: E, rhs: E) -> Result<CheckedTermLemma> {
        Ok(self
            .s
            .prove_lemma(self.r, lemma(self.r, vars, lhs, rhs)?, &self.deps)?)
    }
}

// A single arbitrary lane has exactly four byte inputs after alignment. Use
// lane 0 of the library, then instantiate this open equation at all 16 lanes.
fn lane_agreement(mut i: Instances<'_>) -> Result<CheckedTermLemma> {
    let sort = RawSort::bv(8)?;
    let vars = ["a", "b", "c", "x"].map(|n| i.r.declare(n, sort));
    let [a, b, c, x] = vars.map(DeclId::expr);
    let extended = |r: &mut Raw, v| r.apply(Zext(120), &[v]);
    let av = extended(i.r, a)?;
    let bv = extended(i.r, b)?;
    let cv = extended(i.r, c)?;
    let xv = extended(i.r, x)?;
    let a_need = i.lead(av, 0xc1)?;
    let b_need = i.lead(bv, 0xdf)?;
    let c_need = i.lead(cv, 0xef)?;
    let need = fold(i.r, BvOr, &[a_need, b_need, c_need])?;
    let c0 = byte(i.r, 0xc0);
    let cont = i.r.apply(Slt, &[x, c0])?;
    let cont = flag(i.r, cont, 0xff)?;
    let wrong = i.r.apply(BvXor, &[need, cont])?;
    let f4 = i.r.bv(BvVal::from_le_bytes(&[0xf4; 16], 128));
    let diff = i.xmm(Psubusb, &[xv, f4])?;
    let illegal_high = lane(i.r, diff, 0)?;
    let fe = byte(i.r, 0xfe);
    let lead = i.r.apply(BvAnd, &[x, fe])?;
    let illegal_low = i.r.apply(Eq, &[lead, c0])?;
    let illegal_low = flag(i.r, illegal_low, 0xff)?;
    let ahi = i.xmm(HighNibbles, &[av])?;
    let xhi = i.xmm(HighNibbles, &[xv])?;
    let mask = i.r.bv(BvVal::from_le_bytes(&[15; 16], 128));
    let alo = i.r.apply(BvAnd, &[av, mask])?;
    let h = i.xmm(Pshufb { table: H, lane: 0 }, &[ahi])?;
    let l = i.xmm(Pshufb { table: L, lane: 0 }, &[alo])?;
    let k = i.xmm(Pshufb { table: K, lane: 0 }, &[xhi])?;
    let pair = fold(i.r, BvAnd, &[h, l, k])?;
    let errors = fold(i.r, BvOr, &[wrong, illegal_high, illegal_low, pair])?;
    let actual = nonzero(i.r, errors, 8)?;
    let prior = history(i.r, a, b, c)?;
    let expected = local_error(i.r, prior, x)?;
    i.prove(&vars, actual, expected)
}

fn shift(r: &mut Raw, prev: E, x: E) -> R {
    let tail = extract(r, prev, 8, 120)?;
    r.apply(Concat, &[x, tail])
}

// The projection commutes with the logical one-byte shift for *arbitrary*
// history and error status, not just for a few sampled DFA access words.
fn transport_byte(mut i: Instances<'_>, lane_proof: &CheckedTermLemma) -> Result<CheckedTermLemma> {
    let prev = i.r.declare("history", RawSort::bv(128)?);
    let bad = i.r.declare("rejected", RawSort::Bool);
    let octet = i.r.declare("input", RawSort::bv(8)?);
    let (p, b, x) = (prev.expr(), bad.expr(), octet.expr());
    let a = lane(i.r, p, 15)?;
    let second = lane(i.r, p, 14)?;
    let third = lane(i.r, p, 13)?;
    let error = i.lhs(lane_proof, &[a, second, third, x])?;
    let sticky = i.r.apply(Or, &[b, error])?;
    let after = shift(i.r, p, x)?;
    let old = project(i.r, p, b)?;
    let advanced = step(i.r, old, x)?;
    let observed = project(i.r, after, sticky)?;
    i.prove(&[prev, bad, octet], advanced, observed)
}

fn transport_block(
    mut i: Instances<'_>,
    lane_proof: &CheckedTermLemma,
    one: &CheckedTermLemma,
) -> Result<CheckedTermLemma> {
    let sort = RawSort::bv(128)?;
    let vars = ["prev", "bad", "block"].map(|name| i.r.declare(name, sort));
    let [prev, bad, block] = vars.map(DeclId::expr);
    let mut aligned = [prev; 3];
    for (distance, slot) in (1..=3).zip(&mut aligned) {
        let args = [block, prev];
        *slot = i.xmm(
            Palignr {
                bytes: 16 - distance,
            },
            &args,
        )?;
        i.xmm(History { distance }, &args)?;
    }
    let mut p = prev;
    let mut sticky = nonzero(i.r, bad, 128)?;
    let mut m = project(i.r, prev, sticky)?;
    for j in 0..16 {
        let x = lane(i.r, block, j)?;
        let a = lane(i.r, aligned[0], j)?;
        let b = lane(i.r, aligned[1], j)?;
        let c = lane(i.r, aligned[2], j)?;
        i.lhs(one, &[p, sticky, x])?;
        let error = i.lhs(lane_proof, &[a, b, c, x])?;
        sticky = i.r.apply(Or, &[sticky, error])?;
        p = shift(i.r, p, x)?;
        m = step(i.r, m, x)?;
    }
    let observed = project(i.r, block, sticky)?;
    i.prove(&vars, m, observed)
}

pub struct Lemmas {
    pub bulk: CheckedTermLemma,
    pub one: CheckedTermLemma,
    pub signs: CheckedTermLemma,
    pub nonzero: CheckedTermLemma,
}

pub fn prove(s: &mut Solver, r: &mut Raw) -> Result<Lemmas> {
    let mut lib = Library::new();
    for op in [HighNibbles, Psubusb, Pmovmskb, NonzeroMask]
        .into_iter()
        .chain([0xc1, 0xdf, 0xef, 0xf4].map(|threshold| Above { threshold }))
        .chain([H, L, K].map(|table| Pshufb { table, lane: 0 }))
        .chain((1..=3).flat_map(|distance| {
            [
                Palignr {
                    bytes: 16 - distance,
                },
                History { distance },
            ]
        }))
    {
        let statement = op.statement(r)?;
        let proof = s
            .prove_lemma(r, statement, &[])
            .map_err(|e| format!("{op:?}: {e}"))?;
        lib.insert(op, proof);
    }
    let lane = lane_agreement(Instances {
        s,
        r,
        lib: &lib,
        deps: Vec::new(),
    })?;
    let one = transport_byte(
        Instances {
            s,
            r,
            lib: &lib,
            deps: Vec::new(),
        },
        &lane,
    )?;
    let bulk = transport_block(
        Instances {
            s,
            r,
            lib: &lib,
            deps: Vec::new(),
        },
        &lane,
        &one,
    )?;
    println!(
        "library: {} checked VectorEquation statements (PSHUFB H/L/K, HighNibbles, PALIGNR, PSUBUSB/Above, PMOVMSKB/NonzeroMask, History); authored lane + byte/block transport checked",
        lib.len()
    );
    Ok(Lemmas {
        bulk,
        one,
        signs: lib.remove(&Pmovmskb).ok_or("missing sign lemma")?,
        nonzero: lib.remove(&NonzeroMask).ok_or("missing mask lemma")?,
    })
}
