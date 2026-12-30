//! Authored bounded-history monitor. Bits 0..2 are future obligations, bits
//! 3..6 mark E0, ED, F0 and F4, bit 7 is sticky rejection. Even in the sink
//! the low seven bits continue to shift: no long data-dependent recurrence.
use crate::Result;
use RawOp::*;
use ir_sat::discovery::{FrozenDfa, StateId};
use ir_sdk::verify::script::*;
use std::num::NonZeroU16;

pub type Raw = RawExprArena;
pub type E = ExprId;
pub type R = Result<E, Error>;
pub const LIVE: [u8; 8] = [0, 1, 3, 7, 0x0b, 0x13, 0x27, 0x47];

pub fn num(r: &mut Raw, n: u64, width: u32) -> E {
    r.bv(BvVal::from_u64(n, width))
}
pub fn byte(r: &mut Raw, n: u8) -> E {
    num(r, n.into(), 8)
}
pub fn extract(r: &mut Raw, x: E, lo: u16, width: u16) -> R {
    r.apply(
        Extract {
            hi: lo + width - 1,
            lo,
        },
        &[x],
    )
}
pub fn lane(r: &mut Raw, x: E, i: u16) -> R {
    extract(r, x, i * 8, 8)
}
pub fn fold(r: &mut Raw, op: RawOp, args: &[E]) -> R {
    let (&first, rest) = args.split_first().ok_or(Error::InvalidTerm)?;
    rest.iter()
        .try_fold(first, |acc, &arg| r.apply(op, &[acc, arg]))
}
pub fn eq(r: &mut Raw, x: E, n: u8) -> R {
    let n = byte(r, n);
    r.apply(Eq, &[x, n])
}
pub fn between(r: &mut Raw, x: E, min: u8, max: u8) -> R {
    let lo = byte(r, min);
    let hi = byte(r, max);
    let a = r.apply(Ule, &[lo, x])?;
    let b = r.apply(Ule, &[x, hi])?;
    r.apply(And, &[a, b])
}
pub fn nonzero(r: &mut Raw, x: E, width: u32) -> R {
    let zero = num(r, 0, width);
    let equal = r.apply(Eq, &[x, zero])?;
    r.apply(Not, &[equal])
}
pub fn flag(r: &mut Raw, test: E, mask: u8) -> R {
    let one = byte(r, mask);
    let zero = byte(r, 0);
    r.apply(Ite, &[test, one, zero])
}
fn bit(r: &mut Raw, m: E, i: u16) -> R {
    let b = extract(r, m, i, 1)?;
    let one = num(r, 1, 1);
    r.apply(Eq, &[b, one])
}
fn mark(r: &mut Raw, a: E) -> R {
    let mut tag = byte(r, 0);
    for (lead, mask) in [(0xe0, 8), (0xed, 16), (0xf0, 32), (0xf4, 64)] {
        let special = eq(r, a, lead)?;
        let tag_value = byte(r, mask);
        tag = r.apply(Ite, &[special, tag_value, tag])?;
    }
    Ok(tag)
}
fn requirements(r: &mut Raw, x: E) -> R {
    let short = between(r, x, 0xc2, 0xf4)?;
    let medium = between(r, x, 0xe0, 0xf4)?;
    let long = between(r, x, 0xf0, 0xf4)?;
    let a = flag(r, short, 1)?;
    let b = flag(r, medium, 2)?;
    let c = flag(r, long, 4)?;
    fold(r, BvOr, &[a, b, c])
}
fn advance(r: &mut Raw, mask: E, count: u8) -> R {
    let mask_bits = byte(r, 7);
    let masked = r.apply(BvAnd, &[mask, mask_bits])?;
    let count = byte(r, count);
    r.apply(LShr, &[masked, count])
}

pub fn history(r: &mut Raw, a: E, b: E, c: E) -> R {
    let newest = requirements(r, a)?;
    let second = requirements(r, b)?;
    let third = requirements(r, c)?;
    let second = advance(r, second, 1)?;
    let third = advance(r, third, 2)?;
    let tag = mark(r, a)?;
    fold(r, BvOr, &[newest, second, third, tag])
}

pub fn project(r: &mut Raw, prev: E, rejected: E) -> R {
    let a = lane(r, prev, 15)?;
    let b = lane(r, prev, 14)?;
    let c = lane(r, prev, 13)?;
    let pending = history(r, a, b, c)?;
    let bad = flag(r, rejected, 128)?;
    r.apply(BvOr, &[pending, bad])
}

pub fn local_error(r: &mut Raw, m: E, x: E) -> R {
    let need = bit(r, m, 0)?;
    let cont = between(r, x, 0x80, 0xbf)?;
    let mismatch = r.apply(Xor, &[need, cont])?;
    let overlong = between(r, x, 0xc0, 0xc1)?;
    let illegal = between(r, x, 0xf5, 0xff)?;
    let mut bad = fold(r, Or, &[mismatch, overlong, illegal])?;
    for (i, lo, hi) in [
        (3, 0x80, 0x9f),
        (4, 0xa0, 0xbf),
        (5, 0x80, 0x8f),
        (6, 0x90, 0xbf),
    ] {
        let tagged = bit(r, m, i)?;
        let outside = between(r, x, lo, hi)?;
        let restricted = r.apply(And, &[tagged, outside])?;
        bad = r.apply(Or, &[bad, restricted])?;
    }
    Ok(bad)
}

pub fn step(r: &mut Raw, m: E, x: E) -> R {
    let sticky = bit(r, m, 7)?;
    let error = local_error(r, m, x)?;
    let reject = r.apply(Or, &[sticky, error])?;
    let reject = flag(r, reject, 128)?;
    let remaining = advance(r, m, 1)?;
    let fresh = requirements(r, x)?;
    let tag = mark(r, x)?;
    fold(r, BvOr, &[reject, remaining, fresh, tag])
}

fn canonical(r: &mut Raw, ptr: E) -> R {
    let low = extract(r, ptr, 0, 48)?;
    let extended = r.apply(Sext(16), &[low])?;
    r.apply(Eq, &[ptr, extended])
}
fn span(r: &mut Raw, base: E, last: E) -> R {
    let ok = canonical(r, base)?;
    let lo = extract(r, base, 47, 17)?;
    let hi = extract(r, last, 47, 17)?;
    let half = r.apply(Eq, &[lo, hi])?;
    let fits = r.apply(Ule, &[base, last])?;
    fold(r, And, &[ok, half, fits])
}
pub fn reads(r: &mut Raw, ram: DeclId, start: E, count: u64) -> Result<Vec<E>, Error> {
    (0..count)
        .map(|i| {
            let n = num(r, i, 64);
            let addr = r.apply(Add, &[start, n])?;
            r.apply(Select, &[ram.expr(), addr])
        })
        .collect()
}
// Inclusive occupied endpoint, including u64::MAX. No post-input address,
// alignment of data, disjointness of read-only spans, or extra bytes needed.
fn domain(r: &mut Raw, input: StreamInput, sp: E, df: E) -> R {
    let zero = num(r, 0, 64);
    let one = num(r, 1, 64);
    let empty = r.apply(Eq, &[input.length, zero])?;
    let delta = r.apply(Sub, &[input.length, one])?;
    let last = r.apply(Add, &[input.base, delta])?;
    let last = r.apply(Ite, &[empty, input.base, last])?;
    let data = span(r, input.base, last)?;
    let eight = num(r, 8, 64);
    let popped = r.apply(Add, &[sp, eight])?;
    let stack = span(r, sp, popped)?;
    let low = extract(r, sp, 0, 4)?;
    let residue = num(r, 8, 4);
    let aligned = r.apply(Eq, &[low, residue])?;
    let mut token = reads(r, input.snapshot, sp, 8)?;
    token.reverse();
    let token = fold(r, Concat, &token)?;
    let ret = canonical(r, token)?;
    let clear = num(r, 0, 1);
    let forward = r.apply(Eq, &[df, clear])?;
    fold(r, And, &[data, stack, aligned, ret, forward])
}

pub struct StrictUtf8Spec {
    pub reference: StreamSpec,
    pub domain: StreamDomain,
    pub observation: ObservationPolicy,
}
impl StrictUtf8Spec {
    pub fn new(r: &mut Raw) -> Result<Self, Error> {
        let width = |n| NonZeroU16::new(n).ok_or(Error::InvalidTerm);
        let snapshot = r.declare(
            "entry RAM",
            RawSort::Array {
                index: width(64)?.try_into()?,
                value: width(8)?,
            },
        );
        let word = RawSort::bv(64)?;
        let p = r.declare("p", word);
        let n = r.declare("n", word);
        let sp = r.declare("SP", word);
        let df = r.declare("DF", RawSort::bv(1)?);
        let input = StreamInput {
            snapshot,
            base: p.expr(),
            length: n.expr(),
            element_width: 8,
        };
        let requested = domain(r, input, sp.expr(), df.expr())?;
        let domain = StreamDomain {
            requested,
            bindings: MachineBindings::from([
                (MachineSlot::Ram, snapshot),
                (MachineSlot::Register(X86Reg::RDI.id()), p),
                (MachineSlot::Register(X86Reg::RSI.id()), n),
                (MachineSlot::Register(X86Reg::RSP.id()), sp),
                (MachineSlot::Register(X86Reg::DF.id()), df),
            ]),
        };
        let state = r.declare("UTF-8 monitor", RawSort::bv(8)?);
        let x = r.declare("octet", RawSort::bv(8)?);
        let initial = byte(r, 0);
        let step = step(r, state.expr(), x.expr())?;
        let mask = byte(r, 0x87);
        let masked = r.apply(BvAnd, &[state.expr(), mask])?;
        let accepts = eq(r, masked, 0)?;
        let yes = num(r, 1, 64);
        let no = num(r, 0, 64);
        let observe = r.apply(Ite, &[accepts, yes, no])?;
        Ok(Self {
            reference: StreamSpec::new(r, input, initial, state, x, step, observe)?,
            domain,
            observation: ObservationPolicy::AbiRegister(X86Reg::RAX.id()),
        })
    }
    pub fn monitor(&self) -> StreamMonitor {
        StreamMonitor {
            reference: self.reference.clone(),
            domain: self.domain.clone(),
            observation: self.observation,
            points: Vec::new(),
        }
    }
}

pub fn lemma(r: &Raw, vars: &[DeclId], lhs: E, rhs: E) -> Result<LemmaStatement, Error> {
    let parameters = vars
        .iter()
        .map(|&declaration| {
            Ok(TypedParameter {
                declaration,
                sort: r.sort(declaration.expr())?,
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

// Invalid monitor encodings map to bottom (9), never silently to D.
fn decode(r: &mut Raw, m: E) -> R {
    let bad = bit(r, m, 7)?;
    let dead = byte(r, 8);
    let bottom = byte(r, 9);
    let mut q = r.apply(Ite, &[bad, dead, bottom])?;
    for (i, &v) in LIVE.iter().enumerate() {
        let same = eq(r, m, v)?;
        let id = byte(r, i as u8);
        q = r.apply(Ite, &[same, id, q])?;
    }
    Ok(q)
}
// Compress each frozen row into maximal runs. This is a compilation of the
// supplied table, not a second hand-written UTF-8 transition function.
fn row(r: &mut Raw, transitions: &[StateId; 256], x: E) -> R {
    let mut out = byte(r, transitions[255].0 as u8);
    for i in (0..255).rev() {
        if transitions[i] != transitions[i + 1] {
            let end = byte(r, i as u8);
            let within = r.apply(Ule, &[x, end])?;
            let next = byte(r, transitions[i].0 as u8);
            out = r.apply(Ite, &[within, next, out])?;
        }
    }
    Ok(out)
}

pub fn refinement(
    s: &mut Solver,
    r: &mut Raw,
    spec: &StreamSpec,
    frozen: &FrozenDfa,
) -> Result<CheckedTermLemma> {
    let dfa = frozen.dfa();
    assert_eq!(dfa.state_count(), 9);
    let (m, x, next) = spec.step();
    let q = decode(r, m.expr())?;
    let mut delta = byte(r, 9);
    let mut accepts = num(r, 0, 64);
    for (i, transitions) in dfa.transitions.iter().enumerate() {
        let at = eq(r, q, i as u8)?;
        let target = row(r, transitions, x.expr())?;
        delta = r.apply(Ite, &[at, target, delta])?;
        let acc = num(r, dfa.accepting[i].into(), 64);
        accepts = r.apply(Ite, &[at, acc, accepts])?;
    }
    let start = decode(r, spec.initial())?;
    let entry = eq(r, start, dfa.initial.0 as u8)?;
    let valid = between(r, q, 0, 8)?;
    let successor = decode(r, next)?;
    let transition = r.apply(Eq, &[successor, delta])?;
    let terminal = r.apply(Eq, &[spec.observe().1, accepts])?;
    let preserved = r.apply(And, &[transition, terminal])?;
    let induction = r.apply(Implies, &[valid, preserved])?;
    let holds = r.apply(And, &[entry, induction])?;
    let yes = r.boolean(true);
    Ok(s.prove_lemma(r, lemma(r, &[m, x], holds, yes)?, &[])?)
}
