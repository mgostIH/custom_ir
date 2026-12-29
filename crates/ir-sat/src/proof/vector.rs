//! Legacy XMM equations over the pre-rewrite DAG. Lane zero is the low
//! byte. Constructors produce *statements*, never axioms. The library stores
//! only kernel-checked, premise-free equations in one solver/statement arena.
use super::{
    AttemptBudget, BvVal, CheckedTermLemma, Error, Exhaustion, ExprId, LemmaStatement,
    RawExprArena, RawOp, RawSort, Solver, Term, TypedParameter,
};
use std::collections::{BTreeMap, btree_map::Entry};

/// The same metered query path for checks on the full vector continuation
/// (fault coverage and two-copy independence), not a lemma constructor.
pub(crate) fn check_counterexample(
    s: &mut Solver,
    budget: &mut AttemptBudget,
    bad: Term,
) -> Result<sat_smt::SolveResult, Exhaustion> {
    budget.query(s, &[bad])
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum VectorEquation {
    /// A fixed table and one selected lane of an arbitrary control vector.
    Pshufb {
        table: [u8; 16],
        lane: u8,
    },
    /// PSRLW 4 followed by PAND 0x0f in every byte.
    HighNibbles,
    /// Inputs in instruction order: destination (high), source (low).
    Palignr {
        bytes: u8,
    },
    Psubusb,
    /// `psubusb(x, threshold) != 0` as a full unsigned comparison mask.
    Above {
        threshold: u8,
    },
    /// The low 16 bits of the GPR result. Higher bits are zero-extended.
    Pmovmskb,
    /// Invert the sign mask of PCMPEQB(errors, 0), not the raw error bytes.
    NonzeroMask,
    /// The next block can drop all but the last three bytes of history.
    History {
        distance: u8,
    },
}

pub struct CheckedVectorLemmaLibrary<'a> {
    raw: &'a mut RawExprArena,
    solver: &'a mut Solver,
    budget: &'a mut AttemptBudget,
    lemmas: BTreeMap<VectorEquation, CheckedTermLemma>,
}

impl<'a> CheckedVectorLemmaLibrary<'a> {
    pub fn new(
        raw: &'a mut RawExprArena,
        solver: &'a mut Solver,
        budget: &'a mut AttemptBudget,
    ) -> Self {
        Self {
            raw,
            solver,
            budget,
            lemmas: BTreeMap::new(),
        }
    }

    pub fn prove(&mut self, equation: VectorEquation) -> Result<&CheckedTermLemma, Error> {
        Ok(match self.lemmas.entry(equation) {
            Entry::Occupied(entry) => entry.into_mut(),
            Entry::Vacant(slot) => {
                let statement = equation.statement(self.raw)?;
                let lemma = statement.prove_with_budget(self.raw, self.solver, &[], self.budget)?;
                slot.insert(lemma)
            }
        })
    }

    pub fn into_lemmas(self) -> BTreeMap<VectorEquation, CheckedTermLemma> {
        self.lemmas
    }
}

fn extract(raw: &mut RawExprArena, x: ExprId, lo: u16, width: u16) -> Result<ExprId, Error> {
    raw.apply(
        RawOp::Extract {
            hi: lo + width - 1,
            lo,
        },
        &[x],
    )
}

fn byte(raw: &mut RawExprArena, x: ExprId, lane: u16) -> Result<ExprId, Error> {
    extract(raw, x, 8 * lane, 8)
}

fn pack(
    raw: &mut RawExprArena,
    count: u16,
    mut part: impl FnMut(&mut RawExprArena, u16) -> Result<ExprId, Error>,
) -> Result<ExprId, Error> {
    let mut out = part(raw, 0)?;
    for i in 1..count {
        let hi = part(raw, i)?;
        out = raw.apply(RawOp::Concat, &[hi, out])?;
    }
    Ok(out)
}

fn flag(raw: &mut RawExprArena, test: ExprId, width: u32) -> Result<ExprId, Error> {
    let ones = raw.bv(BvVal::from_u64(0xff, width));
    let zero = raw.bv(BvVal::zero(width));
    raw.apply(RawOp::Ite, &[test, ones, zero])
}

fn shuffle(
    raw: &mut RawExprArena,
    control: ExprId,
    table: [u8; 16],
) -> Result<(ExprId, ExprId), Error> {
    // arch-x86 masks controls before ByteSelect. Model its exact index*8
    // semantics, including zero on an over-wide logical shift. Only one
    // lane needs this proof; the reduced circuit has four 2:1 mux levels.
    let source = raw.bv(BvVal::from_le_bytes(&table, 128));
    let mask = raw.bv(BvVal::from_u64(0x8f, 8));
    let index = raw.apply(RawOp::BvAnd, &[control, mask])?;
    let index = raw.apply(RawOp::Zext(120), &[index])?;
    let three = raw.bv(BvVal::from_u64(3, 128));
    let offset = raw.apply(RawOp::Shl, &[index, three])?;
    let shifted = raw.apply(RawOp::LShr, &[source, offset])?;
    let lhs = extract(raw, shifted, 0, 8)?;
    let mut mux = table.map(|n| raw.bv(BvVal::from_u64(n.into(), 8)));
    let one = raw.bv(BvVal::from_bool(true));
    for bit in 0..4 {
        let select = extract(raw, control, bit, 1)?;
        let select = raw.apply(RawOp::Eq, &[select, one])?;
        for i in 0..(8 >> bit) {
            mux[i] = raw.apply(RawOp::Ite, &[select, mux[2 * i + 1], mux[2 * i]])?;
        }
    }
    let msb = extract(raw, control, 7, 1)?;
    let clear = raw.apply(RawOp::Eq, &[msb, one])?;
    let zero = raw.bv(BvVal::zero(8));
    Ok((lhs, raw.apply(RawOp::Ite, &[clear, zero, mux[0]])?))
}

fn align(raw: &mut RawExprArena, high: ExprId, low: ExprId, bytes: u8) -> Result<ExprId, Error> {
    let pair = raw.apply(RawOp::Concat, &[high, low])?;
    let count = raw.bv(BvVal::from_u64(u64::from(bytes) * 8, 256));
    let shifted = raw.apply(RawOp::LShr, &[pair, count])?;
    extract(raw, shifted, 0, 128)
}

fn saturated(raw: &mut RawExprArena, x: ExprId, y: ExprId) -> Result<ExprId, Error> {
    // SBB(x,y,0): the ninth result bit is borrow, not signed overflow.
    let x = raw.apply(RawOp::Zext(1), &[x])?;
    let y = raw.apply(RawOp::Zext(1), &[y])?;
    let diff = raw.apply(RawOp::Sub, &[x, y])?;
    let borrow = extract(raw, diff, 8, 1)?;
    let value = extract(raw, diff, 0, 8)?;
    let one = raw.bv(BvVal::from_bool(true));
    let borrow = raw.apply(RawOp::Eq, &[borrow, one])?;
    let zero = raw.bv(BvVal::zero(8));
    raw.apply(RawOp::Ite, &[borrow, zero, value])
}

impl VectorEquation {
    pub fn statement(self, raw: &mut RawExprArena) -> Result<LemmaStatement, Error> {
        let sort = RawSort::bv(128)?;
        let first = TypedParameter {
            declaration: raw.declare("xmm0", sort),
            sort,
        };
        let x = first.declaration.expr();
        let mut parameters = vec![first];
        let mut second = |raw: &mut RawExprArena| {
            let declaration = raw.declare("xmm1", sort);
            parameters.push(TypedParameter { declaration, sort });
            declaration.expr()
        };
        let (lhs, rhs) = match self {
            Self::Pshufb { table, lane } => {
                let control = byte(raw, x, lane.into())?;
                shuffle(raw, control, table)?
            }
            Self::HighNibbles => {
                let four = raw.bv(BvVal::from_u64(4, 16));
                let shifted = pack(raw, 8, |raw, i| {
                    let word = extract(raw, x, 16 * i, 16)?;
                    raw.apply(RawOp::LShr, &[word, four])
                })?;
                let mask = raw.bv(BvVal::from_le_bytes(&[0x0f; 16], 128));
                let lhs = raw.apply(RawOp::BvAnd, &[shifted, mask])?;
                let rhs = pack(raw, 16, |raw, i| {
                    let high = extract(raw, x, 8 * i + 4, 4)?;
                    raw.apply(RawOp::Zext(4), &[high])
                })?;
                (lhs, rhs)
            }
            Self::Palignr { bytes } => {
                let y = second(raw);
                let lhs = align(raw, x, y, bytes)?;
                let rhs = pack(raw, 16, |raw, i| match i + u16::from(bytes) {
                    n @ 0..16 => byte(raw, y, n),
                    n @ 16..32 => byte(raw, x, n - 16),
                    _ => Ok(raw.bv(BvVal::zero(8))),
                })?;
                (lhs, rhs)
            }
            Self::History { distance } => {
                if !(1..=3).contains(&distance) {
                    return Err(Error::InvalidTerm);
                }
                let previous = second(raw);
                let lhs = align(raw, x, previous, 16 - distance)?;
                let tail = extract(raw, previous, 104, 24)?;
                let compact = raw.apply(RawOp::Concat, &[x, tail])?;
                let rhs = extract(raw, compact, 8 * u16::from(3 - distance), 128)?;
                (lhs, rhs)
            }
            Self::Psubusb => {
                let y = second(raw);
                let lhs = pack(raw, 16, |raw, i| {
                    let a = byte(raw, x, i)?;
                    let b = byte(raw, y, i)?;
                    saturated(raw, a, b)
                })?;
                let rhs = pack(raw, 16, |raw, i| {
                    let a = byte(raw, x, i)?;
                    let b = byte(raw, y, i)?;
                    let below = raw.apply(RawOp::Ult, &[a, b])?;
                    let diff = raw.apply(RawOp::Sub, &[a, b])?;
                    let zero = raw.bv(BvVal::zero(8));
                    raw.apply(RawOp::Ite, &[below, zero, diff])
                })?;
                (lhs, rhs)
            }
            Self::Above { threshold } => {
                let threshold = raw.bv(BvVal::from_u64(threshold.into(), 8));
                let zero = raw.bv(BvVal::zero(8));
                let lhs = pack(raw, 16, |raw, i| {
                    let b = byte(raw, x, i)?;
                    let difference = saturated(raw, b, threshold)?;
                    let equal = raw.apply(RawOp::Eq, &[difference, zero])?;
                    let outside = flag(raw, equal, 8)?;
                    raw.apply(RawOp::BvNot, &[outside])
                })?;
                let rhs = pack(raw, 16, |raw, i| {
                    let b = byte(raw, x, i)?;
                    let above = raw.apply(RawOp::Ult, &[threshold, b])?;
                    flag(raw, above, 8)
                })?;
                (lhs, rhs)
            }
            Self::Pmovmskb | Self::NonzeroMask => {
                let convert = self == Self::NonzeroMask;
                let zero = raw.bv(BvVal::zero(8));
                let input = if convert {
                    pack(raw, 16, |raw, i| {
                        let b = byte(raw, x, i)?;
                        let equal = raw.apply(RawOp::Eq, &[b, zero])?;
                        flag(raw, equal, 8)
                    })?
                } else {
                    x
                };
                let signs = pack(raw, 16, |raw, i| extract(raw, input, 8 * i + 7, 1))?;
                let lhs = if convert {
                    raw.apply(RawOp::BvNot, &[signs])?
                } else {
                    signs
                };
                let high = raw.bv(BvVal::from_u64(0x80, 8));
                let rhs = pack(raw, 16, |raw, i| {
                    let b = byte(raw, x, i)?;
                    let set = if convert {
                        let equal = raw.apply(RawOp::Eq, &[b, zero])?;
                        raw.apply(RawOp::Not, &[equal])?
                    } else {
                        raw.apply(RawOp::Ule, &[high, b])?
                    };
                    flag(raw, set, 1)
                })?;
                (lhs, rhs)
            }
        };
        Ok(LemmaStatement {
            parameters: parameters.into(),
            premises: Box::default(),
            lhs,
            rhs,
        })
    }
}
