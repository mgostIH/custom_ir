use super::{BvVal, Error, LinearMap, Sort, Term, Terms, expect, proof};

/// The exact term `M(x) xor c`. The offset is not a column of `M`; compose
/// linear stages with [`LinearMap::then`] before applying the final XOR.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AffineMap {
    linear: LinearMap,
    constant: BvVal,
}

impl AffineMap {
    pub fn new(linear: LinearMap, constant: BvVal) -> Result<Self, Error> {
        if linear.columns()[0].width() != constant.width() {
            return Err(Error::InvalidTerm);
        }
        Ok(Self { linear, constant })
    }

    pub fn linear(&self) -> &LinearMap {
        &self.linear
    }
    pub fn constant(&self) -> &BvVal {
        &self.constant
    }

    pub fn apply(&self, s: &mut Terms, input: Term) -> Result<Term, Error> {
        let projected = self.linear.apply(s, input)?;
        let offset = s.bv(self.constant.clone());
        Ok(s.bvxor(projected, offset))
    }

    /// `M(input xor init) xor c`, with the two constants at their own widths.
    pub fn apply_with_init(&self, s: &mut Terms, input: Term, init: &BvVal) -> Result<Term, Error> {
        expect(s, input, Sort::BitVec(init.width()))?;
        let init = s.bv(init.clone());
        let seeded = s.bvxor(input, init);
        self.apply(s, seeded)
    }
}

/// Fit **one untrusted candidate** `M(x) xor c = y` to concrete `(x, y)` pairs.
/// Even a full set of basis samples is not a proof about a program. Put the
/// resulting [`AffineMap::apply`] equality in an invariant or postcondition.
///
/// Uses isolated sat-smt queries with its default GF(2) linear bridge. Each
/// equation XORs the unknown columns at the set input bits and the offset.
/// Underdetermined inputs may admit many answers; no model means no candidate.
pub fn solve_gf2_linear(samples: &[(BvVal, BvVal)]) -> Result<AffineMap, Error> {
    let (x, y) = samples.first().ok_or(Error::InvalidTerm)?;
    let (inputs, outputs) = (x.width(), y.width());
    if samples
        .iter()
        .any(|(x, y)| x.width() != inputs || y.width() != outputs)
    {
        return Err(Error::InvalidTerm);
    }
    let mut fitted = Vec::with_capacity(inputs as usize + 1);
    let mut lo = 0;
    while lo < outputs {
        let mut s = proof::Solver::new();
        // Output rows are independent. Batch them within the bridge's matrix
        // limits even for a multi-lane (e.g. 512 -> 32) state projection.
        let limits = s.config().linear.expect("default linear bridge").gf2;
        let rows = limits.max_rows / samples.len();
        let cols = limits.max_cols / (inputs as usize + 1);
        let width = rows.min(cols).max(1).min((outputs - lo) as usize) as u32;
        let mut columns = Vec::with_capacity(inputs as usize + 1);
        for _ in 0..inputs {
            columns.push(s.declare_bv("column", width));
        }
        let offset = s.declare_bv("offset", width);
        let mut equations = Vec::with_capacity(samples.len());
        for (x, y) in samples {
            let mut sum = offset;
            for (i, &word) in x.limbs().iter().enumerate() {
                let mut bits = word;
                while bits != 0 {
                    let column = i * 64 + bits.trailing_zeros() as usize;
                    sum = s.bvxor(sum, columns[column]);
                    bits &= bits - 1;
                }
            }
            let target = s.bv(y.extract(lo + width - 1, lo));
            equations.push(s.eq(sum, target));
        }
        let result = s.check_sat_assuming(&equations);
        let model = result
            .model()
            .ok_or_else(|| Error::Unsupported(format!("no affine GF(2) candidate: {result:?}")))?;
        let mut eval = model.evaluator(&s);
        for (i, term) in columns.into_iter().chain([offset]).enumerate() {
            let value = eval.eval_bv(term).ok_or(Error::InvalidTerm)?;
            if lo == 0 {
                fitted.push(value);
            } else {
                fitted[i] = value.concat(&fitted[i]);
            }
        }
        lo += width;
    }
    let constant = fitted.pop().expect("at least one output bit");
    AffineMap::new(LinearMap::new(fitted)?, constant)
}
