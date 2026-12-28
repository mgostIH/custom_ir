use super::{BvVal, Error, LinearMap, Sort, Term, Terms, expect};
use ir_sat::gf2_linear::{Gf2Options, Gf2System, Gf2Vector};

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
        if init.width() as usize != self.linear.columns().len() {
            return Err(Error::InvalidTerm);
        }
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
/// Reduce all output bits together in a packed sat-smt GF(2) system. Free
/// coefficients are set to zero. A resource limit or inconsistent sample
/// returns an error; no SMT terms, solver callbacks or SAT fallback are used.
pub fn solve_gf2_linear(samples: &[(BvVal, BvVal)]) -> Result<AffineMap, Error> {
    let (x, y) = samples.first().ok_or(Error::InvalidTerm)?;
    let (inputs, outputs) = (x.width(), y.width());
    let offset = inputs as usize;
    // [x | 1 | y]: pad the coefficient block to a word boundary so each
    // reduced RHS is already a low-bit-first BvVal column.
    let coefficients = (offset + 1).div_ceil(64);
    let output_start = coefficients * 64;
    let cols = output_start + outputs as usize;
    let limits = Gf2Options::default();
    if samples.len() > limits.max_rows || cols > limits.max_cols {
        return Err(Error::Unsupported(
            "GF(2) sample matrix exceeds solver limits".into(),
        ));
    }
    let mut system = Gf2System::new(cols);
    for (x, y) in samples {
        if x.width() != inputs || y.width() != outputs {
            return Err(Error::InvalidTerm);
        }
        let mut words = Vec::with_capacity(cols.div_ceil(64));
        words.extend_from_slice(x.limbs());
        words.resize(coefficients, 0);
        words[offset / 64] |= 1 << (offset % 64);
        words.extend_from_slice(y.limbs());
        system.add_row(Gf2Vector::from_words(cols, words), false);
    }
    let factor = system
        .solve(limits)
        .map_err(|limit| Error::Unsupported(format!("GF(2) reduction: {:?}", limit.reason)))?;
    // A pivot in the augmented block means some XOR of samples has zero
    // coefficients but nonzero output, i.e. at least one inconsistent bit.
    if factor.pivots().iter().any(|p| p.column >= output_start) {
        return Err(Error::Unsupported(
            "inconsistent affine GF(2) samples".into(),
        ));
    }
    let column = |i| match factor.pivot_row(i) {
        Some(row) => BvVal::from_limbs(outputs, &factor.pivots()[row].rhs.words()[coefficients..]),
        None => BvVal::zero(outputs),
    };
    let linear = LinearMap::new((0..offset).map(column).collect())?;
    AffineMap::new(linear, column(offset))
}
