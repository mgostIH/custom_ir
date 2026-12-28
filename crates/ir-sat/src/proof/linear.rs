//! Exact GF(2) maps, by columns in low-bit-first order. A basis check is
//! sound for this representation, never for a caller-provided black box.

use super::{Error, memory::expect};
use sat_smt::{BvVal, MAX_WIDTH, Sort, Term, Terms};

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct LinearMap {
    columns: Vec<BvVal>,
    width: u32,
}

impl LinearMap {
    pub fn new(columns: Vec<BvVal>) -> Result<Self, Error> {
        let width = columns.first().ok_or(Error::InvalidTerm)?.width();
        if columns.len() > MAX_WIDTH as usize || columns.iter().any(|c| c.width() != width) {
            return Err(Error::InvalidTerm);
        }
        Ok(Self { columns, width })
    }

    pub fn columns(&self) -> &[BvVal] {
        &self.columns
    }

    pub fn apply(&self, s: &mut Terms, input: Term) -> Result<Term, Error> {
        expect(s, input, Sort::BitVec(self.columns.len() as u32))?;
        let zero = s.bv_zero(self.width);
        let mut sum = zero;
        for (i, column) in self.columns.iter().enumerate() {
            let bit = s.extract(input, i as u32, i as u32);
            let set = crate::word::is_set(s, bit);
            let value = s.bv(column.clone());
            let part = s.ite(set, value, zero);
            sum = s.bvxor(sum, part);
        }
        Ok(sum)
    }

    /// Compute `after(self(x))` without introducing a symbolic input or
    /// solver gates. Equality of two results compares all columns exactly.
    pub fn then(&self, after: &Self) -> Result<Self, Error> {
        if self.width as usize != after.columns.len() {
            return Err(Error::InvalidTerm);
        }
        let rows: Vec<_> = after.columns.iter().map(BvVal::to_le_bytes).collect();
        let columns = self
            .columns
            .iter()
            .map(|column| {
                let mut out = vec![0; rows[0].len()];
                for (i, byte) in column.to_le_bytes().into_iter().enumerate() {
                    let mut bits = byte;
                    while bits != 0 {
                        let j = i * 8 + bits.trailing_zeros() as usize;
                        for (dst, src) in out.iter_mut().zip(&rows[j]) {
                            *dst ^= src;
                        }
                        bits &= bits - 1;
                    }
                }
                BvVal::from_le_bytes(&out, after.width)
            })
            .collect();
        Self::new(columns)
    }
}
