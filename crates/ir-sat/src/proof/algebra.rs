//! The same exact low-bit-first column representation used by the live
//! checker, expressed in pre-rewrite syntax for open equations and steps.

use super::{BvVal, Error, ExprId, LinearMap, RawExprArena, RawOp, RawSort};

impl LinearMap {
    pub fn apply_raw(&self, raw: &mut RawExprArena, input: ExprId) -> Result<ExprId, Error> {
        let columns = self.columns();
        let width = u16::try_from(columns.len()).map_err(|_| Error::InvalidTerm)?;
        if raw.sort(input)? != RawSort::bv(width)? {
            return Err(Error::InvalidTerm);
        }
        let one = raw.bv(BvVal::from_bool(true));
        let zero = raw.bv(BvVal::zero(columns[0].width()));
        let mut sum = zero;
        for (i, column) in (0..width).zip(columns) {
            let bit = raw.apply(RawOp::Extract { hi: i, lo: i }, &[input])?;
            let set = raw.apply(RawOp::Eq, &[bit, one])?;
            let value = raw.bv(column.clone());
            let part = raw.apply(RawOp::Ite, &[set, value, zero])?;
            sum = raw.apply(RawOp::BvXor, &[sum, part])?;
        }
        Ok(sum)
    }
}
