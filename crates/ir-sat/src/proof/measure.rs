//! A machine word is an unsigned *leaf*. Arithmetic in a measure is not
//! machine arithmetic: extend before adding/multiplying, and prove subtraction
//! is defined. Never assume a no-wrap premise, truncate, or saturate a rank.

use super::Error;
use sat_smt::{BvVal, MAX_WIDTH, Term, Terms};

#[derive(Clone, Copy, Debug)]
pub struct Unsigned {
    arena: u64,
    value: Term,
    defined: Term,
}

impl Unsigned {
    /// Import a live word at its actual width. Use the operations below for
    /// expressions over those words, not modular IR arithmetic.
    pub fn word(s: &mut Terms, value: Term) -> Result<Self, Error> {
        if value.index() >= s.len() || !s.sort(value).is_bv() {
            return Err(Error::InvalidTerm);
        }
        Ok(Self {
            arena: s.arena_id(),
            value,
            defined: s.tt(),
        })
    }

    pub fn constant(s: &mut Terms, n: u128) -> Self {
        let width = (u128::BITS - n.leading_zeros()).max(1);
        let value = s.bv(BvVal::from_u128(n, width));
        Self {
            arena: s.arena_id(),
            value,
            defined: s.tt(),
        }
    }

    pub(super) fn roots(self, s: &Terms) -> Result<[Term; 2], Error> {
        self.width(s)?;
        Ok([self.value, self.defined])
    }

    pub(super) fn bind(self, s: &mut Terms, pairs: &[(Term, Term)]) -> Result<Self, Error> {
        let terms = s.substitute_pairs(&self.roots(s)?, pairs);
        Ok(Self {
            value: terms[0],
            defined: terms[1],
            ..self
        })
    }

    fn width(self, s: &Terms) -> Result<u32, Error> {
        if self.arena != s.arena_id() {
            return Err(Error::InvalidTerm);
        }
        Ok(s.width(self.value))
    }

    fn widen(self, s: &mut Terms, rhs: Self, width: u32) -> Result<(Term, Term), Error> {
        if width > MAX_WIDTH {
            return Err(Error::RankWidth);
        }
        let left = s.zext(self.value, width - self.width(s)?);
        let right = s.zext(rhs.value, width - rhs.width(s)?);
        Ok((left, right))
    }

    pub fn plus(self, s: &mut Terms, rhs: Self) -> Result<Self, Error> {
        let width = self.width(s)?.max(rhs.width(s)?) + 1;
        let (a, b) = self.widen(s, rhs, width)?;
        Ok(Self {
            value: s.bvadd(a, b),
            defined: s.and2(self.defined, rhs.defined),
            ..self
        })
    }

    pub fn times(self, s: &mut Terms, rhs: Self) -> Result<Self, Error> {
        let width = self.width(s)? + rhs.width(s)?;
        let (a, b) = self.widen(s, rhs, width)?;
        Ok(Self {
            value: s.bvmul(a, b),
            defined: s.and2(self.defined, rhs.defined),
            ..self
        })
    }

    pub fn minus(self, s: &mut Terms, rhs: Self) -> Result<Self, Error> {
        let width = self.width(s)?.max(rhs.width(s)?);
        let (a, b) = self.widen(s, rhs, width)?;
        let nonnegative = s.bvuge(a, b);
        let defined = s.and(&[self.defined, rhs.defined, nonnegative]);
        Ok(Self {
            value: s.bvsub(a, b),
            defined,
            ..self
        })
    }
}

pub(super) fn defined(s: &mut Terms, rank: &[Unsigned]) -> Result<Term, Error> {
    let mut valid = s.tt();
    for &component in rank {
        component.width(s)?;
        valid = s.and2(valid, component.defined);
    }
    Ok(valid)
}

/// First differing component wins. All components, including the suffix
/// after a decreasing outer counter, must denote natural numbers.
pub(super) fn decreases(
    s: &mut Terms,
    before: &[Unsigned],
    after: &[Unsigned],
) -> Result<Term, Error> {
    if before.is_empty() || before.len() != after.len() {
        return Err(Error::RankArity);
    }
    let mut less = s.ff();
    for (&a, &b) in before.iter().zip(after).rev() {
        let width = a.width(s)?.max(b.width(s)?);
        let (a, b) = a.widen(s, b, width)?;
        let smaller = s.bvult(b, a);
        let equal = s.eq(a, b);
        let next = s.and2(equal, less);
        less = s.or2(smaller, next);
    }
    let pre = defined(s, before)?;
    let post = defined(s, after)?;
    Ok(s.and(&[pre, post, less]))
}
