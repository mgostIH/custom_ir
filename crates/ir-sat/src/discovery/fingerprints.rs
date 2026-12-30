//! Concrete differential experiments and *untrusted* affine fits (§4d.3–5).
//! All arithmetic is on one explicitly sized coordinate, never across packed lanes.
use std::collections::BTreeMap;

use super::{MembershipCache, MembershipOutcome, UndefinedReason};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct WordWidth(u8);

impl WordWidth {
    pub fn new(bits: u8) -> Option<Self> {
        (1..=128).contains(&bits).then_some(Self(bits))
    }

    pub fn bits(self) -> u8 {
        self.0
    }

    pub fn mask(self) -> u128 {
        u128::MAX >> (128 - self.0)
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum Algebra {
    Gf2,
    Modular,
}

/// The points are ordered [base, x, y, x + y - base] in the selected group.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct DifferentialProbe {
    algebra: Algebra,
    width: WordWidth,
    points: [u128; 4],
}

impl DifferentialProbe {
    pub fn superposition(algebra: Algebra, width: WordWidth, x: u128, y: u128) -> Self {
        Self::translated(algebra, width, 0, x, y)
    }

    pub fn second_difference(width: WordWidth, origin: u128, a: u128, b: u128) -> Self {
        Self::translated(Algebra::Gf2, width, origin, origin ^ a, origin ^ b)
    }

    pub fn translated(algebra: Algebra, width: WordWidth, base: u128, x: u128, y: u128) -> Self {
        let last = match algebra {
            Algebra::Gf2 => x ^ y ^ base,
            Algebra::Modular => x.wrapping_add(y).wrapping_sub(base),
        };
        Self {
            algebra,
            width,
            points: [base, x, y, last].map(|p| p & width.mask()),
        }
    }

    pub fn points(self) -> [u128; 4] {
        self.points
    }

    pub fn algebra(self) -> Algebra {
        self.algebra
    }

    pub fn width(self) -> WordWidth {
        self.width
    }

    /// Check the entire domain *before* executing any point. None means skipped,
    /// not a successful law sample and not a counterexample.
    pub fn sample(
        self,
        region: impl Fn(u128) -> bool,
        mut eval: impl FnMut(u128) -> u128,
    ) -> Option<LawSample> {
        if !self.points.into_iter().all(region) {
            return None;
        }
        let outputs = self.points.map(|p| eval(p) & self.width.mask());
        Some(LawSample {
            probe: self,
            outputs,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct LawSample {
    probe: DifferentialProbe,
    outputs: [u128; 4],
}

impl LawSample {
    pub fn probe(self) -> DifferentialProbe {
        self.probe
    }

    pub fn outputs(self) -> [u128; 4] {
        self.outputs
    }

    pub fn residual(self) -> u128 {
        let [base, x, y, last] = self.outputs;
        match self.probe.algebra {
            Algebra::Gf2 => base ^ x ^ y ^ last,
            Algebra::Modular => {
                last.wrapping_sub(x).wrapping_sub(y).wrapping_add(base) & self.probe.width.mask()
            }
        }
    }

    /// Truncated v₂(0) = w. Sample agreement is not a proved prefix relation.
    pub fn modular_prefix(self) -> Option<u32> {
        (self.probe.algebra == Algebra::Modular).then(|| {
            self.residual()
                .trailing_zeros()
                .min(u32::from(self.probe.width.bits()))
        })
    }
}

/// Linear-size, deterministic schedule. Even an unlimited consumer gets at
/// most three probes per bit, four boundary cases and eight seeded cases.
pub fn structured_probes(
    algebra: Algebra,
    width: WordWidth,
) -> impl Iterator<Item = DifferentialProbe> {
    let mask = width.mask();
    let alt = u128::MAX / 3;
    let top = 1u128 << (width.bits() - 1);
    let pair = move |x, y| DifferentialProbe::superposition(algebra, width, x, y);
    let boundaries = [pair(1, 2), pair(mask, 1), pair(top - 1, 1), pair(alt, !alt)];
    let bits = (0..width.bits()).flat_map(move |i| {
        let a = 1u128 << i;
        let b = if a == top { 1 } else { a << 1 };
        let local = match algebra {
            Algebra::Gf2 => DifferentialProbe::second_difference(width, alt, a, b),
            Algebra::Modular => pair(a, a),
        };
        [pair(a, b), pair(a - 1, 1), local]
    });
    let mut seed = 0x3c6e_f372_fe94_f82bu128;
    let mut next = move || {
        seed ^= seed << 23;
        seed ^= seed >> 17;
        seed ^= seed << 26;
        seed
    };
    boundaries
        .into_iter()
        .chain(bits)
        .chain((0..8).map(move |_| pair(next(), next())))
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AffineFit {
    algebra: Algebra,
    width: WordWidth,
    offset: u128,
    coefficients: Box<[u128]>,
}

impl AffineFit {
    /// GF(2) uses f(0) and each basis vector. Over Z/2^w one generator suffices.
    /// Preflight the entire basis before evaluating even the first point.
    pub fn fit(
        algebra: Algebra,
        width: WordWidth,
        region: impl Fn(u128) -> bool,
        mut eval: impl FnMut(u128) -> u128,
    ) -> Option<Self> {
        let dimensions = match algebra {
            Algebra::Gf2 => width.bits(),
            Algebra::Modular => 1,
        };
        let basis = (0..dimensions).map(|i| 1u128 << i);
        if !region(0) || !basis.clone().all(region) {
            return None;
        }
        let offset = eval(0) & width.mask();
        let coefficients = basis
            .map(|point| {
                let value = eval(point) & width.mask();
                match algebra {
                    Algebra::Gf2 => value ^ offset,
                    Algebra::Modular => value.wrapping_sub(offset) & width.mask(),
                }
            })
            .collect();
        Some(Self {
            algebra,
            width,
            offset,
            coefficients,
        })
    }

    pub fn algebra(&self) -> Algebra {
        self.algebra
    }

    pub fn width(&self) -> WordWidth {
        self.width
    }

    pub fn offset(&self) -> u128 {
        self.offset
    }

    pub fn coefficients(&self) -> &[u128] {
        &self.coefficients
    }

    pub fn predict(&self, x: u128) -> u128 {
        match self.algebra {
            Algebra::Modular => {
                self.offset
                    .wrapping_add(self.coefficients[0].wrapping_mul(x))
                    & self.width.mask()
            }
            Algebra::Gf2 => {
                let mut bits = x & self.width.mask();
                let mut result = self.offset;
                while bits != 0 {
                    result ^= self.coefficients[bits.trailing_zeros() as usize];
                    bits &= bits - 1;
                }
                result
            }
        }
    }

    /// Input-bit index → output-bit index. A repeated target or a translation
    /// is not a coordinate permutation, even if every column is one-hot.
    pub fn coordinate_map(&self) -> Option<Vec<u32>> {
        if self.algebra != Algebra::Gf2 || self.offset != 0 {
            return None;
        }
        let mut used = 0;
        self.coefficients
            .iter()
            .map(|&col| {
                if !col.is_power_of_two() || col & used != 0 {
                    return None;
                }
                used |= col;
                Some(col.trailing_zeros())
            })
            .collect()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum HankelError {
    Work,
    CacheFull,
    Undefined(UndefinedReason),
    WrongPartition,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct HankelObservation {
    pub rows: Vec<usize>,
    pub columns: Vec<usize>,
    pub binary_rank: usize,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Orientation {
    AppendSuffix,
    PrependPrefix,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Splitter {
    pub experiment: usize,
    pub witnesses: [usize; 2],
    pub separated_pairs: u128,
    pub cost: usize,
}

/// Incremental cache over the *same* membership store as ObservationTable.
/// Work covers cells, concatenated bytes, partition updates and packed row ops.
pub struct HankelCache<'a> {
    cache: &'a mut MembershipCache,
    remaining: usize,
    new_key_bytes: usize,
}

fn hankel_buffer<T>(capacity: usize) -> Result<Vec<T>, HankelError> {
    let mut buffer = Vec::new();
    buffer
        .try_reserve_exact(capacity)
        .map_err(|_| HankelError::Work)?;
    Ok(buffer)
}

impl<'a> HankelCache<'a> {
    pub fn new(cache: &'a mut MembershipCache, work: usize) -> Self {
        Self::with_key_budget(cache, work, work)
    }

    /// Byte allowance for *new* keys. Existing L* answers remain readable even
    /// when the insertion budget or the shared cache's entry limit is exhausted.
    pub fn with_key_budget(
        cache: &'a mut MembershipCache,
        work: usize,
        new_key_bytes: usize,
    ) -> Self {
        Self {
            cache,
            remaining: work,
            new_key_bytes,
        }
    }

    fn charge(&mut self, cost: usize) -> Result<(), HankelError> {
        self.remaining = self.remaining.checked_sub(cost).ok_or(HankelError::Work)?;
        Ok(())
    }

    fn cell(
        &mut self,
        prefix: &[u8],
        suffix: &[u8],
        oracle: &mut impl FnMut(&[u8]) -> MembershipOutcome,
    ) -> Result<bool, HankelError> {
        let len = prefix
            .len()
            .checked_add(suffix.len())
            .ok_or(HankelError::Work)?;
        self.charge(len.checked_add(1).ok_or(HankelError::Work)?)?;
        let mut word = hankel_buffer(len)?;
        word.extend_from_slice(prefix);
        word.extend_from_slice(suffix);
        // `word` was fallibly reserved at exactly the key length. Transfer it
        // into the shared map instead of cloning on lookup and again on insert.
        let answer = self
            .cache
            .query_owned(word.into_boxed_slice(), &mut self.new_key_bytes, oracle)
            .ok_or(HankelError::CacheFull)?;
        match answer {
            MembershipOutcome::Accepted => Ok(true),
            MembershipOutcome::Rejected => Ok(false),
            MembershipOutcome::Undefined(reason) => Err(HankelError::Undefined(reason)),
        }
    }

    pub fn observe(
        &mut self,
        prefixes: &[&[u8]],
        suffixes: &[&[u8]],
        mut oracle: impl FnMut(&[u8]) -> MembershipOutcome,
    ) -> Result<HankelObservation, HankelError> {
        let (m, n) = (prefixes.len(), suffixes.len());
        self.charge(
            m.checked_mul(n)
                .and_then(|v| v.checked_add(m))
                .and_then(|v| v.checked_add(n))
                .ok_or(HankelError::Work)?,
        )?;
        let mut columns = hankel_buffer(n)?;
        columns.resize(n, 0);
        let mut rows = hankel_buffer(m)?;
        let words = n.div_ceil(64);
        let mut row_ids = BTreeMap::new();
        let mut pivots = BTreeMap::<usize, Vec<u64>>::new();
        for &prefix in prefixes {
            let mut row = hankel_buffer(words)?;
            row.resize(words, 0u64);
            let mut split = BTreeMap::new();
            for (i, &suffix) in suffixes.iter().enumerate() {
                let bit = self.cell(prefix, suffix, &mut oracle)?;
                row[i / 64] |= u64::from(bit) << (i % 64);
                let next = split.len();
                columns[i] = *split.entry((columns[i], bit)).or_insert(next);
            }
            if let Some(&id) = row_ids.get(&row) {
                rows.push(id);
                continue;
            }
            rows.push(row_ids.len());
            let mut original = hankel_buffer(words)?;
            original.extend_from_slice(&row);
            row_ids.insert(original, row_ids.len());
            // Incremental GF(2) elimination. This statistic is not a DFA size.
            for i in 0..n {
                if row[i / 64] & (1 << (i % 64)) == 0 {
                    continue;
                }
                let Some(other) = pivots.get(&i) else {
                    pivots.insert(i, row);
                    break;
                };
                self.charge(row.len())?;
                for (a, b) in row.iter_mut().zip(other) {
                    *a ^= b;
                }
            }
        }
        Ok(HankelObservation {
            rows,
            columns,
            binary_rank: pivots.len(),
        })
    }

    /// Extend the sampled matrix with genuinely new experiments. In reverse
    /// orientation the retained words are suffixes, and the candidates are
    /// prefixes. Only splits of currently equal classes receive credit.
    pub fn best_split(
        &mut self,
        orientation: Orientation,
        words: &[&[u8]],
        classes: &[usize],
        experiments: &[&[u8]],
        mut oracle: impl FnMut(&[u8]) -> MembershipOutcome,
    ) -> Result<Option<Splitter>, HankelError> {
        if words.len() != classes.len() {
            return Err(HankelError::WrongPartition);
        }
        if words.len() < 2 {
            return Ok(None);
        }
        self.charge(
            words
                .len()
                .checked_mul(experiments.len())
                .ok_or(HankelError::Work)?,
        )?;
        let mut best: Option<Splitter> = None;
        for (experiment, &trial) in experiments.iter().enumerate() {
            let start = self.remaining;
            let mut groups = BTreeMap::<usize, [(usize, usize); 2]>::new();
            let mut pairs = 0u128;
            let mut witness = None;
            for (i, (&word, &class)) in words.iter().zip(classes).enumerate() {
                let bit = match orientation {
                    Orientation::AppendSuffix => self.cell(word, trial, &mut oracle)?,
                    Orientation::PrependPrefix => self.cell(trial, word, &mut oracle)?,
                };
                let group = groups.entry(class).or_default();
                let (count, j) = group[usize::from(!bit)];
                if count != 0 {
                    pairs += count as u128;
                    witness.get_or_insert([j, i]);
                }
                let slot = &mut group[usize::from(bit)];
                *slot = (slot.0 + 1, i);
            }
            let cost = start - self.remaining;
            if let Some(witnesses) = witness
                && best.is_none_or(|b| {
                    pairs.saturating_mul(b.cost as u128)
                        > b.separated_pairs.saturating_mul(cost as u128)
                })
            {
                best = Some(Splitter {
                    experiment,
                    witnesses,
                    separated_pairs: pairs,
                    cost,
                });
            }
        }
        Ok(best)
    }
}

#[cfg(test)]
mod tests {
    use super::{HankelError, hankel_buffer};

    #[test]
    fn impossible_hankel_capacity_is_a_work_limit() {
        assert_eq!(hankel_buffer::<usize>(usize::MAX), Err(HankelError::Work));
    }
}
