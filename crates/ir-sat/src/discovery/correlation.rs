//! Structural diagnostics for failed experiments (§4d.7). Correlation selects
//! further experiments, never an invariant or an assumption for a checker.
use std::collections::BTreeMap;

use super::{
    PhaseKey,
    fingerprints::{Algebra, DifferentialProbe, LawSample, WordWidth},
    portfolio::LawFailure,
};

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum DiagnosticFeature {
    BranchArm {
        site: u64,
        ordinal: u16,
    },
    Carry {
        expression: u64,
        bit: u8,
    },
    Borrow {
        expression: u64,
        bit: u8,
    },
    Saturated(u64),
    HighNibble {
        coordinate: u32,
        class: u8,
    },
    LookupIndex {
        site: u64,
        bucket: u32,
    },
    Alignment {
        address: u32,
        modulus: u16,
        residue: u16,
    },
    RemainingClass(u32),
    Phase(PhaseKey),
    Lane(u16),
    PreviousBlockPredicate(u32),
    PermutedBits,
    FirstIteration,
    OverlapDirection,
    AddressDependent,
    DistinctContinuation,
    ArbitraryCut,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Remedy {
    ModularProbe,
    BitBasisFit,
    ThresholdPartition,
    RestoreHistory,
    PeelInitialization,
    TailTransition,
    LaneMapping,
    IndexPartition,
    DirectionalInvariant,
    RestoreAddress,
    DistinguishingSuffix,
    ReachabilityAndIce,
    GuardPartition,
}

impl DiagnosticFeature {
    pub fn remedy(self, algebra: Algebra) -> Remedy {
        match self {
            Self::Carry { .. } | Self::Borrow { .. } if algebra == Algebra::Gf2 => {
                Remedy::ModularProbe
            }
            Self::PermutedBits => Remedy::BitBasisFit,
            Self::Saturated(_) | Self::HighNibble { .. } => Remedy::ThresholdPartition,
            Self::PreviousBlockPredicate(_) | Self::Alignment { .. } => Remedy::RestoreHistory,
            Self::FirstIteration => Remedy::PeelInitialization,
            Self::RemainingClass(_) => Remedy::TailTransition,
            Self::Lane(_) => Remedy::LaneMapping,
            Self::LookupIndex { .. } => Remedy::IndexPartition,
            Self::OverlapDirection => Remedy::DirectionalInvariant,
            Self::AddressDependent => Remedy::RestoreAddress,
            Self::DistinctContinuation => Remedy::DistinguishingSuffix,
            Self::ArbitraryCut => Remedy::ReachabilityAndIce,
            Self::BranchArm { .. } | Self::Phase(_) | Self::Carry { .. } | Self::Borrow { .. } => {
                Remedy::GuardPartition
            }
        }
    }
}

/// Recover the two perturbations in the probe's own group, not the absolute
/// coordinates reached by applying them at a nonzero base.
fn perturbations(probe: DifferentialProbe) -> [u128; 2] {
    let [base, x, y, _] = probe.points();
    [x, y].map(|p| match probe.algebra() {
        Algebra::Gf2 => p ^ base,
        Algebra::Modular => p.wrapping_sub(base) & probe.width().mask(),
    })
}

/// Derived from the *relationship* between perturbations, not a possibly
/// unrelated status flag at the end of one execution.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FailureSignature {
    pub residual: u128,
    pub carry_into: u128,
    pub borrow_into: u128,
    pub touches_extreme: bool,
    pub modular_prefix: Option<u32>,
}

impl FailureSignature {
    pub fn of(failure: &LawFailure) -> Self {
        let sample = failure.sample();
        let probe = sample.probe();
        let mask = probe.width().mask();
        let [x, y] = perturbations(probe);
        let points = probe.points();
        Self {
            residual: sample.residual(),
            carry_into: (x ^ y ^ x.wrapping_add(y)) & mask,
            borrow_into: (x ^ y ^ x.wrapping_sub(y)) & mask,
            // Zero is the fixed anchor of every untranslated law, not signal.
            touches_extreme: points[0] == mask || points[1..].iter().any(|&v| v == mask || v == 0),
            modular_prefix: sample.modular_prefix(),
        }
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RepairCost {
    pub expression: u32,
    pub splits: u32,
    pub proof: u32,
}

impl RepairCost {
    fn denominator(self) -> u128 {
        1 + u128::from(self.expression) + u128::from(self.splits) + u128::from(self.proof)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CorrelationError {
    WorkLimit,
    SampleMismatch,
}

/// Three disjoint masks per machine word. A bypassed lookup is unavailable,
/// not a lookup at index zero and not a negative observation.
pub struct FeatureColumn {
    pub feature: DiagnosticFeature,
    pub cost: RepairCost,
    samples: usize,
    masks: Vec<[u64; 3]>,
}

impl FeatureColumn {
    pub fn new(
        feature: DiagnosticFeature,
        cost: RepairCost,
        values: &[Option<bool>],
        max_samples: usize,
    ) -> Result<Self, CorrelationError> {
        if values.len() > max_samples || u32::try_from(values.len()).is_err() {
            return Err(CorrelationError::WorkLimit);
        }
        let mut masks = vec![[0; 3]; values.len().div_ceil(64)];
        for (i, &v) in values.iter().enumerate() {
            masks[i / 64][v.map_or(2, usize::from)] |= 1 << (i % 64);
        }
        Ok(Self {
            feature,
            cost,
            samples: values.len(),
            masks,
        })
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FeatureScore {
    pub feature: DiagnosticFeature,
    pub gain: u64,
    pub coverage: u32,
    pub cost: RepairCost,
}

impl FeatureScore {
    fn numerator(self) -> u128 {
        u128::from(self.gain) * u128::from(self.coverage)
    }
}

/// Gain is `left * right - same`: all known cross-partition pairs minus
/// same-category pairs that also cross the partition. With two categories
/// this takes O(features * ceil(samples / 64)) packed intersections after setup.
/// The common denominator `samples` in the coverage fraction cancels.
pub fn rank_features(
    categories: &[u32],
    columns: &[FeatureColumn],
    mut work: usize,
) -> Result<Vec<FeatureScore>, CorrelationError> {
    let mut charge = |n| {
        work = work.checked_sub(n).ok_or(CorrelationError::WorkLimit)?;
        Ok(())
    };
    charge(categories.len())?;
    charge(columns.len())?;
    if u32::try_from(categories.len()).is_err() {
        return Err(CorrelationError::WorkLimit);
    }
    if columns.iter().any(|c| c.samples != categories.len()) {
        return Err(CorrelationError::SampleMismatch);
    }
    let words = categories.len().div_ceil(64);
    let mut outcomes = BTreeMap::<u32, Vec<u64>>::new();
    for (i, &category) in categories.iter().enumerate() {
        let mask = match outcomes.entry(category) {
            std::collections::btree_map::Entry::Occupied(entry) => entry.into_mut(),
            std::collections::btree_map::Entry::Vacant(entry) => {
                charge(words)?;
                entry.insert(vec![0; words])
            }
        };
        mask[i / 64] |= 1 << (i % 64);
    }
    let ops = words
        .checked_mul(outcomes.len())
        .and_then(|n| n.checked_mul(columns.len()))
        .ok_or(CorrelationError::WorkLimit)?;
    charge(ops)?;
    let mut scores = Vec::with_capacity(columns.len());
    for column in columns {
        let (mut left, mut right, mut same) = (0u64, 0u64, 0u64);
        for mask in outcomes.values() {
            let (mut a, mut b) = (0u64, 0u64);
            for (&bits, &[no, yes, _]) in mask.iter().zip(&column.masks) {
                a += u64::from((bits & no).count_ones());
                b += u64::from((bits & yes).count_ones());
            }
            left += a;
            right += b;
            same += a * b;
        }
        // Both totals are bounded by the validated u32 population.
        scores.push(FeatureScore {
            feature: column.feature,
            gain: left * right - same,
            coverage: (left + right) as u32,
            cost: column.cost,
        });
    }
    scores.sort_unstable_by(|a, b| {
        let left = a.numerator().saturating_mul(b.cost.denominator());
        let right = b.numerator().saturating_mul(a.cost.denominator());
        right.cmp(&left).then_with(|| a.feature.cmp(&b.feature))
    });
    Ok(scores)
}

/// Intervene only below `bit` in the two perturbations. Validate both
/// tuples before evaluating either so a missing control cannot look positive.
pub fn toggle_carry(
    probe: DifferentialProbe,
    bit: u8,
    region: impl Fn(u128) -> bool,
    mut eval: impl FnMut(u128) -> u128,
) -> Option<[LawSample; 2]> {
    if bit == 0 || bit >= probe.width().bits() {
        return None;
    }
    let low = (1u128 << bit) - 1;
    let base = probe.points()[0];
    let [x, y] = perturbations(probe);
    let controls = [0, 1].map(|v| {
        let (a, b) = (x | low, (y & !low) | v);
        match probe.algebra() {
            Algebra::Gf2 => DifferentialProbe::second_difference(probe.width(), base, a, b),
            Algebra::Modular => DifferentialProbe::translated(
                Algebra::Modular,
                probe.width(),
                base,
                base.wrapping_add(a),
                base.wrapping_add(b),
            ),
        }
    });
    if !controls.iter().flat_map(|p| p.points()).all(region) {
        return None;
    }
    Some([
        controls[0].sample(|_| true, &mut eval)?,
        controls[1].sample(|_| true, eval)?,
    ])
}

/// A translated regional identity never implicitly introduces global zero.
pub fn regional_sample(
    algebra: Algebra,
    width: WordWidth,
    points: [u128; 3],
    region: impl Fn(u128) -> bool,
    eval: impl FnMut(u128) -> u128,
) -> Option<LawSample> {
    let [base, x, y] = points;
    DifferentialProbe::translated(algebra, width, base, x, y).sample(region, eval)
}

/// Move an unchanged neighborhood through a fixed logical block, keeping the
/// same padding and allocation for all interventions.
pub fn slide_boundary(
    payload: &[u8],
    offsets: &[usize],
    length: usize,
    padding: u8,
    work: usize,
    mut visit: impl FnMut(usize, &[u8]),
) -> Result<(), CorrelationError> {
    if offsets.is_empty() {
        return Ok(());
    }
    let cost = length
        .checked_add(1)
        .and_then(|n| n.checked_mul(offsets.len()))
        .ok_or(CorrelationError::WorkLimit)?;
    if cost > work || length > isize::MAX as usize {
        return Err(CorrelationError::WorkLimit);
    }
    if offsets
        .iter()
        .any(|&i| i > length || payload.len() > length - i)
    {
        return Err(CorrelationError::SampleMismatch);
    }
    let mut word = Vec::new();
    word.try_reserve_exact(length)
        .map_err(|_| CorrelationError::WorkLimit)?;
    word.resize(length, padding);
    for &offset in offsets {
        word.fill(padding);
        word[offset..offset + payload.len()].copy_from_slice(payload);
        visit(offset, &word);
    }
    Ok(())
}
