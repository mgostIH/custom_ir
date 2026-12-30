//! Bounded observational probes for sufficient block summaries (§4d.6).
//! `combine(left, right)` always means left *then* right. Summaries themselves
//! need not be canonical: compare actions, including any indexed effects.
use std::{
    cell::RefCell,
    collections::BTreeSet,
    sync::{Arc, LazyLock},
};

use super::{CandidateDfa, StateId};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Decline {
    MissingOffset,
    ObservableEffects,
    OrderSensitiveArithmetic,
    UnboundedSummary,
    UnestablishedDomain,
    InvalidSummary,
    LengthOverflow,
    StateLimit,
    TransformationLimit,
    WorkLimit,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ActionError {
    Declined(Decline),
    Identity,
    Singleton(usize),
    Split(usize),
    Association(usize, usize),
    Effect(usize),
}

impl From<Decline> for ActionError {
    fn from(reason: Decline) -> Self {
        Self::Declined(reason)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ActionProbe {
    pub splits: usize,
    pub noncommuting_split: Option<usize>,
}

/// Before probing, decline shapes whose missing coordinates, effects, or
/// arithmetic already preclude compositional reasoning. None of the following
/// conditions may be inferred away just because concrete probes happened to pass.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ActionRestrictions {
    pub missing_offset: bool,
    pub unmodeled_effects: bool,
    pub order_sensitive_arithmetic: bool,
    pub unbounded_summary: bool,
    pub requires_unestablished_domain: bool,
}

impl ActionRestrictions {
    pub fn check(self) -> Result<(), Decline> {
        if self.missing_offset {
            Err(Decline::MissingOffset)
        } else if self.unmodeled_effects {
            Err(Decline::ObservableEffects)
        } else if self.order_sensitive_arithmetic {
            Err(Decline::OrderSensitiveArithmetic)
        } else if self.unbounded_summary {
            Err(Decline::UnboundedSummary)
        } else if self.requires_unestablished_domain {
            Err(Decline::UnestablishedDomain)
        } else {
            Ok(())
        }
    }
}

pub trait SummaryAction {
    type Symbol: Copy;
    type State: Copy + Eq;
    type Summary;
    /// Reference observation contract, independent of the candidate's optional
    /// emission lookup: either emit every post-step accumulator or none.
    const EMITS_PREFIX: bool;

    fn restrictions(&self) -> ActionRestrictions {
        ActionRestrictions::default()
    }

    fn identity(&self) -> Self::Summary;
    fn singleton(&self, symbol: Self::Symbol) -> Result<Self::Summary, Decline>;
    fn combine(
        &self,
        first: &Self::Summary,
        second: &Self::Summary,
    ) -> Result<Self::Summary, Decline>;
    fn apply(&self, summary: &Self::Summary, incoming: Self::State)
    -> Result<Self::State, Decline>;
    /// Independent reference transition, not defined by candidate composition.
    fn step(&self, state: Self::State, symbol: Self::Symbol) -> Result<Self::State, Decline>;

    fn summarize(&self, block: &[Self::Symbol]) -> Result<Self::Summary, Decline> {
        block.iter().try_fold(self.identity(), |s, &b| {
            self.combine(&s, &self.singleton(b)?)
        })
    }

    /// None means this action has no observable intermediate output.
    fn emission(
        &self,
        _summary: &Self::Summary,
        _incoming: Self::State,
        _index: usize,
    ) -> Option<Self::State> {
        None
    }

    /// Maximum number of coordinates touched by one summary operation.
    fn coordinates(&self, _length: usize) -> Result<usize, Decline> {
        Ok(1)
    }
}

/// One linear-size experiment, not an enumeration of all decompositions.
/// Reserve for all selected splits, three-way decompositions and replay before
/// touching the input or constructing an all-start-state transformation.
pub fn probe_action<A: SummaryAction>(
    action: &A,
    block: &[A::Symbol],
    incoming: A::State,
    work: usize,
) -> Result<ActionProbe, ActionError> {
    action.restrictions().check()?;
    let n = block.len();
    let coordinates = action.coordinates(n)?.max(1);
    let required = n
        .checked_add(1)
        .and_then(|v| v.checked_mul(256))
        .and_then(|v| v.checked_mul(coordinates))
        .ok_or(Decline::WorkLimit)?;
    if required > work {
        return Err(Decline::WorkLimit.into());
    }
    let identity = action.identity();
    let whole = action.summarize(block)?;
    let result = action.apply(&whole, incoming)?;
    if action.apply(&identity, incoming)? != incoming
        || action.apply(&action.summarize(&[])?, incoming)? != incoming
        || action.apply(&action.combine(&identity, &whole)?, incoming)? != result
        || action.apply(&action.combine(&whole, &identity)?, incoming)? != result
    {
        return Err(ActionError::Identity);
    }
    let mut state = incoming;
    for (i, &symbol) in block.iter().enumerate() {
        let next = action.step(state, symbol)?;
        if action.apply(&action.singleton(symbol)?, state)? != next {
            return Err(ActionError::Singleton(i));
        }
        if action.emission(&whole, incoming, i) != A::EMITS_PREFIX.then_some(next) {
            return Err(ActionError::Effect(i));
        }
        state = next;
    }
    let mut report = ActionProbe {
        splits: 0,
        noncommuting_split: None,
    };
    let cuts = [0, 1, n / 2, 15, 16, 17, n.saturating_sub(1), n];
    for (index, &i) in cuts.iter().enumerate() {
        if i > n || cuts[..index].contains(&i) {
            continue;
        }
        let left = action.summarize(&block[..i])?;
        let right = action.summarize(&block[i..])?;
        let joined = action.combine(&left, &right)?;
        let after_left = action.apply(&left, incoming)?;
        if action.apply(&joined, incoming)? != result
            || action.apply(&right, after_left)? != result
            || result != state
        {
            return Err(ActionError::Split(i));
        }
        let reversed = action.combine(&right, &left)?;
        if action.apply(&reversed, incoming)? != result {
            report.noncommuting_split.get_or_insert(i);
        }
        let j = i + (n - i) / 2;
        let middle = action.summarize(&block[i..j])?;
        let last = action.summarize(&block[j..])?;
        let first_group = action.combine(&action.combine(&left, &middle)?, &last)?;
        let last_group = action.combine(&left, &action.combine(&middle, &last)?)?;
        if action.apply(&first_group, incoming)? != result
            || action.apply(&last_group, incoming)? != result
        {
            return Err(ActionError::Association(i, j));
        }
        for k in 0..n {
            let expected = action.emission(&whole, incoming, k);
            let split = if k < i {
                action.emission(&left, incoming, k)
            } else {
                action.emission(&right, after_left, k - i)
            };
            if expected != split
                || expected != action.emission(&joined, incoming, k)
                || expected != action.emission(&first_group, incoming, k)
                || expected != action.emission(&last_group, incoming, k)
            {
                return Err(ActionError::Effect(k));
            }
            if expected != action.emission(&reversed, incoming, k) {
                report.noncommuting_split.get_or_insert(i);
            }
        }
        report.splits += 1;
    }
    Ok(report)
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct CrcSummary {
    pub len: u64,
    pub raw_zero: u32,
}

pub struct Crc32c;

fn crc_step(mut crc: u32, byte: u8) -> u32 {
    crc ^= u32::from(byte);
    for _ in 0..8 {
        crc = (crc >> 1) ^ (0x82f6_3b78 & 0u32.wrapping_sub(crc & 1));
    }
    crc
}

fn linear(columns: &[u32; 32], mut bits: u32) -> u32 {
    let mut result = 0;
    while bits != 0 {
        result ^= columns[bits.trailing_zeros() as usize];
        bits &= bits - 1;
    }
    result
}

/// T^(2^i) for one zero byte T. Even a declared length of u64::MAX takes
/// at most 64 applications, never a loop over the numerical length.
static CRC_POWERS: LazyLock<[[u32; 32]; 64]> = LazyLock::new(|| {
    let mut table = [[0; 32]; 64];
    table[0] = std::array::from_fn(|i| crc_step(1 << i, 0));
    for i in 1..64 {
        table[i] = table[i - 1].map(|column| linear(&table[i - 1], column));
    }
    table
});

impl SummaryAction for Crc32c {
    type Symbol = u8;
    type State = u32;
    type Summary = CrcSummary;
    const EMITS_PREFIX: bool = false;

    fn identity(&self) -> CrcSummary {
        CrcSummary {
            len: 0,
            raw_zero: 0,
        }
    }
    fn singleton(&self, byte: u8) -> Result<CrcSummary, Decline> {
        Ok(CrcSummary {
            len: 1,
            raw_zero: crc_step(0, byte),
        })
    }
    fn summarize(&self, block: &[u8]) -> Result<CrcSummary, Decline> {
        Ok(CrcSummary {
            len: u64::try_from(block.len()).map_err(|_| Decline::LengthOverflow)?,
            raw_zero: block.iter().copied().fold(0, crc_step),
        })
    }
    fn combine(&self, a: &CrcSummary, b: &CrcSummary) -> Result<CrcSummary, Decline> {
        Ok(CrcSummary {
            len: a.len.checked_add(b.len).ok_or(Decline::LengthOverflow)?,
            raw_zero: self.apply(b, a.raw_zero)?,
        })
    }
    fn apply(&self, summary: &CrcSummary, mut state: u32) -> Result<u32, Decline> {
        let mut len = summary.len;
        while len != 0 {
            state = linear(&CRC_POWERS[len.trailing_zeros() as usize], state);
            len &= len - 1;
        }
        Ok(state ^ summary.raw_zero)
    }
    fn step(&self, state: u32, byte: u8) -> Result<u32, Decline> {
        Ok(crc_step(state, byte))
    }
}

/// Only observed blocks are interned. No closure under composition is built.
pub struct DfaAction<'a> {
    dfa: &'a CandidateDfa,
    limit: usize,
    observed: RefCell<BTreeSet<Arc<[StateId]>>>,
}

impl<'a> DfaAction<'a> {
    pub fn new(
        dfa: &'a CandidateDfa,
        max_states: usize,
        max_transformations: usize,
    ) -> Result<Self, Decline> {
        let m = dfa.state_count();
        if m > max_states || u32::try_from(m).is_err() {
            return Err(Decline::StateLimit);
        }
        if dfa.initial.0 as usize >= m
            || dfa.accepting.len() != m
            || dfa.transitions.iter().flatten().any(|q| q.0 as usize >= m)
        {
            return Err(Decline::InvalidSummary);
        }
        Ok(Self {
            dfa,
            limit: max_transformations,
            observed: RefCell::new(BTreeSet::new()),
        })
    }

    pub fn retained(&self) -> usize {
        self.observed.borrow().len()
    }
}

impl SummaryAction for DfaAction<'_> {
    type Symbol = u8;
    type State = StateId;
    type Summary = Arc<[StateId]>;
    const EMITS_PREFIX: bool = false;

    fn coordinates(&self, _: usize) -> Result<usize, Decline> {
        Ok(self.dfa.state_count())
    }
    fn identity(&self) -> Self::Summary {
        (0..self.dfa.state_count() as u32).map(StateId).collect()
    }
    fn singleton(&self, byte: u8) -> Result<Self::Summary, Decline> {
        Ok(self
            .dfa
            .transitions
            .iter()
            .map(|row| row[usize::from(byte)])
            .collect())
    }
    fn summarize(&self, block: &[u8]) -> Result<Self::Summary, Decline> {
        let mut next = self.identity();
        for state in Arc::make_mut(&mut next) {
            for &byte in block {
                *state = self.dfa.transitions[state.0 as usize][usize::from(byte)];
            }
        }
        let mut observed = self.observed.borrow_mut();
        if let Some(old) = observed.get(&next) {
            return Ok(Arc::clone(old));
        }
        if observed.len() >= self.limit {
            return Err(Decline::TransformationLimit);
        }
        observed.insert(Arc::clone(&next));
        Ok(next)
    }
    fn combine(&self, a: &Self::Summary, b: &Self::Summary) -> Result<Self::Summary, Decline> {
        if a.len() != self.dfa.state_count() || b.len() != self.dfa.state_count() {
            return Err(Decline::InvalidSummary);
        }
        a.iter().map(|&q| self.apply(b, q)).collect()
    }
    fn apply(&self, summary: &Self::Summary, q: StateId) -> Result<StateId, Decline> {
        let m = self.dfa.state_count();
        if summary.len() != m {
            return Err(Decline::InvalidSummary);
        }
        summary
            .get(q.0 as usize)
            .copied()
            .filter(|s| (s.0 as usize) < m)
            .ok_or(Decline::InvalidSummary)
    }
    fn step(&self, q: StateId, byte: u8) -> Result<StateId, Decline> {
        self.dfa
            .transitions
            .get(q.0 as usize)
            .map(|row| row[usize::from(byte)])
            .ok_or(Decline::InvalidSummary)
    }
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct FirstDifference {
    pub len: u64,
    pub first: Option<(u64, u8, u8)>,
}

impl FirstDifference {
    pub fn valid(self) -> bool {
        self.first.is_none_or(|(i, a, b)| i < self.len && a != b)
    }

    pub fn difference(self) -> i32 {
        self.first
            .map_or(0, |(_, a, b)| i32::from(a) - i32::from(b))
    }
}

pub struct Memcmp;

impl SummaryAction for Memcmp {
    type Symbol = (u8, u8);
    type Summary = FirstDifference;
    const EMITS_PREFIX: bool = false;
    type State = FirstDifference;

    fn identity(&self) -> FirstDifference {
        FirstDifference::default()
    }
    fn singleton(&self, (a, b): (u8, u8)) -> Result<FirstDifference, Decline> {
        Ok(FirstDifference {
            len: 1,
            first: (a != b).then_some((0, a, b)),
        })
    }
    fn combine(
        &self,
        a: &FirstDifference,
        b: &FirstDifference,
    ) -> Result<FirstDifference, Decline> {
        if !a.valid() || !b.valid() {
            return Err(Decline::InvalidSummary);
        }
        let len = a.len.checked_add(b.len).ok_or(Decline::LengthOverflow)?;
        // i < b.len and the checked sum above bound the translated index.
        let first = a
            .first
            .or_else(|| b.first.map(|(i, x, y)| (a.len + i, x, y)));
        Ok(FirstDifference { len, first })
    }
    fn apply(
        &self,
        s: &FirstDifference,
        incoming: FirstDifference,
    ) -> Result<FirstDifference, Decline> {
        self.combine(&incoming, s)
    }
    fn step(
        &self,
        mut state: FirstDifference,
        (a, b): (u8, u8),
    ) -> Result<FirstDifference, Decline> {
        if a != b && state.first.is_none() {
            state.first = Some((state.len, a, b));
        }
        state.len = state.len.checked_add(1).ok_or(Decline::LengthOverflow)?;
        Ok(state)
    }
}

/// Concrete local prefix actions only, bounded by the fixed vector width.
/// The aggregate alone would miss differences in intermediate emissions.
pub struct PrefixScan {
    pub lanes: u16,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScanSummary(Box<[u64]>);

impl ScanSummary {
    fn total(&self) -> u64 {
        self.0.last().copied().unwrap_or(0)
    }
}

impl SummaryAction for PrefixScan {
    type Symbol = u64;
    type State = u64;
    type Summary = ScanSummary;
    const EMITS_PREFIX: bool = true;

    fn coordinates(&self, n: usize) -> Result<usize, Decline> {
        if n > usize::from(self.lanes) {
            return Err(Decline::UnboundedSummary);
        }
        Ok(n)
    }
    fn identity(&self) -> ScanSummary {
        ScanSummary(Box::new([]))
    }
    fn singleton(&self, value: u64) -> Result<ScanSummary, Decline> {
        self.coordinates(1)?;
        Ok(ScanSummary(Box::from([value])))
    }
    fn summarize(&self, block: &[u64]) -> Result<ScanSummary, Decline> {
        self.coordinates(block.len())?;
        let mut acc = 0u64;
        Ok(ScanSummary(
            block
                .iter()
                .map(|&v| {
                    acc = acc.wrapping_add(v);
                    acc
                })
                .collect(),
        ))
    }
    fn combine(&self, a: &ScanSummary, b: &ScanSummary) -> Result<ScanSummary, Decline> {
        self.coordinates(
            a.0.len()
                .checked_add(b.0.len())
                .ok_or(Decline::LengthOverflow)?,
        )?;
        Ok(ScanSummary(
            a.0.iter()
                .copied()
                .chain(b.0.iter().map(|&v| a.total().wrapping_add(v)))
                .collect(),
        ))
    }
    fn apply(&self, summary: &ScanSummary, incoming: u64) -> Result<u64, Decline> {
        self.coordinates(summary.0.len())?;
        Ok(incoming.wrapping_add(summary.total()))
    }
    fn step(&self, state: u64, symbol: u64) -> Result<u64, Decline> {
        Ok(state.wrapping_add(symbol))
    }
    fn emission(&self, summary: &ScanSummary, incoming: u64, index: usize) -> Option<u64> {
        summary.0.get(index).map(|v| incoming.wrapping_add(*v))
    }
}
