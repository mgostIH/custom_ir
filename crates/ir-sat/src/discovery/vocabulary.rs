//! Stage 3 bounded predicate grammar widening (`G0..G5`) with deterministic
//! sample-signature bucketing (§4a.10, §5.18).
//!
//! Sample equivalence is strictly a discovery-space reduction: it never
//! authorizes replacing one predicate by another in a theorem. Retaining
//! bounded representatives per signature bucket and re-splitting when a new
//! counterexample arrives keeps search bounded and reversible.

use std::collections::{BTreeMap, BTreeSet};

use super::ice::{BitSet, ConcretePoint};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum GrammarTier {
    /// Existing experiment bits and direct byte equality tests.
    G0 = 0,
    /// Extracted bytes, bit masks, zero/nonzero tests, and nibbles.
    G1 = 1,
    /// Unsigned threshold and interval predicates.
    G2 = 2,
    /// Adjacent-lane and previous-block relationships.
    G3 = 3,
    /// Short Boolean combinations over retained atoms.
    G4 = 4,
    /// Small bounded expression DAG shapes.
    G5 = 5,
}

pub const MAX_EXPR_DEPTH: usize = 32;

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum PredicateExpr {
    /// G0: exact byte equality on `machine[slot]`.
    ByteEq { slot: usize, value: u8 },
    /// G0: import/experiment flag bit.
    ImportBit { bit: usize },
    /// G1: `machine[slot] == 0`.
    ByteZero { slot: usize },
    /// G1: `(machine[slot] & mask) != 0`.
    ByteMaskNonZero { slot: usize, mask: u8 },
    /// G1: `(machine[slot] >> 4) == nibble`.
    HighNibbleEq { slot: usize, nibble: u8 },
    /// G1: `(machine[slot] & 0x0f) == nibble`.
    LowNibbleEq { slot: usize, nibble: u8 },
    /// G2: `machine[slot] >= threshold` (unsigned).
    ByteGe { slot: usize, threshold: u8 },
    /// G2: `lo <= machine[slot] && machine[slot] <= hi` (unsigned).
    ByteRange { slot: usize, lo: u8, hi: u8 },
    /// G3: `machine[a] == machine[b]`.
    SlotsEq { a: usize, b: usize },
    /// G3: `machine[a] < machine[b]` (unsigned).
    SlotsLt { a: usize, b: usize },
    /// G4: negation of a boxed sub-expression.
    Not(Box<PredicateExpr>),
    /// G4: conjunction of two boxed sub-expressions.
    And(Box<PredicateExpr>, Box<PredicateExpr>),
    /// G4: disjunction of two boxed sub-expressions.
    Or(Box<PredicateExpr>, Box<PredicateExpr>),
    /// G5: `((machine[a] ^ machine[b]) & mask) != 0`.
    XorMaskNonZero { a: usize, b: usize, mask: u8 },
    /// G5: `lo <= (machine[slot] & mask) && (machine[slot] & mask) <= hi`.
    MaskedRange {
        slot: usize,
        mask: u8,
        lo: u8,
        hi: u8,
    },
}

impl std::hash::Hash for PredicateExpr {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        // Iterative traversal matching `mix_hash` so deeply nested public
        // expressions never overflow the call stack.
        let mut stack: Vec<&PredicateExpr> = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                Self::ByteEq { slot, value } => {
                    state.write_u8(1);
                    state.write_usize(*slot);
                    state.write_u8(*value);
                }
                Self::ImportBit { bit } => {
                    state.write_u8(2);
                    state.write_usize(*bit);
                }
                Self::ByteZero { slot } => {
                    state.write_u8(3);
                    state.write_usize(*slot);
                }
                Self::ByteMaskNonZero { slot, mask } => {
                    state.write_u8(4);
                    state.write_usize(*slot);
                    state.write_u8(*mask);
                }
                Self::HighNibbleEq { slot, nibble } => {
                    state.write_u8(5);
                    state.write_usize(*slot);
                    state.write_u8(*nibble);
                }
                Self::LowNibbleEq { slot, nibble } => {
                    state.write_u8(6);
                    state.write_usize(*slot);
                    state.write_u8(*nibble);
                }
                Self::ByteGe { slot, threshold } => {
                    state.write_u8(7);
                    state.write_usize(*slot);
                    state.write_u8(*threshold);
                }
                Self::ByteRange { slot, lo, hi } => {
                    state.write_u8(8);
                    state.write_usize(*slot);
                    state.write_u8(*lo);
                    state.write_u8(*hi);
                }
                Self::SlotsEq { a, b } => {
                    state.write_u8(9);
                    state.write_usize(*a);
                    state.write_usize(*b);
                }
                Self::SlotsLt { a, b } => {
                    state.write_u8(10);
                    state.write_usize(*a);
                    state.write_usize(*b);
                }
                Self::Not(inner) => {
                    state.write_u8(11);
                    stack.push(inner);
                }
                Self::And(a, b) => {
                    state.write_u8(12);
                    stack.push(b);
                    stack.push(a);
                }
                Self::Or(a, b) => {
                    state.write_u8(13);
                    stack.push(b);
                    stack.push(a);
                }
                Self::XorMaskNonZero { a, b, mask } => {
                    state.write_u8(14);
                    state.write_usize(*a);
                    state.write_usize(*b);
                    state.write_u8(*mask);
                }
                Self::MaskedRange { slot, mask, lo, hi } => {
                    state.write_u8(15);
                    state.write_usize(*slot);
                    state.write_u8(*mask);
                    state.write_u8(*lo);
                    state.write_u8(*hi);
                }
            }
        }
    }
}

impl Drop for PredicateExpr {
    fn drop(&mut self) {
        // Iterative teardown so dropping a deeply nested caller-supplied tree
        // never overflows the stack.
        let mut stack: Vec<PredicateExpr> = Vec::new();
        let take_children = |node: &mut PredicateExpr, stack: &mut Vec<PredicateExpr>| match node {
            PredicateExpr::Not(inner) => {
                let dummy = PredicateExpr::ByteZero { slot: 0 };
                stack.push(std::mem::replace(inner.as_mut(), dummy));
            }
            PredicateExpr::And(a, b) | PredicateExpr::Or(a, b) => {
                stack.push(std::mem::replace(a.as_mut(), PredicateExpr::ByteZero { slot: 0 }));
                stack.push(std::mem::replace(b.as_mut(), PredicateExpr::ByteZero { slot: 0 }));
            }
            PredicateExpr::ByteEq { .. }
            | PredicateExpr::ImportBit { .. }
            | PredicateExpr::ByteZero { .. }
            | PredicateExpr::ByteMaskNonZero { .. }
            | PredicateExpr::HighNibbleEq { .. }
            | PredicateExpr::LowNibbleEq { .. }
            | PredicateExpr::ByteGe { .. }
            | PredicateExpr::ByteRange { .. }
            | PredicateExpr::SlotsEq { .. }
            | PredicateExpr::SlotsLt { .. }
            | PredicateExpr::XorMaskNonZero { .. }
            | PredicateExpr::MaskedRange { .. } => {}
        };
        take_children(self, &mut stack);
        while let Some(mut node) = stack.pop() {
            take_children(&mut node, &mut stack);
        }
    }
}

impl PredicateExpr {
    pub fn tier(&self) -> GrammarTier {
        match self {
            Self::ByteEq { .. } | Self::ImportBit { .. } => GrammarTier::G0,
            Self::ByteZero { .. }
            | Self::ByteMaskNonZero { .. }
            | Self::HighNibbleEq { .. }
            | Self::LowNibbleEq { .. } => GrammarTier::G1,
            Self::ByteGe { .. } | Self::ByteRange { .. } => GrammarTier::G2,
            Self::SlotsEq { .. } | Self::SlotsLt { .. } => GrammarTier::G3,
            Self::Not(_) | Self::And(_, _) | Self::Or(_, _) => GrammarTier::G4,
            Self::XorMaskNonZero { .. } | Self::MaskedRange { .. } => GrammarTier::G5,
        }
    }

    /// Iterative cost computation so untrusted deep boxed expressions cannot
    /// overflow the stack.
    pub fn node_cost(&self) -> usize {
        let mut total = 0usize;
        let mut stack: Vec<&PredicateExpr> = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                Self::ByteEq { .. }
                | Self::ImportBit { .. }
                | Self::ByteZero { .. }
                | Self::ByteMaskNonZero { .. }
                | Self::HighNibbleEq { .. }
                | Self::LowNibbleEq { .. }
                | Self::ByteGe { .. }
                | Self::ByteRange { .. }
                | Self::SlotsEq { .. }
                | Self::SlotsLt { .. } => total = total.saturating_add(1),
                Self::Not(inner) => {
                    total = total.saturating_add(1);
                    stack.push(inner);
                }
                Self::And(a, b) | Self::Or(a, b) => {
                    total = total.saturating_add(1);
                    stack.push(a);
                    stack.push(b);
                }
                Self::XorMaskNonZero { .. } | Self::MaskedRange { .. } => {
                    total = total.saturating_add(2);
                }
            }
        }
        total
    }

    /// Iterative structural FNV-1a mix (no recursive `Debug` formatting).
    pub(crate) fn mix_hash(&self, h: &mut u64) {
        let mix_u8 = |h: &mut u64, b: u8| {
            *h ^= u64::from(b);
            *h = h.wrapping_mul(0x0100_0000_01b3);
        };
        let mix_u64 = |h: &mut u64, v: u64| {
            for b in v.to_le_bytes() {
                mix_u8(h, b);
            }
        };
        let mut stack: Vec<&PredicateExpr> = vec![self];
        while let Some(node) = stack.pop() {
            match node {
                Self::ByteEq { slot, value } => {
                    mix_u8(h, 1);
                    mix_u64(h, *slot as u64);
                    mix_u8(h, *value);
                }
                Self::ImportBit { bit } => {
                    mix_u8(h, 2);
                    mix_u64(h, *bit as u64);
                }
                Self::ByteZero { slot } => {
                    mix_u8(h, 3);
                    mix_u64(h, *slot as u64);
                }
                Self::ByteMaskNonZero { slot, mask } => {
                    mix_u8(h, 4);
                    mix_u64(h, *slot as u64);
                    mix_u8(h, *mask);
                }
                Self::HighNibbleEq { slot, nibble } => {
                    mix_u8(h, 5);
                    mix_u64(h, *slot as u64);
                    mix_u8(h, *nibble);
                }
                Self::LowNibbleEq { slot, nibble } => {
                    mix_u8(h, 6);
                    mix_u64(h, *slot as u64);
                    mix_u8(h, *nibble);
                }
                Self::ByteGe { slot, threshold } => {
                    mix_u8(h, 7);
                    mix_u64(h, *slot as u64);
                    mix_u8(h, *threshold);
                }
                Self::ByteRange { slot, lo, hi } => {
                    mix_u8(h, 8);
                    mix_u64(h, *slot as u64);
                    mix_u8(h, *lo);
                    mix_u8(h, *hi);
                }
                Self::SlotsEq { a, b } => {
                    mix_u8(h, 9);
                    mix_u64(h, *a as u64);
                    mix_u64(h, *b as u64);
                }
                Self::SlotsLt { a, b } => {
                    mix_u8(h, 10);
                    mix_u64(h, *a as u64);
                    mix_u64(h, *b as u64);
                }
                Self::Not(inner) => {
                    mix_u8(h, 11);
                    stack.push(inner);
                }
                Self::And(a, b) => {
                    mix_u8(h, 12);
                    stack.push(b);
                    stack.push(a);
                }
                Self::Or(a, b) => {
                    mix_u8(h, 13);
                    stack.push(b);
                    stack.push(a);
                }
                Self::XorMaskNonZero { a, b, mask } => {
                    mix_u8(h, 14);
                    mix_u64(h, *a as u64);
                    mix_u64(h, *b as u64);
                    mix_u8(h, *mask);
                }
                Self::MaskedRange { slot, mask, lo, hi } => {
                    mix_u8(h, 15);
                    mix_u64(h, *slot as u64);
                    mix_u8(h, *mask);
                    mix_u8(h, *lo);
                    mix_u8(h, *hi);
                }
            }
        }
    }

    /// Iterative bounded depth + node-visit check returning `Some((depth, nodes))`
    /// or `None` if inspecting the expression would exceed `max_nodes`.
    pub fn depth_and_cost_bounded(&self, max_nodes: usize) -> Option<(usize, usize)> {
        let mut max_depth = 0usize;
        let mut visits = 0usize;
        let mut stack: Vec<(&PredicateExpr, usize)> = vec![(self, 1)];
        while let Some((node, d)) = stack.pop() {
            visits = visits.checked_add(1)?;
            if visits > max_nodes {
                return None;
            }
            if d > max_depth {
                max_depth = d;
            }
            match node {
                Self::ByteEq { .. }
                | Self::ImportBit { .. }
                | Self::ByteZero { .. }
                | Self::ByteMaskNonZero { .. }
                | Self::HighNibbleEq { .. }
                | Self::LowNibbleEq { .. }
                | Self::ByteGe { .. }
                | Self::ByteRange { .. }
                | Self::SlotsEq { .. }
                | Self::SlotsLt { .. }
                | Self::XorMaskNonZero { .. }
                | Self::MaskedRange { .. } => {}
                Self::Not(inner) => stack.push((inner, d.saturating_add(1))),
                Self::And(a, b) | Self::Or(a, b) => {
                    stack.push((a, d.saturating_add(1)));
                    stack.push((b, d.saturating_add(1)));
                }
            }
        }
        Some((max_depth, visits))
    }

    /// Iterative depth check so untrusted caller-supplied boxed expressions
    /// cannot overflow the stack.
    pub fn depth(&self) -> usize {
        let mut max_depth = 0usize;
        let mut stack: Vec<(&PredicateExpr, usize)> = vec![(self, 1)];
        while let Some((node, d)) = stack.pop() {
            if d > max_depth {
                max_depth = d;
            }
            match node {
                Self::ByteEq { .. }
                | Self::ImportBit { .. }
                | Self::ByteZero { .. }
                | Self::ByteMaskNonZero { .. }
                | Self::HighNibbleEq { .. }
                | Self::LowNibbleEq { .. }
                | Self::ByteGe { .. }
                | Self::ByteRange { .. }
                | Self::SlotsEq { .. }
                | Self::SlotsLt { .. }
                | Self::XorMaskNonZero { .. }
                | Self::MaskedRange { .. } => {}
                Self::Not(inner) => stack.push((inner, d.saturating_add(1))),
                Self::And(a, b) | Self::Or(a, b) => {
                    stack.push((a, d.saturating_add(1)));
                    stack.push((b, d.saturating_add(1)));
                }
            }
        }
        max_depth
    }

    /// Total, iterative, panic-free evaluation over a concrete point.
    /// Out-of-bounds slots evaluate to `false`.
    pub fn eval_point(&self, point: &ConcretePoint) -> bool {
        let byte = |slot: usize| point.machine.get(slot).copied();
        enum Frame<'a> {
            Eval(&'a PredicateExpr),
            ApplyNot,
            ApplyAnd,
            ApplyOr,
        }
        let mut work = vec![Frame::Eval(self)];
        let mut vals: Vec<bool> = Vec::new();
        while let Some(frame) = work.pop() {
            match frame {
                Frame::ApplyNot => {
                    if let Some(v) = vals.pop() {
                        vals.push(!v);
                    }
                }
                Frame::ApplyAnd => {
                    if let (Some(b), Some(a)) = (vals.pop(), vals.pop()) {
                        vals.push(a && b);
                    }
                }
                Frame::ApplyOr => {
                    if let (Some(b), Some(a)) = (vals.pop(), vals.pop()) {
                        vals.push(a || b);
                    }
                }
                Frame::Eval(node) => match node {
                    Self::ByteEq { slot, value } => vals.push(byte(*slot) == Some(*value)),
                    Self::ImportBit { bit } => {
                        let byte_idx = *bit / 8;
                        let shift = *bit % 8;
                        vals.push(
                            point
                                .imports
                                .get(byte_idx)
                                .is_some_and(|b| (b >> shift) & 1 == 1),
                        );
                    }
                    Self::ByteZero { slot } => vals.push(byte(*slot) == Some(0)),
                    Self::ByteMaskNonZero { slot, mask } => {
                        vals.push(byte(*slot).is_some_and(|b| (b & *mask) != 0))
                    }
                    Self::HighNibbleEq { slot, nibble } => {
                        vals.push(byte(*slot).is_some_and(|b| (b >> 4) == *nibble))
                    }
                    Self::LowNibbleEq { slot, nibble } => {
                        vals.push(byte(*slot).is_some_and(|b| (b & 0x0f) == *nibble))
                    }
                    Self::ByteGe { slot, threshold } => {
                        vals.push(byte(*slot).is_some_and(|b| b >= *threshold))
                    }
                    Self::ByteRange { slot, lo, hi } => {
                        vals.push(byte(*slot).is_some_and(|b| b >= *lo && b <= *hi))
                    }
                    Self::SlotsEq { a, b } => vals.push(match (byte(*a), byte(*b)) {
                        (Some(x), Some(y)) => x == y,
                        _ => false,
                    }),
                    Self::SlotsLt { a, b } => vals.push(match (byte(*a), byte(*b)) {
                        (Some(x), Some(y)) => x < y,
                        _ => false,
                    }),
                    Self::Not(inner) => {
                        work.push(Frame::ApplyNot);
                        work.push(Frame::Eval(inner));
                    }
                    Self::And(a, b) => {
                        work.push(Frame::ApplyAnd);
                        work.push(Frame::Eval(b));
                        work.push(Frame::Eval(a));
                    }
                    Self::Or(a, b) => {
                        work.push(Frame::ApplyOr);
                        work.push(Frame::Eval(b));
                        work.push(Frame::Eval(a));
                    }
                    Self::XorMaskNonZero { a, b, mask } => {
                        vals.push(match (byte(*a), byte(*b)) {
                            (Some(x), Some(y)) => ((x ^ y) & *mask) != 0,
                            _ => false,
                        })
                    }
                    Self::MaskedRange { slot, mask, lo, hi } => {
                        vals.push(byte(*slot).is_some_and(|b| {
                            let v = b & *mask;
                            v >= *lo && v <= *hi
                        }))
                    }
                },
            }
        }
        vals.pop().unwrap_or(false)
    }

    pub fn eval_all(&self, points: &[ConcretePoint]) -> BitSet {
        let mut bs = BitSet::new(points.len(), false);
        for (i, pt) in points.iter().enumerate() {
            if self.eval_point(pt) {
                bs.set(i);
            }
        }
        bs
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct WideningLimits {
    pub max_tier: GrammarTier,
    pub max_slots: usize,
    pub max_import_bits: usize,
    pub max_candidates: usize,
    pub max_reps_per_signature: usize,
    pub max_combinator_atoms: usize,
}

impl Default for WideningLimits {
    fn default() -> Self {
        Self {
            max_tier: GrammarTier::G5,
            max_slots: 4,
            max_import_bits: 16,
            max_candidates: 2048,
            max_reps_per_signature: 2,
            max_combinator_atoms: 16,
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VocabularyCatalog {
    limits: WideningLimits,
    /// Sample-signature buckets mapping `(eval_bitset, node_cost)` to bounded
    /// retained representatives (discovery-space reduction only).
    buckets: BTreeMap<(BitSet, usize), Vec<PredicateExpr>>,
    candidates_seen: usize,
    truncated: bool,
    work_exhausted: bool,
}

impl VocabularyCatalog {
    pub fn new(limits: WideningLimits) -> Self {
        Self {
            limits,
            buckets: BTreeMap::new(),
            candidates_seen: 0,
            truncated: false,
            work_exhausted: false,
        }
    }

    pub fn limits(&self) -> WideningLimits {
        self.limits
    }

    pub fn candidates_seen(&self) -> usize {
        self.candidates_seen
    }

    pub fn is_truncated(&self) -> bool {
        self.truncated
    }

    pub fn work_exhausted(&self) -> bool {
        self.work_exhausted
    }

    pub fn retained_count(&self) -> usize {
        self.buckets.values().map(Vec::len).sum()
    }

    pub fn retained_ordered(&self) -> Vec<PredicateExpr> {
        let mut out: Vec<PredicateExpr> = self
            .buckets
            .values()
            .flat_map(|v| v.iter().cloned())
            .collect();
        out.sort_by(|a, b| {
            a.tier()
                .cmp(&b.tier())
                .then_with(|| a.node_cost().cmp(&b.node_cost()))
                .then_with(|| a.cmp(b))
        });
        out
    }

    /// Deterministically enumerates predicates from `G0` up to `limits.max_tier`
    /// under `limits.max_candidates` and deduplicates by sample signature.
    pub fn populate(&mut self, points: &[ConcretePoint], extra_byte_values: &[u8]) {
        let mut unlimited = usize::MAX;
        let _ = self.populate_with_work(points, extra_byte_values, &mut unlimited);
    }

    /// Same as [`Self::populate`], but charges enumeration, deduplication, and
    /// candidate evaluation work against `remaining_work`. Returns `false` if
    /// `remaining_work` was exhausted (setting `work_exhausted` and `truncated`).
    pub fn populate_with_work(
        &mut self,
        points: &[ConcretePoint],
        extra_byte_values: &[u8],
        remaining_work: &mut usize,
    ) -> bool {
        self.buckets.clear();
        self.candidates_seen = 0;
        self.truncated = false;
        self.work_exhausted = false;

        let mut atoms_for_g4 = Vec::new();
        let slots = self.limits.max_slots;

        // G0: Import bits and observed/extra byte equalities.
        for bit in 0..self.limits.max_import_bits {
            if !self.insert_candidate_with_work(
                PredicateExpr::ImportBit { bit },
                points,
                remaining_work,
            ) {
                return !self.work_exhausted;
            }
        }
        // Emit caller-supplied extra bytes in G0, checking candidate cap before
        // every deduplication insert. Observed sample bytes are emitted in a
        // trailing pass after `G1..max_tier` so appending new samples never
        // shifts earlier-tier separators past `max_candidates`.
        let mut seen_eq: BTreeSet<(usize, u8)> = BTreeSet::new();
        for slot in 0..slots {
            if !self.charge_work(remaining_work, 1) {
                return false;
            }
            for &value in extra_byte_values {
                if !self.charge_work(remaining_work, 1) {
                    return false;
                }
                if !seen_eq.insert((slot, value)) {
                    continue;
                }
                if self.candidates_seen >= self.limits.max_candidates {
                    self.truncated = true;
                    return true;
                }
                let expr = PredicateExpr::ByteEq { slot, value };
                if !self.insert_candidate_with_work(expr.clone(), points, remaining_work) {
                    return !self.work_exhausted;
                }
                // `seen_eq` already guarantees `(slot, value)` uniqueness in G0.
                if atoms_for_g4.len() < self.limits.max_combinator_atoms {
                    atoms_for_g4.push(expr);
                }
            }
        }

        if self.limits.max_tier >= GrammarTier::G1 {
            for slot in 0..slots {
                let zero = PredicateExpr::ByteZero { slot };
                if !self.insert_candidate_with_work(zero.clone(), points, remaining_work) {
                    return !self.work_exhausted;
                }
                if atoms_for_g4.len() < self.limits.max_combinator_atoms {
                    atoms_for_g4.push(zero);
                }
                for mask in [0x80u8, 0x40, 0x20, 0x10, 0x0f] {
                    let expr = PredicateExpr::ByteMaskNonZero { slot, mask };
                    if !self.insert_candidate_with_work(expr.clone(), points, remaining_work) {
                        return !self.work_exhausted;
                    }
                    if atoms_for_g4.len() < self.limits.max_combinator_atoms {
                        atoms_for_g4.push(expr);
                    }
                }
                for nibble in 0u8..=15 {
                    if !self.insert_candidate_with_work(
                        PredicateExpr::HighNibbleEq { slot, nibble },
                        points,
                        remaining_work,
                    ) {
                        return !self.work_exhausted;
                    }
                }
                for nibble in [0u8, 1, 2, 4, 8, 13, 15] {
                    if !self.insert_candidate_with_work(
                        PredicateExpr::LowNibbleEq { slot, nibble },
                        points,
                        remaining_work,
                    ) {
                        return !self.work_exhausted;
                    }
                }
            }
        }

        if self.limits.max_tier >= GrammarTier::G2 {
            let thresholds = [0x80u8, 0x90, 0xA0, 0xC0, 0xC2, 0xE0, 0xED, 0xF0, 0xF4, 0xF5];
            let ranges = [
                (0x00u8, 0x7Fu8),
                (0x80, 0x8F),
                (0x80, 0x9F),
                (0x80, 0xBF),
                (0x90, 0xBF),
                (0xA0, 0xBF),
                (0xC2, 0xDF),
                (0xE1, 0xEC),
                (0xF1, 0xF3),
            ];
            for slot in 0..slots {
                for &threshold in &thresholds {
                    if !self.insert_candidate_with_work(
                        PredicateExpr::ByteGe { slot, threshold },
                        points,
                        remaining_work,
                    ) {
                        return !self.work_exhausted;
                    }
                }
                for &(lo, hi) in &ranges {
                    let expr = PredicateExpr::ByteRange { slot, lo, hi };
                    if !self.insert_candidate_with_work(expr.clone(), points, remaining_work) {
                        return !self.work_exhausted;
                    }
                    if atoms_for_g4.len() < self.limits.max_combinator_atoms {
                        atoms_for_g4.push(expr);
                    }
                }
            }
        }

        if self.limits.max_tier >= GrammarTier::G3 {
            for a in 0..slots {
                for b in (a + 1)..slots {
                    if !self.insert_candidate_with_work(
                        PredicateExpr::SlotsEq { a, b },
                        points,
                        remaining_work,
                    ) {
                        return !self.work_exhausted;
                    }
                    if !self.insert_candidate_with_work(
                        PredicateExpr::SlotsLt { a, b },
                        points,
                        remaining_work,
                    ) {
                        return !self.work_exhausted;
                    }
                }
            }
        }

        if self.limits.max_tier >= GrammarTier::G4 {
            for atom in &atoms_for_g4 {
                if !self.insert_candidate_with_work(
                    PredicateExpr::Not(Box::new(atom.clone())),
                    points,
                    remaining_work,
                ) {
                    return !self.work_exhausted;
                }
            }
            for i in 0..atoms_for_g4.len() {
                for j in (i + 1)..atoms_for_g4.len() {
                    if !self.insert_candidate_with_work(
                        PredicateExpr::And(
                            Box::new(atoms_for_g4[i].clone()),
                            Box::new(atoms_for_g4[j].clone()),
                        ),
                        points,
                        remaining_work,
                    ) {
                        return !self.work_exhausted;
                    }
                    if !self.insert_candidate_with_work(
                        PredicateExpr::Or(
                            Box::new(atoms_for_g4[i].clone()),
                            Box::new(atoms_for_g4[j].clone()),
                        ),
                        points,
                        remaining_work,
                    ) {
                        return !self.work_exhausted;
                    }
                }
            }
        }

        if self.limits.max_tier >= GrammarTier::G5 {
            for a in 0..slots {
                for b in (a + 1)..slots {
                    for mask in [0x80u8, 0xc0, 0xf0, 0xff] {
                        if !self.insert_candidate_with_work(
                            PredicateExpr::XorMaskNonZero { a, b, mask },
                            points,
                            remaining_work,
                        ) {
                            return !self.work_exhausted;
                        }
                    }
                }
            }
            for slot in 0..slots {
                for &(mask, lo, hi) in &[
                    (0xf0u8, 0x80u8, 0xbfu8),
                    (0xf0, 0xe0, 0xf0),
                    (0xc0, 0x80, 0x80),
                    (0xfe, 0xc0, 0xc0),
                ] {
                    if !self.insert_candidate_with_work(
                        PredicateExpr::MaskedRange { slot, mask, lo, hi },
                        points,
                        remaining_work,
                    ) {
                        return !self.work_exhausted;
                    }
                }
            }
        }

        // Trailing observed-byte equalities in chronological `(point_idx, slot)` order.
        for pt in points {
            if !self.charge_work(remaining_work, 1) {
                return false;
            }
            for (slot, &value) in pt.machine.iter().take(slots).enumerate() {
                if !self.charge_work(remaining_work, 1) {
                    return false;
                }
                if !seen_eq.insert((slot, value)) {
                    continue;
                }
                if self.candidates_seen >= self.limits.max_candidates {
                    self.truncated = true;
                    return true;
                }
                if !self.insert_candidate_with_work(
                    PredicateExpr::ByteEq { slot, value },
                    points,
                    remaining_work,
                ) {
                    return !self.work_exhausted;
                }
            }
        }
        true
    }

    /// Deterministically re-enumerates the bounded catalog against the updated
    /// counterexample set so candidates dropped under earlier sample collisions
    /// can be reconsidered once a new point splits their bucket.
    pub fn rebucket_on_counterexample(
        &mut self,
        points: &[ConcretePoint],
        extra_byte_values: &[u8],
    ) {
        self.populate(points, extra_byte_values);
    }

    fn charge_work(&mut self, remaining_work: &mut usize, cost: usize) -> bool {
        if *remaining_work < cost {
            *remaining_work = 0;
            self.truncated = true;
            self.work_exhausted = true;
            false
        } else {
            *remaining_work -= cost;
            true
        }
    }

    fn insert_candidate_with_work(
        &mut self,
        expr: PredicateExpr,
        points: &[ConcretePoint],
        remaining_work: &mut usize,
    ) -> bool {
        if self.candidates_seen >= self.limits.max_candidates {
            self.truncated = true;
            return false;
        }
        let cost = expr.node_cost();
        let eval_work = 1usize.saturating_add(points.len().saturating_mul(cost));
        if !self.charge_work(remaining_work, eval_work) {
            return false;
        }
        self.candidates_seen += 1;
        let sig = expr.eval_all(points);
        let bucket = self.buckets.entry((sig, cost)).or_default();
        if bucket.len() < self.limits.max_reps_per_signature {
            let mut duplicate = false;
            let mut exhausted = false;
            for existing in bucket.iter() {
                if *remaining_work < cost {
                    *remaining_work = 0;
                    exhausted = true;
                    break;
                }
                *remaining_work -= cost;
                if existing == &expr {
                    duplicate = true;
                    break;
                }
            }
            if exhausted {
                self.truncated = true;
                self.work_exhausted = true;
                return false;
            }
            if !duplicate {
                bucket.push(expr);
            }
        }
        true
    }
}
