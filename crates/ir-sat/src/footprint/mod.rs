//! Physical byte sets and original effects, independent of receipt authority.
//! Addresses are post-translation; offsets and masks always follow increasing
//! physical byte order, not value significance.

use ir_core::{
    ast::{Access, Bits, Endian},
    provenance::{Address, Site},
};
use std::ops::RangeInclusive;

mod range;
pub use range::{Alias, ByteRange, Mapping, Operation, Permissions};
pub mod symbolic;

/// The complete commit predicate for each byte (including successful access
/// and path condition). A uniform predicate needs no per-byte allocation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Commit<C> {
    Uniform(C),
    Masked(Box<[C]>),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Footprint<C> {
    access: Access,
    commit: Commit<C>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Lane<C> {
    pub offset: u64,
    /// Low bit of this byte in the original value.
    pub shift: u32,
    pub commit: C,
}

impl<C: Copy> Footprint<C> {
    pub fn new(access: Access, commit: Commit<C>) -> Result<Self, String> {
        if !access.width.bits().is_multiple_of(8) || !access.align.is_power_of_two() {
            return Err("invalid byte access width or alignment".into());
        }
        if let Commit::Masked(mask) = &commit
            && mask.len() != usize::from(access.width.bits() / 8)
        {
            return Err("incomplete byte commit mask".into());
        }
        Ok(Self { access, commit })
    }

    pub fn access(&self) -> Access {
        self.access
    }
    pub fn commit(&self) -> &Commit<C> {
        &self.commit
    }

    pub fn lanes(&self) -> impl ExactSizeIterator<Item = Lane<C>> + '_ {
        let count = self.access.width.bits() / 8;
        (0..count).map(move |i| {
            let index = match self.access.endian {
                Endian::Little => i,
                Endian::Big => count - 1 - i,
            };
            let commit = match &self.commit {
                Commit::Uniform(condition) => *condition,
                Commit::Masked(mask) => mask[usize::from(i)],
            };
            Lane {
                offset: u64::from(i),
                shift: 8 * u32::from(index),
                commit,
            }
        })
    }
}

/// Identity before optimization. Steps count original IR instructions and
/// terminators from zero. Only supplied IR lacks a machine PC.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct EffectSite {
    pub step: u64,
    pub site: Site,
    pub pc: Option<Address>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EffectKind {
    Store,
    MaskedStore,
}

/// A concrete effect, not evidence that a prefix is reachable. The CPU
/// address can differ from the first physical byte (e.g. aligned-down buses).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OriginalEffect {
    pub at: EffectSite,
    pub address: u64,
    physical: ByteRange,
    footprint: Footprint<bool>,
    value: Bits,
}

impl OriginalEffect {
    pub fn new(
        at: EffectSite,
        address: u64,
        physical: ByteRange,
        footprint: Footprint<bool>,
        value: Bits,
    ) -> Result<Self, String> {
        let access = footprint.access();
        if value.width() != access.width || physical.size() != u64::from(access.width.bits() / 8) {
            return Err("store value and physical footprint must have the access width".into());
        }
        if !address.is_multiple_of(u64::from(access.align)) {
            return Err("unaligned original CPU access".into());
        }
        Ok(Self {
            at,
            address,
            physical,
            footprint,
            value,
        })
    }

    pub fn physical(&self) -> ByteRange {
        self.physical
    }
    pub fn footprint(&self) -> &Footprint<bool> {
        &self.footprint
    }
    pub fn value(&self) -> &Bits {
        &self.value
    }
    pub fn kind(&self) -> EffectKind {
        match self.footprint.commit() {
            Commit::Uniform(_) => EffectKind::Store,
            Commit::Masked(_) => EffectKind::MaskedStore,
        }
    }

    /// Includes uncommitted lanes, in transfer order, even across address zero.
    pub fn bytes(&self) -> impl Iterator<Item = (u64, Lane<bool>)> + '_ {
        self.footprint.lanes().map(|lane| {
            let byte = self
                .physical
                .address(lane.offset)
                .expect("validated footprint width");
            (byte, lane)
        })
    }

    /// Exact committed intersections. Do not join across holes in the mask,
    /// disjoint protected ranges, or the end of the physical address space.
    pub fn overlap(&self, protected: &[ByteRange]) -> Vec<RangeInclusive<u64>> {
        let mut runs: Vec<RangeInclusive<u64>> = Vec::new();
        for (byte, lane) in self.bytes() {
            if !lane.commit || !protected.iter().any(|d| d.contains(byte)) {
                continue;
            }
            if let Some(last) = runs.last_mut()
                && last.end().checked_add(1) == Some(byte)
            {
                *last = *last.start()..=byte;
            } else {
                runs.push(byte..=byte);
            }
        }
        runs
    }
}

/// First intersecting effect in an execution-ordered stream. A trace alone
/// does not establish reachability; the owner must check its original prefix.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct FirstBadStep {
    pub effect: OriginalEffect,
    pub overlap: Vec<RangeInclusive<u64>>,
}

impl FirstBadStep {
    pub fn find(
        effects: impl IntoIterator<Item = OriginalEffect>,
        protected: &[ByteRange],
    ) -> Option<Self> {
        effects.into_iter().find_map(|effect| {
            let overlap = effect.overlap(protected);
            (!overlap.is_empty()).then_some(Self { effect, overlap })
        })
    }
}

/// Instantiate `a ∉ W ⇒ exit[a] == entry[a]` for the actual committed set W.
/// A true result says nothing about writes *inside* W, including restorations.
pub fn frame_at(address: u64, entry: u8, exit: u8, writes: &[OriginalEffect]) -> bool {
    entry == exit
        || writes
            .iter()
            .any(|w| w.bytes().any(|(a, lane)| a == address && lane.commit))
}

#[cfg(test)]
mod tests;
