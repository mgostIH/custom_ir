use ir_core::ast::{Bits, RegId, Width};
use num_bigint::BigUint;

use crate::spec::{Case, Contract, WordInit};

struct OverlapTarget {
    value: u8,
    free: u8,
    locs: Vec<(usize, usize)>,
}

pub(super) struct Cases<'a> {
    contract: &'a Contract,
    words: Vec<WordRange>,
    variable_regions: Vec<usize>,
    /// Precomputed variable overlapping physical bytes.
    /// Cached once in `Cases::new` so `fill()` stays O(variable_bytes).
    overlap_targets: Option<Vec<OverlapTarget>>,
    random: Random,
    pub(super) input: Case,
}

enum WordRange {
    Narrow {
        reg: RegId,
        width: Width,
        lo: u64,
        hi: u64,
        edges: Vec<u64>,
    },
    Wide {
        reg: RegId,
        width: Width,
        lo: BigUint,
        hi: BigUint,
        edges: Vec<Bits>,
    },
}

fn bits_to_biguint(b: &Bits) -> BigUint {
    b.as_biguint()
        .cloned()
        .unwrap_or_else(|| BigUint::from(b.low_u64()))
}

fn wide_edges(width: Width, lo: &BigUint, hi: &BigUint) -> Vec<Bits> {
    let mut edges = Vec::new();
    let one = BigUint::from(1u64);
    let max64 = BigUint::from(u64::MAX);
    let sign = one.clone() << (usize::from(width.bits()) - 1);
    let candidates = [
        lo.clone(),
        hi.clone(),
        lo + &one,
        if hi > &one { hi - &one } else { hi.clone() },
        BigUint::from(0u64),
        one.clone(),
        max64.clone(),
        &max64 + &one,
        &max64 + BigUint::from(2u64),
        sign.clone(),
        if sign > one { sign - &one } else { sign },
    ];
    for value in candidates {
        if &value >= lo && &value <= hi {
            let bits = Bits::from_biguint(width, value);
            if !edges.contains(&bits) {
                edges.push(bits);
            }
        }
    }
    edges
}

impl<'a> Cases<'a> {
    pub(super) fn new(contract: &'a Contract, seed: u64) -> Self {
        let words = contract
            .registers
            .iter()
            .filter_map(|(&reg, init)| match init {
                WordInit::Fixed(_) => None,
                WordInit::Full(width) if width.bits() <= 64 => {
                    let (lo, hi) = (0, u64::MAX >> (64 - width.bits()));
                    Some(WordRange::Narrow { reg, width: *width, lo, hi, edges: word_edges(*width, lo, hi) })
                }
                WordInit::Range { lo, hi } if lo.width().bits() <= 64 => {
                    let (width, lo, hi) = (lo.width(), lo.low_u64(), hi.low_u64());
                    Some(WordRange::Narrow { reg, width, lo, hi, edges: word_edges(width, lo, hi) })
                }
                WordInit::Full(width) => {
                    let lo = BigUint::from(0u64);
                    let hi = (BigUint::from(1u64) << usize::from(width.bits())) - BigUint::from(1u64);
                    let edges = wide_edges(*width, &lo, &hi);
                    Some(WordRange::Wide { reg, width: *width, lo, hi, edges })
                }
                WordInit::Range { lo, hi } => {
                    let width = lo.width();
                    let lo = bits_to_biguint(lo);
                    let hi = bits_to_biguint(hi);
                    let edges = wide_edges(width, &lo, &hi);
                    Some(WordRange::Wide { reg, width, lo, hi, edges })
                }
            })
            .collect();
        let variable_regions = contract
            .regions
            .iter()
            .enumerate()
            .filter_map(|(i, region)| region.bytes.iter().any(|b| b.free != 0).then_some(i))
            .collect();
        let mut input = Case {
            registers: contract
                .registers
                .iter()
                .map(|(&reg, init)| match init {
                    WordInit::Fixed(bits) => (reg, bits.clone()),
                    WordInit::Full(width) => (reg, Bits::from_u64(*width, 0)),
                    WordInit::Range { lo, .. } => (reg, lo.clone()),
                })
                .collect(),
            memory: contract
                .regions
                .iter()
                .map(|region| region.bytes.iter().map(|byte| byte.value).collect())
                .collect(),
        };
        let overlap_targets = if contract.has_overlaps()
            && let Ok((_, layout)) = contract.physical_layout()
        {
            let mut sites: std::collections::BTreeMap<u64, Vec<(usize, usize)>> =
                std::collections::BTreeMap::new();
            for (i, r) in contract.regions.iter().enumerate() {
                for off in 0..r.bytes.len() {
                    if let Some(addr) = r.absolute_base().ok().and_then(|base|base.checked_add(off as u64)) {
                        sites.entry(addr).or_default().push((i, off));
                    }
                }
            }
            let mut targets = Vec::new();
            for (addr, (b, _)) in layout {
                if let Some(locs) = sites.remove(&addr) {
                    for &(ri, off) in &locs {
                        input.memory[ri][off] = b.value;
                    }
                    if b.free != 0 {
                        targets.push(OverlapTarget { value: b.value, free: b.free, locs });
                    }
                }
            }
            Some(targets)
        } else {
            None
        };
        Self {
            contract,
            words,
            variable_regions,
            overlap_targets,
            input,
            random: Random(seed),
        }
    }

    pub(super) fn fill(&mut self, index: usize) {
        // Start with the two extremal cases, then interleave edge probes with
        // independent draws. Once the edge lists end all cases are random.
        let edge = match index {
            0 | 1 => Some(index),
            n if n.is_multiple_of(2) => Some(1 + n / 2),
            _ => None,
        };
        for word in &self.words {
            match word {
                WordRange::Narrow { reg, width, lo, hi, edges } => {
                    let value = edge
                        .and_then(|i| edges.get(i).copied())
                        .unwrap_or_else(|| self.random.inclusive(*lo, *hi));
                    self.input.registers.insert(*reg, Bits::from_u64(*width, value));
                }
                WordRange::Wide { reg, width, lo, hi, edges } => {
                    let bits = edge
                        .and_then(|i| edges.get(i).cloned())
                        .unwrap_or_else(|| {
                            let value = self.random.inclusive_big(*width, lo, hi);
                            Bits::from_biguint(*width, value)
                        });
                    self.input.registers.insert(*reg, bits);
                }
            }
        }
        const BYTE_EDGES: [u8; 8] = [0, 0xff, 1, 2, 0x7f, 0x80, 0x55, 0xaa];
        let byte_edge = edge.and_then(|i| BYTE_EDGES.get(i).copied());
        if let Some(targets) = &self.overlap_targets {
            for target in targets {
                let fresh = byte_edge.unwrap_or_else(|| (self.random.next() >> 56) as u8);
                let byte = target.value | (fresh & target.free);
                for &(ri, off) in &target.locs {
                    self.input.memory[ri][off] = byte;
                }
            }
        } else {
            for &i in &self.variable_regions {
                for (dst, byte) in self.input.memory[i].iter_mut().zip(&self.contract.regions[i].bytes) {
                    if byte.free != 0 {
                        let fresh = byte_edge.unwrap_or_else(|| (self.random.next() >> 56) as u8);
                        *dst = byte.value | (fresh & byte.free);
                    }
                }
            }
        }
    }
}

fn word_edges(width: Width, lo: u64, hi: u64) -> Vec<u64> {
    let sign = 1u64 << (width.bits() - 1);
    let mut edges = Vec::new();
    // Keep an odd address probe near each bound, including intervals far from zero.
    // Probe around 2- and 4-byte boundaries near the ends of length domains too.
    let adjacent = [2, 3, 4, 5].into_iter().flat_map(|offset| {
        [lo.checked_add(offset), hi.checked_sub(offset)].into_iter().flatten()
    });
    for value in [
        lo,
        hi,
        lo | 1,
        hi.saturating_sub(u64::from(hi.is_multiple_of(2))),
        0,
        1,
        2,
        0xff,
        0xffff,
        sign,
        sign - 1,
        0x8000_0000,
        0x7fff_ffff,
    ].into_iter().chain(adjacent) {
        if (lo..=hi).contains(&value) && !edges.contains(&value) {
            edges.push(value);
        }
    }
    edges
}

struct Random(u64);

impl Random {
    /// SplitMix64; the sequence is stable across platforms, including seed zero.
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let z = (self.0 ^ (self.0 >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn inclusive(&mut self, lo: u64, hi: u64) -> u64 {
        let span = (hi - lo).wrapping_add(1);
        if span == 0 {
            return self.next();
        }
        if span == 1 {
            return lo;
        }
        // Reject the incomplete modulo bucket rather than biasing an interval.
        let threshold = span.wrapping_neg() % span;
        loop {
            let word = self.next();
            if word >= threshold {
                return lo + word % span;
            }
        }
    }

    fn inclusive_big(&mut self, width: Width, lo: &BigUint, hi: &BigUint) -> BigUint {
        let span = (hi - lo) + BigUint::from(1u64);
        if span <= BigUint::from(1u64) {
            return lo.clone();
        }
        let max_bits = usize::from(width.bits());
        let byte_len = max_bits.div_ceil(8);
        let top_mask = {
            let rem = max_bits % 8;
            if rem == 0 { 0xffu8 } else { (1u8 << rem) - 1 }
        };
        let mut bytes = vec![0u8; byte_len];
        let mut draw = || {
            for chunk in bytes.chunks_mut(8) {
                let raw = self.next().to_le_bytes();
                chunk.copy_from_slice(&raw[..chunk.len()]);
            }
            if let Some(last) = bytes.last_mut() {
                *last &= top_mask;
            }
            BigUint::from_bytes_le(&bytes)
        };
        let modulus = BigUint::from(1u64) << max_bits;
        let rem = &modulus % &span;
        if rem == BigUint::from(0u64) {
            return lo + (draw() % &span);
        }
        let threshold = &modulus - &rem;
        loop {
            let value = draw();
            if value < threshold {
                return lo + (value % &span);
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::spec::{Byte, Region, RegionKind};

    #[test]
    fn edges_and_random_cover_full_words_and_independent_masks() -> Result<(), String> {
        let wide = RegId(0);
        let pointer = RegId(1);
        let lo = u64::MAX - 0xff;
        let hi = u64::MAX - 1;
        let mut contract = Contract::default();
        contract.registers.insert(
            wide,
            WordInit::range(Bits::from_u64(Width::B64, 0), Bits::from_u64(Width::B64, u64::MAX))?,
        );
        contract.registers.insert(
            pointer,
            WordInit::range(Bits::from_u64(Width::B64, lo), Bits::from_u64(Width::B64, hi))?,
        );
        contract.regions.push(Region::absolute(0, vec![Byte { value: 0xa0, free: 1 }, Byte { value: 0x42, free: 1 }], RegionKind::ReadOnly).expect("valid region"));

        let mut first = Cases::new(&contract, 0);
        let mut second = Cases::new(&contract, 0);
        let mut wide_values = Vec::new();
        let mut pointer_values = Vec::new();
        let mut masks = [false; 4];
        for index in 0..96 {
            first.fill(index);
            second.fill(index);
            assert_eq!(first.input, second.input);
            contract.validate_case(&first.input)?;
            wide_values.push(first.input.registers[&wide].low_u64());
            pointer_values.push(first.input.registers[&pointer].low_u64());
            let bytes = &first.input.memory[0];
            masks[usize::from(((bytes[0] & 1) << 1) | (bytes[1] & 1))] = true;
        }
        for edge in [0, 1, 2, 0xff, 0xffff, 0x7fff_ffff, 0x8000_0000, u64::MAX, u64::MAX / 2, 1 << 63] {
            assert!(wide_values.contains(&edge), "missing edge {edge:#x}");
        }
        assert!(pointer_values.contains(&(lo + 1)));
        assert!(pointer_values.contains(&(lo + 4)));
        assert!(pointer_values.iter().any(|&value| lo + 1 < value && value < hi - 1));
        assert_eq!(masks, [true; 4]);
        Ok(())
    }

    #[test]
    fn wide_bv65_range_samples_both_endpoints() -> Result<(), String> {
        let w = Width::new(65).ok_or("bv65")?;
        let lo: BigUint = BigUint::from(1u64) << 64;
        let hi = &lo + BigUint::from(1u64);
        let reg = RegId(0);
        let mut contract = Contract::default();
        contract.registers.insert(
            reg,
            WordInit::range(Bits::from_biguint(w, lo.clone()), Bits::from_biguint(w, hi.clone()))?,
        );
        let mut cases = Cases::new(&contract, 0);
        let mut saw_lo = false;
        let mut saw_hi = false;
        for index in 0..32 {
            cases.fill(index);
            let got = &cases.input.registers[&reg];
            contract.validate_case(&cases.input)?;
            let val = bits_to_biguint(got);
            if val == lo { saw_lo = true; }
            if val == hi { saw_hi = true; }
        }
        assert!(saw_lo && saw_hi, "wide bv65 range must sample both endpoints");
        Ok(())
    }
}
