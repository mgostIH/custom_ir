use ir_core::ast::{Bits, RegId, Width};

use crate::spec::{Case, Contract, WordInit};

pub(super) struct Cases<'a> {
    contract: &'a Contract,
    words: Vec<WordRange>,
    variable_regions: Vec<usize>,
    random: Random,
    pub(super) input: Case,
}

struct WordRange {
    reg: RegId,
    width: Width,
    lo: u64,
    hi: u64,
    edges: Vec<u64>,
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
                    Some(WordRange { reg, width: *width, lo, hi, edges: word_edges(*width, lo, hi) })
                }
                WordInit::Range { lo, hi } if lo.width().bits() <= 64 => {
                    let (width, lo, hi) = (lo.width(), lo.low_u64(), hi.low_u64());
                    Some(WordRange { reg, width, lo, hi, edges: word_edges(width, lo, hi) })
                }
                WordInit::Full(_) | WordInit::Range { .. } => None,
            })
            .collect();
        let variable_regions = contract
            .regions
            .iter()
            .enumerate()
            .filter_map(|(i, region)| region.bytes.iter().any(|b| b.free != 0).then_some(i))
            .collect();
        let input = Case {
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
        Self {
            contract,
            words,
            variable_regions,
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
            let value = edge
                .and_then(|i| word.edges.get(i).copied())
                .unwrap_or_else(|| self.random.inclusive(word.lo, word.hi));
            self.input.registers.insert(word.reg, Bits::from_u64(word.width, value));
        }
        const BYTE_EDGES: [u8; 8] = [0, 0xff, 1, 2, 0x7f, 0x80, 0x55, 0xaa];
        let byte_edge = edge.and_then(|i| BYTE_EDGES.get(i).copied());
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
        contract.regions.push(Region {
            base: 0,
            bytes: vec![Byte { value: 0xa0, free: 1 }, Byte { value: 0x42, free: 1 }],
            kind: RegionKind::ReadOnly,
        });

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
}
