use std::borrow::Cow;

use ir_analysis::project::ByteRange;

use super::*;

const ITEM_LIMIT: u64 = 376;
const ITEM_STRIDE: u64 = 44;
const HOLD_EFFECT: u64 = 18;
pub(super) const R0: RegId = RegId(0);
pub(super) const R1: RegId = RegId(1);

#[derive(Clone, Copy)]
pub(super) enum Kind { SignedDiv, UnsignedDiv, SignedRem, Sanitize, Item }

impl Kind {
    pub(super) fn named(name: &str) -> Option<Self> {
        Some(match name {
            "__divsi3" => Self::SignedDiv,
            "__udivsi3" => Self::UnsignedDiv,
            "__modsi3" => Self::SignedRem,
            "SanitizeItemId" => Self::Sanitize,
            "GetItemHoldEffect" => Self::Item,
            _ => return None,
        })
    }

    pub(super) fn plan(self) -> SamplePlan {
        match self {
            Self::SignedDiv | Self::UnsignedDiv | Self::SignedRem => SamplePlan::Division,
            Self::Sanitize | Self::Item => SamplePlan::Item,
        }
    }

    /// The private stack bytes below entry SP: libgcc's helpers or the offline fixture's.
    pub(super) fn private_bytes(self, libgcc: bool) -> usize {
        match self {
            Self::SignedDiv | Self::SignedRem if !libgcc => 16,
            Self::SignedRem => 8,
            Self::Item => 12,
            Self::SignedDiv | Self::UnsignedDiv | Self::Sanitize => 4,
        }
    }

    pub(super) fn clobbers(self) -> &'static [RegId] {
        match self {
            Self::SignedDiv | Self::SignedRem => &[R1, RegId(2), RegId(3), RegId(12), LR, PC, N, Z, C, V],
            Self::UnsignedDiv => &[R1, RegId(2), RegId(3), LR, PC, N, Z, C, V],
            Self::Item => &[R1, LR, PC, N, Z, C, V],
            Self::Sanitize => &[R1, PC, N, Z, C, V],
        }
    }

    pub(super) fn domain(self) -> &'static str {
        match self {
            Self::SignedDiv => "arbitrary r0/r1 bv32; r0 returns signed quotient truncated toward zero, signed MIN for MIN/-1, and 0 after this image's __div0 for a zero divisor",
            Self::SignedRem => "arbitrary r0/r1 bv32; r0 returns signed remainder with dividend's sign, 0 for MIN/-1, and 0 after this image's __div0 for a zero divisor",
            Self::UnsignedDiv => "arbitrary r0/r1 bv32; r0 returns unsigned quotient, and 0 after this image's __div0 for a zero divisor",
            Self::Sanitize => "arbitrary r0 bv32; low u16 item IDs 0..376 inclusive are unchanged, others map to 0; observe r0, callee-saved registers, Thumb state and normal exit",
            Self::Item => "arbitrary r0 bv32; sanitize its low u16 and read the matching hold-effect byte (gItems + 18 + 44*index) from this image; observe r0, callee-saved registers, Thumb state and normal exit",
        }
    }

    pub(super) fn spec(self, mutant: bool, table: Option<&ItemTable<'_>>) -> Cow<'static, str> {
        let source = match self {
            Self::SignedDiv => include_str!("../data/divsi3.ir"),
            Self::UnsignedDiv => include_str!("../data/udivsi3.ir"),
            Self::SignedRem => include_str!("../data/modsi3.ir"),
            Self::Sanitize => include_str!("../data/sanitize_item_id.ir"),
            Self::Item => include_str!("../data/get_item_hold_effect.ir"),
        };
        let mut source = if let Some(table) = table {
            Cow::Owned(source.replace("ITEM_TABLE_BASE", &format!("{:#010x}", table.base)))
        } else {
            Cow::Borrowed(source)
        };
        if mutant {
            let (good, bad) = match self {
                Self::SignedDiv | Self::UnsignedDiv | Self::SignedRem => ("%zero, 0:bv32,", "%zero, 1:bv32,"),
                Self::Sanitize => ("376:bv32", "375:bv32"),
                Self::Item => ("%row, 18:bv32", "%row, 19:bv32"),
            };
            source = Cow::Owned(source.replace(good, bad));
        }
        source
    }

    /// The second result register this image's helper leaves exactly defined
    /// (`--extra-results`), if any.
    pub(super) fn extra_result(self, real: bool, scope: ExtraResults) -> Option<ExtraResult> {
        use ExtraResults::{Full, NonzeroDivisor};
        Some(match (self, real, scope) {
            (Self::UnsignedDiv, true, NonzeroDivisor) => ExtraResult {
                register: RegId(2), entry_input: false, spec: include_str!("../data/udivsi3_r2_nonzero.ir"),
                meaning: "r2 returns the unsigned quotient",
            },
            (Self::SignedDiv, true, NonzeroDivisor) => ExtraResult {
                register: RegId(2), entry_input: false, spec: include_str!("../data/divsi3_r2_nonzero.ir"),
                meaning: "r2 returns the quotient's magnitude |r0| / |r1| (unsigned)",
            },
            (Self::UnsignedDiv, true, Full) => ExtraResult {
                register: RegId(2), entry_input: true, spec: include_str!("../data/udivsi3_r2.ir"),
                meaning: "r2 returns the unsigned quotient, and keeps its entry value for a zero divisor",
            },
            (Self::SignedDiv, true, Full) => ExtraResult {
                register: RegId(2), entry_input: true, spec: include_str!("../data/divsi3_r2.ir"),
                meaning: "r2 returns the quotient's magnitude |r0| / |r1| (unsigned), and keeps its entry value for a zero divisor",
            },
            (Self::UnsignedDiv, false, _) => ExtraResult {
                register: R1, entry_input: false, spec: include_str!("../data/fixture_udivsi3_r1.ir"),
                meaning: "r1 returns the unsigned remainder, and 0 for a zero divisor",
            },
            (Self::SignedDiv, false, _) => ExtraResult {
                register: R1, entry_input: false, spec: include_str!("../data/fixture_divsi3_r1.ir"),
                meaning: "r1 returns the remainder's magnitude |r0| % |r1| (unsigned), and 0 for a zero divisor",
            },
            (Self::SignedRem, false, _) => ExtraResult {
                register: R1, entry_input: false, spec: include_str!("../data/fixture_modsi3_r1.ir"),
                meaning: "r1 returns the remainder's magnitude |r0| % |r1| (unsigned), and 0 for a zero divisor",
            },
            (Self::SignedRem, true, _) | (Self::Sanitize | Self::Item, _, _) => return None,
        })
    }
}

/// A second, exactly specified result register of a division helper. Its spec returns
/// `r0`'s result and then this register's; with `entry_input`, it also takes the
/// register's entry value as its last parameter.
#[derive(Clone, Copy)]
pub(super) struct ExtraResult {
    pub register: RegId,
    pub entry_input: bool,
    pub spec: &'static str,
    pub meaning: &'static str,
}

pub(super) struct ItemTable<'a> {
    base: u64,
    literal: u64,
    literal_bytes: &'a [u8],
    table_bytes: &'a [u8],
}

impl<'a> ItemTable<'a> {
    pub(super) fn read(elf: &Elf<'_>, cart: &ExecutableRom<'_, 'a>, entry: Address, body_len: u64) -> Result<Self, String> {
        let symbol = elf.symbol_by_name("gItems").ok_or("missing gItems in paired ELF")?;
        let base = symbol.address();
        let len = (ITEM_LIMIT + 1) * ITEM_STRIDE;
        if symbol.size() < len {
            return Err(format!("gItems ELF extent is too short for {} entries of {ITEM_STRIDE} bytes", ITEM_LIMIT + 1));
        }
        let literal = entry.pc.checked_add(body_len).and_then(|end| end.checked_sub(4))
            .filter(|address| *address >= entry.pc && address.is_multiple_of(4))
            .ok_or("expected an aligned trailing gItems literal in the GetItemHoldEffect symbol")?;
        let readonly = |address: u64, len: u64| {
            cart.readonly().iter().find_map(|&(start, bytes)| {
                let offset = usize::try_from(address.checked_sub(start)?).ok()?;
                bytes.get(offset..)?.get(..len as usize)
            }).ok_or_else(|| format!("{len} immutable matched bytes unavailable at {address:#010x}"))
        };
        let literal_bytes = readonly(literal, 4)?;
        if u64::from(u32::from_le_bytes(literal_bytes.try_into().expect("four-byte literal"))) != base {
            return Err("GetItemHoldEffect trailing literal does not name gItems in this ELF/ROM pair".into());
        }
        let start = base + HOLD_EFFECT;
        Ok(Self { base, literal, literal_bytes, table_bytes: readonly(start, ITEM_STRIDE * ITEM_LIMIT + 1)? })
    }

    pub(super) fn contract_regions(&self, contract: &mut Contract) {
        for (base, bytes) in self.regions() {
            contract.regions.push(Region { base, bytes: fixed_bytes(bytes), kind: RegionKind::ReadOnly });
        }
    }

    pub(super) fn read_envelopes(&self) -> Vec<ByteRange> {
        self.regions().into_iter()
            .map(|(start, bytes)| ByteRange { start, end: start + bytes.len() as u64 })
            .collect()
    }

    fn regions(&self) -> [(u64, &[u8]); 2] {
        [(self.literal, self.literal_bytes), (self.base + HOLD_EFFECT, self.table_bytes)]
    }

    pub(super) fn test_layout(&self) -> String {
        let [(literal, word), (start, bytes)] = self.regions();
        format!("; fixed matched ROM literal [{literal:#010x},{:#010x}) and gItems hold-effect envelope [{start:#010x},{:#010x})",
            literal + word.len() as u64, start + bytes.len() as u64)
    }
}

// The generic edge scheduler visits equal-index edge values in each register.
// A Cartesian prefix, rather than equal-index probes, guarantees MIN/-1 and
// nonzero dividends with zero divisors in the same native test run.
const DIV_EDGES: [u64; 12] = [
    0, 1, 2, 3, 0x7fff_fffe, 0x7fff_ffff, 0x8000_0000, 0x8000_0001, 0xffff_0000, 0xffff_fffd, 0xffff_fffe, 0xffff_ffff,
];
const ITEM_EDGES: [u64; 8] = [377, 0xffff, 0x10000, 0x10001, 0x10178, 0x10179, 0xffff_0000, 0xffff_ffff];

#[derive(Clone, Copy)]
pub(in crate) enum SamplePlan { Default, Division, Item, Checksum }

impl SamplePlan {
    pub(in crate) fn overrides(self, case: usize) -> impl Iterator<Item = (RegId, u64)> {
        match self {
            Self::Division if case < DIV_EDGES.len() * DIV_EDGES.len() => [
                Some((R0, DIV_EDGES[case / DIV_EDGES.len()])),
                Some((R1, DIV_EDGES[case % DIV_EDGES.len()])),
            ],
            Self::Item if case as u64 <= ITEM_LIMIT => [Some((R0, case as u64)), None],
            Self::Item => [ITEM_EDGES.get(case - ITEM_LIMIT as usize - 1).map(|&id| (R0, id)), None],
            Self::Checksum if case <= MAX_LENGTH => [Some((R1, case as u64)), None],
            Self::Default | Self::Division | Self::Checksum => [None, None],
        }.into_iter().flatten()
    }

    pub(super) fn schedule(self) -> String {
        let prefix = match self {
            Self::Division => format!("first {} r0/r1 cases are row-major Cartesian product of {DIV_EDGES:x?} (hex); ", DIV_EDGES.len().pow(2)),
            Self::Item => format!("initial r0 overrides are 0..={ITEM_LIMIT}, then {ITEM_EDGES:x?} (hex); "),
            Self::Checksum => format!("initial r1 overrides run every byte length 0..={MAX_LENGTH}; "),
            Self::Default => String::new(),
        };
        format!("{prefix}all non-overridden ranged registers and free memory bytes use the standard seeded edge/SplitMix64 schedule at absolute case indices")
    }
}
