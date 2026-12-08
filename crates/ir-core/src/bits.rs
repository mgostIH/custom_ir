use std::fmt;

use num_bigint::BigUint;

/// The positive bit width of a bitvector.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
#[serde(try_from = "u16", into = "u16")]
pub struct Width(u16);

impl TryFrom<u16> for Width {
    type Error = String;

    fn try_from(bits: u16) -> Result<Self, String> {
        Self::new(bits).ok_or_else(|| "a bit width is positive".into())
    }
}

impl From<Width> for u16 {
    fn from(width: Width) -> u16 { width.0 }
}

impl Width {
    pub const B1: Self = Self(1);
    pub const B3: Self = Self(3);
    pub const B5: Self = Self(5);
    pub const B8: Self = Self(8);
    pub const B16: Self = Self(16);
    pub const B32: Self = Self(32);
    pub const B64: Self = Self(64);

    pub const fn new(bits: u16) -> Option<Self> {
        if bits == 0 { None } else { Some(Self(bits)) }
    }

    pub const fn bits(self) -> u16 {
        self.0
    }
}

impl fmt::Display for Width {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "bv{}", self.bits())
    }
}

/// A fixed-width unsigned bit pattern; signedness belongs to the operations.
/// Values of up to 64 bits are stored inline.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Bits {
    width: Width,
    repr: Repr,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
enum Repr {
    Inline(u64),
    Wide(BigUint),
}

impl Bits {
    /// Constructs a bitvector, discarding bits above `width`.
    pub fn from_u64(width: Width, value: u64) -> Self {
        let repr = if width.bits() <= 64 {
            Repr::Inline(value & (u64::MAX >> (64 - width.bits())))
        } else {
            Repr::Wide(BigUint::from(value))
        };
        Self { width, repr }
    }

    /// A width-indexed low-bit mask. Counts at or above the width produce all ones.
    pub fn low_ones(width: Width, count: u16) -> Self {
        let n = count.min(width.bits());
        if n <= 64 {
            Self::from_u64(
                width,
                1u64.checked_shl(n.into()).unwrap_or(0).wrapping_sub(1),
            )
        } else {
            Self::from_biguint(width, (BigUint::from(1u8) << n) - 1u8)
        }
    }

    /// The exact unsigned literal 2^bit, or None if it would not fit.
    pub fn one_hot(width: Width, bit: u16) -> Option<Self> {
        if bit >= width.bits() {
            None
        } else if bit < 64 {
            Some(Self::from_u64(width, 1u64 << bit))
        } else {
            Some(Self::from_biguint(width, BigUint::from(1u8) << bit))
        }
    }

    /// Constructs a bitvector, discarding bits above `width`.
    pub fn from_biguint(width: Width, mut value: BigUint) -> Self {
        if width.bits() <= 64 {
            return Self::from_u64(width, value.iter_u64_digits().next().unwrap_or(0));
        }
        let bits = u64::from(width.bits());
        let value_bits = value.bits();
        if value_bits == bits + 1 {
            value.set_bit(bits, false);
        } else if value_bits > bits {
            value &= (BigUint::from(1u8) << width.bits()) - 1u32;
        }
        Self {
            width,
            repr: Repr::Wide(value),
        }
    }

    pub const fn width(&self) -> Width {
        self.width
    }

    /// Returns the least significant 64 bits (zero-padded for shorter values).
    pub fn low_u64(&self) -> u64 {
        match &self.repr {
            Repr::Inline(value) => *value,
            Repr::Wide(value) => value.iter_u64_digits().next().unwrap_or(0),
        }
    }

    /// Borrows the numeric value when the declared width exceeds 64 bits.
    pub fn as_biguint(&self) -> Option<&BigUint> {
        match &self.repr {
            Repr::Inline(_) => None,
            Repr::Wide(value) => Some(value),
        }
    }

    /// Constructs from unsigned little-endian bytes, truncating or zero-padding to `width`.
    pub fn from_le_bytes(width: Width, bytes: &[u8]) -> Self {
        let bytes = &bytes[..bytes.len().min(usize::from(width.bits().div_ceil(8)))];
        if width.bits() <= 64 {
            let mut word = [0; 8];
            word[..bytes.len()].copy_from_slice(bytes);
            Self::from_u64(width, u64::from_le_bytes(word))
        } else {
            Self::from_biguint(width, BigUint::from_bytes_le(bytes))
        }
    }

    /// Constructs from unsigned big-endian bytes, truncating or zero-padding to `width`.
    pub fn from_be_bytes(width: Width, bytes: &[u8]) -> Self {
        let len = bytes.len().min(usize::from(width.bits().div_ceil(8)));
        let bytes = &bytes[bytes.len() - len..];
        if width.bits() <= 64 {
            let mut word = [0; 8];
            word[8 - len..].copy_from_slice(bytes);
            Self::from_u64(width, u64::from_be_bytes(word))
        } else {
            Self::from_biguint(width, BigUint::from_bytes_be(bytes))
        }
    }

    /// Returns exactly `ceil(width / 8)` little-endian bytes, with zero high padding.
    pub fn to_le_bytes(&self) -> Vec<u8> {
        let len = usize::from(self.width.bits().div_ceil(8));
        match &self.repr {
            Repr::Inline(value) => value.to_le_bytes()[..len].to_vec(),
            Repr::Wide(value) => {
                let mut bytes = Vec::with_capacity(len);
                for word in value.iter_u64_digits() {
                    let remaining = (len - bytes.len()).min(8);
                    bytes.extend_from_slice(&word.to_le_bytes()[..remaining]);
                }
                bytes.resize(len, 0);
                bytes
            }
        }
    }

    /// Parses an unsigned decimal, `0x` hexadecimal, or `0b` binary literal.
    /// Unlike the modular constructors, this rejects values that do not fit.
    pub fn parse(width: Width, text: &str) -> Result<Self, String> {
        let (radix, digits) = match text.as_bytes() {
            [b'0', b'x' | b'X', ..] => (16, &text[2..]),
            [b'0', b'b' | b'B', ..] => (2, &text[2..]),
            _ => (10, text),
        };
        // Never repeat an unbounded token in a parse diagnostic.
        let preview = || match text.char_indices().nth(80) {
            Some((end, _)) => format!("{:?}...", &text[..end]),
            None => format!("{text:?}"),
        };
        if digits.is_empty() || !digits.bytes().all(|b| char::from(b).is_digit(radix)) {
            return Err(format!("invalid bitvector literal {}", preview()));
        }
        let overflow = || format!("bitvector literal {} does not fit {width}", preview());
        let significant = digits.trim_start_matches('0');
        let digits = if significant.is_empty() { "0" } else { significant };
        let bits = u32::from(width.bits());
        let max_digits = match radix {
            2 => bits,
            // 30103/100000 is a conservative upper bound for log10(2).
            10 => (bits * 30_103).div_ceil(100_000),
            16 => bits.div_ceil(4),
            _ => unreachable!(),
        };
        if digits.len() > max_digits as usize {
            return Err(overflow());
        }
        if width.bits() <= 64 {
            let value = u64::from_str_radix(digits, radix).map_err(|_| overflow())?;
            if value > u64::MAX >> (64 - width.bits()) {
                return Err(overflow());
            }
            return Ok(Self::from_u64(width, value));
        }
        let value = BigUint::parse_bytes(digits.as_bytes(), radix)
            .ok_or_else(|| format!("invalid bitvector literal {}", preview()))?;
        if value.bits() > u64::from(width.bits()) {
            return Err(overflow());
        }
        Ok(Self {
            width,
            repr: Repr::Wide(value),
        })
    }
}

impl fmt::Display for Bits {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match &self.repr {
            Repr::Inline(value) => fmt::Display::fmt(value, f),
            Repr::Wide(value) => fmt::Display::fmt(value, f),
        }
    }
}

#[cfg(test)]
mod tests {
    #![allow(clippy::unwrap_used)]

    use super::*;

    #[test]
    fn width_and_inline_values() {
        assert_eq!(Width::new(0), None);
        assert_eq!(Width::new(u16::MAX).unwrap().bits(), u16::MAX);
        assert_eq!(Width::B1.to_string(), "bv1");
        let value = Bits::from_u64(Width::B8, 0x1234);
        assert!(value.as_biguint().is_none());
        assert_eq!(value.low_u64(), 0x34);
        assert_eq!(value.to_string(), "52");
        assert_ne!(value, Bits::from_u64(Width::B16, 0x34));
        assert_eq!(Bits::from_u64(Width::B64, u64::MAX).low_u64(), u64::MAX);
    }

    #[test]
    fn literals_are_checked_and_display_is_unsigned() {
        let width = Width::new(65).unwrap();
        let value = Bits::parse(width, "0X1FFFFFFFFFFFFFFFF").unwrap();
        assert_eq!(value.low_u64(), u64::MAX);
        assert_eq!(value.to_string(), "36893488147419103231");
        assert_eq!(Bits::parse(width, &value.to_string()).unwrap(), value);
        assert!(Bits::parse(width, "36893488147419103232").is_err());
        assert!(Bits::parse(Width::B64, "18446744073709551616").is_err());
        assert!(Bits::parse(Width::B8, "256").is_err());
        assert_eq!(Bits::parse(Width::B8, "0B01010101").unwrap().low_u64(), 85);
        for invalid in ["", "-1", "+1", "0x", "0b2", "1_2", " 1", "９"] {
            assert!(Bits::parse(Width::B8, invalid).is_err(), "{invalid:?}");
            assert!(Bits::parse(width, invalid).is_err(), "{invalid:?}");
        }
    }

    #[test]
    fn oversized_literals_are_rejected_without_copying_the_token() {
        let width = Width::new(65).unwrap();
        for prefix in ["", "0x", "0b"] {
            let oversized = format!("{prefix}{}", "1".repeat(100_000));
            let err = Bits::parse(width, &oversized).unwrap_err();
            assert!(err.ends_with("does not fit bv65") && err.len() < 128, "diagnostic length: {}", err.len());
            let padded = format!("{prefix}{}1", "0".repeat(100_000));
            assert_eq!(Bits::parse(width, &padded).unwrap(), Bits::from_u64(width, 1));
        }
    }

    #[test]
    fn bytes_truncate_and_pad_across_storage_boundaries() {
        let bytes = [0xff; 10];
        let width = Width::new(9).unwrap();
        assert_eq!(Bits::from_le_bytes(width, &bytes).to_le_bytes(), [0xff, 1]);
        let width = Width::new(65).unwrap();
        let value = Bits::from_le_bytes(width, &bytes);
        assert_eq!(value, Bits::parse(width, "0x1ffffffffffffffff").unwrap());
        assert_eq!(
            value.to_le_bytes(),
            [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 1]
        );
        assert_eq!(
            Bits::from_le_bytes(width, &[7]).to_le_bytes(),
            [7, 0, 0, 0, 0, 0, 0, 0, 0]
        );
        assert_eq!(Bits::from_le_bytes(Width::B1, &[]).to_le_bytes(), [0]);
    }
}
