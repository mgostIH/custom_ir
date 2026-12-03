use std::fmt;

/// Absolute, half-open byte range. The endpoint may exceed the address width.
pub(crate) struct HexRange(pub u128, pub u128);

impl fmt::Display for HexRange {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let space = if out.alternate() { " " } else { "" };
        write!(out, "[{:#x},{space}{:#x})", self.0, self.1)
    }
}
