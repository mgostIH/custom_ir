//! Byte-strided memory geometry, with arithmetic separate from access width.

use crate::stride::{AddressArithmetic, IndexKind, IndexedAccess};
use ir_core::ast::{Operand, ValueId, Width};
use std::{cmp::Reverse, fmt};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub enum IndexArithmetic {
    WrapMod(Width),
    /// A wrapped `word`-width sum is sign-extended before adding `outer_offset`
    /// modulo `pointer_width`. In a one-axis layout the inner sum includes
    /// the base and base offset, as in [`AddressArithmetic::SignExtended`].
    SignExtended { word: Width, pointer_width: Width, outer_offset: i64 },
    ZeroExtended(Width),
    AffineExact,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub enum AxisExtent {
    /// Inclusive unsigned bounds on the index, with `min <= max`.
    UnsignedRange { min: u64, max: u64 },
    UpperExclusive(u64),
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub struct StridedAxis<I> {
    pub index: I,
    pub stride_bytes: i64,
    pub arithmetic: IndexArithmetic,
    pub extent: Option<AxisExtent>,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub struct StridedLayout<B, I> {
    pub base: B,
    pub base_offset_bytes: i64,
    /// Use [`Self::canonicalize`] to put caller-supplied axes in canonical order.
    pub axes: Vec<StridedAxis<I>>,
    pub access_width_bytes: u16,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub enum MemoryAccessKind {
    Read,
    Write,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub enum AccessProvenance {
    Observed,
    /// The axis's SSA ID witnesses a recurrence; the index is its iteration ordinal.
    IndexedRecurrence,
    Derived,
}

#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub struct MemoryObservation<B, I> {
    pub layout: StridedLayout<B, I>,
    pub kind: MemoryAccessKind,
    pub provenance: AccessProvenance,
}

impl<B, I> StridedLayout<B, I> {
    /// Orders axes outer-to-inner by descending absolute stride, then by
    /// signed stride, index, arithmetic, and extent, all ascending. No axes
    /// are merged or removed, even when they have zero or identical strides.
    pub fn canonicalize(mut self) -> Self
    where
        I: Ord,
    {
        self.axes.sort_unstable_by(|a, b| {
            (Reverse(a.stride_bytes.unsigned_abs()), a.stride_bytes, &a.index, a.arithmetic, a.extent)
                .cmp(&(Reverse(b.stride_bytes.unsigned_abs()), b.stride_bytes, &b.index, b.arithmetic, b.extent))
        });
        self
    }

    /// Whether this is a single forward axis whose byte stride equals the access width.
    pub fn is_packed_contiguous(&self) -> bool {
        matches!(self.axes.as_slice(), [axis] if axis.stride_bytes > 0
            && axis.stride_bytes == i64::from(self.access_width_bytes))
    }
}

impl StridedLayout<Operand, ValueId> {
    /// Convert the address geometry. Site and symbolic ordering evidence stay
    /// on the source access; use [`MemoryObservation::from_indexed_access`]
    /// to retain the distinction between an SSA value and a recurrence witness.
    pub fn from_indexed_access(access: &IndexedAccess, access_width_bytes: u16, pointer_width: Width) -> Self {
        let arithmetic = match access.arithmetic {
            AddressArithmetic::Native => IndexArithmetic::WrapMod(pointer_width),
            AddressArithmetic::SignExtended { word, outer_offset } => {
                IndexArithmetic::SignExtended { word, pointer_width, outer_offset }
            }
        };
        let extent = access.count_bound
            .filter(|&(min, max)| min <= max)
            .map(|(min, max)| AxisExtent::UnsignedRange { min, max });
        Self {
            base: access.base.clone(),
            base_offset_bytes: access.offset,
            axes: vec![StridedAxis { index: access.index, stride_bytes: access.stride, arithmetic, extent }],
            access_width_bytes,
        }
    }
}

impl MemoryObservation<Operand, ValueId> {
    pub fn from_indexed_access(
        access: &IndexedAccess,
        kind: MemoryAccessKind,
        access_width_bytes: u16,
        pointer_width: Width,
    ) -> Self {
        Self {
            layout: StridedLayout::from_indexed_access(access, access_width_bytes, pointer_width),
            kind,
            provenance: match access.index_kind {
                IndexKind::Value => AccessProvenance::Observed,
                IndexKind::Iteration => AccessProvenance::IndexedRecurrence,
            },
        }
    }
}

impl<B: fmt::Display, I: fmt::Display> StridedLayout<B, I> {
    pub fn format_honest(&self) -> String {
        self.to_string()
    }

    fn fmt_sum(&self, f: &mut fmt::Formatter<'_>, annotate_axes: bool) -> fmt::Result {
        write!(f, "{}", self.base)?;
        fmt_offset(f, self.base_offset_bytes)?;
        for axis in &self.axes {
            write!(f, " + {}*{}", axis.index, axis.stride_bytes)?;
            if annotate_axes {
                match axis.arithmetic {
                    IndexArithmetic::WrapMod(width) => write!(f, "[wrap:{width}]"),
                    IndexArithmetic::SignExtended { word, pointer_width, outer_offset } => {
                        write!(f, "[sext:{word}->{pointer_width}")?;
                        fmt_offset(f, outer_offset)?;
                        f.write_str("]")
                    }
                    IndexArithmetic::ZeroExtended(width) => write!(f, "[zext:{width}]"),
                    IndexArithmetic::AffineExact => f.write_str("[exact]"),
                }?;
            }
        }
        Ok(())
    }
}

fn fmt_offset(f: &mut fmt::Formatter<'_>, offset: i64) -> fmt::Result {
    match offset.cmp(&0) {
        std::cmp::Ordering::Less => write!(f, " - {}", offset.unsigned_abs()),
        std::cmp::Ordering::Equal => Ok(()),
        std::cmp::Ordering::Greater => write!(f, " + {offset}"),
    }
}

impl<B: fmt::Display, I: fmt::Display> fmt::Display for StridedLayout<B, I> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.axes.as_slice() {
            [StridedAxis { arithmetic: IndexArithmetic::WrapMod(width), .. }] => {
                write!(f, "wrap:{width}(")?;
                self.fmt_sum(f, false)?;
                f.write_str(")")?;
            }
            [StridedAxis { arithmetic: IndexArithmetic::SignExtended { word, pointer_width, outer_offset }, .. }] => {
                write!(f, "wrap:{pointer_width}(sext:{word}(wrap:{word}(")?;
                self.fmt_sum(f, false)?;
                f.write_str("))")?;
                fmt_offset(f, *outer_offset)?;
                f.write_str(")")?;
            }
            _ => self.fmt_sum(f, true)?,
        }
        write!(f, " (access {}B)", self.access_width_bytes)
    }
}

#[cfg(test)]
mod tests;
