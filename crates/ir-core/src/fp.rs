//! Interpret a bitvector at the operation, never at the storage location. Every operation takes
//! a final bv3 rounding mode (0 nearest-even, 1 toward zero, 2 down, 3 up; others fault).
use crate::bits::Width;
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum FpFormat {
    F32,
    F64,
}
impl FpFormat {
    pub const fn width(self) -> Width {
        match self {
            Self::F32 => Width::B32,
            Self::F64 => Width::B64,
        }
    }
    pub const fn frac(self) -> u32 {
        match self {
            Self::F32 => 23,
            Self::F64 => 52,
        }
    }
    pub const fn exp_bits(self) -> u32 {
        match self {
            Self::F32 => 8,
            Self::F64 => 11,
        }
    }
    pub const fn bias(self) -> i32 {
        (1 << (self.exp_bits() - 1)) - 1
    }
    pub const fn sign_mask(self) -> u64 {
        1 << (self.frac() + self.exp_bits())
    }
    pub const fn frac_mask(self) -> u64 {
        (1 << self.frac()) - 1
    }
    pub const fn quiet_mask(self) -> u64 {
        1 << (self.frac() - 1)
    }
    pub const fn exp_mask(self) -> u64 {
        ((1 << self.exp_bits()) - 1) << self.frac()
    }
}
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum NanPolicy {
    #[default]
    /// Propagate the first NaN, or use a positive canonical NaN if none is present.
    First,
    /// Propagate the first NaN, or use a negative canonical NaN if none is present.
    FirstNegative,
    /// Always return the positive canonical NaN.
    Canonical,
}
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub enum Tininess {
    Before,
    #[default]
    After,
}
#[derive(Clone, Copy, Debug, Default, Eq, Hash, PartialEq)]
pub struct FpPolicy {
    pub daz: bool,
    pub ftz: bool,
    pub nan: NanPolicy,
    pub tininess: Tininess,
    pub trap_subnormal: bool,
}
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum FpKind {
    Add,
    Sub,
    Mul,
    Div,
    Sqrt,
    Fma,
    Eq,
    Lt,
    Le,
    Unordered,
    ToInt { width: Width, signed: bool },
    FromInt { width: Width, signed: bool },
    Convert(FpFormat),
}
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct FpInst {
    pub kind: FpKind,
    pub format: FpFormat,
    pub policy: FpPolicy,
}
impl FpInst {
    pub const fn result_width(self) -> Width {
        match self.kind {
            FpKind::ToInt { width, .. } => width,
            FpKind::Convert(dst) => dst.width(),
            FpKind::Eq | FpKind::Lt | FpKind::Le | FpKind::Unordered => Width::B1,
            FpKind::Add
            | FpKind::Sub
            | FpKind::Mul
            | FpKind::Div
            | FpKind::Fma
            | FpKind::Sqrt
            | FpKind::FromInt { .. } => self.format.width(),
        }
    }
}
