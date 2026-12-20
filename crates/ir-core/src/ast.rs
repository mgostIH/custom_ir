//! Algebraic IR. Block identifiers index `Function::blocks`; value identifiers are function-local.
use crate::observation::StatusSlot;
pub use crate::bits::{Bits, Width};
pub use crate::fp::*;

macro_rules! id {
    ($name:ident, $ty:ty) => {
        #[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
        #[serde(transparent)]
        pub struct $name(pub $ty);
    };
}
id!(ValueId, u32);
id!(BlockId, u32);
id!(RegId, u16);
id!(ContextId, u32);
pub type Pc = u64;

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct Binding {
    pub id: ValueId,
    pub width: Width,
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Operand {
    Value(ValueId),
    Imm(Bits),
}

macro_rules! mnemonics {
    ($name:ident { $($variant:ident => $text:literal),+ $(,)? }) => {
        #[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
        pub enum $name { $($variant),+ }
        impl $name {
            pub const ALL: &'static [Self] = &[$(Self::$variant),+];
            pub const fn name(self) -> &'static str {
                match self { $(Self::$variant => $text),+ }
            }
        }
    }
}
mnemonics!(Unary { Not=>"not", Neg=>"neg", Clz=>"clz", Ctz=>"ctz", Popcnt=>"popcnt" });
mnemonics!(Binary {
    Add=>"add", Sub=>"sub", Mul=>"mul", UDiv=>"udiv", SDiv=>"sdiv", URem=>"urem", SRem=>"srem",
    And=>"and", Or=>"or", Xor=>"xor", Shl=>"shl", LShr=>"lshr", AShr=>"ashr", Rol=>"rol", Ror=>"ror",
    Eq=>"eq", Ne=>"ne", ULt=>"ult", ULe=>"ule", SLt=>"slt", SLe=>"sle",
});
impl Binary {
    pub const fn is_comparison(self) -> bool {
        match self {
            Self::Eq | Self::Ne | Self::ULt | Self::ULe | Self::SLt | Self::SLe => true,
            Self::Add | Self::Sub | Self::Mul | Self::UDiv | Self::SDiv | Self::URem
            | Self::SRem | Self::And | Self::Or | Self::Xor | Self::Shl | Self::LShr
            | Self::AShr | Self::Rol | Self::Ror => false,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, serde::Serialize, serde::Deserialize)]
pub enum Endian {
    Little,
    Big,
}

/// Minimum required alignment in bytes. Width is the accessed data width, not the address width.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, serde::Serialize, serde::Deserialize)]
pub struct Access {
    pub width: Width,
    pub endian: Endian,
    pub align: u16,
}

/// An IR-defined trap or an architecture-specific trap code.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TrapReason {
    Unimplemented,
    FpSubnormal,
    FpRoundingMode,
    FpControlState,
    Arch(u32),
}

impl std::fmt::Display for TrapReason {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Unimplemented => f.write_str("unimplemented"),
            Self::FpSubnormal => f.write_str("fp_subnormal"),
            Self::FpRoundingMode => f.write_str("fp_rounding_mode"),
            Self::FpControlState => f.write_str("fp_control_state"),
            Self::Arch(code) => std::fmt::Display::fmt(code, f),
        }
    }
}

/// A general ordering fence or an architecture-specific barrier code.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum BarrierReason {
    Fence,
    Arch(u32),
}

impl std::fmt::Display for BarrierReason {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::Fence => f.write_str("fence"),
            Self::Arch(code) => std::fmt::Display::fmt(code, f),
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum ObservationOp {
    RequireConcrete(Width),
    RequireValid(StatusSlot),
    Invalidate(StatusSlot),
    WriteStatus(StatusSlot),
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Op {
    Observe(ObservationOp),
    Const(Bits),
    Unary(Unary),
    Binary(Binary),
    Adc,
    Sbb,
    Select,
    Extract {
        lo: u16,
        width: Width,
    },
    Concat,
    ZExt(Width),
    SExt(Width),
    Trunc(Width),
    LaneMap {
        lane: Width,
        op: Binary,
    },
    ByteSelect,
    Fp(FpInst),
    ReadReg(RegId, Width),
    WriteReg(RegId, Width),
    ReadMem(Access),
    WriteMem(Access),
    /// Ordered host input by ID. The host cannot change CPU registers; it only observes
    /// them through a fault snapshot under the precise-fault contract.
    ReadInput(u32, Width),
    /// Any value of the width, chosen anew each time: what a model leaves
    /// open. Nothing observes it happen, no host supplies it and no
    /// execution can run it; only analyses, which must assume every value.
    Havoc(Width),
    Trap(TrapReason),
    Barrier(BarrierReason),
    DeviceRead(u32, Width),
    DeviceWrite(u32, Width),
}
impl Op {
    /// Only total pure operations can be speculated, eliminated, or moved across a state write.
    pub fn is_total_pure(&self) -> bool {
        self.is_pure() && !matches!(self, Self::Fp(_))
    }
    pub fn is_pure(&self) -> bool {
        match self {
            Self::Const(_)
            | Self::Unary(_)
            | Self::Binary(_)
            | Self::Adc
            | Self::Sbb
            | Self::Select
            | Self::Extract { .. }
            | Self::Concat
            | Self::ZExt(_)
            | Self::SExt(_)
            | Self::Trunc(_)
            | Self::LaneMap { .. }
            | Self::Fp(_)
            | Self::ByteSelect => true,
            Self::Observe(_)
            | Self::ReadReg(..)
            | Self::WriteReg(..)
            | Self::ReadMem(_)
            | Self::WriteMem(_)
            | Self::ReadInput(..)
            | Self::Havoc(_)
            | Self::Trap(_)
            | Self::Barrier(_)
            | Self::DeviceRead(..)
            | Self::DeviceWrite(..) => false,
        }
    }
}

#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Inst {
    pub results: Vec<Binding>,
    pub op: Op,
    pub args: Vec<Operand>,
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Edge {
    pub block: BlockId,
    pub args: Vec<Operand>,
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Term {
    Jump(Edge),
    BranchIf {
        cond: Operand,
        yes: Edge,
        no: Edge,
    },
    IndirectJump {
        context: Operand,
        target: Operand,
    },
    Call {
        context: Operand,
        target: Operand,
        continuation: Edge,
    },
    Return(Vec<Operand>),
    TrapExit(TrapReason),
}

macro_rules! term_visitors {
    ($edges:ident, $visit:ident $(,$mut:tt)?) => {
        pub fn $edges(&$($mut)? self) -> impl Iterator<Item=&$($mut)? Edge> {
            match self {
                Self::Jump(e) | Self::Call{continuation:e,..} => [Some(e), None],
                Self::BranchIf{yes,no,..} => [Some(yes),Some(no)],
                Self::IndirectJump{..}|Self::Return(_)|Self::TrapExit(_) => [None,None],
            }.into_iter().flatten()
        }
        pub fn $visit(&$($mut)? self, mut f: impl FnMut(&$($mut)? Operand)) {
            match self {
                Self::BranchIf{cond,..}=>f(cond),
                Self::IndirectJump{context,target}|Self::Call{context,target,..}=>{f(context);f(target);}
                Self::Return(vs)=>vs.into_iter().for_each(&mut f),
                Self::Jump(_)|Self::TrapExit(_)=>{}
            }
            for edge in self.$edges(){for v in &$($mut)? edge.args{f(v);}}
        }
    };
}
impl Term {
    term_visitors!(edges, visit_operands);
    term_visitors!(edges_mut, visit_operands_mut, mut);
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Block {
    pub params: Vec<Binding>,
    pub insts: Vec<Inst>,
    pub term: Term,
}
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Function {
    pub name: String,
    pub params: Vec<Binding>,
    pub returns: Vec<Width>,
    pub blocks: Vec<Block>,
}
