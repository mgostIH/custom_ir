//! Observable register state at instruction boundaries. This contract does not weaken memory
//! ordering or change access addresses, widths, values, callbacks, or host event ordering.
use crate::ast::Op;

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum MemoryContract {
    /// Ordinary memory and input reads neither observe nor change CPU registers. On failure,
    /// the register snapshot is not part of equivalence; the faulting operation itself still is.
    #[default]
    Normal,
    /// An ordinary memory or input fault exposes all registers at the faulting instruction.
    /// Success still cannot change them. Use this when precise architectural exceptions matter.
    PreciseFaults,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum RegisterEffect {
    /// No externally visible register snapshot and no host register changes.
    Preserve,
    /// Register state must be committed; registers are unchanged on normal return.
    Observe,
    /// Observe register state and allow the external handler to replace it.
    Clobber,
}
impl MemoryContract {
    /// Effect on the host-visible register bank; explicit register accesses are handled
    /// directly by promotion and symbolic execution, not as opaque host calls.
    pub fn register_effect(self, op: &Op) -> RegisterEffect {
        match op {
            Op::ReadMem(_) | Op::WriteMem(_) | Op::ReadInput(..) => match self {
                Self::Normal => RegisterEffect::Preserve,
                Self::PreciseFaults => RegisterEffect::Observe,
            },
            // Status writes target a single explicitly bound carrier, not
            // arbitrary host state. Promotion handles that write directly.
            Op::Observe(_) | Op::Fp(_) => RegisterEffect::Observe,
            Op::DeviceRead(..) | Op::DeviceWrite(..) | Op::Barrier(_) | Op::Trap(_) => {
                RegisterEffect::Clobber
            }
            // Nothing happens that a host could see, and nothing can fault.
            Op::Havoc(_)
            | Op::ReadReg(..)
            | Op::WriteReg(..)
            | Op::Const(_)
            | Op::Unary(_)
            | Op::Binary(_)
            | Op::Adc
            | Op::Sbb
            | Op::Select
            | Op::Extract { .. }
            | Op::Concat
            | Op::ZExt(_)
            | Op::SExt(_)
            | Op::Trunc(_)
            | Op::LaneMap { .. }
            | Op::ByteSelect => RegisterEffect::Preserve,
        }
    }
}
