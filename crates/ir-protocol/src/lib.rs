//! Machine contracts and IRPB transport shared by controllers and adapters.
//! This boundary cannot depend on `ir-index`, even in tests. Index conversions
//! belong in `ir-workbench`.
//! ```compile_fail
//! use ir_index::Index;
//! fn adapter_cannot_open_an_index(_: &Index) {}
//! ```
#![forbid(unsafe_code)]

pub mod checkpoint;
pub mod contract;
pub mod dynamic;
pub mod error;
pub mod event;
pub mod machine;
pub mod probe;
pub mod state;
pub mod transport;

pub use arch_common::{AbiId, BinaryFormat, Isa, MachineTarget, Sha1, TargetProfile, image_sha1};
pub use ir_core::{ast::{Bits, ContextId, Endian, RegId, TrapReason, Width}, provenance::Address};

pub mod registers {
    pub mod x86 {
        pub use arch_common::registers::x86::{FLAGS, FS_BASE, GS_BASE, LONG, MXCSR, RFLAGS, RIP, RSP};
    }
    pub mod gba {
        pub use arch_common::registers::gba::{LR, PC, SP, T};
    }
}

pub use checkpoint::{CheckpointBudget, CheckpointStore};
pub use contract::*;
pub use dynamic::*;
pub use transport::protocol::{IRPB_MAX_VERSION, IrpbVersion, PROTOCOL_VERSION, PROTOCOL_VERSION_V9};
pub use error::*;
pub use event::*;
pub use machine::*;
pub use probe::*;
pub use state::*;
