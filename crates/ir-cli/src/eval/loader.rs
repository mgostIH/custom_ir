//! Loader byte admission shared by evaluation, inspection and checking.
//!
//! Thin CLI adapter delegating directly to `ir_sdk::eval`.

pub(crate) use ir_sdk::eval::{
    cartridge_elf, concrete_readonly, guard_loader_bytes, unverified_instruction,
};
