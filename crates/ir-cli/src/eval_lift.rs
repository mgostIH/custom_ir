//! Link bounded, individually lifted machine windows without cross-window register promotion.
//!
//! Thin CLI adapter delegating directly to `ir_sdk::eval`.

pub(super) use ir_sdk::eval::{
    lift_body as body, normalize_x86, prepare_x86, preserve_uses, token_widths,
};
