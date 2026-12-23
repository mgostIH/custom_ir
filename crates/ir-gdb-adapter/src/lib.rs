//! Pure-Rust safe GDB Remote Serial Protocol (RSP) adapter for IRPB v7.
//!
//! Advertises `CAP_OBSERVE | CAP_MUTATE` (no `CAP_REVERSIBLE`, no
//! `CAP_HW_WATCHPOINT`), verifies bound remote executable bytes before accepting
//! IRPB `Hello`, and performs zero `unsafe` code with zero external crates.
#![forbid(unsafe_code)]

pub mod attest;
pub mod machine;
pub mod regs;
pub mod rsp;
pub mod xml;

pub use attest::{AttestSpan, RemotePlacement, attest_remote};
pub use machine::{CloseMode, GdbConfig, GdbMachine};
pub use regs::RegLayout;
pub use rsp::{RspClient, StopReply};
