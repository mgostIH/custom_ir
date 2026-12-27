//! Thin CLI launcher adapter for `custom-ir index` and `custom-ir trace-audit`.
//!
//! Round 90 W2 Arm A replaces these stubs using **`ir_sdk` and `std` only**.

use std::{ffi::OsString, process::ExitCode};

pub(crate) fn help_index() -> &'static str {
    "Usage: custom-ir index <elf|pe|gba|n64> [OPTIONS]\n"
}

pub(crate) fn help_trace_audit() -> &'static str {
    "Usage: custom-ir trace-audit <INDEX> <TRACE> [--format text|json]\n"
}

pub(crate) fn run_index(_args: &[OsString]) -> ExitCode {
    eprintln!("custom-ir index: launcher not yet wired");
    ExitCode::from(2)
}

pub(crate) fn run_trace_audit(_args: &[OsString]) -> ExitCode {
    eprintln!("custom-ir trace-audit: launcher not yet wired");
    ExitCode::from(2)
}
