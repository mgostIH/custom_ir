//! Thin CLI launcher adapter for `custom-ir pseudo` and `custom-ir inspect`.
//!
//! Round 90 W2 Arm B replaces these stubs using **`ir_sdk` and `std` only**.

use std::{ffi::OsString, process::ExitCode};

pub(crate) fn help_pseudo() -> &'static str {
    "Usage: custom-ir pseudo <IMAGE> <SELECTOR> [OPTIONS]\n"
}

pub(crate) fn help_inspect() -> &'static str {
    "Usage: custom-ir inspect <IMAGE> <SELECTOR> [OPTIONS]\n"
}

pub(crate) fn run_pseudo(_args: &[OsString]) -> ExitCode {
    eprintln!("custom-ir pseudo: launcher not yet wired");
    ExitCode::from(2)
}

pub(crate) fn run_inspect(_args: &[OsString]) -> ExitCode {
    eprintln!("custom-ir inspect: launcher not yet wired");
    ExitCode::from(2)
}
