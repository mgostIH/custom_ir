//! Thin re-export adapter delegating runtime subprocess handling to `ir-sdk::live::process`.

use std::path::{Path, PathBuf};

pub(super) use ir_sdk::live::process::AdapterProcess;

pub(super) fn locate(explicit: Option<&Path>) -> Result<PathBuf, String> {
    ir_sdk::live::process::locate_linux_adapter(explicit).map_err(|e| e.to_string())
}

pub(super) fn locate_named(
    binary_name: &str,
    env_var: &str,
    explicit: Option<&Path>,
) -> Result<PathBuf, String> {
    ir_sdk::live::process::locate_named(binary_name, env_var, explicit).map_err(|e| e.to_string())
}
