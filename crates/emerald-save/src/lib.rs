//! Hardware-grounded GBA analysis drivers. No emulator linkage or ROM dependency.
pub mod button;
pub mod cartridge;
pub mod trace_replay;

use std::path::PathBuf;

/// Environment variable naming the pokeemerald checkout for explicit real runs.
pub const CHECKOUT_ENV: &str = "POKEEMERALD_DIR";

/// The directory holding `pokeemerald.elf` and `pokeemerald.gba` for an explicit
/// real run: `--checkout DIR` when given, else `$POKEEMERALD_DIR`. No path is
/// guessed, and a missing image is an error for the caller, never a skip.
pub fn checkout(explicit: Option<PathBuf>) -> Result<PathBuf, String> {
    explicit
        .or_else(|| std::env::var_os(CHECKOUT_ENV).filter(|dir| !dir.is_empty()).map(PathBuf::from))
        .ok_or_else(|| format!("a real Emerald run needs --checkout DIR or the {CHECKOUT_ENV} environment variable"))
}
