//! Cargo may put the test under PROFILE/deps or PROFILE/build/CRATE/HASH/deps.
use std::path::PathBuf;

pub(crate) fn sibling(name: &str) -> PathBuf {
    let executable = std::env::current_exe().expect("test executable");
    let profile = executable
        .ancestors()
        .find(|p| p.ends_with("build"))
        .or_else(|| executable.ancestors().find(|p| p.ends_with("deps")))
        .and_then(std::path::Path::parent)
        .expect("Cargo profile");
    profile.join(name)
}
