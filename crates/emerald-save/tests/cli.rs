use std::process::Command;

#[test]
fn explicit_real_checkout_without_images_exits_nonzero() {
    let output = Command::new(env!("CARGO_BIN_EXE_emerald-save"))
        .args(["--real", "--checkout", "/nonexistent"])
        .output()
        .expect("emerald-save binary runs");
    assert!(!output.status.success(), "missing ROM must not be a successful skip");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("missing pokeemerald.elf in /nonexistent"), "{stderr}");
    assert!(!String::from_utf8_lossy(&output.stdout).contains("SKIP"));
}

#[test]
fn real_without_checkout_or_environment_names_both() {
    let output = Command::new(env!("CARGO_BIN_EXE_emerald-save"))
        .arg("--real")
        .env_remove("POKEEMERALD_DIR")
        .output()
        .expect("emerald-save binary runs");
    assert!(!output.status.success());
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(stderr.contains("--checkout") && stderr.contains("POKEEMERALD_DIR"), "{stderr}");
}
