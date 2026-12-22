//! Pre-release adversarial public-surface audit: malformed inputs must exit
//! cleanly without panics or leaking Rust `{:?}` debug formatting.
use std::process::Command;

fn bin() -> Command {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
}

fn assert_clean_failure(mut cmd: Command, label: &str) {
    let out = cmd.output().expect("spawn custom-ir");
    let code = out.status.code().expect("terminated normally (no signal/abort)");
    assert!(
        matches!(code, 1 | 2),
        "{label}: expected exit code 1 or 2, got {code}; stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stderr = String::from_utf8_lossy(&out.stderr);
    assert!(!stderr.contains("panicked at"), "{label}: panic leaked: {stderr}");
}

#[test]
fn malformed_images_and_json_fail_cleanly() {
    let dir = std::env::temp_dir().join(format!("ir-cli-adv-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);

    let bad_elf = dir.join("bad.elf");
    std::fs::write(&bad_elf, b"\x7fELF\x02\x01").expect("write");
    assert_clean_failure({ let mut c = bin(); c.args(["elf", bad_elf.to_str().unwrap()]); c }, "truncated elf");

    let bad_pe = dir.join("bad.dll");
    std::fs::write(&bad_pe, b"MZ\x00\x00").expect("write");
    assert_clean_failure({ let mut c = bin(); c.args(["pe", bad_pe.to_str().unwrap()]); c }, "truncated pe");

    let bad_n64 = dir.join("bad.n64");
    std::fs::write(&bad_n64, b"\x80\x37\x12\x40").expect("write");
    assert_clean_failure({ let mut c = bin(); c.args(["n64", bad_n64.to_str().unwrap()]); c }, "truncated n64");

    let bad_json = dir.join("bad.json");
    std::fs::write(&bad_json, b"{not valid json").expect("write");
    assert_clean_failure(
        { let mut c = bin(); c.args(["overlay", "apply-batch", "--batch", bad_json.to_str().unwrap(), "--overlay", bad_json.to_str().unwrap(), "--image-sha1", "0000000000000000000000000000000000000000"]); c },
        "corrupt batch json",
    );
    assert_clean_failure(
        { let mut c = bin(); c.args(["trace", "import", "--input", bad_json.to_str().unwrap(), "--output", dir.join("out.json").to_str().unwrap(), "--elf", bad_elf.to_str().unwrap()]); c },
        "corrupt trace import",
    );
    assert_clean_failure(
        { let mut c = bin(); c.args(["runtime", "probe", "--gdb", "not-a-host", "--elf", bad_elf.to_str().unwrap()]); c },
        "invalid gdb endpoint",
    );
    assert_clean_failure(
        { let mut c = bin(); c.args(["--bogus-flag-xyz"]); c },
        "unknown top-level flag",
    );

    let _ = std::fs::remove_dir_all(&dir);
}
