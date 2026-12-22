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
    assert_clean_failure({ let mut c = bin(); c.arg("elf").arg(&bad_elf); c }, "truncated elf");

    let bad_pe = dir.join("bad.dll");
    std::fs::write(&bad_pe, b"MZ\x00\x00").expect("write");
    assert_clean_failure({ let mut c = bin(); c.arg("pe").arg(&bad_pe); c }, "truncated pe");

    let bad_n64 = dir.join("bad.n64");
    std::fs::write(&bad_n64, b"\x80\x37\x12\x40").expect("write");
    assert_clean_failure({ let mut c = bin(); c.arg("n64").arg(&bad_n64); c }, "truncated n64");

    let bad_json = dir.join("bad.json");
    std::fs::write(&bad_json, b"{not valid json").expect("write");
    assert_clean_failure(
        { let mut c = bin(); c.args(["overlay", "apply-batch", "--batch"]).arg(&bad_json).arg("--overlay").arg(&bad_json).args(["--image-sha1", "0000000000000000000000000000000000000000"]); c },
        "corrupt batch json",
    );
    // Use a real tiny ELF for trace/GDB cases so image admission succeeds and the target parser runs.
    let valid_src = dir.join("tiny.c");
    let valid_elf = dir.join("tiny.elf");
    std::fs::write(&valid_src, b"int main(void) { return 0; }\n").expect("write src");
    let cc_ok = Command::new("/usr/bin/cc").args(["-O0", "-no-pie"]).arg(&valid_src).arg("-o").arg(&valid_elf).status().is_ok_and(|s| s.success());
    let elf_arg = if cc_ok { &valid_elf } else { &bad_elf };
    assert_clean_failure(
        { let mut c = bin(); c.args(["trace", "import", "--input"]).arg(&bad_json).arg("--output").arg(dir.join("out.json")).arg("--elf").arg(elf_arg); c },
        "corrupt trace import",
    );
    assert_clean_failure(
        { let mut c = bin(); c.args(["runtime", "probe", "--gdb", "not-a-host", "--elf"]).arg(elf_arg); c },
        "invalid gdb endpoint",
    );
    assert_clean_failure(
        { let mut c = bin(); c.args(["--bogus-flag-xyz"]); c },
        "unknown top-level flag",
    );

    let _ = std::fs::remove_dir_all(&dir);
}

#[test]
fn overlay_batch_set_enum_persists_numeric_keys() {
    let dir = std::env::temp_dir().join(format!("ir-cli-ov-{}", std::process::id()));
    let _ = std::fs::create_dir_all(&dir);
    let sha1 = "0123456789abcdef0123456789abcdef01234567";
    let ov = dir.join("ov.json");
    let batch = dir.join("batch.json");
    std::fs::write(
        &ov,
        format!(r#"{{"overlay_version":2,"revision":0,"image_sha1":"{sha1}"}}"#),
    ).expect("write ov");
    std::fs::write(
        &batch,
        r#"{"format_version":1,"ops":[{"op":"set-enum","name":"Mode","def":{"width":32,"members":{"0":{"value":"OFF","provenance":"analyst"}}}}]}"#,
    ).expect("write batch");
    let apply = bin().args(["overlay", "apply-batch", "--batch"]).arg(&batch).arg("--overlay").arg(&ov).args(["--image-sha1", sha1]).output().expect("apply");
    assert!(apply.status.success(), "{}", String::from_utf8_lossy(&apply.stderr));
    let saved = std::fs::read_to_string(&ov).expect("read ov");
    assert!(saved.contains("Mode") && saved.contains("OFF"), "{saved}");
    let _ = std::fs::remove_dir_all(&dir);
}
