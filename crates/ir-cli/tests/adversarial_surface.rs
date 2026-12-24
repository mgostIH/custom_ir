//! Pre-release adversarial public-surface audit: malformed inputs must exit
//! cleanly without panics or leaking Rust `{:?}` debug formatting.
use std::process::Command;

fn bin() -> Command {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
}

fn assert_clean_failure(cmd: Command, label: &str) {
    let _ = assert_clean_failure_output(cmd, label);
}

fn assert_clean_failure_after_path(cmd: Command, label: &str, path: &std::path::Path, needles: &[&str]) {
    let stderr = assert_clean_failure_output(cmd, label);
    let mut scrubbed = stderr.clone();
    if let Some(full) = path.to_str() {
        scrubbed = scrubbed.replace(full, "<path>");
    }
    if let Some(name) = path.file_name().and_then(|n| n.to_str()) {
        scrubbed = scrubbed.replace(name, "<file>");
    }
    let lower = scrubbed.to_ascii_lowercase();
    assert!(
        needles.iter().any(|n| lower.contains(&n.to_ascii_lowercase())),
        "{label}: expected stderr diagnostic (excluding path) to contain one of {needles:?}, got: {stderr:?}"
    );
}

fn assert_clean_failure_output(mut cmd: Command, label: &str) -> String {
    let out = cmd.output().expect("spawn custom-ir");
    let code = out.status.code().expect("terminated normally (no signal/abort)");
    assert!(
        matches!(code, 1 | 2),
        "{label}: expected exit code 1 or 2, got {code}; stdout={:?} stderr={:?}",
        String::from_utf8_lossy(&out.stdout),
        String::from_utf8_lossy(&out.stderr)
    );
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    assert!(!stderr.contains("panicked at"), "{label}: panic leaked: {stderr}");
    stderr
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

#[test]
fn adversarial_patch_and_overlay_inputs_fail_cleanly() {
    let dir = std::env::temp_dir().join(format!("ir-cli-adv-patch-{}", std::process::id()));
    let _ = std::fs::remove_dir_all(&dir);
    std::fs::create_dir_all(&dir).expect("mkdir");

    let valid_src = dir.join("tiny.c");
    let valid_elf = dir.join("tiny.elf");
    std::fs::write(&valid_src, b"int main(void) { return 0; }\n").expect("write src");
    let cc_ok = Command::new("/usr/bin/cc")
        .args(["-O0", "-no-pie"])
        .arg(&valid_src)
        .arg("-o")
        .arg(&valid_elf)
        .status()
        .is_ok_and(|s| s.success());
    assert!(cc_ok, "cc failed");

    // 1. Truncated, non-UTF8, oversized, and wrong-base PatchSet JSON files.
    let trunc_patch = dir.join("trunc.json");
    std::fs::write(&trunc_patch, br#"{"format_version":1,"base_sha1":"#).expect("write");
    assert_clean_failure_after_path(
        { let mut c = bin(); c.args(["patch", "verify", "--file"]).arg(&trunc_patch).arg("--elf").arg(&valid_elf); c },
        "truncated patch json",
        &trunc_patch,
        &["eof", "json", "parse"],
    );

    let target_tag = ir_workbench::workspace::patches::format_target_tag(arch_common::MachineTarget::X86_SYSV);
    let zero_rev = "0".repeat(64);
    let non_utf8_patch = dir.join("nonutf8.json");
    assert!(
        bin().args(["patch", "init", "--file"]).arg(&non_utf8_patch).args(["--elf"]).arg(&valid_elf).args(["--name", "UTF8_MARK"]).status().expect("patch init").success(),
        "valid base patch init must succeed"
    );
    assert!(
        bin().args(["patch", "show", "--file"]).arg(&non_utf8_patch).status().expect("patch show valid").success(),
        "valid patch show must succeed before byte flip"
    );
    let mut non_utf8_bytes = std::fs::read(&non_utf8_patch).expect("read valid patch");
    let mark_pos = non_utf8_bytes.windows(b"UTF8_MARK".len()).position(|w| w == b"UTF8_MARK").expect("marker in valid patch");
    non_utf8_bytes[mark_pos] = 0xff;
    std::fs::write(&non_utf8_patch, non_utf8_bytes).expect("write");
    assert_clean_failure_after_path(
        { let mut c = bin(); c.args(["patch", "show", "--file"]).arg(&non_utf8_patch); c },
        "non-utf8 patch json",
        &non_utf8_patch,
        &["utf-8", "utf8", "unicode"],
    );

    let big_patch = dir.join("oversized.json");
    std::fs::write(&big_patch, vec![b' '; (2 << 20) + 16]).expect("write");
    assert_clean_failure_after_path(
        { let mut c = bin(); c.args(["patch", "show", "--file"]).arg(&big_patch); c },
        "oversized patch json",
        &big_patch,
        &["exceeds", "too large", "limit", "bytes"],
    );

    let wrong_base_patch = dir.join("wrong_base.json");
    let fake_sha = "f".repeat(40);
    std::fs::write(
        &wrong_base_patch,
        format!(
            r#"{{"format_version":1,"base_sha1":"{fake_sha}","target":"{target_tag}","static_base":"0x0","revision_id":"{zero_rev}","edits":[]}}"#
        ),
    )
    .expect("write");
    assert_clean_failure_after_path(
        { let mut c = bin(); c.args(["patch", "verify", "--file"]).arg(&wrong_base_patch).arg("--elf").arg(&valid_elf); c },
        "wrong-base patch json",
        &wrong_base_patch,
        &["base_sha1", "sha1", "mismatch", "does not match"],
    );

    // 2. Duplicate overlapping edit inside PatchSet JSON.
    let dup_patch = dir.join("dup.json");
    let elf_sha = ir_image::hex_digest(arch_common::image_sha1(&std::fs::read(&valid_elf).expect("read elf")));
    std::fs::write(
        &dup_patch,
        format!(
            r#"{{"format_version":1,"base_sha1":"{elf_sha}","target":"{target_tag}","static_base":"0x0","revision_id":"{zero_rev}","edits":[{{"addr":"0x401000","original_hex":"90","replacement_hex":"91"}},{{"addr":"0x401000","original_hex":"90","replacement_hex":"cc"}}]}}"#
        ),
    )
    .expect("write");
    assert_clean_failure_after_path(
        { let mut c = bin(); c.args(["patch", "verify", "--file"]).arg(&dup_patch).arg("--elf").arg(&valid_elf); c },
        "duplicate overlapping patch edit",
        &dup_patch,
        &["overlap"],
    );

    // 3. Symlink PatchSet JSON refused.
    #[cfg(unix)]
    {
        let link_patch = dir.join("link.json");
        std::os::unix::fs::symlink(&wrong_base_patch, &link_patch).expect("symlink");
        assert_clean_failure_after_path(
            { let mut c = bin(); c.args(["patch", "show", "--file"]).arg(&link_patch); c },
            "symlink patch json",
            &link_patch,
            &["symbolic link", "symlink", "regular file"],
        );
    }

    // 4. Corrupt, truncated, and non-UTF8 Overlay v2 files (isolated dirs so overlay ownership stays distinct).
    let bad_ov_dir = dir.join("ov_utf8");
    std::fs::create_dir_all(&bad_ov_dir).expect("mkdir ov_utf8");
    let bad_ov = bad_ov_dir.join("bad_overlay.json");
    let ov_batch = bad_ov_dir.join("bad_ov_batch.json");
    std::fs::write(&bad_ov, format!(r#"{{"overlay_version":2,"revision":0,"image_sha1":"{elf_sha}"}}"#)).expect("write ov");
    std::fs::write(
        &ov_batch,
        r#"{"format_version":1,"ops":[{"op":"set-enum","name":"Mode","def":{"width":32,"members":{"0":{"value":"UTF8_OV_MARK","provenance":"analyst"}}}}]}"#,
    ).expect("write batch");
    assert!(
        bin().args(["overlay", "apply-batch", "--batch"]).arg(&ov_batch).arg("--overlay").arg(&bad_ov).args(["--image-sha1", &elf_sha]).status().expect("apply").success(),
        "valid overlay apply-batch must succeed"
    );
    assert!(
        bin().args(["overlay", "search", "--overlay"]).arg(&bad_ov).status().expect("search valid").success(),
        "valid overlay search must succeed before byte flip"
    );
    let mut bad_ov_bytes = std::fs::read(&bad_ov).expect("read valid overlay");
    let ov_mark = bad_ov_bytes.windows(b"UTF8_OV_MARK".len()).position(|w| w == b"UTF8_OV_MARK").expect("marker in valid overlay");
    bad_ov_bytes[ov_mark] = 0xff;
    std::fs::write(&bad_ov, bad_ov_bytes).expect("write");
    assert_clean_failure_after_path(
        { let mut c = bin(); c.args(["overlay", "search", "--overlay"]).arg(&bad_ov); c },
        "corrupt non-utf8 overlay",
        &bad_ov,
        &["utf-8", "utf8", "unicode"],
    );
    let trunc_ov = dir.join("trunc_overlay.json");
    std::fs::write(&trunc_ov, br#"{"overlay_version":2,"revision":"#).expect("write");
    assert_clean_failure_after_path(
        { let mut c = bin(); c.args(["overlay", "search", "--overlay"]).arg(&trunc_ov); c },
        "truncated valid-utf8 overlay",
        &trunc_ov,
        &["eof", "expected", "invalid"],
    );
    let wrong_ver_ov = dir.join("wrong_ver_overlay.json");
    std::fs::write(
        &wrong_ver_ov,
        format!(r#"{{"overlay_version":999,"revision":0,"image_sha1":"{elf_sha}"}}"#),
    )
    .expect("write");
    assert_clean_failure_after_path(
        { let mut c = bin(); c.args(["overlay", "search", "--overlay"]).arg(&wrong_ver_ov); c },
        "wrong overlay version",
        &wrong_ver_ov,
        &["version", "999", "unsupported"],
    );

    let _ = std::fs::remove_dir_all(&dir);
}
