//! Integration tests for `ir-sdk::live` sessions, compile-time safety
//! contracts, and both runnable live examples (`08` and `09`).

#![cfg(feature = "live")]
#![forbid(unsafe_code)]

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
))]
use std::fs;

use ir_image::{AdmissionPolicy, PatchEdit, PatchSet};
use ir_sdk::{
    live::{
        Gdb, GdbAttachConfig, GdbTargetSpec, KeysSource, Linux, Mgba, RTC_EPOCH_MAX,
        RTC_EPOCH_MIN, RtcEpoch, Session, parse_gba_key_mask,
    },
    prelude::*,
};

#[allow(dead_code)]
#[path = "../examples/08_live_patch_attestation/main.rs"]
mod ex08;

#[allow(dead_code)]
#[path = "../examples/09_emerald_rtc_gameplay/main.rs"]
mod ex09;

#[test]
fn portable_example_08_elf_and_patch_validation() {
    let elf_bytes = ex08::build_tiny_elf();
    let program = Program::<Elf64>::from_elf_bytes(elf_bytes).expect("admit tiny elf");
    let spec = GdbTargetSpec::from_elf(&program, "tiny.elf".into()).expect("elf gdb spec");
    assert_eq!(spec.sha1.to_string(), program.digest());
    let edit = PatchEdit::new(0x401000, vec![0xb8], vec![0xb9], None).expect("edit");
    assert!(program.apply_patch(PatchSet::from_edits(vec![edit]).expect("ps")).is_err());
}

#[test]
fn portable_example_09_rtc_keys_and_gpio_checks() {
    let dir = ex09::PrivateTempDir::new("port09").expect("private temp dir");
    let min = RtcEpoch::new(RTC_EPOCH_MIN).expect("min");
    let max = RtcEpoch::new(RTC_EPOCH_MAX).expect("max");
    assert!(min.get() < max.get());
    #[cfg(all(
        target_os = "linux",
        any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
    ))]
    {
        let keys_path = dir.path().join("sample.keys");
        fs::write(&keys_path, "10:Start\n").expect("write keys");
        KeysSource::File(keys_path)
            .validate()
            .expect("valid keys file");
    }
    let synth_rom = vec![0u8; 0x200];
    let synth_prog = Program::<Gba>::from_gba_bytes(synth_rom, None, AdmissionPolicy::AllowRawCartridge)
        .expect("admit synth gba");
    let spec = GdbTargetSpec::from_gba(&synth_prog, dir.path().join("synth.gba")).expect("spec");
    assert!(spec.exec_spans.iter().all(|s| {
        let end = s.static_va.saturating_add(s.len);
        end <= gba_image::HEADER_END || s.static_va >= gba_image::FOLDABLE_START
    }));
}

#[test]
#[ignore = "requires live ir-linux-adapter and ir-gdb-adapter (run with -- --ignored)"]
fn live_example_08_patch_attestation() {
    let dir = ex08::PrivateTempDir::new("test").expect("private temp dir");
    let summary = ex08::run_scenario(dir.path()).expect("example 08 scenario");
    assert!(
        summary.linux_diff_ran,
        "live_example_08 requires ir-linux-adapter"
    );
    assert!(summary.linux_diff_exact_match);
    assert!(
        summary.gdb_session_ran,
        "live_example_08 requires ir-gdb-adapter"
    );
    assert!(summary.patched_readback_ok, "patched bytes must read back");
    assert!(summary.reverted_readback_ok, "reverted bytes must read back");
    assert!(
        summary.mutated_after_revert_rejected,
        "observations must remain permanently rejected with CodeGenerationMutated"
    );
    assert!(
        summary.root_branch_also_rejected,
        "pre-mutation root branch must also remain rejected after code generation mutated"
    );
    assert!(summary.final_code_generation >= 2);
}

#[test]
#[ignore = "requires POKEEMERALD_DIR and MGBA_BUILD_DIR (run with -- --ignored)"]
fn live_example_09_emerald_rtc_gameplay() {
    let dir = ex09::PrivateTempDir::new("test").expect("private temp dir");
    let summary = ex09::run_scenario(dir.path()).expect("example 09 scenario");
    assert!(summary.invalid_epochs_rejected);
    assert!(summary.valid_epochs_accepted);
    assert!(summary.rtc_env_isolated);
    assert!(summary.keys_source_ok);
    assert!(summary.state_inputs_ok);
    assert!(summary.gpio_window_excluded);
    assert!(
        summary.live_emerald_ran,
        "live_example_09 requires POKEEMERALD_DIR and MGBA_BUILD_DIR"
    );
    assert!(
        summary.live_deterministic,
        "repeated Emerald replay must match across 32 KiB IWRAM + 16 KiB EWRAM + 21 regs"
    );
    assert!(
        summary.live_idle_diverged,
        "scripted gameplay keys must diverge from idle boot"
    );
    assert!(
        summary.live_epoch_diverged,
        "changing only RtcEpoch must diverge Emerald state"
    );
}

#[test]
fn rtc_epoch_and_keys_source_validation() {
    assert!(RtcEpoch::new(RTC_EPOCH_MIN - 1).is_err());
    assert!(RtcEpoch::new(RTC_EPOCH_MAX + 1).is_err());
    assert_eq!(RtcEpoch::new(RTC_EPOCH_MIN).expect("min").get(), 946_684_800);
    assert_eq!(RtcEpoch::new(RTC_EPOCH_MAX).expect("max").get(), 4_030_862_011);
    assert_eq!(parse_gba_key_mask("None").expect("none"), 0);
    assert_eq!(parse_gba_key_mask("0x3ff").expect("all"), 0x3ff);
    assert!(parse_gba_key_mask("0x400").is_err());
    assert!(KeysSource::Inline("A\0B".to_owned()).validate().is_err());
}

#[cfg(all(
    target_os = "linux",
    any(target_arch = "x86_64", target_arch = "x86", target_arch = "aarch64")
))]
#[test]
fn keys_file_rejects_symlinks() {
    let dir = ex09::PrivateTempDir::new("sym").expect("private temp dir");
    let real = dir.path().join("real.keys");
    let link = dir.path().join("link.keys");
    fs::write(&real, "10:Start\n").expect("write real");
    std::os::unix::fs::symlink(&real, &link).expect("symlink");
    assert!(KeysSource::File(link).validate().is_err());
}

#[test]
fn gdb_target_spec_rejects_mismatched_and_empty_foreign_revisions() {
    let elf_bytes = ex08::build_tiny_elf();
    let program = Program::<Elf64>::from_elf_bytes(elf_bytes).expect("admit elf");
    let mut spec =
        GdbTargetSpec::from_elf(&program, "tiny.elf".into()).expect("elf gdb spec");
    let synth_rom = vec![0u8; 0x200];
    let gba = Program::<Gba>::from_gba_bytes(synth_rom, None, AdmissionPolicy::AllowRawCartridge)
        .expect("admit gba");
    let gba_edit = PatchEdit::new(0x0800_0100, vec![0x00], vec![0x01], None).expect("edit");
    let gba_rev = gba
        .apply_patch(PatchSet::from_edits(vec![gba_edit]).expect("ps"))
        .expect("rev");
    assert!(spec.apply_revision(gba_rev.revision()).is_err());

    let foreign_empty = gba
        .image()
        .with_patch_set(PatchSet::empty())
        .expect("empty foreign revision");
    assert!(spec.apply_revision(&foreign_empty).is_err());
}

#[cfg(unix)]
#[test]
fn attach_gdb_rejects_mismatched_or_patched_spec_before_spawn() {
    let elf_bytes = ex08::build_tiny_elf();
    let program = Program::<Elf64>::from_elf_bytes(elf_bytes.clone()).expect("admit elf");
    let mut cfg = GdbAttachConfig::new("127.0.0.1:1".to_owned());
    cfg.adapter = Some("/nonexistent/ir-gdb-adapter".into());

    let synth_rom = vec![0u8; 0x200];
    let gba = Program::<Gba>::from_gba_bytes(synth_rom, None, AdmissionPolicy::AllowRawCartridge)
        .expect("admit gba");
    let gba_spec = GdbTargetSpec::from_gba(&gba, "synth.gba".into()).expect("gba spec");
    let err_target = Session::<Elf64, Gdb>::attach_gdb(&program, &gba_spec, &cfg)
        .err()
        .expect("target mismatch must fail before spawn");
    assert!(!err_target.to_string().contains("nonexistent"), "{err_target}");

    let mut bad_digest = GdbTargetSpec::from_elf(&program, "tiny.elf".into()).expect("elf spec");
    bad_digest.sha1.0[0] ^= 0xff;
    bad_digest.effective_sha1 = bad_digest.sha1;
    let err_digest = Session::<Elf64, Gdb>::attach_gdb(&program, &bad_digest, &cfg)
        .err()
        .expect("digest mismatch must fail before spawn");
    assert!(err_digest.to_string().contains("SHA-1"), "{err_digest}");

    let mut bad_base = GdbTargetSpec::from_elf(&program, "tiny.elf".into()).expect("elf spec");
    bad_base.static_base = 0xdead_0000;
    let err_base = Session::<Elf64, Gdb>::attach_gdb(&program, &bad_base, &cfg)
        .err()
        .expect("load base mismatch must fail before spawn");
    assert!(err_base.to_string().contains("static_base"), "{err_base}");

    let mut patched_spec = GdbTargetSpec::from_elf(&program, "tiny.elf".into()).expect("elf spec");
    patched_spec.effective_sha1.0[0] ^= 0x01;
    let err_patched = Session::<Elf64, Gdb>::attach_gdb(&program, &patched_spec, &cfg)
        .err()
        .expect("patched spec must fail base attach before spawn");
    assert!(err_patched.to_string().contains("unmodified base"), "{err_patched}");

    let mut shortened_exec = GdbTargetSpec::from_elf(&program, "tiny.elf".into()).expect("elf spec");
    shortened_exec.exec_spans[0].len -= 1;
    let err_exec = Session::<Elf64, Gdb>::attach_gdb(&program, &shortened_exec, &cfg)
        .err()
        .expect("shortened exec_spans must fail before spawn");
    assert!(err_exec.to_string().contains("exec_spans"), "{err_exec}");
}

#[cfg(unix)]
#[test]
fn collect_gdb_recording_rejects_tampered_spec_before_spawn() {
    let dir = ex08::PrivateTempDir::new("collect_spec").expect("temp dir");
    let elf_path = dir.path().join("tiny.elf");
    let elf_bytes = ex08::build_tiny_elf();
    std::fs::write(&elf_path, &elf_bytes).expect("write elf");
    let program = Program::<Elf64>::from_elf_bytes(elf_bytes.clone()).expect("admit elf");
    let adapter = std::path::Path::new("/nonexistent/ir-gdb-adapter");

    let mut shortened_exec = GdbTargetSpec::from_elf(&program, elf_path.clone()).expect("elf spec");
    shortened_exec.exec_spans[0].len -= 1;
    let err_exec = ir_sdk::live::gdb::collect_gdb_recording(
        &shortened_exec,
        adapter,
        "127.0.0.1:1",
        None,
        1000,
        64,
        ir_sdk::live::GdbClosePolicy::Detach,
        ir_sdk::live::GdbVerificationPolicy::VerifiedOnly,
        &[],
    )
    .expect_err("shortened exec_spans must fail before spawn");
    assert!(err_exec.to_string().contains("exec_spans"), "{err_exec}");
    assert!(!err_exec.to_string().contains("nonexistent"), "{err_exec}");

    // Mutate raw_bytes AND sha1 consistently: disk re-read must still reject before spawn.
    let mut tampered_bytes = elf_bytes;
    let last = tampered_bytes.len() - 1;
    tampered_bytes[last] ^= 0xff;
    let tampered_prog = Program::<Elf64>::from_elf_bytes(tampered_bytes).expect("admit tampered");
    let tampered_spec = GdbTargetSpec::from_elf(&tampered_prog, elf_path.clone()).expect("tampered spec");
    let err_disk = ir_sdk::live::gdb::collect_gdb_recording(
        &tampered_spec,
        adapter,
        "127.0.0.1:1",
        None,
        1000,
        64,
        ir_sdk::live::GdbClosePolicy::Detach,
        ir_sdk::live::GdbVerificationPolicy::VerifiedOnly,
        &[],
    )
    .expect_err("caller-mutated raw_bytes must fail against disk image before spawn");
    assert!(err_disk.to_string().contains("SHA-1"), "{err_disk}");
    assert!(!err_disk.to_string().contains("nonexistent"), "{err_disk}");

    // Positive patched fixed-address ET_EXEC descriptor must pass validation and reach spawn.
    let edit = PatchEdit::new(
        ex08::PATCH_VA,
        ex08::ORIG_PATCH_BYTES.to_vec(),
        ex08::NEW_PATCH_BYTES.to_vec(),
        Some("et-exec-patch".to_owned()),
    )
    .expect("edit");
    let rev = program
        .apply_patch(PatchSet::from_edits(vec![edit]).expect("patch set"))
        .expect("apply patch");
    let mut patched_spec = GdbTargetSpec::from_elf(&program, elf_path).expect("base spec");
    patched_spec.apply_revision(rev.revision()).expect("apply revision to spec");
    let err_spawn = ir_sdk::live::gdb::collect_gdb_recording(
        &patched_spec,
        adapter,
        "127.0.0.1:1",
        None,
        1000,
        64,
        ir_sdk::live::GdbClosePolicy::Detach,
        ir_sdk::live::GdbVerificationPolicy::VerifiedOnly,
        &[],
    )
    .expect_err("missing adapter after validation passes");
    assert!(
        err_spawn.to_string().contains("nonexistent")
            || err_spawn.to_string().contains("No such file")
            || err_spawn.to_string().contains("ir-gdb-adapter"),
        "expected valid patched ET_EXEC spec to pass validation and reach spawn, got: {err_spawn}"
    );
}

#[test]
fn session_method_signatures_bind_targets_and_backends() {
    // Compile-time check that key backend/target-scoped constructors and methods exist.
    let _linux_launch = Session::<Elf64, Linux>::launch_linux;
    let _mgba_launch = Session::<Gba, Mgba>::launch_mgba;
    let _gdb_apply_elf = Session::<Elf64, Gdb>::apply_revision;
    let _gdb_apply_pe = Session::<Pe64, Gdb>::apply_revision;
    let _gdb_apply_gba = Session::<Gba, Gdb>::apply_revision;
    let _gdb_apply_n64 = Session::<N64, Gdb>::apply_revision;
}

#[cfg(feature = "gba-replay")]
#[test]
fn gba_replay_feature_helpers_link_and_reject_empty_trace() {
    let cpu = arch_gba::trace::Cpu {
        cpsr: 0,
        regs: [0u32; 16],
    };
    let trace = arch_gba::trace::Trace {
        version: "1".to_owned(),
        rom_sha1: [0u8; 20],
        frame: 0,
        keys: 0,
        initial: cpu,
        final_state: cpu,
        initial_ram: std::collections::BTreeMap::new(),
        final_ram: std::collections::BTreeMap::new(),
        initial_events: Vec::new(),
        steps: Vec::new(),
    };
    assert!(ir_sdk::live::verify_gba_trace(&trace).is_err());
    assert!(ir_sdk::live::solve_emerald_button_branch(&trace).is_err());
}

#[cfg(unix)]
#[test]
#[ignore = "requires live ir-gdb-adapter (run with -- --ignored)"]
fn cross_arm_seed_binding_tracks_apply_revert_and_reapply() {
    use ir_sdk::concolic::{SEED_PROVENANCE, SeedBinding, SeedBindingKind, VerifiedSeed, verify_seed_binding};
    use ir_sdk::live::{GDB_ADAPTER, GDB_ADAPTER_ENV, GdbClosePolicy, locate_named};

    let dir = ex08::PrivateTempDir::new("seedbind").expect("private temp dir");
    let elf_bytes = ex08::build_tiny_elf();
    let elf_path = dir.path().join("seed_bind.elf");
    std::fs::write(&elf_path, &elf_bytes).expect("write elf");

    let program = Program::<Elf64>::from_elf_bytes(elf_bytes.clone()).expect("admit elf");
    let edit = PatchEdit::new(
        ex08::PATCH_VA,
        ex08::ORIG_PATCH_BYTES.to_vec(),
        ex08::NEW_PATCH_BYTES.to_vec(),
        Some("seed-bind-edit".to_owned()),
    )
    .expect("edit");
    let rev = program
        .apply_patch(PatchSet::from_edits(vec![edit]).expect("patch set"))
        .expect("apply patch");

    let make_seed = |kind: SeedBindingKind, active: &str, base_digest: Option<String>| VerifiedSeed {
        seed_version: 1,
        provenance: SEED_PROVENANCE.to_owned(),
        replayed: true,
        entry: "0x401020".to_owned(),
        image_sha1: active.to_owned(),
        image_base: format!("{:#x}", program.image().load_base()),
        isa: "x86".to_owned(),
        abi: "sysv".to_owned(),
        target: "0x401020".to_owned(),
        registers: std::collections::BTreeMap::new(),
        memory: std::collections::BTreeMap::new(),
        inputs: Vec::new(),
        private_stack: false,
        ram: false,
        aligned: false,
        mxcsr: false,
        inline_depth: 0,
        binding: SeedBinding {
            kind,
            active_digest: active.to_owned(),
            base_digest,
            image_base: program.image().load_base(),
        },
    };

    let base_seed = make_seed(SeedBindingKind::Base, program.digest(), None);
    let rev_seed = make_seed(
        SeedBindingKind::Revision,
        rev.effective_digest(),
        Some(program.digest().to_owned()),
    );

    let adapter = locate_named(GDB_ADAPTER, GDB_ADAPTER_ENV, None)
        .expect("cross_arm_seed_binding requires ir-gdb-adapter");
    let server = ex08::spawn_mock_gdb_server(&elf_bytes).expect("mock gdb server");
    let spec = GdbTargetSpec::from_elf(&program, elf_path).expect("gdb spec");
    let mut cfg = GdbAttachConfig::new(server.endpoint().to_owned());
    cfg.adapter = Some(adapter);
    cfg.on_close = GdbClosePolicy::Detach;
    cfg.loopback_only = true;

    let mut session = Session::<Elf64, Gdb>::attach_gdb(&program, &spec, &cfg).expect("attach gdb");

    // Base state: base seed matches, revision seed rejected.
    verify_seed_binding(session.effective_image(), &base_seed).expect("base seed valid at base");
    assert!(verify_seed_binding(session.effective_image(), &rev_seed).is_err());

    // After apply_revision: revision seed matches, base seed rejected.
    let applied = session.apply_revision(&rev).expect("apply revision");
    assert!(matches!(applied, ir_sdk::live::MutationOutcome::Applied { .. }));
    assert!(verify_seed_binding(session.effective_image(), &base_seed).is_err());
    verify_seed_binding(session.effective_image(), &rev_seed).expect("rev seed valid after apply");

    // After revert_to_base: base seed matches again, revision seed rejected.
    let reverted = session.revert_to_base().expect("revert");
    assert!(matches!(reverted, ir_sdk::live::MutationOutcome::Applied { .. }));
    verify_seed_binding(session.effective_image(), &base_seed).expect("base seed valid after revert");
    assert!(verify_seed_binding(session.effective_image(), &rev_seed).is_err());

    // Reapply revision: revision seed matches again, base seed rejected.
    let reapplied = session.apply_revision(&rev).expect("reapply revision");
    assert!(matches!(reapplied, ir_sdk::live::MutationOutcome::Applied { .. }));
    assert!(verify_seed_binding(session.effective_image(), &base_seed).is_err());
    verify_seed_binding(session.effective_image(), &rev_seed).expect("rev seed valid after reapply");

    let closed = session.close();
    server.stop();
    assert!(closed.reaped && closed.detach_ok);
}

#[test]
fn launch_mgba_rejects_symlink_rom_before_spawning() {
    let dir = ex09::PrivateTempDir::new("mgba_symlink").expect("private temp dir");
    let rom = vec![0u8; 0x200];
    let rom_path = dir.path().join("real.gba");
    std::fs::write(&rom_path, &rom).expect("write real rom");
    #[cfg(unix)]
    {
        let link_path = dir.path().join("link.gba");
        std::os::unix::fs::symlink(&rom_path, &link_path).expect("create symlink");
        let prog = Program::<Gba>::from_gba_bytes(rom, None, AdmissionPolicy::AllowRawCartridge)
            .expect("admit gba");
        let cfg = ir_sdk::live::MgbaLaunchConfig::default();
        let err = match Session::<Gba, Mgba>::launch_mgba(&prog, &link_path, &cfg) {
            Ok(_) => panic!("symlink ROM path must be rejected before spawning"),
            Err(err) => err,
        };
        assert!(
            err.to_string().to_lowercase().contains("symlink"),
            "expected symlink error, got: {err}"
        );
    }
}
