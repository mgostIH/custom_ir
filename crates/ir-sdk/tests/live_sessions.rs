//! Integration tests for `ir-sdk::live` sessions, compile-time safety
//! contracts, and both runnable live examples (`08` and `09`).

#![cfg(feature = "live")]
#![forbid(unsafe_code)]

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

fn require_live() -> bool {
    std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1")
}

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
fn live_example_08_patch_attestation() {
    let dir = ex08::PrivateTempDir::new("test").expect("private temp dir");
    let summary = ex08::run_scenario(dir.path()).expect("example 08 scenario");
    if require_live() {
        assert!(summary.linux_diff_ran, "CUSTOM_IR_REQUIRE_LIVE=1 requires Linux diff-exec");
        assert!(summary.gdb_session_ran, "CUSTOM_IR_REQUIRE_LIVE=1 requires GDB session");
    }
    if !summary.linux_diff_ran && !summary.gdb_session_ran {
        eprintln!(
            "SKIPPED live assertions for example 08: adapters not present (set CUSTOM_IR_REQUIRE_LIVE=1 to require)"
        );
        return;
    }
    if summary.linux_diff_ran {
        assert!(summary.linux_diff_exact_match);
    } else {
        eprintln!("SKIPPED Linux diff-exec assertion for example 08: ir-linux-adapter not present");
    }
    if summary.gdb_session_ran {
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
    } else {
        eprintln!("SKIPPED GDB session assertions for example 08: ir-gdb-adapter not present");
    }
}

#[test]
fn live_example_09_emerald_rtc_gameplay() {
    let dir = ex09::PrivateTempDir::new("test").expect("private temp dir");
    let summary = ex09::run_scenario(dir.path()).expect("example 09 scenario");
    assert!(summary.invalid_epochs_rejected);
    assert!(summary.valid_epochs_accepted);
    assert!(summary.rtc_env_isolated);
    assert!(summary.keys_source_ok);
    assert!(summary.state_inputs_ok);
    assert!(summary.gpio_window_excluded);
    if require_live() {
        assert!(
            summary.live_emerald_ran,
            "CUSTOM_IR_REQUIRE_LIVE=1 requires POKEEMERALD_DIR and MGBA_BUILD_DIR"
        );
    }
    if summary.live_emerald_ran {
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
    } else {
        eprintln!(
            "SKIPPED live Emerald replay assertions for example 09: POKEEMERALD_DIR/MGBA_BUILD_DIR not set (set CUSTOM_IR_REQUIRE_LIVE=1 to require)"
        );
    }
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

#[cfg(unix)]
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
