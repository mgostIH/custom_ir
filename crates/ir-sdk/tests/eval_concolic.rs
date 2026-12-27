//! End-to-end integration tests for `ir_sdk::eval` and `ir_sdk::concolic`,
//! reusing example `05_concolic_trap_and_patch` directly via `#[path = ...]`.

#[allow(dead_code)]
#[path = "../examples/05_concolic_trap_and_patch/main.rs"]
mod ex05;

use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::PathBuf,
    sync::atomic::{AtomicU64, Ordering},
};

use ir_core::{
    ast::{Bits, BlockId, RegId, Width},
    provenance::Address,
};
use ir_image::{PatchEdit, PatchSet};
use ir_sat::concolic::{Coverage, Exploration, SolverStats};
use ir_sdk::{
    concolic::{
        ConcolicLimits, ConcolicOutcome, ConcolicTarget, GuestConcolicSpec, MAX_SYM_RAM_REGION,
        SearchLimitation, SeedBindingKind, StandaloneConcolicSpec, SymRamSpec,
        collect_limitations_with_failure_count, execute_concolic_ir,
        execute_concolic_with_seed_validator, replay_seed_on_code, validate_memory_inputs,
        verify_seed_binding,
    },
    eval::{
        BatchOptions, EvalStop, GuestEvalSpec, MAX_PREVIEW_BYTES, MAX_REGS,
        StandaloneIrEvalRequest, eval_ir, eval_ir_with_options, evaluate_snapshot, execute_eval,
    },
    prelude::*,
    target::GbaReg,
};
#[cfg(feature = "cranelift")]
use ir_sdk::eval::EvalBufferSpec;

#[test]
fn concolic_trap_and_patch_example_scenario() {
    let s = ex05::run_scenario().expect("example 05 scenario");
    assert_eq!(s.fma_rax, 0x4160_0000, "vfmadd231ps 3*4+2 must equal 14.0f32: {s:?}");
    assert!(s.fma_ymm0h_zeroed, "vzeroupper must clear ymm0h: {s:?}");
    assert!(s.fma_returned_with_mxcsr, "fma_lane0 must return under default MXCSR: {s:?}");
    assert_eq!(s.discovered_rdi, 0x1337, "concolic must find magic input 0x1337: {s:?}");
    assert_eq!(s.discovered_trap_pc, Some(0x401028), "trap must map back to ud2 PC: {s:?}");
    assert_eq!(
        s.winner_replay_status,
        ir_sdk::ReplayStatus::TargetVerified,
        "winning case must pass independent replay: {s:?}"
    );
    assert!(s.base_seed_binding_checked, "base seed must reject patched revision: {s:?}");
    assert!(s.revision_seed_binding_checked, "revision seed must reject base program: {s:?}");
    assert!(
        s.reached_with_concretization,
        "concolic must preserve AddressOrPayloadConcretized even on Reached: {s:?}"
    );
    assert!(s.base_replay_trapped, "concrete replay on base must trap at ud2: {s:?}");
    assert!(s.patched_replay_clean, "concrete replay on patched revision must return 0: {s:?}");
    assert!(
        s.patched_concolic_no_trap_found,
        "concolic re-check on patched revision must find zero traps (only CoveragePruned allowed if Unknown): {s:?}"
    );
    assert!(s.patched_concolic_branches.0 >= 2);
    #[cfg(feature = "cranelift")]
    assert_eq!(
        s.cranelift_parity_matched,
        Some(true),
        "Cranelift JIT parity must match interpreter on fma_lane0: {s:?}"
    );
    #[cfg(not(feature = "cranelift"))]
    assert_eq!(s.cranelift_parity_matched, None);
}

#[test]
fn standalone_eval_and_concolic_ir_work_without_cli() {
    let f = ir_core::text::parse(
        "fn @branch(%x: bv32) -> bv32 {
           entry:
             %c: bv1 = eq %x, 42:bv32
             br_if %c, hit, miss
           hit:
             trap[7]
             trap_exit[7]
           miss:
             ret 0:bv32
         }",
    )
    .expect("parse IR");

    let miss_res = eval_ir(&f, vec![Bits::from_u64(Width::B32, 0)]).expect("eval miss");
    assert_eq!(miss_res.stop, EvalStop::Returned);
    assert_eq!(miss_res.return_values, vec![Bits::from_u64(Width::B32, 0)]);

    let hit_res = eval_ir(&f, vec![Bits::from_u64(Width::B32, 42)]).expect("eval hit");
    assert!(hit_res.stop.is_trap(), "expected trap on x=42, got {:?}", hit_res.stop);

    #[cfg(feature = "cranelift")]
    {
        let parity = ir_sdk::eval::eval_ir_with_cranelift_parity(
            &f,
            ir_sdk::eval::StandaloneIrEvalRequest {
                arguments: vec![Bits::from_u64(Width::B32, 0)],
                ..Default::default()
            },
        )
        .expect("standalone cranelift parity");
        assert!(parity.matched(), "expected standalone parity match: {:?}", parity.status);
    }

    let report = execute_concolic_ir(
        &f,
        StandaloneConcolicSpec {
            target: Some(ConcolicTarget::Block(BlockId(1))),
            limits: ConcolicLimits::default(),
            verify_winner: true,
            ..Default::default()
        },
    )
    .expect("concolic IR");
    assert_eq!(report.outcome, ConcolicOutcome::Reached);
    let winner = report.winner().expect("winner");
    assert_eq!(winner.replay_status, ir_sdk::ReplayStatus::TargetVerified);
    assert_eq!(winner.inputs.params[0].low_u64(), 42);
}

#[test]
fn collect_limitations_preserves_every_variant_even_when_target_reached() {
    let empty = Exploration {
        coverage: Coverage::default(),
        runs: Vec::new(),
        failures: Vec::new(),
        run_limit_reached: true,
        indirect_complete: false,
        target_reached: true,
        winning_run: None,
        concretizations: 1,
        fp_non_trapping_pins: 1,
        fp_trap_exit_pruned: 1,
        coverage_pruned: 1,
        rom_table_restricted: 1,
        rom_address_class_restricted: 1,
        unimplemented_traps: 1,
        consistency_unevaluated: 1,
        solver_stats: SolverStats {
            clipped_queries: 1,
            ..SolverStats::default()
        },
    };
    let got = collect_limitations_with_failure_count(&empty, 1, 1);
    assert_eq!(got.len(), SearchLimitation::ALL.len());
    for expected in SearchLimitation::ALL {
        assert!(
            got.contains(&expected),
            "missing limitation variant {expected:?} ({})",
            expected.as_str()
        );
    }
}

const TEST_TEXT_BASE: u64 = 0x401000;
const TEST_RDI: RegId = RegId(7);
const TEST_RSI: RegId = RegId(6);
#[cfg(feature = "cranelift")]
const TEST_RAX: RegId = RegId(0);
static TEST_TMP_SEQ: AtomicU64 = AtomicU64::new(0);

struct TestTempDir(PathBuf);

impl TestTempDir {
    fn new(tag: &str) -> Self {
        let base = std::env::temp_dir();
        for _ in 0..64 {
            let id = TEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
            let nanos = std::time::SystemTime::now()
                .duration_since(std::time::UNIX_EPOCH)
                .map_or(0, |d| d.as_nanos());
            let path = base.join(format!(
                "custom_ir_eval_concolic_test_{tag}_{}_{id}_{nanos:x}",
                std::process::id()
            ));
            let mut builder = fs::DirBuilder::new();
            #[cfg(unix)]
            {
                use std::os::unix::fs::DirBuilderExt;
                builder.mode(0o700);
            }
            match builder.create(&path) {
                Ok(()) => return Self(path),
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(err) => panic!("create exclusive test temp dir: {err}"),
            }
        }
        panic!("failed to allocate unique private test temp dir");
    }
}

impl Drop for TestTempDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn u32_at(buf: &mut [u8], at: usize, value: u32) {
    buf[at..at + 4].copy_from_slice(&value.to_le_bytes());
}

fn u64_at(buf: &mut [u8], at: usize, value: u64) {
    buf[at..at + 8].copy_from_slice(&value.to_le_bytes());
}

fn build_test_elf(functions: &[(u64, &str, &[u8])]) -> Vec<u8> {
    let text_file = 0x1000usize;
    let text_size = 0x400usize;
    let shoff = text_file + text_size + 0x100;
    let symtab_off = shoff + 5 * 64 + 0x40;
    let strtab_off = symtab_off + 0x400;
    let shstrtab_off = strtab_off + 0x400;
    let total_len = shstrtab_off + 0x100;
    let mut image = vec![0u8; total_len];
    image[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    image[16..20].copy_from_slice(&[2, 0, 62, 0]);
    u32_at(&mut image, 20, 1);
    u64_at(&mut image, 24, TEST_TEXT_BASE);
    u64_at(&mut image, 32, 64);
    u64_at(&mut image, 40, shoff as u64);
    image[52..64].copy_from_slice(&[64, 0, 56, 0, 1, 0, 64, 0, 5, 0, 4, 0]);
    u32_at(&mut image, 64, 1);
    u32_at(&mut image, 68, 5);
    u64_at(&mut image, 72, text_file as u64);
    u64_at(&mut image, 80, TEST_TEXT_BASE);
    u64_at(&mut image, 88, TEST_TEXT_BASE);
    u64_at(&mut image, 96, text_size as u64);
    u64_at(&mut image, 104, text_size as u64);
    u64_at(&mut image, 112, 0x1000);

    let mut strings = vec![0u8];
    let mut symbols = vec![0u8; 24];
    for &(pc, name, bytes) in functions {
        let off = text_file + usize::try_from(pc - TEST_TEXT_BASE).expect("code offset");
        image[off..off + bytes.len()].copy_from_slice(bytes);
        symbols.extend_from_slice(&(strings.len() as u32).to_le_bytes());
        symbols.extend_from_slice(&[0x12, 0, 1, 0]);
        symbols.extend_from_slice(&pc.to_le_bytes());
        symbols.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
    }
    image[symtab_off..symtab_off + symbols.len()].copy_from_slice(&symbols);
    image[strtab_off..strtab_off + strings.len()].copy_from_slice(&strings);
    let shstrtab = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    image[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);

    let s1 = shoff + 64;
    u32_at(&mut image, s1, 1);
    u32_at(&mut image, s1 + 4, 1);
    u64_at(&mut image, s1 + 8, 6);
    u64_at(&mut image, s1 + 16, TEST_TEXT_BASE);
    u64_at(&mut image, s1 + 24, text_file as u64);
    u64_at(&mut image, s1 + 32, text_size as u64);
    u64_at(&mut image, s1 + 48, 16);

    let s2 = shoff + 2 * 64;
    u32_at(&mut image, s2, 7);
    u32_at(&mut image, s2 + 4, 2);
    u64_at(&mut image, s2 + 24, symtab_off as u64);
    u64_at(&mut image, s2 + 32, symbols.len() as u64);
    u32_at(&mut image, s2 + 40, 3);
    u32_at(&mut image, s2 + 44, 1);
    u64_at(&mut image, s2 + 48, 8);
    u64_at(&mut image, s2 + 56, 24);

    let s3 = shoff + 3 * 64;
    u32_at(&mut image, s3, 15);
    u32_at(&mut image, s3 + 4, 3);
    u64_at(&mut image, s3 + 24, strtab_off as u64);
    u64_at(&mut image, s3 + 32, strings.len() as u64);
    u64_at(&mut image, s3 + 48, 1);

    let s4 = shoff + 4 * 64;
    u32_at(&mut image, s4, 23);
    u32_at(&mut image, s4 + 4, 3);
    u64_at(&mut image, s4 + 24, shstrtab_off as u64);
    u64_at(&mut image, s4 + 32, shstrtab.len() as u64);
    u64_at(&mut image, s4 + 48, 1);
    image
}

#[test]
fn execute_concolic_ir_rejects_invalid_sym_ram_regs_and_widths() {
    let f = ir_core::text::parse(
        "fn @check(%x: bv32) -> bv32 {
           entry:
             %r: bv32 = read_reg[0, bv32]
             ret %r
         }",
    )
    .expect("parse IR");

    // Zero-length symbolic RAM must error cleanly without underflow.
    assert!(validate_memory_inputs(&[SymRamSpec { start: 0x100, len: 0 }], &[]).is_err());
    let zero_err = execute_concolic_ir(
        &f,
        StandaloneConcolicSpec {
            sym_ram: vec![SymRamSpec { start: 0x100, len: 0 }],
            ..Default::default()
        },
    )
    .expect_err("len=0 sym_ram must fail");
    assert!(zero_err.to_string().contains("1..="), "{zero_err}");

    // Oversized single symbolic RAM region must fail.
    let big_err = execute_concolic_ir(
        &f,
        StandaloneConcolicSpec {
            sym_ram: vec![SymRamSpec {
                start: 0x100,
                len: 65536,
            }],
            ..Default::default()
        },
    )
    .expect_err("len=65536 sym_ram must fail");
    assert!(big_err.to_string().contains("1..="), "{big_err}");

    // Combined symbolic RAM above MAX_SYM_RAM_TOTAL must fail.
    let total_err = execute_concolic_ir(
        &f,
        StandaloneConcolicSpec {
            sym_ram: (0..5)
                .map(|i| SymRamSpec {
                    start: i * (MAX_SYM_RAM_REGION as u64),
                    len: MAX_SYM_RAM_REGION,
                })
                .collect(),
            ..Default::default()
        },
    )
    .expect_err("excessive total sym_ram must fail");
    assert!(total_err.to_string().contains("total bytes"), "{total_err}");

    // More than MAX_REGS register seeds must fail.
    let regs: BTreeMap<RegId, Bits> = (0..=MAX_REGS)
        .map(|i| (RegId(i as u16), Bits::from_u64(Width::B32, 0)))
        .collect();
    assert!(
        execute_concolic_ir(
            &f,
            StandaloneConcolicSpec {
                regs,
                ..Default::default()
            },
        )
        .is_err(),
        "more than MAX_REGS must fail"
    );

    // Wrong seed_params width must fail.
    assert!(
        execute_concolic_ir(
            &f,
            StandaloneConcolicSpec {
                seed_params: vec![Bits::from_u64(Width::B64, 0)],
                ..Default::default()
            },
        )
        .is_err(),
        "wrong seed_params width must fail"
    );

    // Wrong register seed width must fail.
    let mut bad_reg = BTreeMap::new();
    bad_reg.insert(RegId(0), Bits::from_u64(Width::B64, 0));
    assert!(
        execute_concolic_ir(
            &f,
            StandaloneConcolicSpec {
                regs: bad_reg,
                ..Default::default()
            },
        )
        .is_err(),
        "wrong register width must fail"
    );
}

#[test]
fn seed_binding_tracks_base_digest_and_rejects_unvalidated_or_mutated_seeds() {
    // cmp edi, 0x1337; jne +2; ud2; mov eax, 0; ret
    let code: &[u8] = &[
        0x81, 0xff, 0x37, 0x13, 0x00, 0x00, 0x75, 0x02, 0x0f, 0x0b, 0xb8, 0x00, 0x00, 0x00, 0x00,
        0xc3,
    ];
    let elf = build_test_elf(&[(TEST_TEXT_BASE, "check", code)]);
    let tmp = TestTempDir::new("seed_validator");
    let base = Program::<Elf64>::from_elf_bytes(elf).expect("load elf");

    // A failing pre-publish validator must return Err and leave no file behind.
    let rejected_seed = tmp.0.join("rejected.seed.json");
    let err = execute_concolic_with_seed_validator(
        base.image(),
        GuestConcolicSpec {
            entry: Address {
                context: ir_core::ast::ContextId(0),
                pc: TEST_TEXT_BASE,
            },
            sym_regs: BTreeSet::from([TEST_RDI]),
            target: Some(ConcolicTarget::Pc(Address {
                context: ir_core::ast::ContextId(0),
                pc: TEST_TEXT_BASE + 6,
            })),
            emit_seed: Some(rejected_seed.clone()),
            ..Default::default()
        },
        &|_payload| Err("forced validation failure".to_owned()),
    )
    .expect_err("rejecting validator must abort before publishing");
    assert!(err.to_string().contains("forced validation failure"), "{err}");
    assert!(
        !rejected_seed.exists(),
        "rejected seed must never be written to disk"
    );

    // A patched revision seed emitted via ConcolicRequest must record base_digest.
    let rdi = X86Reg::from_id(TEST_RDI).expect("rdi");
    let patch = PatchSet::from_edits(vec![PatchEdit::new(
        TEST_TEXT_BASE + 8,
        vec![0x0f, 0x0b],
        vec![0x90, 0x90],
        Some("nop_ud2".to_owned()),
    )
    .expect("patch edit")])
    .expect("patch");
    let rev = base.apply_patch(patch).expect("apply patch");
    let rev_seed_path = tmp.0.join("rev.seed.json");
    let rev_report = rev
        .function(TEST_TEXT_BASE)
        .expect("rev func")
        .concolic()
        .sym_reg(rdi)
        .expect("sym rdi")
        .reach_pc(Address {
            context: ir_core::ast::ContextId(0),
            pc: TEST_TEXT_BASE + 15,
        })
        .expect("reach ret")
        .emit_seed(&rev_seed_path)
        .run()
        .expect("rev concolic");
    let rev_seed = rev_report.verified_seed.expect("rev verified seed");
    assert_eq!(rev_seed.binding.kind, SeedBindingKind::Revision);
    assert_eq!(rev_seed.binding.active_digest, rev_seed.image_sha1);
    assert_eq!(rev_seed.binding.base_digest.as_deref(), Some(base.digest()));
    assert!(replay_seed_on_code(&rev, &rev_seed, 10_000).is_ok());

    let mut bad_active = rev_seed.clone();
    bad_active.binding.active_digest = "0000000000000000000000000000000000000000".to_owned();
    assert!(verify_seed_binding(rev.image(), &bad_active).is_err());

    let mut bad_replayed = rev_seed.clone();
    bad_replayed.replayed = false;
    assert!(replay_seed_on_code(&rev, &bad_replayed, 10_000).is_err());

    let mut bad_base = rev_seed.clone();
    bad_base.binding.kind = SeedBindingKind::Base;
    bad_base.binding.base_digest = Some("deadbeef".to_owned());
    assert!(verify_seed_binding(base.image(), &bad_base).is_err());

    let mut bad_image_base = rev_seed.clone();
    bad_image_base.binding.image_base = 0x1000;
    assert!(verify_seed_binding(rev.image(), &bad_image_base).is_err());
    assert!(replay_seed_on_code(&rev, &bad_image_base, 10_000).is_err());

    let oversized_tmp = tmp.0.join("oversized.seed.json");
    let huge = serde_json::json!({ "pad": "a".repeat((16 << 20) + 1) });
    assert!(
        ir_sdk::concolic::publish_seed(&oversized_tmp, &huge).is_err(),
        "SDK publish_seed must reject >16 MiB payloads"
    );
    assert!(!oversized_tmp.exists());
}

#[test]
fn snapshot_validation_entry_binding_bank_scoping_and_preview_caps() {
    let f_code: &[u8] = &[0xb8, 0x2a, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 42; ret
    let g_code: &[u8] = &[0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3]; // mov eax, 7; ret
    let elf = build_test_elf(&[(TEST_TEXT_BASE, "f", f_code), (TEST_TEXT_BASE + 0x10, "g", g_code)]);
    let base = Program::<Elf64>::from_elf_bytes(elf).expect("load elf");

    // Batch defaults must not retain full guest memory snapshots per site.
    assert!(!BatchOptions::default().include_memory_snapshot);

    // Typed register lookup must reject foreign register banks (GbaReg on Elf64).
    let eval_f = base
        .function(TEST_TEXT_BASE)
        .expect("f")
        .eval()
        .run()
        .expect("eval f");
    let x86_rax = X86Reg::from_id(RegId(0)).expect("x86 rax");
    let gba_r0 = GbaReg::from_id(RegId(0)).expect("gba r0");
    assert_eq!(eval_f.register(x86_rax).map(Bits::low_u64), Some(42));
    assert_eq!(eval_f.register(gba_r0), None, "foreign GbaReg must not alias x86 rax");
    assert_eq!(eval_f.raw_register(RegId(0)).map(Bits::low_u64), Some(42));

    // Unsorted higher-address-first snapshot hiding code overlap must fail closed.
    let unsorted_snap = ir_index::trace::Snapshot {
        entry: TEST_TEXT_BASE,
        regs: BTreeMap::from([("rsp".to_owned(), "0x7fff00000ff8".to_owned())]),
        memory: vec![
            ir_index::trace::Memory {
                addr: 0x7fff_0000_0ff8,
                bytes: 0x7ffe_0000_0000u64.to_le_bytes().to_vec(),
                writable: true,
            },
            ir_index::trace::Memory {
                addr: TEST_TEXT_BASE,
                bytes: vec![0x90],
                writable: true,
            },
        ],
        note: None,
    };
    assert!(
        evaluate_snapshot(base.image(), &unsorted_snap, GuestEvalSpec::default()).is_err(),
        "unsorted snapshot spans must be rejected before W^X checks"
    );

    // 1-byte snapshot span at u64::MAX must fail cleanly without overflow/panic.
    let overflow_snap = ir_index::trace::Snapshot {
        entry: TEST_TEXT_BASE,
        regs: BTreeMap::from([("rsp".to_owned(), "0x7fff00000ff8".to_owned())]),
        memory: vec![
            ir_index::trace::Memory {
                addr: 0x7fff_0000_0ff8,
                bytes: 0x7ffe_0000_0000u64.to_le_bytes().to_vec(),
                writable: true,
            },
            ir_index::trace::Memory {
                addr: u64::MAX,
                bytes: vec![0xaa],
                writable: true,
            },
        ],
        note: None,
    };
    assert!(
        evaluate_snapshot(base.image(), &overflow_snap, GuestEvalSpec::default()).is_err(),
        "u64::MAX snapshot span must fail checked exclusive-end validation"
    );

    // Snapshot for `f` attached to `g` must be rejected.
    let f_snap = ir_index::trace::Snapshot {
        entry: TEST_TEXT_BASE,
        regs: BTreeMap::from([("rsp".to_owned(), "0x7fff00000ff8".to_owned())]),
        memory: vec![ir_index::trace::Memory {
            addr: 0x7fff_0000_0ff8,
            bytes: 0x7ffe_0000_0000u64.to_le_bytes().to_vec(),
            writable: true,
        }],
        note: None,
    };
    let mismatch_err = base
        .function(TEST_TEXT_BASE + 0x10)
        .expect("g")
        .eval()
        .snapshot(f_snap)
        .run()
        .expect_err("snapshot of f must be rejected when attached to g");
    assert!(
        mismatch_err.to_string().contains("does not match requested entry"),
        "{mismatch_err}"
    );

    // Non-generic evaluators must enforce inspect_mem preview bounds.
    let bad_guest_preview = execute_eval(
        base.image(),
        GuestEvalSpec {
            entry: Address {
                context: ir_core::ast::ContextId(0),
                pc: TEST_TEXT_BASE,
            },
            inspect_mem: vec![(RegId(0), MAX_PREVIEW_BYTES + 1)],
            ..Default::default()
        },
        None,
    );
    assert!(bad_guest_preview.is_err());

    let ir_fn = ir_core::text::parse("fn @id() -> bv32 { entry: ret 0:bv32 }").expect("parse");
    let bad_ir_preview = eval_ir_with_options(
        &ir_fn,
        StandaloneIrEvalRequest {
            inspect_mem: vec![(RegId(0), "r0".to_owned(), MAX_PREVIEW_BYTES + 1)],
            ..Default::default()
        },
    );
    assert!(bad_ir_preview.is_err());
}

#[test]
fn non_terminating_trap_event_is_retained_and_verified_past_earlier_unimplemented() {
    let f = ir_core::text::parse(
        "fn @two_traps(%x: bv32) -> bv32 {
           entry:
             trap[unimplemented]
             %c: bv1 = eq %x, 9:bv32
             br_if %c, real_trap, done
           real_trap:
             trap[7]
             ret 1:bv32
           done:
             ret 0:bv32
         }",
    )
    .expect("parse IR");

    let report = execute_concolic_ir(
        &f,
        StandaloneConcolicSpec {
            target: Some(ConcolicTarget::Trap),
            limits: ConcolicLimits::default(),
            verify_winner: true,
            ..Default::default()
        },
    )
    .expect("concolic two_traps");
    assert_eq!(report.outcome, ConcolicOutcome::Reached);
    let winner = report.winner().expect("winner");
    assert_eq!(
        winner.replay_status,
        ir_sdk::ReplayStatus::TargetVerified,
        "winning non-terminating trap[7] must pass replay verification past earlier unimplemented trap"
    );
    let trap = winner.trap.as_ref().expect("retained non-terminating trap");
    assert_eq!(trap.reason, ir_core::ast::TrapReason::Arch(7));

    // Modeled Op::Trap followed by terminal TrapExit(Unimplemented): winning_trap
    // must still select the modeled Arch(7) trap over terminal Unimplemented.
    let trailing_unimpl = ir_core::text::parse(
        "fn @trap_then_unimpl(%x: bv32) -> bv32 {
           entry:
             %c: bv1 = eq %x, 9:bv32
             br_if %c, modeled_trap, done
           modeled_trap:
             trap[7]
             trap_exit[unimplemented]
           done:
             ret 0:bv32
         }",
    )
    .expect("parse trailing unimpl IR");
    let trailing_report = execute_concolic_ir(
        &trailing_unimpl,
        StandaloneConcolicSpec {
            target: Some(ConcolicTarget::Trap),
            limits: ConcolicLimits::default(),
            verify_winner: true,
            ..Default::default()
        },
    )
    .expect("concolic trailing unimpl");
    assert_eq!(trailing_report.outcome, ConcolicOutcome::Reached);
    let trailing_win = trailing_report.winner().expect("trailing winner");
    assert_eq!(trailing_win.replay_status, ir_sdk::ReplayStatus::TargetVerified);
    assert_eq!(
        trailing_win.trap.as_ref().map(|t| t.reason),
        Some(ir_core::ast::TrapReason::Arch(7))
    );

    // Public W^X entry points must reject unsorted slices before partition_point.
    let unsorted_regions = vec![
        ir_eval::sandbox::MemoryRegion {
            start: 0x500000,
            bytes: vec![0x00],
            writable: true,
            name: "high".into(),
        },
        ir_eval::sandbox::MemoryRegion {
            start: TEST_TEXT_BASE,
            bytes: vec![0x90],
            writable: true,
            name: "low".into(),
        },
    ];
    assert!(
        ir_sdk::eval::check_captured_code(&unsorted_regions, TEST_TEXT_BASE, &[0xc3], "").is_err(),
        "check_captured_code must reject unsorted slices"
    );
    let elf = build_test_elf(&[(TEST_TEXT_BASE, "f", &[0xc3])]);
    let base = Program::<Elf64>::from_elf_bytes(elf).expect("load elf");
    assert!(
        ir_sdk::eval::check_image_code(base.image(), &unsorted_regions).is_err(),
        "check_image_code must reject unsorted slices"
    );

    // GBA snapshot binding must honor `$t` using the same register parser as admission.
    let mut rom = vec![0u8; 0x200];
    rom[0xc0..0xc2].copy_from_slice(&0x4770u16.to_le_bytes()); // Thumb: bx lr
    let gba = Program::<Gba>::from_gba_bytes(
        rom,
        None,
        ir_image::AdmissionPolicy::AllowRawCartridge,
    )
    .expect("load raw gba");
    let gba_snap = ir_index::trace::Snapshot {
        entry: 0x0800_00c0,
        regs: BTreeMap::from([
            ("$t".to_owned(), "0x1".to_owned()),
            ("sp".to_owned(), "0x03007f00".to_owned()),
            ("lr".to_owned(), "0x080000c5".to_owned()),
        ]),
        memory: Vec::new(),
        note: None,
    };
    let gba_eval = evaluate_snapshot(gba.image(), &gba_snap, GuestEvalSpec::default())
        .expect("gba $t=1 snapshot replay must enter Thumb mode");
    assert_eq!(gba_eval.stop, EvalStop::Returned);
    assert_eq!(
        gba_eval.entry.map(|a| a.context),
        Some(arch_common::registers::gba::THUMB)
    );
}

#[test]
fn replay_verify_guest_pops_callee_frame_when_return_pc_matches_callee_entry() {
    // 0x401000: test esi, esi; je call_helper; call shared; ret
    // 0x40100a: call helper
    // 0x40100f (shared): cmp edi, 0x42; jne ok; ud2; ok: mov eax, 0; ret
    // 0x40101f (helper): mov eax, 1; ret
    let code: &[u8] = &[
        0x85, 0xf6, 0x74, 0x06, 0xe8, 0x06, 0x00, 0x00, 0x00, 0xc3, 0xe8, 0x10, 0x00, 0x00, 0x00,
        0x81, 0xff, 0x42, 0x00, 0x00, 0x00, 0x75, 0x02, 0x0f, 0x0b, 0xb8, 0x00, 0x00, 0x00, 0x00,
        0xc3, 0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3,
    ];
    let elf = build_test_elf(&[(TEST_TEXT_BASE, "root", code)]);
    let base = Program::<Elf64>::from_elf_bytes(elf).expect("load elf");

    // Seed esi=0 so root calls helper; helper returns directly to `shared` (0x40100f),
    // which is also a lifted callee entry reached via the `esi != 0` branch.
    let rdi = X86Reg::from_id(TEST_RDI).expect("rdi");
    let rsi = X86Reg::from_id(TEST_RSI).expect("rsi");
    let report = base
        .function(TEST_TEXT_BASE)
        .expect("root func")
        .concolic()
        .reg_u64(rsi, 0)
        .expect("set rsi=0")
        .sym_reg(rdi)
        .expect("sym rdi")
        .inline_depth(1)
        .expect("inline depth 1")
        .sink_trap()
        .expect("sink trap")
        .run()
        .expect("concolic run");
    assert_eq!(report.outcome, ConcolicOutcome::Reached);
    let winner = report.winner().expect("winner");
    assert_eq!(
        winner.replay_status,
        ir_sdk::ReplayStatus::TargetVerified,
        "callee returning to a PC that is also a callee entry must pop cleanly"
    );
    let trap = winner.trap.as_ref().expect("trap info");
    assert_eq!(trap.function, None, "trap must execute in root scope after helper returns");
    assert_eq!(trap.pc.map(|p| p.pc), Some(TEST_TEXT_BASE + 0x17));
}

#[cfg(feature = "cranelift")]
#[test]
fn cranelift_parity_reports_rejected_callee_compilation() {
    // The caller has no flag accesses. The callee writes flags, requiring replay observers.
    let elf = build_test_elf(&[
        (TEST_TEXT_BASE, "caller", &[0xe8, 0x0b, 0, 0, 0, 0xc3]),
        (TEST_TEXT_BASE + 0x10, "callee", &[0x31, 0xc0, 0xc3]),
    ]);
    let program = Program::<Elf64>::from_elf_bytes(elf).expect("ELF");
    let report = program
        .function(TEST_TEXT_BASE)
        .expect("caller")
        .eval()
        .run_with_cranelift_parity()
        .expect("interpreter result");
    assert_eq!(report.interpreted.stop, EvalStop::Returned);
    assert!(matches!(
        report.status,
        CraneliftParityStatus::CompileFailed { reason } if reason.contains("replay observers")
    ));
}

#[cfg(feature = "cranelift")]
#[test]
fn cranelift_parity_nested_call_depth_limit_and_uninit_scratch_buffer() {
    // 0x401000 outer: call inner; lea eax, [rax + 10]; ret  (avoids RFLAGS so no Op::Observe)
    let outer: &[u8] = &[0xe8, 0x0b, 0x00, 0x00, 0x00, 0x8d, 0x40, 0x0a, 0xc3];
    // 0x401010 inner: lea eax, [rdi + 1]; ret
    let inner: &[u8] = &[0x8d, 0x47, 0x01, 0xc3];
    // 0x401020 recurse: call recurse; ret
    let recurse: &[u8] = &[0xe8, 0xfb, 0xff, 0xff, 0xff, 0xc3];
    // 0x401030 write_scratch: mov dword ptr [rdi], 0x12345678; mov eax, [rdi]; ret
    let write_scratch: &[u8] = &[0xc7, 0x07, 0x78, 0x56, 0x34, 0x12, 0x8b, 0x07, 0xc3];
    let elf = build_test_elf(&[
        (TEST_TEXT_BASE, "outer", outer),
        (TEST_TEXT_BASE + 0x10, "inner", inner),
        (TEST_TEXT_BASE + 0x20, "recurse", recurse),
        (TEST_TEXT_BASE + 0x30, "write_scratch", write_scratch),
    ]);
    let base = Program::<Elf64>::from_elf_bytes(elf).expect("load parity elf");
    let rax = X86Reg::from_id(TEST_RAX).expect("rax");
    let rdi = X86Reg::from_id(TEST_RDI).expect("rdi");

    let nested = base
        .function(TEST_TEXT_BASE)
        .expect("outer")
        .eval()
        .reg_u64(rdi, 31)
        .expect("rdi")
        .run_with_cranelift_parity()
        .expect("nested parity");
    assert!(nested.matched(), "nested call parity failed: {:?}", nested.status);
    assert_eq!(nested.interpreted.register(rax).map(Bits::low_u64), Some(42));

    let depth_hit = base
        .function(TEST_TEXT_BASE + 0x20)
        .expect("recurse")
        .eval()
        .run_with_cranelift_parity()
        .expect("recurse parity");
    assert!(
        matches!(depth_hit.interpreted.stop, EvalStop::CallDepthLimit { .. }),
        "expected CallDepthLimit, got {:?}",
        depth_hit.interpreted.stop
    );
    assert!(
        depth_hit.matched(),
        "CallDepthLimit depth alignment failed: {:?}",
        depth_hit.status
    );

    let scratch = eval_with_cranelift_parity(
        base.image(),
        GuestEvalSpec {
            entry: Address {
                context: ir_core::ast::ContextId(0),
                pc: TEST_TEXT_BASE + 0x30,
            },
            buffers: vec![EvalBufferSpec {
                reg: TEST_RDI,
                name: "rdi".to_owned(),
                initial_bytes: Vec::new(),
                size: 16,
                uninitialized: true,
            }],
            ..Default::default()
        },
    )
    .expect("scratch parity");
    assert!(
        scratch.matched(),
        "uninitialized scratch buffer parity failed: {:?}",
        scratch.status
    );
    assert_eq!(
        scratch.interpreted.register(rax).map(Bits::low_u64),
        Some(0x1234_5678)
    );

    let budget_mismatch = base
        .function(TEST_TEXT_BASE)
        .expect("outer budget")
        .eval()
        .reg_u64(rdi, 1)
        .expect("rdi")
        .max_steps(1)
        .expect("max_steps")
        .run_with_cranelift_parity()
        .expect("budget parity");
    assert!(
        matches!(
            budget_mismatch.status,
            CraneliftParityStatus::Unsupported { .. }
        ),
        "step-vs-block budget exhaustion must report Unsupported, got {:?}",
        budget_mismatch.status
    );

    // Self-cycle and two-function indirect tail-jump cycles must terminate with
    // Unsupported without overflowing the stack.
    let self_tail: &[u8] = &[
        0x48, 0xb8, 0x40, 0x10, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xe0,
    ];
    let tail_a: &[u8] = &[
        0x48, 0xb8, 0x60, 0x10, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xe0,
    ];
    let tail_b: &[u8] = &[
        0x48, 0xb8, 0x50, 0x10, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xe0,
    ];
    let cycle_elf = build_test_elf(&[
        (TEST_TEXT_BASE + 0x40, "self_tail", self_tail),
        (TEST_TEXT_BASE + 0x50, "tail_a", tail_a),
        (TEST_TEXT_BASE + 0x60, "tail_b", tail_b),
    ]);
    let cycle_prog = Program::<Elf64>::from_elf_bytes(cycle_elf).expect("load cycle elf");
    let self_cycle = cycle_prog
        .function(TEST_TEXT_BASE + 0x40)
        .expect("self_tail")
        .eval()
        .max_steps(2000)
        .expect("max_steps")
        .run_with_cranelift_parity()
        .expect("self_cycle parity");
    assert!(
        matches!(self_cycle.status, CraneliftParityStatus::Unsupported { .. }),
        "self tail cycle must report Unsupported, got {:?}",
        self_cycle.status
    );
    let pair_cycle = cycle_prog
        .function(TEST_TEXT_BASE + 0x50)
        .expect("tail_a")
        .eval()
        .max_steps(2000)
        .expect("max_steps")
        .run_with_cranelift_parity()
        .expect("pair_cycle parity");
    assert!(
        matches!(pair_cycle.status, CraneliftParityStatus::Unsupported { .. }),
        "two-function tail cycle must report Unsupported, got {:?}",
        pair_cycle.status
    );

    // Finite indirect tail jump (`tail_fin_a` -> `tail_fin_b` -> `ret`) exercises
    // the iterative `'tail` loop cleanly to completion.
    let tail_fin_a: &[u8] = &[
        0x48, 0xb8, 0x80, 0x10, 0x40, 0x00, 0x00, 0x00, 0x00, 0x00, 0xff, 0xe0,
    ];
    let tail_fin_b: &[u8] = &[0x8d, 0x47, 0x05, 0xc3]; // lea eax, [rdi + 5]; ret
    let fin_elf = build_test_elf(&[
        (TEST_TEXT_BASE + 0x70, "tail_fin_a", tail_fin_a),
        (TEST_TEXT_BASE + 0x80, "tail_fin_b", tail_fin_b),
    ]);
    let fin_prog = Program::<Elf64>::from_elf_bytes(fin_elf).expect("load finite tail elf");
    let fin_tail = fin_prog
        .function(TEST_TEXT_BASE + 0x70)
        .expect("tail_fin_a")
        .eval()
        .reg_u64(rdi, 37)
        .expect("rdi")
        .run_with_cranelift_parity()
        .expect("finite indirect tail parity");
    assert!(
        fin_tail.matched(),
        "finite indirect tail parity failed: {:?}",
        fin_tail.status
    );
    assert_eq!(fin_tail.interpreted.register(rax).map(Bits::low_u64), Some(42));
}

#[test]
fn eval_contract_stack_bytes_buffer_names_and_concolic_not_requested() {
    // Standalone IR has stack_bytes == 0 and inline_ir == false.
    let ir_fn = ir_core::text::parse("fn @id() -> bv32 { entry: ret 0:bv32 }").expect("parse");
    let standalone = eval_ir(&ir_fn, Vec::new()).expect("standalone eval");
    assert_eq!(standalone.contract.stack_bytes, 0);
    assert_eq!(standalone.contract.register_home_bytes, 0);
    assert!(!standalone.contract.inline_ir);
    assert!(!standalone.contract.captured);

    // Caller-supplied EvalBufferSpec.name is honored in standalone IR.
    let named_ir = ir_core::text::parse(
        "fn @buf_ir() -> bv32 {
           entry:
             %p: bv64 = read_reg[7, bv64]
             write_mem[bv32, le, align=1] %p, 0x11223344:bv32
             ret 0:bv32
         }",
    )
    .expect("parse buf_ir");
    let named_standalone = eval_ir_with_options(
        &named_ir,
        StandaloneIrEvalRequest {
            buffers: vec![ir_sdk::eval::EvalBufferSpec {
                reg: RegId(7),
                name: "my_payload".to_owned(),
                initial_bytes: Vec::new(),
                size: 8,
                uninitialized: true,
            }],
            ..Default::default()
        },
    )
    .expect("named standalone buffer");
    assert!(named_standalone.buffers.contains_key("my_payload"));
    assert!(!named_standalone.buffers.contains_key("r7"));

    // Ordinary guest eval allocates a stack (> 0); captured snapshot has stack_bytes == 0.
    let ret_code: &[u8] = &[0xc3];
    let write_code: &[u8] = &[0xc7, 0x07, 0x55, 0x66, 0x77, 0x88, 0xc3];
    let elf = build_test_elf(&[
        (TEST_TEXT_BASE, "ret_fn", ret_code),
        (TEST_TEXT_BASE + 0x10, "write_fn", write_code),
    ]);
    let prog = Program::<Elf64>::from_elf_bytes(elf).expect("load elf");
    let ordinary = prog.function(TEST_TEXT_BASE).expect("f").eval().run().expect("ordinary");
    assert!(ordinary.contract.stack_bytes > 0);
    assert!(!ordinary.contract.captured);

    let snap = ir_index::trace::Snapshot {
        entry: TEST_TEXT_BASE,
        regs: BTreeMap::from([("rsp".to_owned(), "0x7fff00000ff8".to_owned())]),
        memory: vec![ir_index::trace::Memory {
            addr: 0x7fff_0000_0ff8,
            bytes: 0x7ffe_0000_0000u64.to_le_bytes().to_vec(),
            writable: true,
        }],
        note: None,
    };
    let captured = evaluate_snapshot(prog.image(), &snap, GuestEvalSpec::default())
        .expect("captured eval");
    assert_eq!(captured.contract.stack_bytes, 0);
    assert!(captured.contract.captured);

    // Caller-supplied EvalBufferSpec.name is honored in guest eval (and Cranelift parity).
    let guest_named = execute_eval(
        prog.image(),
        GuestEvalSpec {
            entry: Address {
                context: ir_core::ast::ContextId(0),
                pc: TEST_TEXT_BASE + 0x10,
            },
            buffers: vec![ir_sdk::eval::EvalBufferSpec {
                reg: TEST_RDI,
                name: "custom_out".to_owned(),
                initial_bytes: Vec::new(),
                size: 8,
                uninitialized: true,
            }],
            ..Default::default()
        },
        None,
    )
    .expect("named guest eval");
    assert!(guest_named.buffers.contains_key("custom_out"));
    assert!(!guest_named.buffers.contains_key("rdi"));

    // A caller-supplied buffer named "caller_frame_backing" must remain visible
    // (only the synthetic batch backing buffer bound to FRAME_BACKING is hidden).
    let colliding_name = execute_eval(
        prog.image(),
        GuestEvalSpec {
            entry: Address {
                context: ir_core::ast::ContextId(0),
                pc: TEST_TEXT_BASE + 0x10,
            },
            buffers: vec![ir_sdk::eval::EvalBufferSpec {
                reg: TEST_RDI,
                name: "caller_frame_backing".to_owned(),
                initial_bytes: Vec::new(),
                size: 8,
                uninitialized: true,
            }],
            ..Default::default()
        },
        None,
    )
    .expect("caller_frame_backing named guest buffer");
    assert!(
        colliding_name.buffers.contains_key("caller_frame_backing"),
        "caller-supplied buffer named caller_frame_backing must not be hidden"
    );

    #[cfg(feature = "cranelift")]
    {
        let parity_named = eval_with_cranelift_parity(
            prog.image(),
            GuestEvalSpec {
                entry: Address {
                    context: ir_core::ast::ContextId(0),
                    pc: TEST_TEXT_BASE + 0x10,
                },
                buffers: vec![EvalBufferSpec {
                    reg: TEST_RDI,
                    name: "custom_parity".to_owned(),
                    initial_bytes: Vec::new(),
                    size: 8,
                    uninitialized: true,
                }],
                ..Default::default()
            },
        )
        .expect("named parity eval");
        assert!(parity_named.matched(), "{:?}", parity_named.status);
        assert!(parity_named.interpreted.buffers.contains_key("custom_parity"));
    }

    // Misaligned N64 word load faults cleanly with architectural AdEL (trap 4).
    let mut n64_rom = vec![0u8; 0x2000];
    n64_rom[0..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]);
    n64_rom[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    // lw $v0, 1($zero); jr $ra; nop
    n64_rom[0x1000..0x100c].copy_from_slice(&[
        0x8c, 0x02, 0x00, 0x01,
        0x03, 0xe0, 0x00, 0x08,
        0x00, 0x00, 0x00, 0x00,
    ]);
    let n64 = Program::<N64>::from_n64_bytes(n64_rom).expect("load n64");
    let n64_eval = n64
        .fr0_function(0xffff_ffff_8000_0400)
        .expect("n64 fn")
        .eval()
        .run()
        .expect("n64 eval");
    assert!(
        matches!(n64_eval.stop, EvalStop::Trapped { .. }),
        "expected misaligned N64 load trap, got {:?}",
        n64_eval.stop
    );
    #[cfg(feature = "cranelift")]
    {
        let n64_parity = n64
            .fr0_function(0xffff_ffff_8000_0400)
            .expect("n64 fn")
            .eval()
            .run_with_cranelift_parity()
            .expect("n64 parity");
        assert!(
            matches!(
                n64_parity.status,
                CraneliftParityStatus::Matched | CraneliftParityStatus::Unsupported { .. }
            ),
            "unexpected misaligned N64 parity mismatch: {:?}",
            n64_parity.status
        );
    }

    // Concolic .without_winner_verification() reports ReplayStatus::NotRequested.
    let trap_code: &[u8] = &[0x0f, 0x0b];
    let trap_elf = build_test_elf(&[(TEST_TEXT_BASE, "trap_fn", trap_code)]);
    let trap_prog = Program::<Elf64>::from_elf_bytes(trap_elf).expect("load trap elf");
    let unverified_report = trap_prog
        .function(TEST_TEXT_BASE)
        .expect("trap fn")
        .concolic()
        .sink_trap()
        .expect("sink trap")
        .without_winner_verification()
        .run()
        .expect("unverified guest concolic");
    assert_eq!(unverified_report.outcome, ConcolicOutcome::Reached);
    assert_eq!(
        unverified_report.winner().expect("winner").replay_status,
        ir_sdk::ReplayStatus::NotRequested
    );
}
