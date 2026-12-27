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
    eval::{EvalStop, MAX_REGS, eval_ir},
    prelude::*,
};
#[cfg(feature = "cranelift")]
use ir_sdk::eval::{EvalBufferSpec, GuestEvalSpec};

#[test]
fn concolic_trap_and_patch_example_scenario() {
    let s = ex05::run_scenario().expect("example 05 scenario");
    assert_eq!(s.fma_rax, 0x4160_0000, "vfmadd231ps 3*4+2 must equal 14.0f32: {s:?}");
    assert!(s.fma_ymm0h_zeroed, "vzeroupper must clear ymm0h: {s:?}");
    assert!(s.fma_returned_with_mxcsr, "fma_lane0 must return under default MXCSR: {s:?}");
    assert_eq!(s.discovered_rdi, 0x1337, "concolic must find magic input 0x1337: {s:?}");
    assert_eq!(s.discovered_trap_pc, Some(0x401028), "trap must map back to ud2 PC: {s:?}");
    assert!(s.winner_replay_verified, "winning case must pass independent replay: {s:?}");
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
    assert!(winner.replay_verified);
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
        let id = TEST_TMP_SEQ.fetch_add(1, Ordering::Relaxed);
        let path = base.join(format!(
            "custom_ir_eval_concolic_test_{tag}_{}_{id}",
            std::process::id()
        ));
        let _ = fs::remove_dir_all(&path);
        fs::create_dir_all(&path).expect("create test temp dir");
        Self(path)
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
    assert!(
        winner.replay_verified,
        "callee returning to a PC that is also a callee entry must pop cleanly"
    );
    let trap = winner.trap.as_ref().expect("trap info");
    assert_eq!(trap.function, None, "trap must execute in root scope after helper returns");
    assert_eq!(trap.pc.map(|p| p.pc), Some(TEST_TEXT_BASE + 0x17));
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
}
