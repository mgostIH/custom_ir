#![cfg(unix)]
//! Real-binary prover, ISA dispatch-safety, callback recovery, and patch
//! verification benchmark suite. Gated on `CUSTOM_IR_BENCHMARKS_DIR`
//! (strictly required when `CUSTOM_IR_REQUIRE_LIVE=1`).
//! Zero guest source files are read; only compiled ELF binaries are inspected.

use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicU64, Ordering},
    time::Instant,
};

use ir_image::{AdmissionPolicy, ImageSource, PatchEdit, PatchSet, PlacementRequest};
use ir_index::{Index, PublishedSummary};
use ir_workbench::workspace::patches::{PatchSetFile, write_patch_file};
use object::{Object, ObjectSymbol};
use serde_json::Value;

const CLI: &str = env!("CARGO_BIN_EXE_custom-ir");
const DEFAULT_PIE_BASE: u64 = 0x5555_5555_4000;
static NONCE: AtomicU64 = AtomicU64::new(1);

struct TempDirGuard(PathBuf);
impl TempDirGuard {
    fn new(tag: &str) -> Self {
        let dir = std::env::temp_dir().join(format!(
            "ir_verify_bench_{tag}_{}_{}",
            std::process::id(),
            NONCE.fetch_add(1, Ordering::Relaxed)
        ));
        let _ = fs::remove_dir_all(&dir);
        fs::create_dir_all(&dir).expect("create temp dir");
        Self(dir)
    }
    fn path(&self) -> &Path {
        &self.0
    }
}
impl Drop for TempDirGuard {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

fn require_live() -> bool {
    std::env::var_os("CUSTOM_IR_REQUIRE_LIVE").is_some_and(|v| v == "1")
}

fn benchmarks_dir() -> Option<PathBuf> {
    match std::env::var_os("CUSTOM_IR_BENCHMARKS_DIR") {
        Some(dir) => Some(PathBuf::from(dir)),
        None => {
            assert!(
                !require_live(),
                "CUSTOM_IR_REQUIRE_LIVE=1 requires CUSTOM_IR_BENCHMARKS_DIR to be set"
            );
            eprintln!("skipping verify_benchmarks: CUSTOM_IR_BENCHMARKS_DIR unset");
            None
        }
    }
}

fn run_json(args: &[&str]) -> (Option<i32>, Value, String, u128) {
    let start = Instant::now();
    let out = Command::new(CLI).args(args).output().expect("run custom-ir");
    let ms = start.elapsed().as_millis();
    let stderr = String::from_utf8_lossy(&out.stderr).into_owned();
    let json: Value = serde_json::from_slice(&out.stdout).unwrap_or_else(|e| {
        panic!(
            "invalid JSON from custom-ir {args:?}: {e}\nstdout={}\nstderr={stderr}",
            String::from_utf8_lossy(&out.stdout)
        )
    });
    (out.status.code(), json, stderr, ms)
}

fn elf_sym_addr(elf_bytes: &[u8], name: &str) -> u64 {
    object::File::parse(elf_bytes)
        .expect("parse ELF")
        .symbols()
        .find(|s| s.name() == Ok(name))
        .unwrap_or_else(|| panic!("missing symbol {name}"))
        .address()
}

fn row_at(index: &Index, pc: u64) -> Option<&PublishedSummary> {
    index.functions.iter().find(|row| row.entry.1 == pc)
}

fn callback_notes(row: &PublishedSummary) -> Vec<&str> {
    row.diagnostics()
        .iter()
        .map(String::as_str)
        .filter(|s| s.starts_with("import-callback:"))
        .collect()
}

/// Exercise the public claim boundary directly, without CLI lift-policy selection.
fn check_receipt_comparison_boundary(
    image: &ir_image::AdmittedImage, raw: &[u8], dir: &Path,
    [gp_left, gp_right, overlap]: [ir_core::provenance::Address; 3],
) -> Result<(), Box<dyn std::error::Error>> {
    use arch_common::{abi::SYSV, registers::x86::RSP};
    use ir_core::ast::Width;
    use ir_sat::{compare::{Contract, Side, Verdict, compare_with_stats}, equiv::PrivateStack, receipt::{RamHost, Refusal}};
    use ir_workbench::claim::{ComparisonBody, MachineMemory, MachinePreparation, prepare_machine, receipts::Session};

    let session = Session::load(dir, image, Some(raw), None, false)?;
    let memory = MachineMemory::new(image, None)?;
    let mut request = MachinePreparation::new(&memory, gp_right);
    request.ordinary_ram = true;
    request.include_exceptions = false;
    let peer = prepare_machine(image, request).map_err(|e| e.to_string())?;
    let rax = SYSV.results[0];
    let mut c = Contract {
        canonical_48: true, canonical_stack: true, registers: [rax].into(),
        entry_widths: [(rax, Width::B64), (RSP, Width::B64)].into(),
        private_stack: Some(PrivateStack { sp: RSP, frame: 64, alignment: 16 }), entry_stack_residue: 8,
        sides: std::array::from_fn(|_| Side { image: peer.prepared.readonly().into(), ..Default::default() }),
        ..Default::default()
    };
    let bind = |entry| session.ram(image, entry, RamHost::Comparison(&c, &c.sides[0]));
    let gp = bind(gp_left)?;
    let open = bind(overlap)?;
    let bound = ComparisonBody::Originals(&gp);
    let specialized = ComparisonBody::Machine(&peer);
    for (left, right) in [(bound, specialized), (specialized, bound)] {
        let (v, stats) = left.compare_with_stats(right, &mut c, Default::default())?;
        assert!(matches!(v, Verdict::Unknown { kind: "contract", .. }), "{v:?}");
        assert!(stats.projection_telemetry.sides.iter().all(|side| side.is_empty()));
    }

    // The Jcc includes the helper's extent in the root. The CALL has a
    // valid slot and closes under SAT, but not under machine ownership.
    let plan = open.plan();
    assert_eq!(plan.check_control(), Err(Refusal::OpenControl));
    let body = ComparisonBody::Originals(&open);
    c.calls = [Some(plan); 2];
    for force_original in [false, true] {
        c.force_original = force_original;
        let (v, stats) = compare_with_stats(plan.original(), plan.original(), &c, Default::default());
        assert!(matches!(v, Verdict::Equivalent(_)), "{v:?}");
        let sat = stats.projection_telemetry.totals();
        assert_eq!((sat.projected_activations, sat.original_activations), if force_original { (0, 2) } else { (2, 0) });
        let (v, stats) = body.compare_with_stats(body, &mut c, Default::default())?;
        assert!(matches!(v, Verdict::Unknown { kind: "open_cfg", .. }), "{v:?}");
        let t = stats.projection_telemetry.totals();
        assert_eq!((t.attempted, t.failed_attempts()), (2, 2));
        assert_eq!((t.projected_activations, t.original_activations), (0, 0));
        assert!(t.refusals.is_empty(), "{t:?}");
    }
    Ok(())
}

/// Local, source-controlled ELF: both the receipts and the comparison
/// subjects are freshly lifted from the very same executable mapping.
#[test]
fn sysv_machine_leaf_projection_and_symbolic_loop() -> Result<(), Box<dyn std::error::Error>> {
    use ir_core::ast::{Bits, RegId, Width};
    use ir_sat::{
        receipt::{ExactMethod, Moment, Precondition, Predicate, Request, Requirement, ValueSource, publish},
        spec::{Contract, Output, Source, WordInit},
    };
    let tmp = TempDirGuard::new("machine_leaf");
    let asm = tmp.path().join("calls.s");
    let path = tmp.path().join("calls.elf");
    let dir = tmp.path().join("proofs");
    fs::create_dir(&dir)?;
    fs::write(&asm, r#"
        .text
        .macro fn name
        .globl \name
        .type \name,@function
    \name:
        .endm
        .macro end name
        .size \name,.-\name
        .endm
        .macro invoke callee
        lea -8(%rsp),%rsp
        call \callee
        lea 8(%rsp),%rsp
        .endm

        fn inc1
        mov $7,%edx
        lea 1(%rax),%rax
        ret
        end inc1
        fn inc2
        mov $7,%edx
        lea 2(%rax),%rax
        ret
        end inc2
        fn identity
        ret
        end identity
        fn guarded
        lea 1(%rax),%rax
        ret
        end guarded
        fn guarded_pred
        lea 1(%rax),%rax
        ret
        end guarded_pred
        fn reads
        mov (%rsp),%rdx
        lea 1(%rax),%rax
        ret
        end reads
        fn trapping
        cmp $0,%rax
        jne 1f
        lea 1(%rax),%rax
        ret
    1:  hlt
        end trapping

        fn root
        invoke inc1
        invoke inc2
        ret
        end root
        fn mutant
        invoke inc1
        invoke inc1
        ret
        end mutant
        fn live
        invoke inc1
        lea (%rax,%rdx),%rax
        invoke inc2
        lea (%rax,%rdx),%rax
        ret
        end live
        fn gp_left
        mov $1,%eax
        movzbl (%rdi),%eax
        invoke identity
        ret
        end gp_left
        fn gp_right
        movzbl (%rdi),%eax
        ret
        end gp_right
        fn overlap
        test %rdi,%rdi
        je identity
        invoke identity
        ret
        end overlap
        fn outside
        lea 24(%rsp),%rsp
        call inc1
        lea -24(%rsp),%rsp
        ret
        end outside
        fn short_stack
        call inc1
        ret
        end short_stack
        fn corrupt
        invoke inc1
        movq $0,(%rsp)
        ret
        end corrupt
        fn rom_stack
        lea marker+8(%rip),%rsp
        call inc1
        ret
        end rom_stack
        fn constrained
        invoke guarded
        ret
        end constrained
        fn constrained_ok
        mov $0,%eax
        invoke guarded
        ret
        end constrained_ok
        fn on_path
        cmp $0,%rax
        jne 7f
        invoke guarded_pred
    7:  ret
        end on_path
        fn plus_if_zero
        cmp $0,%rax
        jne 8f
        mov $1,%eax
    8:  ret
        end plus_if_zero
        fn mem
        invoke reads
        ret
        end mem
        fn with_trap
        invoke trapping
        ret
        end with_trap

        fn add3
        lea 3(%rax),%rax
        ret
        end add3
        fn add17
        lea 17(%rax),%rax
        ret
        end add17
        fn add1
        lea 1(%rax),%rax
        ret
        end add1
        fn constant
        mov $1,%eax
        ret
        end constant

        fn scalar
        invoke inc1
    2:  cmp $0,%rdi
        je 3f
        lea 3(%rax),%rax
        lea -1(%rdi),%rdi
        jmp 2b
    3:  ret
        end scalar
        .macro unrolled name, helper, tail
        fn \name
        invoke \helper
    4:  cmp $2,%rdi
        jb 5f
        lea 6(%rax),%rax
        lea -2(%rdi),%rdi
        jmp 4b
    5:  cmp $0,%rdi
        je 6f
        lea \tail(%rax),%rax
    6:  ret
        end \name
        .endm
        unrolled paired,inc1,3
        unrolled bad_tail,inc1,4
        unrolled bad_helper,inc2,3
        .section .rodata
        .balign 16
        .quad 0
    marker:
        .quad 0
    "#)?;
    let out = Command::new("cc")
        .args(["-nostdlib", "-static", "-no-pie", "-Wl,--build-id=none,-e,root", "-o"])
        .arg(&path).arg(&asm).output()?;
    assert!(out.status.success(), "{out:?}");
    let raw = fs::read(&path)?;
    let image = ir_image::admit(ImageSource::Elf(&raw), PlacementRequest::default(), AdmissionPolicy::default())?;
    let ir_image::ImageBytes::Elf(img) = image.bytes() else { unreachable!() };
    let symbol = |name: &str| img.functions.iter().find_map(|(&at, (n, _))| (n == name).then_some(at))
        .ok_or_else(|| format!("missing ELF symbol {name}"));
    let rax = RegId(0);
    let mut requests = Vec::new();
    for (name, increment, narrow) in [
        ("inc1", 1, false), ("inc2", 2, false), ("identity", 0, false), ("guarded", 1, true),
        ("reads", 1, false), ("trapping", 1, true), ("guarded_pred", 1, true),
    ] {
        let program = ir_workbench::claim::receipts::x86_program(img, &raw, symbol(name)?, false, 4096)?;
        let mut init = WordInit::Full(Width::B64);
        let mut requires = None;
        if name == "guarded_pred" {
            let body = ir_core::text::parse("fn @zero(%x:bv64) -> bv1 { entry: %ok:bv1 = eq %x,0:bv64\n ret %ok }")?;
            let pred = Predicate::check(
                std::sync::Arc::new(ir_core::verified::OwnedVerifiedFunction::verify(body)?),
                Box::new([ValueSource::Register { when: Moment::Entry, reg: rax }]),
                Moment::Entry, &[(rax, Width::B64)].into(), &[],
            )?;
            requires = Some(Precondition { conjuncts: Box::new([Requirement::Predicate(pred)]) });
        } else if narrow {
            init = WordInit::Fixed(Bits::from_u64(Width::B64, 0));
        }
        let c = Contract {
            registers: [(rax, init)].into(), requires,
            outputs: vec![(Output::Register(rax), Output::Return(0))],
            spec_args: vec![Source::Register(rax)],
            ..Default::default()
        };
        let spec = if narrow {
            "fn @one(%x:bv64) -> bv64 { entry: ret 1:bv64 }".to_string()
        } else {
            format!("fn @inc(%x:bv64) -> bv64 {{ entry: %y:bv64 = add %x, {increment}:bv64\n ret %y }}")
        };
        requests.push(Request::verification(program, ir_core::text::parse(&spec)?, c, ExactMethod::ExactSmtUnsat)?);
    }
    publish(&dir, &requests)?;
    check_receipt_comparison_boundary(&image, &raw, &dir, [symbol("gp_left")?, symbol("gp_right")?, symbol("overlap")?])?;
    let elf = path.to_str().expect("ELF path");
    let package = dir.to_str().expect("receipt path");
    let table = format!("{:#x}:1", elf_sym_addr(&raw, "marker"));
    let compare = |lhs: &str, rhs: &str, extra: &[&str], expected: &str| {
        let mut args = vec![
            "compare", "--left-elf", elf, "--left-symbol", lhs, "--left-receipts", package,
            "--right-elf", elf, "--right-symbol", rhs, "--format", "json",
            "--private-stack", "rsp:64:16:8", "--left-table", &table, "--max-blocks", "32",
        ];
        args.extend_from_slice(extra);
        let (rc, doc, stderr, ms) = run_json(&args);
        let t = &doc["projection_telemetry"];
        eprintln!("machine {lhs}/{rhs} {:?}: {} {} projected={} original={} attempted={} failed={} refusals={} ({ms}ms)",
            extra.first(), doc["verdict"], doc["proof"]["method"], t["projected_activations"],
            t["original_activations"], t["attempted"], t["failed_attempts"], t["refusals"]);
        assert_eq!(doc["verdict"], expected, "{lhs}/{rhs}: {stderr} {doc}");
        if expected == "Divergent" {
            assert_eq!(rc, Some(1));
            assert_eq!(doc["counterexample_kind"], "ReplayedCounterexample", "{doc}");
            assert_eq!(doc["witness_provenance"], "original_body_replay");
            for side in ["left", "right"] { assert_eq!(doc[side]["replayed_by"], "ir-eval"); }
        }
        doc
    };
    let canonical = ["--canonical-inputs"];
    let success = compare("root", "add3", &canonical, "Equivalent");
    let t = &success["projection_telemetry"];
    assert_eq!(t["attempted"], 2, "{success}");
    assert_eq!(t["projected_activations"], 2, "{success}");
    assert_eq!(t["original_activations"], 0);
    assert_eq!(t["failed_attempts"], 0);
    assert_eq!(t["refusals"], serde_json::json!({}));
    let sites = t["sites"].as_array().expect("site counts");
    assert_eq!(sites.len(), 2);
    assert_ne!(sites[0]["entry"], sites[1]["entry"]);
    assert!(sites.iter().all(|s| s["side"] == "left" && s["projected_activations"] == 1));
    let forced = compare("root", "add3", &["--force-original", "--canonical-inputs"], "Equivalent");
    assert_eq!(forced["subjects"][0]["applications"], success["subjects"][0]["applications"]);
    let t = &forced["projection_telemetry"];
    assert_eq!(t["attempted"], 2);
    assert_eq!(t["failed_attempts"], 0);
    assert_eq!(t["projected_activations"], 0);
    assert_eq!(t["original_activations"], 2);
    assert_eq!(t["refusals"], serde_json::json!({"forced_original": 2}));
    let mutant = compare("mutant", "add3", &canonical, "Divergent");
    assert_eq!(mutant["projection_telemetry"]["projected_activations"], 2);

    for (lhs, rhs, verdict, reason, n) in [
        ("live", "add17", "Equivalent", "live_clobber", 2),
        ("constrained", "constant", "Divergent", "entry_guard", 1),
        ("mem", "add1", "Equivalent", "memory_effect", 1),
        ("with_trap", "add1", "Divergent", "trap_op", 1),
        ("root", "add3", "Equivalent", "address_mismatch", 2),
    ] {
        let flags: &[&str] = if reason == "address_mismatch" { &[] } else { &canonical };
        let doc = compare(lhs, rhs, flags, verdict);
        let t = &doc["projection_telemetry"];
        assert_eq!(t["projected_activations"], 0, "{doc}");
        assert_eq!(t["original_activations"], n, "{doc}");
        assert_eq!(t["refusals"][reason], n, "{doc}");
    }
    for (lhs, rhs) in [("constrained_ok", "constant"), ("on_path", "plus_if_zero")] {
        let covered = compare(lhs, rhs, &canonical, "Equivalent");
        assert_eq!(covered["projection_telemetry"]["projected_activations"], 1, "{covered}");
    }
    // Both bodies must take #GP for a noncanonical RDI. Specializing only
    // the unreceipted peer used to exclude that input from the joint query.
    let gp = compare("gp_left", "gp_right", &["--canonical-inputs", "--zero-extend", "rax:1"], "Divergent");
    assert_eq!(gp["first_difference"], "exit.reg0", "{gp}");
    for side in ["left", "right"] {
        assert_eq!(gp[side]["exit"], serde_json::json!({"kind":"trap","reason":"Arch(2)"}));
    }
    let word = |n| Bits::from_u64(Width::B64, n).to_string();
    assert_eq!(gp["input"]["registers"]["reg0"]["value"], word(0));
    assert_eq!(gp["left"]["registers"]["reg0"]["value"], word(1));
    assert_eq!(gp["right"]["registers"]["reg0"]["value"], word(0));

    // The slot at entry RSP+16 is aligned and clear of this ELF but is not
    // in the [RSP-64, RSP) window that the projection is allowed to use.
    let outside = compare("outside", "add1", &["--canonical-inputs", "--zero-extend", "rsp:16"], "Equivalent");
    let t = &outside["projection_telemetry"];
    assert_eq!(t["attempted"], 1);
    assert_eq!(t["failed_attempts"], 0);
    assert_eq!(t["projected_activations"], 0);
    assert_eq!(t["original_activations"], 1);
    assert_eq!(t["refusals"], serde_json::json!({"slot_outside_private_stack": 1}));

    for name in ["short_stack", "corrupt"] {
        let doc = compare(name, "add1", &canonical, "Unknown");
        assert_eq!(doc["blocker"]["kind"], "open_cfg", "{doc}");
        let t = &doc["projection_telemetry"];
        assert_eq!(t["failed_attempts"], 1, "{doc}");
        assert_eq!(t["projected_activations"], 0);
        assert_eq!(t["original_activations"], 0);
    }
    let fault = compare("rom_stack", "add1", &canonical, "Divergent");
    assert_eq!(fault["left"]["exit"]["kind"], "fault", "{fault}");
    assert_eq!(fault["projection_telemetry"]["attempted"], 0);

    // One projected helper per side, then an arbitrary number of full
    // iterations and (for odd n) one scalar tail. Replay both mutations.
    let paired = ["--canonical-inputs", "--right-receipts", package];
    let proof = compare("scalar", "paired", &paired, "Equivalent");
    assert_eq!(proof["proof"]["method"], "phased_lockstep_induction", "{proof}");
    let t = &proof["projection_telemetry"];
    assert_eq!(t["attempted"], 4, "{proof}");
    assert_eq!(t["failed_attempts"], 2);
    assert_eq!(t["projected_activations"], 2);
    assert_eq!(t["original_activations"], 0);
    assert_eq!(t["refusals"], serde_json::json!({}));
    for bad in ["bad_tail", "bad_helper"] {
        let replay = compare("scalar", bad, &paired, "Divergent");
        assert_eq!(replay["projection_telemetry"]["projected_activations"], 2, "{replay}");
    }
    Ok(())
}

#[test]
fn verify_medium_isa_safety_dispatchers() {
    let Some(root) = benchmarks_dir() else {
        return;
    };
    let elf = root.join("verify/bin/verify_medium.elf");
    assert!(elf.is_file(), "missing {}", elf.display());
    let elf_s = elf.to_str().expect("utf8");

    for sym in [
        "dispatch_crc32_safe",
        "dispatch_pclmul_safe",
        "dispatch_pmaddubsw_safe",
        "dispatch_avx2_safe",
    ] {
        let (rc, doc, stderr, ms) = run_json(&[
            "check", "--isa-safety", "--elf", elf_s, "--symbol", sym, "--format", "json",
        ]);
        assert_eq!(rc, Some(0), "{sym}: stderr={stderr} doc={doc}");
        assert_eq!(doc["verdict"], "safe", "{sym}: {doc}");
        assert_eq!(doc["guarded_sites"], 1, "{sym}: {doc}");
        assert_eq!(doc["reachable_guarded_sites"], 1, "{sym}: {doc}");
        assert_eq!(doc["violations"].as_array().map(Vec::len), Some(0), "{sym}: {doc}");
        eprintln!(
            "verify_medium {sym}: verdict=safe rc=0 guarded=1/1 solver_calls={} solver_ticks={} ({ms}ms)",
            doc["solver_calls"], doc["solver_ticks"]
        );
    }

    for (sym, expected_kinds) in [
        ("dispatch_avx2_missing_osxsave", vec!["missing_osxsave", "missing_xsave"]),
        ("dispatch_avx2_missing_xcr0", vec!["missing_xcr0_avx_state"]),
        ("dispatch_crc32_bypass", vec!["missing_sse4_2"]),
    ] {
        let (rc, doc, stderr, ms) = run_json(&[
            "check", "--isa-safety", "--elf", elf_s, "--symbol", sym, "--format", "json",
        ]);
        assert_eq!(rc, Some(1), "{sym}: stderr={stderr} doc={doc}");
        assert_eq!(doc["verdict"], "violation", "{sym}: {doc}");
        let violations = doc["violations"].as_array().expect("violations array");
        assert!(!violations.is_empty(), "{sym}: expected violations");
        assert!(
            violations.iter().all(|v| v["replay_verified"] == true),
            "{sym}: all violations must be replay_verified: {doc}"
        );
        let kinds: Vec<&str> = violations
            .iter()
            .filter_map(|v| v["kind"].as_str())
            .collect();
        assert_eq!(kinds, expected_kinds, "{sym}: unexpected violation kinds: {doc}");
        eprintln!(
            "verify_medium {sym}: verdict=violation rc=1 kinds={kinds:?} replay_verified=true solver_calls={} solver_ticks={} ({ms}ms)",
            doc["solver_calls"], doc["solver_ticks"]
        );
    }
}

#[test]
fn verify_easy_stripped_callbacks_and_loop_compare() {
    let Some(root) = benchmarks_dir() else {
        return;
    };
    let start = Instant::now();
    let elf = root.join("verify/bin/verify_easy.elf");
    let stripped = root.join("verify/bin/verify_easy.stripped.elf");
    assert!(elf.is_file() && stripped.is_file(), "missing verify_easy binaries");
    let elf_s = elf.to_str().expect("utf8");
    let stripped_s = stripped.to_str().expect("utf8");
    let elf_bytes = fs::read(&elf).expect("read verify_easy.elf");
    let cmp_pc = DEFAULT_PIE_BASE + elf_sym_addr(&elf_bytes, "cmp_u32_desc");

    let tmp = TempDirGuard::new("verify_easy");
    let idx_default_path = tmp.path().join("default.index");
    let idx_cb_path = tmp.path().join("callbacks.index");

    let out_def = Command::new(CLI)
        .args(["elf", stripped_s, "--index-all", "--index-out", idx_default_path.to_str().expect("utf8")])
        .output()
        .expect("index default");
    assert!(out_def.status.success(), "{}", String::from_utf8_lossy(&out_def.stderr));

    let out_cb = Command::new(CLI)
        .args([
            "elf", stripped_s, "--index-all", "--index-import-callbacks",
            "--index-out", idx_cb_path.to_str().expect("utf8"),
        ])
        .output()
        .expect("index callbacks");
    assert!(out_cb.status.success(), "{}", String::from_utf8_lossy(&out_cb.stderr));

    let idx_def = Index::read(fs::read(&idx_default_path).expect("read default index").as_slice()).expect("parse default");
    let idx_cb = Index::read(fs::read(&idx_cb_path).expect("read cb index").as_slice()).expect("parse cb");
    assert!(!idx_def.header.contracts.iter().any(|c| c.starts_with("import-callbacks:")));
    assert!(idx_cb.header.contracts.iter().any(|c| c.starts_with("import-callbacks:")));

    if let Some(def_row) = row_at(&idx_def, cmp_pc) {
        assert!(callback_notes(def_row).is_empty(), "default mode must not emit import-callback notes");
    }
    let cb_row = row_at(&idx_cb, cmp_pc).expect("cmp_u32_desc must be present in callback index");
    assert!(cb_row.failure().is_none(), "cmp_u32_desc analysis failure: {:?}", cb_row.failure());
    let notes = callback_notes(cb_row);
    assert_eq!(notes.len(), 1, "expected qsort comparator note on cmp_u32_desc: {notes:?}");
    assert!(
        notes[0].contains("import=qsort")
            && notes[0].contains("role=qsort.comparator")
            && notes[0].contains(&format!("target={cmp_pc:#x}")),
        "unexpected callback note: {}",
        notes[0]
    );
    eprintln!("verify_easy.stripped callback note: {}", notes[0]);

    let compare = |lhs: &str, rhs: &str| run_json(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", lhs,
        "--right-elf", elf_s, "--right-symbol", rhs,
        "--canonical-inputs", "--format", "json",
    ]);
    for (scalar, pair) in [
        ("sum_bytes_1b", "sum_bytes_2b"),
        ("crc32c_loop_1b", "crc32c_loop_2b"),
    ] {
        for (lhs, rhs, strides) in [(scalar, pair, [2, 1]), (pair, scalar, [1, 2])] {
            let (rc, doc, stderr, ms) = compare(lhs, rhs);
            assert_eq!(rc, Some(0), "{lhs} vs {rhs}: stderr={stderr} doc={doc}");
            assert_eq!(doc["verdict"], "Equivalent", "{doc}");
            assert_eq!(doc["proof"]["method"], "phased_lockstep_induction", "{doc}");
            assert_eq!(doc["proof"]["strides"], serde_json::json!(strides), "{doc}");
            eprintln!("verify_easy {lhs} vs {rhs}: Equivalent proof={} ({ms}ms)", doc["proof"]);
        }
    }
    for (lhs, rhs) in [
        ("sum_bytes_1b", "sum_bytes_2b_bug_tail"),
        ("sum_bytes_1b", "sum_bytes_2b_bug_second"),
        ("crc32c_loop_1b", "crc32c_loop_2b_bug_tail"),
    ] {
        let (rc, doc, stderr, ms) = compare(lhs, rhs);
        assert_eq!(rc, Some(1), "{lhs} vs {rhs}: stderr={stderr} doc={doc}");
        assert_eq!(doc["verdict"], "Divergent", "{doc}");
        assert_eq!(doc["counterexample_kind"], "ReplayedCounterexample", "{doc}");
        eprintln!("verify_easy {lhs} vs {rhs}: Divergent cex={} ({ms}ms)", doc["counterexample_kind"]);
    }
    eprintln!("verify_easy total: {:?}", start.elapsed());
}

#[test]
fn verify_hard_pclmul_pmaddubsw_and_patch_callee_saved() {
    let Some(root) = benchmarks_dir() else {
        return;
    };
    let elf = root.join("verify/bin/verify_hard.elf");
    assert!(elf.is_file(), "missing {}", elf.display());
    let elf_s = elf.to_str().expect("utf8");
    let elf_bytes = fs::read(&elf).expect("read verify_hard.elf");

    // 1. PCLMULQDQ selector mismatch must be caught on xmm0 (and self-compare is Equivalent).
    let (rc_diff, doc_diff, stderr_diff, ms_diff) = run_json(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", "pclmul_fold_const",
        "--right-elf", elf_s, "--right-symbol", "pclmul_fold_bug_sel",
        "--register", "xmm0", "--canonical-inputs", "--format", "json",
    ]);
    assert_eq!(rc_diff, Some(1), "stderr={stderr_diff} doc={doc_diff}");
    assert_eq!(doc_diff["verdict"], "Divergent", "{doc_diff}");
    assert_eq!(doc_diff["counterexample_kind"], "ReplayedCounterexample", "{doc_diff}");
    assert_eq!(doc_diff["first_difference"], "exit.reg32", "{doc_diff}");
    eprintln!("verify_hard pclmul_fold_const vs bug_sel: verdict=Divergent rc=1 ({ms_diff}ms)");

    let (rc_eq, doc_eq, stderr_eq, ms_eq) = run_json(&[
        "compare",
        "--left-elf", elf_s, "--left-symbol", "pclmul_fold_const",
        "--right-elf", elf_s, "--right-symbol", "pclmul_fold_const",
        "--register", "xmm0", "--canonical-inputs", "--format", "json",
    ]);
    assert_eq!(rc_eq, Some(0), "stderr={stderr_eq} doc={doc_eq}");
    assert_eq!(doc_eq["verdict"], "Equivalent", "{doc_eq}");
    eprintln!("verify_hard pclmul_fold_const self: verdict=Equivalent rc=0 ({ms_eq}ms)");

    // 2. Concrete eval sanity on legacy PMADDUBSW (32767) and AVX2 VPMADDUBSW (-32768).
    let (rc_leg, doc_leg, stderr_leg, ms_leg) = run_json(&[
        "eval", "--elf", elf_s, "--symbol", "pmaddubsw_legacy",
        "--reg", "xmm0=0xffffffffffffffffffffffffffffffff",
        "--reg", "xmm1=0x7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f7f",
        "--format", "json",
    ]);
    assert_eq!(rc_leg, Some(0), "stderr={stderr_leg} doc={doc_leg}");
    assert_eq!(doc_leg["verdict"]["kind"], "Returned", "{doc_leg}");
    assert_eq!(
        doc_leg["final_regs"]["xmm0"],
        "0x7fff7fff7fff7fff7fff7fff7fff7fff",
        "{doc_leg}"
    );
    eprintln!("verify_hard pmaddubsw_legacy eval: xmm0=0x7fff..7fff rc=0 ({ms_leg}ms)");

    let (rc_avx, doc_avx, stderr_avx, ms_avx) = run_json(&[
        "eval", "--elf", elf_s, "--symbol", "vpmaddubsw_avx2",
        "--reg", "ymm0=0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff",
        "--reg", "ymm1=0x8080808080808080808080808080808080808080808080808080808080808080",
        "--format", "json",
    ]);
    assert_eq!(rc_avx, Some(0), "stderr={stderr_avx} doc={doc_avx}");
    assert_eq!(doc_avx["verdict"]["kind"], "Returned", "{doc_avx}");
    assert_eq!(
        doc_avx["final_regs"]["xmm0"],
        "0x80008000800080008000800080008000",
        "{doc_avx}"
    );
    assert_eq!(
        doc_avx["final_regs"]["ymm0h"],
        "0x80008000800080008000800080008000",
        "{doc_avx}"
    );
    eprintln!("verify_hard vpmaddubsw_avx2 eval: ymm0=0x8000..8000 rc=0 ({ms_avx}ms)");

    // 3. `compare --base-vs-patch --check-callee-saved` on `patch_target_fn`.
    let base_img = ir_image::admit(
        ImageSource::Elf(&elf_bytes),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )
    .expect("admit verify_hard.elf");
    let fn_addr = elf_sym_addr(&elf_bytes, "patch_target_fn");
    let tmp = TempDirGuard::new("verify_hard_patch");

    // Equivalent patch: swap `mov rcx, rdx` (48 89 d1) and `xor rdi, rax` (48 31 c7) at +0x0a.
    let eq_edit = PatchEdit::new(
        fn_addr + 0x0a,
        vec![0x48, 0x89, 0xd1, 0x48, 0x31, 0xc7],
        vec![0x48, 0x31, 0xc7, 0x48, 0x89, 0xd1],
        Some("reorder-independent".into()),
    )
    .expect("eq edit");
    let eq_file = PatchSetFile::from_patch_set(
        Some("eq".into()),
        &base_img,
        &PatchSet::from_edits(vec![eq_edit]).expect("eq patchset"),
    );
    let eq_path = tmp.path().join("eq.json");
    write_patch_file(&eq_path, &eq_file).expect("write eq patch");

    // `compare --base-vs-patch` uses `--private-stack rsp:64:16:8` so the return slot
    // cannot alias the patched instruction bytes inside immutable `.text`.
    let (rc_peq, doc_peq, stderr_peq, ms_peq) = run_json(&[
        "compare", "--base-vs-patch", "--check-callee-saved", "--canonical-inputs",
        "--private-stack", "rsp:64:16:8",
        "--patch", eq_path.to_str().expect("utf8"),
        "--elf", elf_s, "--symbol", "patch_target_fn",
        "--format", "json",
    ]);
    assert_eq!(rc_peq, Some(0), "stderr={stderr_peq} doc={doc_peq}");
    assert_eq!(doc_peq["verdict"], "Equivalent", "{doc_peq}");
    eprintln!("verify_hard patch_target_fn eq reorder: verdict=Equivalent rc=0 ({ms_peq}ms)");

    // Callee-saved clobber patch at +0x35: `ret; nop...` (c3 66 2e 0f 1f) -> `lea rbx, [rbx+1]; ret` (48 8d 5b 01 c3).
    // Preserves `rax` and all flags identically while clobbering callee-saved `rbx`.
    let clob_edit = PatchEdit::new(
        fn_addr + 0x35,
        vec![0xc3, 0x66, 0x2e, 0x0f, 0x1f],
        vec![0x48, 0x8d, 0x5b, 0x01, 0xc3],
        Some("clobber-rbx".into()),
    )
    .expect("clobber edit");
    let clob_file = PatchSetFile::from_patch_set(
        Some("clobber_rbx".into()),
        &base_img,
        &PatchSet::from_edits(vec![clob_edit]).expect("clobber patchset"),
    );
    let clob_path = tmp.path().join("clobber.json");
    write_patch_file(&clob_path, &clob_file).expect("write clobber patch");

    // Without `--check-callee-saved`, `rax` is unchanged so base vs patch is Equivalent.
    let (rc_no_cc, doc_no_cc, stderr_no_cc, ms_no_cc) = run_json(&[
        "compare", "--base-vs-patch", "--canonical-inputs",
        "--private-stack", "rsp:64:16:8",
        "--patch", clob_path.to_str().expect("utf8"),
        "--elf", elf_s, "--symbol", "patch_target_fn",
        "--format", "json",
    ]);
    assert_eq!(rc_no_cc, Some(0), "stderr={stderr_no_cc} doc={doc_no_cc}");
    assert_eq!(doc_no_cc["verdict"], "Equivalent", "{doc_no_cc}");
    eprintln!("verify_hard patch_target_fn clobber-rbx (rax only): verdict=Equivalent rc=0 ({ms_no_cc}ms)");

    // With `--check-callee-saved`, `rbx` clobber MUST be refuted with a replayed counterexample.
    let (rc_cc, doc_cc, stderr_cc, ms_cc) = run_json(&[
        "compare", "--base-vs-patch", "--check-callee-saved", "--canonical-inputs",
        "--private-stack", "rsp:64:16:8",
        "--patch", clob_path.to_str().expect("utf8"),
        "--elf", elf_s, "--symbol", "patch_target_fn",
        "--format", "json",
    ]);
    assert_eq!(rc_cc, Some(1), "stderr={stderr_cc} doc={doc_cc}");
    assert_eq!(doc_cc["verdict"], "Divergent", "{doc_cc}");
    assert_eq!(doc_cc["counterexample_kind"], "ReplayedCounterexample", "{doc_cc}");
    assert_eq!(doc_cc["first_difference"], "exit.reg3", "{doc_cc}");
    eprintln!(
        "verify_hard patch_target_fn clobber-rbx (--check-callee-saved): verdict=Divergent rc=1 first_diff={} ({ms_cc}ms)",
        doc_cc["first_difference"]
    );
}

#[test]
fn existing_benchmarks_csys_callback_auth_and_x64_avx2_fma_eval() {
    let Some(root) = benchmarks_dir() else {
        return;
    };
    let csys_elf = root.join("bin/c_sys_medium.elf");
    let csys_stripped = root.join("bin/c_sys_medium.stripped.elf");
    let avx2_elf = root.join("x64_modern/bin/x64_avx2_fma.elf");
    assert!(
        csys_elf.is_file() && csys_stripped.is_file() && avx2_elf.is_file(),
        "missing existing benchmark ELFs"
    );

    // 1. `c_sys_medium.stripped.elf` is linked without DF_BIND_NOW (lazy PLT qsort@plt),
    //    so `--index-import-callbacks` must fail closed and emit zero import-callback notes.
    let tmp = TempDirGuard::new("existing_bench");
    let csys_idx_path = tmp.path().join("csys_cb.index");
    let csys_out = Command::new(CLI)
        .args([
            "elf", csys_stripped.to_str().expect("utf8"),
            "--index-all", "--index-import-callbacks",
            "--index-out", csys_idx_path.to_str().expect("utf8"),
        ])
        .output()
        .expect("index c_sys_medium.stripped.elf");
    assert!(csys_out.status.success(), "{}", String::from_utf8_lossy(&csys_out.stderr));
    let csys_idx = Index::read(fs::read(&csys_idx_path).expect("read csys index").as_slice()).expect("parse csys index");
    assert!(csys_idx.header.contracts.iter().any(|c| c.starts_with("import-callbacks:")));
    let csys_bytes = fs::read(&csys_elf).expect("read c_sys_medium.elf");
    let cmp_asc_pc = elf_sym_addr(&csys_bytes, "cmp_u32_asc");
    let cmp_asc_row = row_at(&csys_idx, cmp_asc_pc).expect("cmp_u32_asc present");
    assert!(cmp_asc_row.failure().is_none(), "cmp_u32_asc analysis failure: {:?}", cmp_asc_row.failure());
    assert!(
        callback_notes(cmp_asc_row).is_empty(),
        "lazy PLT without DF_BIND_NOW must not emit authenticated import-callback note: {:?}",
        callback_notes(cmp_asc_row)
    );
    eprintln!(
        "c_sys_medium.stripped: fail-closed verified (no DF_BIND_NOW -> 0 import-callback notes on cmp_u32_asc@{cmp_asc_pc:#x})"
    );

    // 2. `x64_avx2_fma.elf` inspect + concrete eval sanity on `avx2_memchr_kernel`.
    let avx2_s = avx2_elf.to_str().expect("utf8");
    let insp = Command::new(CLI)
        .args(["inspect", "--elf", avx2_s, "--symbol", "avx2_memchr_kernel", "--format", "brief"])
        .output()
        .expect("inspect avx2_memchr_kernel");
    assert!(insp.status.success(), "{}", String::from_utf8_lossy(&insp.stderr));

    let (rc_hit, doc_hit, stderr_hit, ms_hit) = run_json(&[
        "eval", "--elf", avx2_s, "--symbol", "avx2_memchr_kernel",
        "--buf-hex", "rdi=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff",
        "--reg", "rsi=32", "--reg", "rdx=0x55",
        "--format", "json",
    ]);
    assert_eq!(rc_hit, Some(0), "stderr={stderr_hit} doc={doc_hit}");
    assert_eq!(doc_hit["verdict"]["kind"], "Returned", "{doc_hit}");
    assert_eq!(doc_hit["final_regs"]["rax"], "0x5", "{doc_hit}");
    eprintln!("x64_avx2_fma avx2_memchr_kernel(hit 0x55): rax=0x5 rc=0 ({ms_hit}ms)");

    let (rc_miss, doc_miss, stderr_miss, ms_miss) = run_json(&[
        "eval", "--elf", avx2_s, "--symbol", "avx2_memchr_kernel",
        "--buf-hex", "rdi=00112233445566778899aabbccddeeff00112233445566778899aabbccddeeff",
        "--reg", "rsi=32", "--reg", "rdx=0x42",
        "--format", "json",
    ]);
    assert_eq!(rc_miss, Some(0), "stderr={stderr_miss} doc={doc_miss}");
    assert_eq!(doc_miss["verdict"]["kind"], "Returned", "{doc_miss}");
    assert_eq!(doc_miss["final_regs"]["rax"], "0xffffffff", "{doc_miss}");
    eprintln!("x64_avx2_fma avx2_memchr_kernel(miss 0x42): rax=0xffffffff rc=0 ({ms_miss}ms)");
}
