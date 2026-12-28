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
};

use ir_image::{AdmissionPolicy, ImageSource, PatchEdit, PatchSet, PlacementRequest};
use ir_index::{Index, PublishedSummary};
use object::{Object, ObjectSymbol};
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
    image: &ir_image::AdmittedImage,
    raw: &[u8],
    dir: &Path,
    [gp_left, gp_right, overlap]: [ir_core::provenance::Address; 3],
) -> Result<(), Box<dyn std::error::Error>> {
    use arch_common::{abi::SYSV, registers::x86::RSP};
    use ir_core::ast::Width;
    use ir_sat::{
        compare::{Contract, Side, Verdict, compare_with_stats},
        equiv::PrivateStack,
        receipt::{RamHost, Refusal},
    };
    use ir_workbench::claim::{
        ComparisonBody, MachineMemory, MachinePreparation, prepare_machine, receipts::Session,
    };

    let session = Session::load(dir, image, Some(raw), None, ir_sdk::MxcsrPolicy::Checked)?;
    let memory = MachineMemory::new(image, None)?;
    let mut request = MachinePreparation::new(&memory, gp_right);
    request.ordinary_ram = true;
    request.include_exceptions = false;
    let peer = prepare_machine(image, request).map_err(|e| e.to_string())?;
    let rax = SYSV.results[0];
    let mut c = Contract {
        canonical_48: true,
        canonical_stack: true,
        registers: [rax].into(),
        entry_widths: [(rax, Width::B64), (RSP, Width::B64)].into(),
        private_stack: Some(PrivateStack {
            sp: RSP,
            frame: 64,
            alignment: 16,
        }),
        entry_stack_residue: 8,
        sides: std::array::from_fn(|_| Side {
            image: peer.prepared.readonly().into(),
            ..Default::default()
        }),
        ..Default::default()
    };
    let bind = |entry| session.ram(image, entry, RamHost::Comparison(&c, &c.sides[0]));
    let gp = bind(gp_left)?;
    let open = bind(overlap)?;
    let bound = ComparisonBody::Originals(&gp);
    let specialized = ComparisonBody::Machine(&peer);
    for (left, right) in [(bound, specialized), (specialized, bound)] {
        let (v, stats) = left.compare_with_stats(right, &mut c, Default::default())?;
        assert!(
            matches!(
                v,
                Verdict::Unknown {
                    kind: "contract",
                    ..
                }
            ),
            "{v:?}"
        );
        assert!(
            stats
                .projection_telemetry
                .sides
                .iter()
                .all(|side| side.is_empty())
        );
    }

    // The Jcc includes the helper's extent in the root. The CALL has a
    // valid slot and closes under SAT, but not under machine ownership.
    let plan = open.plan();
    assert_eq!(plan.check_control(), Err(Refusal::OpenControl));
    let body = ComparisonBody::Originals(&open);
    c.calls = [Some(plan); 2];
    for force_original in [false, true] {
        c.force_original = force_original;
        let (v, stats) =
            compare_with_stats(plan.original(), plan.original(), &c, Default::default());
        assert!(matches!(v, Verdict::Equivalent(_)), "{v:?}");
        let sat = stats.projection_telemetry.totals();
        assert_eq!(
            (sat.projected_activations, sat.original_activations),
            if force_original { (0, 2) } else { (2, 0) }
        );
        let (v, stats) = body.compare_with_stats(body, &mut c, Default::default())?;
        assert!(
            matches!(
                v,
                Verdict::Unknown {
                    kind: "open_cfg",
                    ..
                }
            ),
            "{v:?}"
        );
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
        receipt::{
            ExactMethod, Moment, Precondition, Predicate, Request, Requirement, ValueSource,
            publish,
        },
        spec::{Contract, Output, Source, WordInit},
    };
    let tmp = TempDirGuard::new("machine_leaf");
    let asm = tmp.path().join("calls.s");
    let path = tmp.path().join("calls.elf");
    let dir = tmp.path().join("proofs");
    fs::create_dir(&dir)?;
    fs::write(
        &asm,
        r#"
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
    "#,
    )?;
    let out = Command::new("cc")
        .args([
            "-nostdlib",
            "-static",
            "-no-pie",
            "-Wl,--build-id=none,-e,root",
            "-o",
        ])
        .arg(&path)
        .arg(&asm)
        .output()?;
    assert!(out.status.success(), "{out:?}");
    let raw = fs::read(&path)?;
    let image = ir_image::admit(
        ImageSource::Elf(&raw),
        PlacementRequest::default(),
        AdmissionPolicy::default(),
    )?;
    let ir_image::ImageBytes::Elf(img) = image.bytes() else {
        unreachable!()
    };
    let symbol = |name: &str| {
        img.functions
            .iter()
            .find_map(|(&at, (n, _))| (n == name).then_some(at))
            .ok_or_else(|| format!("missing ELF symbol {name}"))
    };
    let rax = RegId(0);
    let mut requests = Vec::new();
    for (name, increment, narrow) in [
        ("inc1", 1, false),
        ("inc2", 2, false),
        ("identity", 0, false),
        ("guarded", 1, true),
        ("reads", 1, false),
        ("trapping", 1, true),
        ("guarded_pred", 1, true),
    ] {
        let program =
            ir_workbench::claim::receipts::x86_program(img, &raw, symbol(name)?, ir_sdk::MxcsrPolicy::Checked, 4096)?;
        let mut init = WordInit::Full(Width::B64);
        let mut requires = None;
        if name == "guarded_pred" {
            let body = ir_core::text::parse(
                "fn @zero(%x:bv64) -> bv1 { entry: %ok:bv1 = eq %x,0:bv64\n ret %ok }",
            )?;
            let pred = Predicate::check(
                std::sync::Arc::new(ir_core::verified::OwnedVerifiedFunction::verify(body)?),
                Box::new([ValueSource::Register {
                    when: Moment::Entry,
                    reg: rax,
                }]),
                Moment::Entry,
                &[(rax, Width::B64)].into(),
                &[],
            )?;
            requires = Some(Precondition {
                conjuncts: Box::new([Requirement::Predicate(pred)]),
            });
        } else if narrow {
            init = WordInit::Fixed(Bits::from_u64(Width::B64, 0));
        }
        let c = Contract {
            registers: [(rax, init)].into(),
            requires,
            outputs: vec![(Output::Register(rax), Output::Return(0))],
            spec_args: vec![Source::Register(rax)],
            ..Default::default()
        };
        let spec = if narrow {
            "fn @one(%x:bv64) -> bv64 { entry: ret 1:bv64 }".to_string()
        } else {
            format!(
                "fn @inc(%x:bv64) -> bv64 {{ entry: %y:bv64 = add %x, {increment}:bv64\n ret %y }}"
            )
        };
        requests.push(Request::verification(
            program,
            ir_core::text::parse(&spec)?,
            c,
            ExactMethod::ExactSmtUnsat,
        )?);
    }
    publish(&dir, &requests)?;
    check_receipt_comparison_boundary(
        &image,
        &raw,
        &dir,
        [symbol("gp_left")?, symbol("gp_right")?, symbol("overlap")?],
    )?;
    use ir_sdk::verify::ReceiptSession;
    let p = Image::<Elf64>::open_elf(&path)?;
    let receipts = ReceiptSession::load_program(&dir, &p, Default::default())?;
    let table = GuestSpan::new(elf_sym_addr(&raw, "marker"), ByteLen(1));
    #[derive(Clone, Copy, PartialEq)]
    enum Mode {
        Projected,
        Forced,
        Unconstrained,
        Paired,
        ZeroRax,
        ZeroRsp,
    }
    use Mode::*;
    let compare = |lhs: &str,
                   rhs: &str,
                   mode: Mode,
                   expected: &str|
     -> Result<_, Box<dyn std::error::Error>> {
        let mut req = p
            .function_by_name(lhs)?
            .compare(p.function_by_name(rhs)?)
            .with_receipts(
                Some(receipts.inner()),
                (mode == Paired).then_some(receipts.inner()),
            )
            .private_stack(X86Reg::RSP, StackLayout::new(64, 16, 8))
            .table(CompareSide::Left, table)
            .max_blocks(32);
        if mode != Unconstrained {
            req = req.canonical_inputs();
        }
        req = match mode {
            Forced => req.force_original(),
            ZeroRax => req.zero_extend(X86Reg::RAX, 1),
            ZeroRsp => req.zero_extend(X86Reg::RSP, 16),
            Projected | Unconstrained | Paired => req,
        };
        let out = req.run()?;
        let verdict = out.verdict();
        assert_eq!(
            verdict.exit_code(),
            match expected {
                "Equivalent" => 0,
                "Divergent" => 1,
                _ => 2,
            },
            "{lhs}/{rhs}: {verdict:?}"
        );
        if let CompareVerdict::Divergent(d) = verdict {
            assert!(d.replay().is_some(), "missing original-body replay");
        }
        Ok(out)
    };
    let success = compare("root", "add3", Projected, "Equivalent")?;
    let t = success.telemetry().totals();
    assert_eq!(
        (
            t.attempted,
            t.projected_activations,
            t.original_activations,
            t.failed_attempts()
        ),
        (2, 2, 0, 0)
    );
    assert!(t.refusals.is_empty());
    let [left, right] = &success.telemetry().sides;
    assert!(right.is_empty());
    assert_eq!(left.len(), 2);
    assert!(left.values().all(|c| c.projected_activations == 1));
    assert_eq!(
        left.keys()
            .map(|k| k.2)
            .collect::<std::collections::BTreeSet<_>>()
            .len(),
        2
    );
    let forced = compare("root", "add3", Forced, "Equivalent")?;
    let t = forced.telemetry().totals();
    assert_eq!(
        (
            t.attempted,
            t.projected_activations,
            t.original_activations,
            t.failed_attempts()
        ),
        (2, 0, 2, 0)
    );
    assert_eq!(t.refusals, [("forced_original", 2)].into());
    assert!(forced.telemetry().sides[0].keys().eq(left.keys()));
    assert_eq!(
        compare("mutant", "add3", Projected, "Divergent")?
            .telemetry()
            .totals()
            .projected_activations,
        2
    );
    for (lhs, rhs, verdict, reason, n) in [
        ("live", "add17", "Equivalent", "live_clobber", 2),
        ("constrained", "constant", "Divergent", "entry_guard", 1),
        ("mem", "add1", "Equivalent", "memory_effect", 1),
        ("with_trap", "add1", "Divergent", "trap_op", 1),
        ("root", "add3", "Equivalent", "address_mismatch", 2),
    ] {
        let mode = if reason == "address_mismatch" {
            Unconstrained
        } else {
            Projected
        };
        let t = compare(lhs, rhs, mode, verdict)?.telemetry().totals();
        assert_eq!((t.projected_activations, t.original_activations), (0, n));
        assert_eq!(t.refusals[reason], n);
    }
    for (lhs, rhs) in [("constrained_ok", "constant"), ("on_path", "plus_if_zero")] {
        assert_eq!(
            compare(lhs, rhs, Projected, "Equivalent")?
                .telemetry()
                .totals()
                .projected_activations,
            1
        );
    }
    let gp = compare("gp_left", "gp_right", ZeroRax, "Divergent")?;
    let CompareVerdict::Divergent(d) = gp.verdict() else {
        panic!("not divergent")
    };
    assert_eq!(d.first(), "exit.reg0");
    let replay = d.replay().ok_or("GP replay")?;
    for side in [&replay.left, &replay.right] {
        assert!(matches!(
            side.exit,
            ir_sat::equiv::RamExit::Trap(ir_core::ast::TrapReason::Arch(2))
        ));
    }
    assert_eq!(replay.registers[&rax].low_u64(), 0);
    assert_eq!(replay.left.registers[&rax].low_u64(), 1);
    assert_eq!(replay.right.registers[&rax].low_u64(), 0);
    let t = compare("outside", "add1", ZeroRsp, "Equivalent")?
        .telemetry()
        .totals();
    assert_eq!(
        (
            t.attempted,
            t.failed_attempts(),
            t.projected_activations,
            t.original_activations
        ),
        (1, 0, 0, 1)
    );
    assert_eq!(t.refusals, [("slot_outside_private_stack", 1)].into());
    for name in ["short_stack", "corrupt"] {
        let r = compare(name, "add1", Projected, "Unknown")?;
        assert!(matches!(
            r.verdict(),
            CompareVerdict::Inconclusive(CompareBlocker::OpenControl(_))
        ));
        let t = r.telemetry().totals();
        assert_eq!(
            (
                t.failed_attempts(),
                t.projected_activations,
                t.original_activations
            ),
            (1, 0, 0)
        );
    }
    let fault = compare("rom_stack", "add1", Projected, "Divergent")?;
    assert_eq!(fault.telemetry().totals().attempted, 0);
    let CompareVerdict::Divergent(d) = fault.verdict() else {
        panic!("expected fault")
    };
    assert!(d.faults()[0].is_some());
    let proof = compare("scalar", "paired", Paired, "Equivalent")?;
    let CompareVerdict::Conditional(under) = proof.verdict() else {
        panic!("lost stack and image premises: {:?}", proof.verdict())
    };
    assert!(matches!(
        under.proof(),
        RelationalProofKind::PhasedLockstep { .. }
    ));
    let t = proof.telemetry().totals();
    assert_eq!(
        (
            t.attempted,
            t.failed_attempts(),
            t.projected_activations,
            t.original_activations
        ),
        (4, 2, 2, 0)
    );
    assert!(t.refusals.is_empty());
    for bad in ["bad_tail", "bad_helper"] {
        assert_eq!(
            compare("scalar", bad, Paired, "Divergent")?
                .telemetry()
                .totals()
                .projected_activations,
            2
        );
    }
    Ok(())
}
use ir_sdk::{
    ByteLen, Elf64, GuestSpan, Program as Image, StackLayout, X86Reg,
    compare::{CompareBlocker, CompareSide, CompareVerdict, RelationalProofKind},
};
type Test = Result<(), Box<dyn std::error::Error>>;
#[test]
fn verify_medium_isa_safety_dispatchers() -> Test {
    let Some(root) = benchmarks_dir() else {
        return Ok(());
    };
    let program = Image::<Elf64>::open_elf(root.join("verify/bin/verify_medium.elf"))?;
    let analyze = |name| -> Result<_, Box<dyn std::error::Error>> {
        let verdict = program
            .function_by_name(name)?
            .isa_safety(Default::default())?;
        Ok(serde_json::to_value(verdict.report())?)
    };
    for sym in [
        "dispatch_crc32_safe",
        "dispatch_pclmul_safe",
        "dispatch_pmaddubsw_safe",
        "dispatch_avx2_safe",
    ] {
        let doc = analyze(sym)?;
        assert_eq!(doc["verdict"], "safe", "{sym}: {doc}");
        assert_eq!(doc["guarded_sites"], 1, "{sym}: {doc}");
        assert_eq!(doc["reachable_guarded_sites"], 1, "{sym}: {doc}");
        assert_eq!(
            doc["violations"].as_array().map(Vec::len),
            Some(0),
            "{sym}: {doc}"
        );
    }
    for (sym, expected_kinds) in [
        (
            "dispatch_avx2_missing_osxsave",
            vec!["missing_osxsave", "missing_xsave"],
        ),
        ("dispatch_avx2_missing_xcr0", vec!["missing_xcr0_avx_state"]),
        ("dispatch_crc32_bypass", vec!["missing_sse4_2"]),
    ] {
        let doc = analyze(sym)?;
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
        assert_eq!(
            kinds, expected_kinds,
            "{sym}: unexpected violation kinds: {doc}"
        );
    }
    Ok(())
}
fn callbacks(path: &Path) -> Result<Index, Box<dyn std::error::Error>> {
    let p = Image::<Elf64>::open_elf(path)?;
    let mut req = ir_sdk::index::IndexBuildRequest::new(&p);
    req.options.import_callbacks = true;
    Ok(req.build()?.artifact)
}
#[test]
fn verify_easy_stripped_callbacks_and_loop_compare() -> Test {
    let Some(root) = benchmarks_dir() else {
        return Ok(());
    };
    let elf = root.join("verify/bin/verify_easy.elf");
    let stripped = root.join("verify/bin/verify_easy.stripped.elf");
    assert!(
        elf.is_file() && stripped.is_file(),
        "missing verify_easy binaries"
    );
    let elf_bytes = fs::read(&elf).expect("read verify_easy.elf");
    let cmp_pc = DEFAULT_PIE_BASE + elf_sym_addr(&elf_bytes, "cmp_u32_desc");
    let stripped_program = Image::<Elf64>::open_elf(&stripped)?;
    let idx_def = ir_sdk::index::IndexBuildRequest::new(&stripped_program)
        .build()?
        .artifact;
    let idx_cb = callbacks(&stripped)?;
    assert!(
        !idx_def
            .header
            .contracts
            .iter()
            .any(|c| c.starts_with("import-callbacks:"))
    );
    assert!(
        idx_cb
            .header
            .contracts
            .iter()
            .any(|c| c.starts_with("import-callbacks:"))
    );

    if let Some(def_row) = row_at(&idx_def, cmp_pc) {
        assert!(
            callback_notes(def_row).is_empty(),
            "default mode must not emit import-callback notes"
        );
    }
    let cb_row = row_at(&idx_cb, cmp_pc).expect("cmp_u32_desc must be present in callback index");
    assert!(
        cb_row.failure().is_none(),
        "cmp_u32_desc analysis failure: {:?}",
        cb_row.failure()
    );
    let notes = callback_notes(cb_row);
    assert_eq!(
        notes.len(),
        1,
        "expected qsort comparator note on cmp_u32_desc: {notes:?}"
    );
    assert!(
        notes[0].contains("import=qsort")
            && notes[0].contains("role=qsort.comparator")
            && notes[0].contains(&format!("target={cmp_pc:#x}")),
        "unexpected callback note: {}",
        notes[0]
    );
    let p = Image::<Elf64>::open_elf(elf)?;
    let compare = |lhs, rhs| {
        p.function_by_name(lhs)?
            .compare(p.function_by_name(rhs)?)
            .canonical_inputs()
            .run()
    };
    for (scalar, pair) in [
        ("sum_bytes_1b", "sum_bytes_2b"),
        ("crc32c_loop_1b", "crc32c_loop_2b"),
    ] {
        for (lhs, rhs, strides) in [(scalar, pair, [2, 1]), (pair, scalar, [1, 2])] {
            let out = compare(lhs, rhs)?;
            assert!(
                matches!(out.verdict(),CompareVerdict::Conditional(conditional) if matches!(conditional.proof(),RelationalProofKind::PhasedLockstep{strides:s,..} if s==&strides))
            );
        }
    }
    for (lhs, rhs) in [
        ("sum_bytes_1b", "sum_bytes_2b_bug_tail"),
        ("sum_bytes_1b", "sum_bytes_2b_bug_second"),
        ("crc32c_loop_1b", "crc32c_loop_2b_bug_tail"),
    ] {
        let out = compare(lhs, rhs)?;
        assert!(matches!(out.verdict(),CompareVerdict::Divergent(d) if d.replay().is_some()));
    }
    Ok(())
}
#[test]
fn verify_hard_pclmul_pmaddubsw_and_patch_callee_saved() -> Test {
    let Some(root) = benchmarks_dir() else {
        return Ok(());
    };
    let elf = root.join("verify/bin/verify_hard.elf");
    let elf_bytes = fs::read(&elf)?;
    let program = Image::<Elf64>::open_elf(&elf)?;
    let f = program.function_by_name("pclmul_fold_const")?;
    let check = |g| f.compare(g).register(X86Reg::XMM0).canonical_inputs().run();
    assert!(
        matches!(check(program.function_by_name("pclmul_fold_bug_sel")?)?.verdict(),CompareVerdict::Divergent(d) if d.first()=="exit.reg32"&&d.replay().is_some())
    );
    assert_eq!(check(f)?.verdict().exit_code(), 0);
    let width = ir_core::ast::Width::new(128).expect("128");
    let vector = |byte| ir_core::ast::Bits::from_le_bytes(width, &[byte; 16]);
    for (name, rhs, expected) in [
        ("pmaddubsw_legacy", 0x7f, 0x7fff7fff7fff7fff_u64),
        ("vpmaddubsw_avx2", 0x80, 0x8000800080008000),
    ] {
        let mut req = program
            .function_by_name(name)?
            .eval()
            .reg(X86Reg::XMM0, vector(0xff))?
            .reg(X86Reg::XMM1, vector(rhs))?;
        let mut outputs = vec![X86Reg::XMM0];
        if rhs == 0x80 {
            req = req
                .reg(X86Reg::YMM0H, vector(0xff))?
                .reg(X86Reg::YMM1H, vector(rhs))?;
            outputs.push(X86Reg::YMM0H);
        }
        let result = req.run()?;
        assert!(result.stop.is_returned());
        let expected = ir_core::ast::Bits::from_le_bytes(width, [expected.to_le_bytes(); 2].as_flattened());
        for reg in outputs {
            assert_eq!(result.register(reg).ok_or("vector")?, &expected);
        }
    }
    let fn_addr = elf_sym_addr(&elf_bytes, "patch_target_fn");
    // Equivalent patch: swap `mov rcx, rdx` (48 89 d1) and `xor rdi, rax` (48 31 c7) at +0x0a.
    let eq_edit = PatchEdit::new(
        fn_addr + 0x0a,
        vec![0x48, 0x89, 0xd1, 0x48, 0x31, 0xc7],
        vec![0x48, 0x31, 0xc7, 0x48, 0x89, 0xd1],
        Some("reorder-independent".into()),
    )
    .expect("eq edit");
    // Callee-saved clobber patch at +0x35: `ret; nop...` (c3 66 2e 0f 1f) -> `lea rbx, [rbx+1]; ret` (48 8d 5b 01 c3).
    // Preserves `rax` and all flags identically while clobbering callee-saved `rbx`.
    let clob_edit = PatchEdit::new(
        fn_addr + 0x35,
        vec![0xc3, 0x66, 0x2e, 0x0f, 0x1f],
        vec![0x48, 0x8d, 0x5b, 0x01, 0xc3],
        Some("clobber-rbx".into()),
    )
    .expect("clobber edit");
    let target = program.function_by_name("patch_target_fn")?;
    for (edit, changed) in [(eq_edit, false), (clob_edit, true)] {
        let rev = program.apply_patch(PatchSet::from_edits(vec![edit])?)?;
        let compare = || {
            target
                .compare(rev.function_by_name("patch_target_fn").expect("patched"))
                .canonical_inputs()
                .private_stack(X86Reg::RSP, StackLayout::new(64, 16, 8))
        };
        assert_eq!(compare().run()?.verdict().exit_code(), 0);
        let out = compare().observe_callee_saved_gprs().run()?;
        if changed {
            assert!(
                matches!(out.verdict(),CompareVerdict::Divergent(d) if d.first()=="exit.reg3"&&d.replay().is_some())
            );
        } else {
            assert_eq!(out.verdict().exit_code(), 0);
        }
    }
    Ok(())
}
#[test]
fn existing_benchmarks_csys_callback_auth_and_x64_avx2_fma_eval() -> Test {
    let Some(root) = benchmarks_dir() else {
        return Ok(());
    };
    let csys_elf = root.join("bin/c_sys_medium.elf");
    let csys_stripped = root.join("bin/c_sys_medium.stripped.elf");
    let avx2_elf = root.join("x64_modern/bin/x64_avx2_fma.elf");
    assert!(
        csys_elf.is_file() && csys_stripped.is_file() && avx2_elf.is_file(),
        "missing existing benchmark ELFs"
    );
    let csys_idx = callbacks(&csys_stripped)?;
    assert!(
        csys_idx
            .header
            .contracts
            .iter()
            .any(|c| c.starts_with("import-callbacks:"))
    );
    let csys_bytes = fs::read(&csys_elf).expect("read c_sys_medium.elf");
    let cmp_asc_pc = elf_sym_addr(&csys_bytes, "cmp_u32_asc");
    let cmp_asc_row = row_at(&csys_idx, cmp_asc_pc).expect("cmp_u32_asc present");
    assert!(
        cmp_asc_row.failure().is_none(),
        "cmp_u32_asc analysis failure: {:?}",
        cmp_asc_row.failure()
    );
    assert!(
        callback_notes(cmp_asc_row).is_empty(),
        "lazy PLT without DF_BIND_NOW must not emit authenticated import-callback note: {:?}",
        callback_notes(cmp_asc_row)
    );
    let program = Image::<Elf64>::open_elf(avx2_elf)?;
    let f = program.function_by_name("avx2_memchr_kernel")?;
    for (byte, result) in [(0x55, 5), (0x42, 0xffffffff)] {
        let buffer: Vec<u8> = (0..16).map(|n| n * 17).cycle().take(32).collect();
        let out = f
            .eval()
            .buffer_bytes(X86Reg::RDI, buffer)?
            .reg_u64(X86Reg::RSI, 32)?
            .reg_u64(X86Reg::RDX, byte)?
            .run()?;
        assert!(out.stop.is_returned());
        assert_eq!(out.register(X86Reg::RAX).ok_or("result")?.low_u64(), result);
    }
    Ok(())
}
