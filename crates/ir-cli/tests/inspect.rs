//! `custom-ir inspect` and `custom-ir query`, run as the real binary.
use std::{fs, path::{Path, PathBuf}, process::Command, sync::atomic::{AtomicUsize, Ordering}};
use ir_cli::inspect;
use serde_json::{Value, json};

/// Stdout on success; stderr (the diagnostic) on a nonzero exit.
fn custom_ir(args: &[&str]) -> Result<Vec<u8>, String> {
    let output = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(args)
        .env_remove("POKEEMERALD_DIR")
        .output()
        .map_err(|error| error.to_string())?;
    if output.status.success() {
        Ok(output.stdout)
    } else {
        Err(String::from_utf8_lossy(&output.stderr).into_owned())
    }
}

fn run(args: &[&str]) -> Result<Vec<u8>, String> {
    custom_ir(&[&["inspect"], args].concat())
}

fn rows(out: &[u8]) -> Vec<Value> {
    std::str::from_utf8(out).expect("UTF-8 dossier").lines()
        .map(|line| serde_json::from_str(line).expect("JSON record")).collect()
}

fn row<'a>(items: &'a [Value], kind: &str) -> &'a Value {
    items.iter().find(|r| r["kind"] == kind).unwrap_or_else(|| panic!("missing {kind} record"))
}

struct TestDir(PathBuf);

impl TestDir {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path = std::env::temp_dir().join(format!("inspect-module-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(error) => panic!("{}: {error}", path.display()),
            }
        }
    }

    fn path(&self) -> &str { self.0.to_str().expect("UTF-8 fixture path") }
}

impl Drop for TestDir {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}

#[test]
fn help_documents_live_and_cold_query_modes_and_selector_syntax() -> Result<(), String> {
    let text = String::from_utf8(run(&["--help"])?).map_err(|e| e.to_string())?;
    let words: std::collections::BTreeSet<_> = text
        .split(|c: char| !c.is_ascii_alphanumeric() && c != '-')
        .filter(|s| s.starts_with("--")).collect();
    for option in [
        "--help", "--", "--fixture", "--hardware", "--real", "--rom", "--arm", "--thumb",
        "--format", "--dossier", "--verbose", "--emit-ir", "--view", "--mem2reg", "--use-summaries",
        "--symbol", "--entry", "--max-functions", "--assume-aligned-loads", "--slice", "--slice-only",
        "--assume-default-mxcsr",
        "--index", "--project", "--index-all", "--index-out", "--index-private-stack-values",
        "--profile-out", "--query-index", "--who-touches", "--global-struct", "--callers",
        "--callees", "--include-local", "--stats", "--top-globals", "--witness-limit", "--all-witnesses",
        "--include-possible", "--reads-only", "--writes-only", "--offset",
        "--pseudo-strict", "--overlay", "--allow-sha1-mismatch", "--n64",
    ] {
        assert!(words.contains(option), "undocumented option {option}: {text}");
    }
    for syntax in ["START..END", "NAME", "site:bN:I", "+0x", "canonical|guided|clean", "text|brief|pseudo|dossier"] {
        assert!(text.contains(syntax), "undocumented syntax {syntax}: {text}");
    }
    Ok(())
}

#[test]
fn dossier_cli_rejects_missing_hardware_inputs() {
    for args in [&["--dossier", "--hardware"][..], &["--dossier", "--hardware", "--checkout", "checkout"]] {
        let error = run(args).expect_err("incomplete hardware arguments");
        assert!(error.contains("custom-ir inspect [--dossier]"), "{error}");
    }
}

#[test]
fn inspection_and_boot_reject_repeated_singletons_before_opening_images() {
    let missing = custom_ir(&["n64", "--fixture", "--index", "-h"]).expect_err("help is not a path");
    assert!(missing.contains("--index requires a path"), "{missing}");
    for flag in ["--index", "--overlay", "--trace", "--export-ir", "--entry", "--max-functions", "--view",
        "--symbol", "--slice", "--immutable-boot-rodata", "--format"] {
        let message = custom_ir(&["n64", "unopened", flag, flag]).expect_err("missing option value");
        assert!(message.contains(flag) && (message.contains("requires") || message.contains("needs")), "{message}");
    }
    for flags in [&["--max-functions", "1"][..], &["--format", "brief"], &["--mem2reg"], &["--verbose"],
        &["--view", "clean"], &["--summary-only"], &["--root-only"], &["--assume-aligned-loads"]] {
        let diagnostic = |prefix: &[&str]| custom_ir(&[prefix, flags, flags].concat()).expect_err("duplicate option");
        let inspect = diagnostic(&["inspect", "--real", "unopened"]);
        let boot = diagnostic(&["n64", "unopened"]);
        for message in [&inspect, &boot] {
            assert!(message.contains(flags[0]) && message.contains("only once"), "{message}");
        }
    }
}

#[test]
fn option_diagnostics_are_specific() {
    for (args, reason) in [
        (&["--format", "yaml"][..], "unknown output format"),
        (&["--format", "text", "--dossier"], "conflicting"),
        (&["--view", "fast"], "unknown L1 view"),
        (&["--view", "guided", "--view", "clean"], "specify --view only once"),
        (&["--view", "canonical", "--mem2reg"], "requires --view clean"),
        (&["--mem2reg", "--view", "guided"], "requires --view clean"),
        (&["--index-private-stack-values", "--real"], "requires --index-all"),
        (&["--real", "--entry", "0x100000000"], "a GBA --entry is a 32-bit address"),
        (&["--real", "--entry", "0x08000101/ctx0"], "conflicting instruction context"),
        (&["--real", "--entry", "--thumb"], "requires a value"),
        (&["--real", ""], "--real requires a nonempty path"),
        (&["--real", "--checkout", ""], "--checkout requires a nonempty path"),
        (&["--real", "--checkout", "-h"], "--checkout requires a directory path"),
        (&["--real", "--entry", "8000100", "--thumb", "--arm"], "mutually exclusive"),
        (&["--fixture", "x86", "--assume-aligned-loads"], "GBA/N64 contract"),
        (&["--fixture", "x86", "--assume-default-mxcsr"], "requires --elf or --pe"),
        (&["--elf", "unused", "--entry", "0x401000", "--export-ir", "unused.ir", "--assume-default-mxcsr"], "cannot encode"),
        (&["--fixture", "thumb", "--max-functions", "0"], "positive integer"),
        (&["--fixture", "thumb", "--symbol", "entry"], "select roots only"),
        (&["--hardware", "trace", "--entry", "8000100"], "trace entry roots"),
        (&["--hardware", "trace", "--view", "canonical", "--mem2reg"], "requires --view clean"),
        (&["--hardware", "trace", "--use-summaries"], "requires --project"),
        (&["--hardware", "trace", "--index-all", "--index-out", "unused"], "does not build an index"),
        (&["--rom", "missing.gba", "--entry", "8000100"], "explicit"),
        (&["--rom", "missing.gba", "--symbol", "entry"], "no symbol table"),
        (&["--fixture", "thumb", "--format", "brief", "--slice-only"], "explicit --slice"),
        (&["--fixture", "thumb", "--dossier", "--slice", "return", "--slice-only"], "requires --format brief"),
        (&["--fixture", "thumb", "--index-all", "--index-out", "unused", "--format", "brief", "--slice", "return", "--slice-only"], "require a separate inspection"),
        (&["--query-index", "unused", "--slice-only"], "takes no lifting, indexing or display option (--slice-only)"),
        (&["--query-index", "unused", "--callers", "entry", "--include-local"], "requires --callees"),
    ] {
        let error = run(args).expect_err("invalid query options");
        assert!(error.contains(reason), "{args:?}: {error}");
    }
}

/// A fixed-address ELF64 with a single executable segment and no section table.
fn x86_executable(entry: u64, code: &[u8]) -> Vec<u8> {
    let mut elf = vec![0; 120];
    elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
    elf[16..20].copy_from_slice(&[2, 0, 62, 0]); // ET_EXEC, EM_X86_64
    elf[20] = 1; // EV_CURRENT
    elf[24..32].copy_from_slice(&entry.to_le_bytes());
    elf[32] = 64; // e_phoff
    elf[52..58].copy_from_slice(&[64, 0, 56, 0, 1, 0]); // ELF header size, PH size and count
    elf[64] = 1; // PT_LOAD
    elf[68] = 5; // PF_R | PF_X
    elf[72] = 120; // p_offset
    elf[80..88].copy_from_slice(&entry.to_le_bytes()); // p_vaddr
    elf[96..104].copy_from_slice(&(code.len() as u64).to_le_bytes()); // p_filesz
    elf[104..112].copy_from_slice(&(code.len() as u64).to_le_bytes()); // p_memsz
    elf[112] = 1; // p_align
    elf.extend_from_slice(code);
    elf
}

#[test]
fn sysv_index_reports_fp_and_integer_functions_in_separate_banks() -> Result<(), String> {
    let dir = TestDir::new();
    let mut floating = Vec::new();
    for lane in 0..8u8 {
        // movss [rdi+4*lane], xmm<lane>
        floating.extend([0xf3, 0x0f, 0x11, 0x47 | lane << 3, 4 * lane]);
    }
    floating.extend([0xf3, 0x0f, 0x10, 0x07, 0xc3]); // movss xmm0, [rdi]; ret
    let integer = [0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3]; // mov rax,rdi; add rax,rsi; ret
    for (name, body, inputs, outputs) in [
        ("float", floating.as_slice(), "rdi, xmm0, xmm1, xmm2, xmm3, xmm4, xmm5, xmm6, xmm7", "xmm0"),
        ("integer", integer.as_slice(), "rsi, rdi", "rax"),
    ] {
        let image = dir.0.join(format!("{name}.elf"));
        let index = dir.0.join(format!("{name}.index"));
        fs::write(&image, x86_executable(0x401000, body)).map_err(|e| e.to_string())?;
        let image = image.to_str().ok_or("non-UTF8 ELF path")?;
        let index = index.to_str().ok_or("non-UTF8 index path")?;
        custom_ir(&["elf", image, "--index-all", "--index-out", index])?;
        let summary = custom_ir(&["query", index, "--function", "0x401000"])?;
        let summary = String::from_utf8_lossy(&summary);
        assert!(summary.contains(&format!("  inputs [{inputs}] {{")), "{summary}");
        assert!(summary.contains(&format!("  outputs [{outputs}] {{")), "{summary}");
        if name == "integer" { assert!(!summary.contains("xmm"), "{summary}"); }
    }
    Ok(())
}

#[test]
fn x86_inspect_reports_realigned_locals_without_an_unresolved_return() -> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    let path = dir.0.join("frame.elf");
    let entry = 0x401000;
    let body = [
        0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xe4, 0xe0, 0x48, 0x83, 0xec, 0x40,
        0x48, 0xc7, 0x44, 0x24, 0x38, 42, 0, 0, 0, // movq $42, 0x38(%rsp)
        0x48, 0x8b, 0x44, 0x24, 0x38, 0xc9, 0xc3, // mov 0x38(%rsp),%rax; leave; ret
    ];
    fs::write(&path, x86_executable(entry, &body))?;
    let path = path.to_str().ok_or("non-UTF8 ELF path")?;
    let brief = String::from_utf8(run(&["--elf", path, "--entry", "0x401000", "--format", "brief"])?)?;
    assert!(brief.contains("realigned-SP-8:bv64"), "{brief}");
    let index = dir.0.join("frame.index");
    let out = index.to_str().ok_or("non-UTF8 index path")?;
    run(&["--elf", path, "--entry", "0x401000", "--index-all", "--index-out", out, "--jobs", "1"])?;
    let index = ir_index::Index::read(fs::read(index)?.as_slice())?;
    let row = index.functions.iter().find(|row| row.entry.1 == entry).ok_or("missing frame row")?;
    assert_eq!(row.machine_returns, 1, "{row:?}");
    assert!(!row.local_unresolved && !row.inputs.contains(&5), "{row:?}");
    Ok(())
}

#[test]
fn an_unused_guarded_receipt_does_not_remove_library_exports() -> Result<(), Box<dyn std::error::Error>> {
    use std::collections::{BTreeMap, BTreeSet};

    use arch_gba::{AAPCS, THUMB};
    use ir_analysis::{discover::{Discovery, Limits}, frame::FrameContract, project::*};
    use ir_core::provenance::Address;
    use ir_index::whole::{self, BuildOptions};

    let dir = TestDir::new();
    let root = &dir.0;
    fs::create_dir_all(root.join("facts/specs"))?;
    let entry = |pc| Address { context: THUMB, pc };
    let (caller, callee) = (entry(0x0800_0100), entry(0x0800_0200));
    let bytes = [0x00, 0x20, 0x70, 0x47];
    let spec = "fn @bound(%d: bv32) -> bv32 { entry: ret 1:bv32 }";
    let bound = VerifiedSummary::seal_with_readonly(callee.into(), &bytes, &bytes, "specs/bound.ir".into(), spec,
        SummaryContract {
            domain: "guarded result".into(), test_domain: "fixture".into(),
            parameters: vec![RegisterBinding { register: 1, width: 32 }],
            results: vec![RegisterBinding { register: 0, width: 32 }],
            preserved: vec![], clobbers: vec![],
            preconditions: vec![ValuePrecondition { register: 1, width: 32,
                constraint: ValueConstraint::UnsignedRange { min: 4, max: u32::MAX.into() } }],
            stack: SummaryStack::None, bus: SummaryBus::Gba,
        }, Verification::ExactSmtUnsat,
        SummaryFootprint { register_reads: vec![1], register_writes: vec![0], ..Default::default() }, &AAPCS, &ir_passes::ReadOnlyImage::new(&[])?)?;
    let receipt = VerifiedSummary::seal_guarded(bound, GuardedReturnBound { result: 0, divisor: 1, min: 4 })?.record;
    fs::write(root.join("manifest.json"), serde_json::to_vec(&serde_json::json!({
        "version": 1, "sha1": receipt.image_sha1, "isa": "gba", "abi": AAPCS.name
    }))?)?;
    fs::write(root.join("facts/specs/bound.ir"), spec)?;
    fs::write(root.join("facts/summaries.jsonl"), serde_json::to_vec(&receipt)?)?;
    let project = Project::load(root)?;
    let proved = project.proved_bodies(&bytes, "gba", AAPCS.name, &AAPCS, FrameContract::AbiPrivateLocals,
        [], &[], |_, _| Ok(&bytes))?;
    let entries = BTreeMap::from([(caller, "caller".into()), (callee, "callee".into())]);
    let exports = BTreeSet::from([caller, callee]);
    let leaf = ir_core::text::parse("fn @callee() -> () { entry:\n write_reg[0, bv32] 0:bv32\n ret }")?;
    for divisor in [0, 4] {
        let body = ir_core::text::parse(&format!("fn @caller() -> () {{
            entry:
                write_reg[14, bv32] 1:bv32
                write_reg[1, bv32] {divisor}:bv32
                call 1:bv32, {}:bv32, done
            done: ret
        }}", callee.pc))?;
        let options = BuildOptions { exports: Some(&exports), proved_return_bounds: Some(&proved.return_bounds), ..Default::default() };
        let (rows, _, products) = whole::build_exporting(&entries, &AAPCS, &[], Limits::default(), options, |addr| {
            let mut found = Discovery::default();
            found.functions.insert(addr, if addr == caller { body.clone() } else { leaf.clone() });
            Ok(found)
        })?;
        let row = rows.iter().find(|row| row.entry == caller.into()).ok_or("missing caller")?;
        assert_eq!(row.remainder_uses.len(), usize::from(divisor == 4));
        assert_eq!(row.proved_receipt, divisor == 4);
        assert_eq!(products.exports.contains_key(&caller), divisor == 0);
        assert!(products.exports.contains_key(&callee));
    }
    Ok(())
}

#[test]
fn x86_stack_return_receipt_proves_restored_caller_stack_and_rejects_bad_exits() -> Result<(), Box<dyn std::error::Error>> {
    use ir_analysis::{discover::{Limits, discover}, frame::FrameContract, project::{Project, Verification}, view::{self, IrView}};
    use ir_core::ast::{Bits, RegId, Width};
    use ir_sat::spec::{BinaryExit, Byte, Contract, ExactLimits, Output, Region, RegionKind, Source, Verdict, WordInit, exact};
    use serde_json::json;

    let dir = TestDir::new();
    let asm = dir.0.join("return.s");
    let path = dir.0.join("return.elf");
    fs::write(&asm, "
        .text
        .globl receipt_caller
        .type receipt_caller,@function
    receipt_caller:
        push %rdi
        call receipt_leaf
        pop %rdi
        add %rdi,%rax
        pxor %xmm0,%xmm0
        pxor %xmm1,%xmm1
        ret
        .size receipt_caller,.-receipt_caller
        .type receipt_leaf,@function
    receipt_leaf:
        push %rbx
        mov %rdi,%rbx
        lea 5(%rbx),%rax
        pop %rbx
        ret
        .size receipt_leaf,.-receipt_leaf
        .type bad_slot,@function
    bad_slot:
        movq $0,(%rsp)
        ret
        .size bad_slot,.-bad_slot
        .type bad_sp,@function
    bad_sp:
        ret $8
        .size bad_sp,.-bad_sp
    ")?;
    let assembled = Command::new("cc")
        .args(["-nostdlib", "-static", "-no-pie", "-Wl,--build-id=none,-e,receipt_caller", "-o"])
        .arg(&path).arg(&asm).output()?;
    assert!(assembled.status.success(), "{}", String::from_utf8_lossy(&assembled.stderr));
    let elf_path = path.to_str().ok_or("non-UTF8 ELF path")?;
    let spec = dir.0.join("receipt.ir");
    let contract = dir.0.join("receipt.json");
    let receipts = dir.0.join("receipts");
    fs::write(&spec, "fn @leaf(%x: bv64) -> bv64 {
        entry: %result: bv64 = add %x, 5:bv64
        ret %result
    }")?;
    fs::write(&contract, serde_json::to_vec(&json!({
        "registers": ([3,7].map(|id| json!({"id":id, "init":{"range":{"width":64,"lo":0,"hi":"0xffffffffffffffff"}}}))),
        "preserved": [2], "binary_args": [], "spec_args": [{"register":7}],
        "outputs": [{"binary":{"register":0},"spec":{"return":0}}],
        "binary_exit":"return", "binary_bus":"flat", "spec_bus":"flat"
    }))?)?;
    let verify = |symbol| -> Result<_, Box<dyn std::error::Error>> {
        Ok(Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .args(["verify", "--require", "exact-total", "--elf", elf_path, "--symbol", symbol, "--spec"])
            .arg(&spec).arg("--contract").arg(&contract).arg("--export-summary").arg(&receipts)
            .output()?)
    };
    for (symbol, reason) in [("bad_slot", "return-address slot is not proved intact"), ("bad_sp", "SP = entry SP + 8")] {
        let out = verify(symbol)?;
        assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains(reason), "{out:?}");
        assert!(!receipts.exists(), "rejected receipt left a project");
        println!("{symbol} rejected: {reason}");
    }
    let original = fs::read(&contract)?;
    let mut invalid: serde_json::Value = serde_json::from_slice(&original)?;
    invalid["preserved"] = json!([65535]);
    fs::write(&contract, serde_json::to_vec(&invalid)?)?;
    let out = verify("receipt_leaf")?;
    assert!(!out.status.success() && String::from_utf8_lossy(&out.stderr).contains("unknown register RegId(65535)"), "{out:?}");
    assert!(!receipts.exists(), "an unknown untouched register left a project");
    fs::write(&contract, original)?;
    let proof = verify("receipt_leaf")?;
    assert!(proof.status.success(), "{}\n{}", String::from_utf8_lossy(&proof.stdout), String::from_utf8_lossy(&proof.stderr));
    let proof = String::from_utf8(proof.stdout)?;
    assert!(proof.contains("exit SP = entry SP + 8") && proof.contains("ExactSatDrat"), "{proof}");
    println!("{proof}");

    let raw = fs::read(&path)?;
    let image = ir_cli::elf::Executable::load(&raw, None)?;
    let mappings = image.mappings();
    let abi = &arch_x86::SYSV;
    let (&leaf, (_,len)) = image.functions.iter().find(|(_, (name,_))| name=="receipt_leaf").ok_or("leaf")?;
    let code = mappings.iter().find_map(|m| {
        let d = leaf.pc.checked_sub(m.guest.pc)?;
        if d.checked_add(*len)? > m.len { return None; }
        let start = usize::try_from(m.file_offset + d).ok()?;
        raw.get(start..start.checked_add(usize::try_from(*len).ok()?)?)
    }).ok_or("leaf bytes")?;
    let starts: Vec<_> = arch_x86::instruction_starts(code,leaf.pc).map(|pc| ir_core::provenance::Address {pc,..leaf}).collect();
    use ir_sat::receipt::{self, MachineKind, Program};
    let subject = Program::linked(MachineKind::X86SysVElf64, abi,
        &arch_x86::assume_canonical_memory_and_control_targets(), leaf.pc, code, leaf, &starts)?;
    let requests = receipt::proposals(&receipts,&subject,|_| Ok(subject.clone()))?;
    let admitted = receipt::admit(&receipts,&requests)?;
    assert!(admitted.receipt(leaf).is_some());
    let artifact = |ext:&str| -> Result<_,Box<dyn std::error::Error>> {
        fs::read_dir(receipts.join("artifacts"))?.filter_map(Result::ok).map(|e|e.path())
            .find(|p| p.extension().is_some_and(|s|s==ext)).ok_or_else(||"missing proof".into())
    };
    let cnf_bytes=fs::read(artifact("cnf")?)?;
    let proof_file=artifact("drat")?;
    let proof_bytes=fs::read(&proof_file)?;
    fs::write(&proof_file, b"0\n0\n")?;
    assert!(receipt::admit(&receipts,&requests).is_err(),"damaged stack proof admitted");

    // TODO(r50-p5/p8): migrate/remove once why/inspect cut over to v3
    use ir_analysis::project::{RegisterBinding, SummaryBus, SummaryContract, SummaryFootprint, SummaryStack, VerifiedSummary};
    let receipts = dir.0.join("project");
    let digest=|data:&[u8]| arch_common::image_sha1(data).iter().map(|b|format!("{b:02x}")).collect::<String>();
    let (cnf_sha1,drat_sha1)=(digest(&cnf_bytes),digest(&proof_bytes));
    let text=fs::read_to_string(spec)?;
    let legacy=VerifiedSummary::seal_stack_return(leaf.into(),&raw,code,"specs/leaf.ir".into(),&text,SummaryContract {
        domain:"scalar ABI".into(),test_domain:"fixture".into(),parameters:vec![RegisterBinding {register:7,width:64}],
        results:vec![RegisterBinding {register:0,width:64}],preserved:abi.callee_saved.iter().filter(|&&r| r!=abi.stack_pointer).map(|r|r.0).chain([2]).collect(),
        clobbers:vec![],preconditions:vec![],stack:SummaryStack::AbiPrivate{below_sp:8},bus:SummaryBus::OrdinaryMemory,
    },Verification::ExactSatDrat {cnf_sha1:cnf_sha1.clone(),drat_sha1:drat_sha1.clone()},
        SummaryFootprint {register_reads:vec![7],register_writes:vec![0],..Default::default()},abi)?.record;
    fs::create_dir_all(receipts.join("facts/specs"))?;
    fs::create_dir_all(receipts.join("facts/proofs"))?;
    fs::write(receipts.join("manifest.json"),json!({"version":1,"sha1":legacy.image_sha1,"isa":"x86","abi":"sysv"}).to_string())?;
    fs::write(receipts.join("facts/specs/leaf.ir"),text)?;
    fs::write(receipts.join(format!("facts/proofs/{cnf_sha1}.cnf")),cnf_bytes)?;
    fs::write(receipts.join(format!("facts/proofs/{drat_sha1}.drat")),proof_bytes)?;
    fs::write(receipts.join("facts/summaries.jsonl"),serde_json::to_string(&legacy)?)?;
    let project_path = receipts.to_str().ok_or("non-UTF8 receipt path")?;
    let live = String::from_utf8(run(&["--elf", elf_path, "--symbol", "receipt_caller", "--project", project_path,
        "--use-summaries", "--format", "brief"])?)?;
    assert!(live.contains("specs/leaf.ir: 1 scalar inlines; 0 stateful interfaces; 0 retained call sites")
        && live.contains("exact_sat_drat"), "{live}");
    let startup = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["mcp", "--elf", elf_path, "--project", project_path]).output()?;
    assert!(!startup.status.success() && startup.stdout.is_empty(), "{startup:?}");
    assert!(String::from_utf8_lossy(&startup.stderr).contains("MCP startup --project does not support ELF, PE or N64 projects with summary receipts"), "{startup:?}");
    let index = dir.0.join("proved.index");
    let index_path = index.to_str().ok_or("non-UTF8 index path")?;
    run(&["--elf", elf_path, "--project", project_path, "--index-all", "--index-out", index_path, "--jobs", "1"])?;
    let serial = fs::read(&index)?;
    for jobs in ["4", "8", "12"] {
        let parallel = dir.0.join(format!("proved-{jobs}.index"));
        run(&["--elf", elf_path, "--project", project_path, "--index-all",
            "--index-out", parallel.to_str().ok_or("non-UTF8 index path")?, "--jobs", jobs])?;
        assert_eq!(serial, fs::read(parallel)?, "jobs={jobs}");
    }
    let index = ir_index::Index::read(serial.as_slice())?;
    assert!(index.functions.iter().any(|row| row.name == "receipt_leaf" && row.proved_receipt_here));
    let caller = index.functions.iter().find(|row| row.name == "receipt_caller").ok_or("missing caller row")?;
    assert!(caller.proved_receipt && caller.machine_returns != 0, "{caller:?}");

    let project = Project::load(&receipts)?;
    let [receipt] = project.summaries.as_slice() else { return Err("missing sealed stack return".into()); };
    assert_eq!(receipt.stack_return_adjust(), Some(8));
    let Verification::ExactSatDrat { cnf_sha1, drat_sha1 } = &receipt.verification else { return Err("missing DRAT".into()); };
    let proof_path = receipts.join(format!("facts/proofs/{drat_sha1}.drat"));
    let drat = fs::read_to_string(&proof_path)?;
    let dimacs = fs::read(receipts.join(format!("facts/proofs/{cnf_sha1}.cnf")))?;
    let cnf = sat_types::dimacs::parse_dimacs(&dimacs, sat_types::dimacs::ParseOptions { relaxed: false })
        .map_err(|error| format!("{error:?}"))?.cnf;
    sat_testkit::rup::check_drat(&cnf, &drat)?;
    let bound = project.bind_summaries(&raw, "x86", "sysv", abi, |at, len| {
        mappings.iter().find_map(|m| {
            let delta = at.pc.checked_sub(m.guest.pc)?;
            if delta.checked_add(len)? > m.len { return None; }
            let start = usize::try_from(m.file_offset + delta).ok()?;
            raw.get(start..start.checked_add(usize::try_from(len).ok()?)?)
        }).ok_or_else(|| "missing code bytes".into())
    })?;
    let lift = arch_x86::assume_canonical_memory_and_control_targets();
    let entry = image.entry;
    let end = entry.pc + image.extent(entry).ok_or("missing fixture caller extent")?;
    let found = discover(&[entry], abi, &[], Limits { max_functions: 1, ..Limits::default() }, |at| {
        if at.pc < entry.pc { return Ok(None); }
        image.decode(at, Some(end), &lift)
    }, None)?;
    let caller = view::prepare_module(&found, abi, FrameContract::AbiPrivateLocals, IrView::Canonical, Some(&bound), Default::default())?;
    assert_eq!(caller.summary.as_ref().ok_or("omitted L3")?.applied.len(), 1);
    let caller = &caller.functions[&entry];
    let expected = ir_core::text::parse("fn @caller(%x: bv64) -> (bv64, bv64) {
        entry: %double: bv64 = add %x, %x
        %res: bv64 = add %double, 5:bv64
        ret %res, 0x1008:bv64
    }")?;
    let mut stack = vec![Byte::ANY; 0x28];
    let token = 0x42_0000u64;
    for (byte, value) in stack[0x20..].iter_mut().zip(token.to_le_bytes()) { *byte = Byte::fixed(value); }
    let observations = Contract {
        registers: [
            (RegId(7), WordInit::Range { width: Width::B64, lo: 0, hi: u64::MAX }),
            (arch_x86::RSP, WordInit::Fixed(Bits::from_u64(Width::B64, 0x1000))),
        ].into(),
        regions: vec![Region { base: 0xfe0, bytes: stack, kind: RegionKind::Ram }],
        spec_args: vec![Source::Register(RegId(7))],
        outputs: vec![(Output::Register(RegId(0)), Output::Return(0)), (Output::Register(arch_x86::RSP), Output::Return(1))],
        binary_exit: BinaryExit::Indirect(ir_core::provenance::Address { context: arch_x86::LONG, pc: token }),
        ..Contract::default()
    };
    let verdict = exact(caller, &expected, &observations, ExactLimits { drat: true, ..Default::default() })?;
    assert!(matches!(verdict, Verdict::ProvedEquivalent { certificate: ir_sat::spec::Certificate::Drat(_) }), "{verdict:?}");
    println!("L3 caller: exact lifted return to entry token; saved local contributes to rax; exit rsp=entry rsp+8");
    fs::write(proof_path, drat.strip_suffix("0\n").ok_or("missing empty clause")?)?;
    assert!(Project::load(&receipts).expect_err("mutant proof was admitted").contains("proof SHA-1 mismatch"));
    Ok(())
}

#[test]
fn elf_mxcsr_view_is_explicit_in_reports_and_matched_to_snapshots() -> Result<(), String> {
    let dir = TestDir::new();
    let image = dir.0.join("fp.elf");
    fs::write(&image, x86_executable(0x401000, &[0xf3, 0x0f, 0x58, 0xc1, 0xc3])) // addss xmm0,xmm1; ret
        .map_err(|e| e.to_string())?;
    let image = image.to_str().ok_or("non-UTF8 ELF path")?;
    let paths = [dir.0.join("guarded.index"), dir.0.join("assumed.index")];
    let mut origins = Vec::new();
    for (n, path) in paths.iter().enumerate() {
        let assume = n == 1;
        let opt = if assume { &["--assume-default-mxcsr"][..] } else { &[] };
        let path = path.to_str().ok_or("non-UTF8 index path")?;
        custom_ir(&[&["elf", image, "--index-all", "--index-out", path], opt].concat())?;
        let file = std::io::BufReader::new(fs::File::open(path).map_err(|e| e.to_string())?);
        let index = ir_index::Index::read(file)?;
        assert_eq!(index.functions.len(), 1);
        assert!(!index.functions[0].unmodeled_here);
        assert_eq!(index.functions[0].mxcsr_guard_sites, u32::from(!assume));
        assert!(index.functions[0].diagnostics.iter().all(|d| !d.contains("MxcsrControlGuard")));
        let stats = String::from_utf8_lossy(&custom_ir(&["query", path, "--stats"])?).into_owned();
        assert!(stats.contains(&format!("unmodeled instructions: 0 functions; MXCSR-control guards: {} sites", usize::from(!assume))), "{stats}");
        assert_eq!(index.functions[0].effects.trap, !assume);
        let origin = &index.header.contracts[0];
        assert_eq!(origin.contains("assumes default MXCSR controls"), assume, "{origin}");
        origins.push(origin.clone());

        let live = ["--elf", image, "--format", "brief", "--index", path];
        let brief = String::from_utf8_lossy(&run(&[&live[..], opt].concat())?).into_owned();
        assert_eq!(brief.lines().next().unwrap_or("").contains("assumes default MXCSR controls"), assume, "{brief}");
        assert_eq!(brief.contains("MXCSR-control guards: 1 sites"), !assume, "{brief}");
        assert!(!brief.contains("unsupported instruction"), "{brief}");
        let wrong = if assume { &[][..] } else { &["--assume-default-mxcsr"][..] };
        assert!(run(&[&live[..], wrong].concat()).expect_err("mixed ELF analysis contracts").contains("another loader model"));

        let check = ["check", "--elf", image, "--entry", "0x401000", "--format", "json", "--emit-ir"];
        let out: Value = serde_json::from_slice(&custom_ir(&[&check[..], opt].concat())?).map_err(|e| e.to_string())?;
        assert_eq!(out["contract"]["assume_default_mxcsr"], assume);
    }
    assert!(origins[1].starts_with(&origins[0]));
    Ok(())
}

#[test]
fn mxcsr_guard_does_not_hide_unmodeled_opcodes() -> Result<(), String> {
    let dir = TestDir::new();
    let image = dir.0.join("mixed.elf");
    // ADDSS xmm0,xmm1; VPXOR xmm0,xmm0,xmm1 (unmodeled).
    fs::write(&image, x86_executable(0x401000, &[0xf3, 0x0f, 0x58, 0xc1, 0xc5, 0xf9, 0xef, 0xc1]))
        .map_err(|e| e.to_string())?;
    let image = image.to_str().ok_or("non-UTF8 ELF path")?;
    let path = dir.0.join("mixed.index");
    let path = path.to_str().ok_or("non-UTF8 index path")?;
    custom_ir(&["elf", image, "--index-all", "--index-out", path])?;
    let snapshot = ir_index::Index::read(fs::read(path).map_err(|e| e.to_string())?.as_slice())?;
    assert!(snapshot.functions[0].unmodeled_here && snapshot.functions[0].mxcsr_guard_sites == 1);
    let stats = String::from_utf8_lossy(&custom_ir(&["query", path, "--stats"])?).into_owned();
    assert!(stats.contains("unmodeled instructions: 1 functions; MXCSR-control guards: 1 sites"), "{stats}");
    let brief = String::from_utf8_lossy(&run(&["--elf", image, "--format", "brief"])?).into_owned();
    assert!(brief.contains("unsupported instruction") && brief.contains("MXCSR-control guards: 1 sites"), "{brief}");
    let root = String::from_utf8_lossy(&run(&["--elf", image, "--format", "brief", "--root-only", "--summary-only"])?).into_owned();
    assert!(root.contains("Unsupported instruction sites: 1") && root.contains("MXCSR-control guards: 1 sites"), "{root}");
    Ok(())
}

#[test]
fn check_resolves_x86_register_names_past_the_register_id_gap() -> Result<(), String> {
    let dir = TestDir::new();
    let image = dir.0.join("xmm.elf");
    // xorps xmm0,xmm0; xorps xmm6,xmm6; ret
    fs::write(&image, x86_executable(0x401000, &[0x0f, 0x57, 0xc0, 0x0f, 0x57, 0xf6, 0xc3]))
        .map_err(|e| e.to_string())?;
    let image = image.to_str().ok_or("non-UTF8 ELF path")?;
    let out = custom_ir(&["check", "--elf", image, "--entry", "0x401000", "--assert", "return:xmm0 == xmm6"])?;
    let text = String::from_utf8_lossy(&out);
    assert!(text.contains("(xmm0)") && text.contains("(xmm6)") && text.contains("PROVED"), "{text}");
    Ok(())
}

#[test]
fn executable_dependence_distinguishes_unread_input_from_unavailable_output() -> Result<(), String> {
    let dir = TestDir::new();
    let image = dir.0.join("registers.elf");
    // mov %rsi,%rax; ret
    fs::write(&image, x86_executable(0x401000, &[0x48, 0x89, 0xf0, 0xc3])).map_err(|e| e.to_string())?;
    let check = |query: &str| Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["check", "--elf"]).arg(&image).args(["--entry", "0x401000", "--private-stack", "--depends-on", query])
        .output().map_err(|e| e.to_string());
    let unread = check("return:rax:rdi")?;
    assert_eq!(unread.status.code(), Some(0), "{unread:?}");
    assert!(String::from_utf8_lossy(&unread.stdout).contains("INDEPENDENT (input register rdi is unread)"));
    let dependent = check("return:rax:rsi")?;
    assert_eq!(dependent.status.code(), Some(1), "{dependent:?}");
    assert!(String::from_utf8_lossy(&dependent.stdout).contains(":rsi: VALUE DEPENDENT"));
    let unavailable = check("return:reg7:rax")?;
    assert_eq!(unavailable.status.code(), Some(2), "{unavailable:?}");
    assert!(String::from_utf8_lossy(&unavailable.stderr).contains("register rdi is not read or written"));
    for query in ["return:rax:reg65535", "return:rax:missing", "return:rax:rdi[63+2]"] {
        assert_eq!(check(query)?.status.code(), Some(2), "{query}");
    }
    Ok(())
}

#[test]
fn sysv_frame_contract_keeps_the_fs_thread_pointer_but_not_gs() -> Result<(), String> {
    use arch_x86::{FS_BASE, GS_BASE, SYSV};
    use ir_analysis::frame::recover;
    use ir_core::text::parse;

    // The standalone frame contract assumes the unavailable callee conforms
    // to the ABI; this is not a value or memory-origin proof about that callee.
    let body = |reg: ir_core::ast::RegId, value: &str| parse(&format!("\
        fn @base() -> () {{
        entry:
            call 0:bv32, 0x401000:bv64, resume
        resume:
            %base: bv64 = read_reg[{id}, bv64]
            write_reg[{id}, bv64] {value}
            ret
        }}", id = reg.0));
    let callee_saved = SYSV.callee_saved.iter().copied().filter(|&r| r != FS_BASE).collect::<Vec<_>>();
    let previous_abi = arch_common::Abi { callee_saved: &callee_saved, ..SYSV };
    let preserved = body(FS_BASE, "%base")?;
    assert!(recover(&preserved, &SYSV)?.preserved_registers.contains(&FS_BASE));
    assert!(!recover(&preserved, &previous_abi)?.preserved_registers.contains(&FS_BASE));
    assert!(!recover(&body(FS_BASE, "0:bv64")?, &SYSV)?.preserved_registers.contains(&FS_BASE));
    // User code may move GS across a call: writing back the post-call value restores nothing.
    assert!(!recover(&body(GS_BASE, "%base")?, &SYSV)?.preserved_registers.contains(&GS_BASE));
    Ok(())
}

#[test]
fn embedded_fixture_uses_selected_output_contract_and_focus() -> Result<(), String> {
    let baseline = run(&["--dossier", "--fixture", "thumb", "--max-functions", "1", "--emit-ir"])?;
    let aligned = run(&[
        "--fixture", "thumb", "--format", "dossier", "--assume-aligned-loads", "--emit-ir",
        "--max-functions", "1", "--slice", "return", "--slice", "reg:r0", "--slice", "site:b0:0",
    ])?;
    let baseline = rows(&baseline);
    let aligned = rows(&aligned);
    assert_eq!(baseline[0]["contracts"]["aligned_dynamic_loads_assumed"], false);
    assert_eq!(aligned[0]["contracts"]["aligned_dynamic_loads_assumed"], true);
    assert_eq!(aligned[0]["reg_names"]["13"], "sp");
    assert_eq!(aligned[0]["reg_names"]["14"], "lr");
    assert_eq!(aligned.iter().filter(|row| row["kind"] == "function").count(), 1);
    assert!(aligned.iter().any(|row| row["kind"] == "diagnostic" && row["code"] == "function_limit"));
    assert!(row(&aligned, "annotated_l1")["ir"].as_str().expect("mnemonic IR").contains("inspect_fixture"));
    let slices: Vec<_> = aligned.iter().filter(|row| row["kind"] == "focus_slice").collect();
    assert!(slices.iter().any(|row| row["label"] == "queried L1 site"));
    assert!(slices.iter().any(|row| row["label"] == "register read" || row["label"] == "register write"));
    assert!(slices.iter().any(|row| row["label"] == "ABI return control/target"));
    assert!(run(&["--fixture", "thumb", "--slice", "site:b999:0"]).expect_err("absent site").contains("does not exist"));

    let brief = String::from_utf8(run(&["--fixture", "x86", "--format", "brief", "--max-functions", "1", "--slice", "reg:rax"])?).map_err(|e| e.to_string())?;
    assert!(brief.contains("rsp"));
    assert!(brief.contains("Focused may-dependence"));
    assert!(brief.contains("inspect_fixture"));
    let text = String::from_utf8(run(&["--fixture", "thumb", "--format", "text", "--max-functions", "1", "--emit-ir"])?).map_err(|e| e.to_string())?;
    assert!(text.contains("inspect_fixture"));
    Ok(())
}

#[test]
fn declared_fixture_root_replaces_lifted_effects_in_all_reports() -> Result<(), String> {
    let dir = TestDir::new();
    let manifest = |contracts: &[&str]| inspect::fixture::visit(Some("thumb"), |fixture, _| {
        fs::write(dir.0.join("manifest.json"), serde_json::json!({
            "version": 1, "sha1": fixture.image().digest, "isa": "gba", "abi": "aapcs",
            "contracts": contracts,
        }).to_string()).map_err(|e| e.to_string())
    });
    let base = ["--fixture", "thumb", "--project", dir.path(), "--max-functions", "1"];
    let report = |extra: &[&str]| run(&[base.as_slice(), extra].concat());
    let brief = |extra: &[&str]| String::from_utf8(report(&[&["--format", "brief"][..], extra].concat())?)
        .map_err(|e| e.to_string());
    manifest(&[])?;
    let lifted = brief(&[])?;
    assert!(lifted.contains("direct-call") && !lifted.contains("declared-contract"), "{lifted}");
    assert!(!lifted.contains("0x2003f00"), "{lifted}");

    manifest(&["declared-callee-contracts"])?;
    fs::create_dir(dir.0.join("facts")).map_err(|e| e.to_string())?;
    let evidence = "fixture declares one byte written and a zero return";
    let mut entry = ir_analysis::Pc::default();
    inspect::fixture::visit(Some("thumb"), |fixture, _| {
        entry = fixture.roots[0].into();
        let declared = serde_json::json!({
            "address": entry, "evidence": evidence, "reads": [], "writes": [0], "must_write": [0],
            "memory_reads": "none", "memory_writes": {"ranges": [{"start": 0x0200_3f00, "end": 0x0200_3f01}]},
            "returns": [{"register": 0, "max": 0}],
        });
        // A body the analyzed module neither is nor calls.
        let unrelated = serde_json::json!({
            "address": [entry.0, 0x0800_ff00], "evidence": "unrelated body", "reads": [], "writes": [],
            "memory_reads": "none", "memory_writes": "none",
        });
        fs::write(dir.0.join("facts/contracts.jsonl"), format!("{declared}\n{unrelated}\n")).map_err(|e| e.to_string())
    })?;
    let declaration = format!("declared-contract {entry}: {evidence}");
    let contract = format!("{}{entry}: {evidence}", ir_index::whole::DECLARED_BODY_PREFIX);
    for mode in [&[][..], &["--view", "clean", "--summary-only"]] {
        let declared = brief(mode)?;
        assert!(declared.lines().any(|line| line.trim_start().starts_with("W ") && line.contains("0x2003f00")),
            "missing declared write: {declared}");
        for expected in [declaration.as_str(), &contract, ir_index::whole::DECLARED_BODY_CONTRACT] {
            assert!(declared.contains(expected), "missing {expected:?}: {declared}");
        }
        assert!(!declared.contains("direct-call"), "{declared}");
        // Round 16: a compact brief names only the declared bodies it uses.
        assert!(!declared.contains("unrelated body")
            && declared.contains("Contract: 1 more declared bodies of the project, neither analyzed nor called here"), "{declared}");
    }
    let verbose = brief(&["--verbose"])?;
    assert!(verbose.contains("unrelated body") && !verbose.contains("more declared bodies"), "{verbose}");
    let pseudo = String::from_utf8(report(&["--format", "pseudo"])?).map_err(|e| e.to_string())?;
    let (header, _) = pseudo.split_once("\nfn ").ok_or("missing pseudo function")?;
    for expected in [evidence, "declared-contract at", "Live body assumptions:", "Image contract:", "frame=AbiPrivateLocals"] {
        assert!(header.contains(expected), "missing {expected:?}: {pseudo}");
    }
    let verbose_pseudo = String::from_utf8(report(&["--format", "pseudo", "--verbose"])?).map_err(|e| e.to_string())?;
    assert!(verbose_pseudo.contains(&contract), "{verbose_pseudo}");
    let dossier = rows(&report(&["--dossier", "--emit-ir"])?);
    let contracts = dossier[0]["contracts"]["declared_callee_bodies"].as_array().ok_or("missing declaration contracts")?;
    assert!(contracts.iter().any(|line| line == &contract));
    let function = row(&dossier, "function");
    assert_eq!(function["declared_contract"], true);
    assert_eq!(function["declared_here"], true);
    assert_eq!(function["declared_bodies"][0]["evidence"], evidence);
    assert_eq!(function["effects"]["memory_write_count"], 1);
    assert_eq!(function["effects"]["read_input"], "absent_in_modeled_ir");
    let listing = row(&dossier, "annotated_l1")["ir"].as_str().ok_or("missing annotated IR")?;
    assert!(listing.lines().skip(1).all(|line| !line.contains(" @0x")), "{listing}");
    let text = String::from_utf8(report(&["--format", "text"])?).map_err(|e| e.to_string())?;
    assert!(text.contains(&declaration) && text.contains("0x2003f00"), "{text}");
    Ok(())
}

/// A body standing in for a callee cannot model a return that pops the
/// stack: live inspection refuses the declaration as indexing does.
#[test]
fn live_inspection_refuses_declarations_the_abi_return_cannot_model() -> Result<(), String> {
    let dir = TestDir::new();
    fs::create_dir(dir.0.join("facts")).map_err(|e| e.to_string())?;
    let mut entry = ir_analysis::Pc::default();
    inspect::fixture::visit(Some("x86"), |fixture, _| {
        entry = fixture.roots[0].into();
        fs::write(dir.0.join("manifest.json"), serde_json::json!({
            "version": 1, "sha1": fixture.image().digest, "isa": "x86", "abi": "sysv",
            "load_base": 0, "contracts": ["declared-callee-contracts"],
        }).to_string()).map_err(|e| e.to_string())
    })?;
    fs::write(dir.0.join("facts/contracts.jsonl"), serde_json::json!({
        "address": entry, "evidence": "a helper", "reads": [], "writes": [], "must_write": [],
        "memory_reads": "none", "memory_writes": "none", "returns": [],
    }).to_string()).map_err(|e| e.to_string())?;
    let error = run(&["--fixture", "x86", "--project", dir.path(), "--format", "brief", "--max-functions", "1"])
        .expect_err("a declaration the return cannot model was inspected");
    assert!(error.contains("declared bodies:") && error.contains("moves the stack pointer by 8 bytes"), "{error}");
    Ok(())
}

#[test]
fn n64_declared_callee_is_live_or_indexed_according_to_discovery_limit() -> Result<(), String> {
    use ir_cli::n64::{dossier::sha1_hex, fixture};

    let dir = TestDir::new();
    fs::create_dir(dir.0.join("facts")).map_err(|e| e.to_string())?;
    fs::write(dir.0.join("manifest.json"), serde_json::json!({
        "version": 1, "sha1": sha1_hex(arch_common::image_sha1(&fixture::image())), "isa": "mips", "abi": "o32",
        "contracts": ["declared-callee-contracts"],
    }).to_string()).map_err(|e| e.to_string())?;
    let callee = ir_analysis::Pc::from(fixture::HELPER);
    let evidence = "offline helper declaration";
    let address = fixture::RAM + 0xff0;
    fs::write(dir.0.join("facts/contracts.jsonl"), serde_json::json!({
        "address": callee, "evidence": evidence, "reads": [], "writes": [2], "must_write": [2],
        "memory_reads": "none", "memory_writes": {"ranges": [{"start": address, "end": address + 1}]},
        "returns": [{"register": 2, "max": 0}],
    }).to_string()).map_err(|e| e.to_string())?;
    let base = ["n64", "--fixture", "--project", dir.path()];
    let run = |extra: &[&str]| custom_ir(&[base.as_slice(), extra].concat());
    let index = dir.0.join("fixture.index");
    let path = index.to_str().ok_or("non-UTF8 index path")?;
    run(&["--index-all", "--index-out", path])?;
    let brief = |limit| String::from_utf8(run(&["--format", "brief", "--max-functions", limit, "--index", path])?)
        .map_err(|e| e.to_string());
    let live = brief("2")?;
    for expected in [format!("declared-contract via callee {callee}: {evidence}"),
        format!("declared-contract {callee}: {evidence}"), format!("{address:#x}")] {
        assert!(live.contains(&expected), "missing {expected:?}: {live}");
    }
    let indexed = brief("1")?;
    assert!(indexed.contains("recorded effect flags: [declared-contract]"), "{indexed}");
    assert!(!indexed.contains("declared-contract via callee"), "{indexed}");
    assert!(!indexed.contains(&format!("  declared-contract {callee}:")), "{indexed}");
    assert!(!indexed.lines().any(|line| line.trim_start().starts_with("W ") && line.contains(&format!("{address:#x}"))), "{indexed}");
    let entry = format!("{:#x}", fixture::HELPER.pc);
    let text = String::from_utf8(run(&["--entry", &entry, "--format", "text", "--max-functions", "1"])?)
        .map_err(|e| e.to_string())?;
    assert!(text.contains(&format!("declared-contract {callee}: {evidence}"))
        && text.contains(&format!("{address:#x}")), "{text}");
    Ok(())
}

/// An exact MIPS receipt is refused, live and indexed: export checks a proof
/// parametric in its entry link only for the interworking ABI, and this one
/// was proved under one fixed `$ra`.
#[test]
fn n64_exact_receipt_under_a_fixed_link_is_refused() -> Result<(), String> {
    use arch_mips::{MIPS, O32};
    use ir_analysis::project::{RegisterBinding, SummaryBus, SummaryContract, SummaryFootprint, SummaryStack, Verification, VerifiedSummary};
    use ir_core::{ast::{Bits, RegId, Width}, provenance::Address, text::parse};
    use ir_sat::spec::{BinaryExit, Certificate, Contract, ExactLimits, Output, Verdict, WordInit, exact};

    let dir = TestDir::new();
    let mut rom = vec![0u8; 0x1008];
    for (offset, word) in [(0, 0x8037_1240u32), (8, 0x8000_4200), (0x1000, 0x03e0_0008), (0x1004, 0x2402_1234)] {
        rom[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    let image = ir_cli::n64::image::Image::parse(rom)?;
    let guest = image.decode(image.entry, None)?.ok_or("missing fixture function")?;
    let spec_text = "fn @constant() -> bv64 { entry:\n ret 0x1234:bv64\n}";
    let spec = parse(spec_text)?;
    let link = RegId(31);
    let ret = Address { context: MIPS, pc: image.entry.pc + 0x100 };
    let preserved = O32.callee_saved.to_vec();
    let input = WordInit::Range { width: Width::B64, lo: 0, hi: u64::MAX };
    let c = Contract {
        registers: preserved.iter().map(|&reg| (reg, input.clone()))
            .chain([(link, WordInit::Fixed(Bits::from_u64(Width::B64, ret.pc)))]).collect(),
        preserved: preserved.clone(), binary_exit: BinaryExit::Indirect(ret),
        outputs: vec![(Output::Register(RegId(2)), Output::Return(0))],
        ..Default::default()
    };
    let verdict = exact(&guest.function, &spec, &c, ExactLimits::default())?;
    let Verdict::ProvedEquivalent { certificate } = verdict else {
        return Err(format!("expected exact fixture proof, got {verdict:?}"));
    };
    let verification = match certificate {
        Certificate::SmtUnsat => Verification::ExactSmtUnsat,
        Certificate::Exhaustive { domain_size } => {
            Verification::ExactExhaustive { domain_size: u64::try_from(domain_size).map_err(|e| e.to_string())? }
        }
        Certificate::Drat(_) | Certificate::Inductive(_) => return Err("unexpected fixture proof method".into()),
    };
    let receipt = VerifiedSummary::seal(image.entry.into(), &image.normalized, &image.normalized[0x1000..],
        "specs/constant.ir".into(), spec_text, SummaryContract {
            domain: "constant-return fixture".into(), test_domain: "exact result and preservation with an external link".into(),
            parameters: vec![], results: vec![RegisterBinding { register: 2, width: 64 }],
            preserved: preserved.into_iter().map(|reg| reg.0).collect(), clobbers: vec![], preconditions: vec![],
            stack: SummaryStack::None, bus: SummaryBus::OrdinaryMemory,
        }, verification, SummaryFootprint { register_reads: vec![31], register_writes: vec![2], ..Default::default() }, &O32)?;
    fs::create_dir_all(dir.0.join("facts/specs")).map_err(|e| e.to_string())?;
    let save = |path: &str, bytes: &[u8]| fs::write(dir.0.join(path), bytes).map_err(|e| e.to_string());
    save("manifest.json", serde_json::json!({"version": 1, "sha1": receipt.image_sha1, "isa": "mips", "abi": "o32"}).to_string().as_bytes())?;
    save("facts/specs/constant.ir", spec_text.as_bytes())?;
    save("facts/summaries.jsonl", &serde_json::to_vec(&receipt).map_err(|e| e.to_string())?)?;
    save("image.z64", &image.normalized)?;
    let rom_path = dir.0.join("image.z64");
    let index = dir.0.join("image.index");
    let index_path = index.to_str().ok_or("non-UTF8 index path")?;
    let base = ["n64", "--n64", rom_path.to_str().ok_or("non-UTF8 ROM path")?, "--project", dir.path()];
    for extra in [&["--format", "dossier"][..], &["--index-all", "--index-out", index_path]] {
        let refused = custom_ir(&[base.as_slice(), extra].concat()).expect_err("a fixed-link MIPS receipt was admitted");
        assert!(refused.contains("only an interworking-ABI proof is checked parametric"), "{refused}");
    }
    assert!(!index.exists(), "a refused admission wrote an index");
    Ok(())
}

#[test]
fn brief_slice_only_preserves_reported_sites_and_handles_no_matches() -> Result<(), String> {
    let args = ["--fixture", "thumb", "--max-functions", "1", "--format", "brief", "--slice-only"];
    let render = |seed| {
        String::from_utf8(run(&[args.as_slice(), &["--slice", seed]].concat())?).map_err(|e| e.to_string())
    };
    let only = render("site:b0:term")?;
    assert!(only.contains("not executable IR") && only.contains("in-slice bb0.term"), "{only}");
    let unmatched = render("reg:65535")?;
    assert!(unmatched.contains("Focus reg:65535: no matching site"), "{unmatched}");
    // The summary sections and function evidence remain; no block is listed.
    assert!(unmatched.contains("L1 blocks omitted (no available slice)") && !unmatched.contains("  bb0:"), "{unmatched}");
    assert!(unmatched.contains("Discovery") && unmatched.contains("L1 @"), "{unmatched}");
    Ok(())
}

#[test]
fn selected_views_keep_discovery_and_label_their_contracts() -> Result<(), String> {
    let args = ["--fixture", "thumb", "--max-functions", "1", "--dossier", "--emit-ir"];
    let render = |selection: &[&str]| run(&[args.as_slice(), selection].concat());
    let default = render(&[])?;
    assert_eq!(default, render(&["--view", "canonical"])?);
    let canonical = rows(&default);
    let discovery = |items: &[Value]| {
        items.iter().filter(|row| row["kind"] == "edge" || row["kind"] == "diagnostic")
            .cloned().collect::<Vec<_>>()
    };
    assert!(!discovery(&canonical).is_empty());
    assert_eq!(render(&["--mem2reg"])?, render(&["--view", "clean", "--mem2reg"])?);
    for (flags, name, seeded, promoted) in [
        (&["--view", "guided"][..], "fact_guided_l1", false, false),
        (&["--view", "clean"], "clean_l1", true, false),
        (&["--mem2reg"], "clean_private_stack_l1", true, true),
    ] {
        let output = rows(&render(flags)?);
        assert_eq!(output[0]["analyzed_ir"], name);
        assert_eq!(output[0]["contracts"]["abi_entry_sp_alignment_seeded"], seeded);
        assert_eq!(output[0]["contracts"]["private_stack_mem2reg"].is_string(), promoted);
        assert_eq!(discovery(&output), discovery(&canonical));
        let count = &row(&output, "function")["l1_ops"];
        assert_eq!(count["canonical"], row(&canonical, "function")["l1_ops"]["canonical"]);
        if seeded {
            assert!(count["analyzed"].is_u64() && count["guided"].is_null());
        } else {
            assert!(count["guided"].is_u64());
        }
        assert_ne!(row(&output, "annotated_l1")["ir"], row(&canonical, "annotated_l1")["ir"]);
    }
    let text = run(&["--fixture", "thumb", "--max-functions", "1", "--mem2reg"])?;
    let text = std::str::from_utf8(&text).map_err(|error| error.to_string())?;
    assert!(text.contains("ABI entry SP alignment seeded: true"));
    assert!(text.contains("Private-stack mem2reg: private stack bytes are mapped, nonfaulting, plain RAM"));
    Ok(())
}

#[test]
fn mem2reg_promotes_a_real_thumb_stack_spill_without_relabeling_it() -> Result<(), String> {
    let dir = TestDir::new();
    let path = dir.0.join("spill.gba");
    let mut rom = vec![0; 0x100];
    rom.extend_from_slice(&[
        0x81, 0xb0, // sub sp, #4
        0x00, 0x90, // str r0, [sp]
        0x00, 0x20, // movs r0, #0
        0x00, 0x98, // ldr r0, [sp]
        0x01, 0xb0, // add sp, #4
        0x70, 0x47, // bx lr
    ]);
    fs::write(&path, rom).map_err(|error| error.to_string())?;
    let args = ["--rom", path.to_str().ok_or("non-UTF-8 path")?, "--entry", "8000101",
        "--thumb", "--dossier", "--emit-ir", "--view", "clean"];
    let clean = rows(&run(&args)?);
    let promoted = rows(&run(&[args.as_slice(), &["--mem2reg"]].concat())?);
    let access_at = |items: &[Value], operation: &str, pc: &str| {
        row(items, "annotated_l1")["ir"].as_str().expect("L1 text").lines()
            .any(|line| line.contains(operation) && line.contains(pc))
    };
    for (operation, pc) in [("write_mem[", "@0x8000102"), ("read_mem[", "@0x8000106")] {
        assert!(access_at(&clean, operation, pc));
        assert!(!access_at(&promoted, operation, pc));
    }
    let ops = |items: &[Value]| row(items, "function")["l1_ops"]["analyzed"].as_u64().expect("L1 count");
    assert!(ops(&promoted) < ops(&clean));
    Ok(())
}

#[test]
fn brief_header_is_compact_unless_verbose_without_narrowing_dossier() -> Result<(), String> {
    let source = ["--fixture", "thumb", "--max-functions", "1"];
    let brief = [&source[..], &["--format", "brief"]].concat();
    let compact = String::from_utf8(run(&brief)?).map_err(|e| e.to_string())?;
    assert!(compact.starts_with("Brief \"fixture thumb\" — canonical discovery L1"), "{compact}");
    assert!(compact.contains("details: --verbose or --format dossier"), "{compact}");
    for detail in ["Contracts:", "caller-readonly", "Limits:", "Notation:"] {
        assert!(!compact.contains(detail), "{detail}: {compact}");
    }
    let verbose = String::from_utf8(run(&[&brief[..], &["--verbose"]].concat())?).map_err(|e| e.to_string())?;
    for detail in ["Contracts: memory=normal", "caller-readonly", "Limits:", "Notation:", "callee-saved="] {
        assert!(verbose.contains(detail), "{detail}: {verbose}");
    }
    let dossier = rows(&run(&[&source[..], &["--format", "dossier"]].concat())?);
    assert!(dossier[0]["contracts"]["frame_isolation"].is_string());
    assert!(!dossier[0]["image"]["readonly_ranges"].as_array().ok_or("missing readonly ranges")?.is_empty());
    Ok(())
}

// Linked ARM/Thumb ELF plus matching cartridge: main calls a non-default
// symbol, then returns. An explicit data mapping separates them.
const ROOT: u32 = 0x0800_0100;
const POOL: u32 = ROOT + 8;
const LOAD: u32 = ROOT + 12;

fn cartridge_fixture(dir: &Path) -> Vec<u8> {
    cartridge_fixture_with_callee(dir, [0x00, 0x88, 0x70, 0x47]) // ldrh r0,[r0]; bx lr
}

fn cartridge_fixture_with_callee(dir: &Path, callee: [u8; 4]) -> Vec<u8> {
    let caller = [0x00, 0xb5, 0x00, 0xf0, 0x03, 0xf8, 0x00, 0xbd]; // push {lr}; bl LOAD; pop {pc}
    cartridge_fixture_with_code(dir, &caller, &callee)
}

fn cartridge_fixture_with_code(dir: &Path, caller: &[u8], callee: &[u8]) -> Vec<u8> {
    let pool = ROOT + caller.len() as u32;
    let load = pool + 4;
    let mut text_bytes = caller.to_vec();
    text_bytes.extend([0x30, 0x01, 0x00, 0x04]); // $d literal
    text_bytes.extend_from_slice(callee);
    write_cartridge_fixture(dir, &text_bytes, &[
        ("$t", ROOT, 0, 0),
        ("$d", pool, 0, 0),
        ("$t.2", load, 0, 0),
        ("arbitrary_root", ROOT | 1, caller.len() as u32, 0x12),
        ("odd_load", load | 1, callee.len() as u32, 0x12),
        ("pool_name", pool, 4, 0x11),
    ])
}

#[test]
fn real_inspection_defaults_to_an_executable_elf_entry_without_known_symbols() -> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    cartridge_fixture_with_code(&dir.0, &[0x70, 0x47], &[0x70, 0x47]);
    let flags = ["--real", dir.path(), "--format", "ir-json"];
    let selected = run(&[&flags[..], &["--symbol", "arbitrary_root"]].concat())?;
    let automatic = run(&flags)?;
    assert_eq!(automatic, selected);
    let report: Value = serde_json::from_slice(&automatic)?;
    assert_eq!(report["ir_json_version"], 1);
    let functions = report["functions"].as_array().ok_or("missing functions")?;
    assert_eq!(functions.len(), 1);
    assert_eq!(functions[0]["name"], "arbitrary_root");
    Ok(())
}

#[test]
fn cartridge_command_selectors_distinguish_directories_from_raw_roms() -> Result<(), String> {
    let dir = TestDir::new();
    cartridge_fixture_with_code(&dir.0, &[0x07, 0x20, 0x70, 0x47], &[0x70, 0x47]);
    let query = ["--symbol", "arbitrary_root", "--bounds", "return:r0", "--format", "json"];
    let check = |options: &[&str]| custom_ir(&[&["check"][..], options, &query].concat());
    let inspect = |options: &[&str]| run(&[options, &["--symbol", "arbitrary_root", "--format", "ir-json"]].concat());
    let direct = inspect(&["--real", dir.path()])?;
    assert_eq!(direct, inspect(&["--real", "--checkout", dir.path()])?);
    let by_dir = check(&["--real", dir.path()])?;
    assert_eq!(by_dir, check(&["--real", "--checkout", dir.path()])?);
    assert_eq!(serde_json::from_slice::<Value>(&by_dir).expect("bounds")["observations"][0]["outer"]["unsigned"], json!([7,7]));
    for flags in [["--real", dir.path(), "--checkout", "other"], ["--checkout", "other", "--real", dir.path()]] {
        for result in [inspect(&flags), check(&flags)] {
            let error = result.expect_err("conflicting image directories");
            assert!(error.contains("conflicting image directories") && error.contains("--real") && error.contains("--checkout"), "{error}");
        }
    }
    let raw = dir.0.join("pokeemerald.gba");
    for option in ["--real", "--rom"] {
        let error = run(&[option, raw.to_str().expect("path"), "--symbol", "arbitrary_root"]).expect_err("no ELF symbols");
        for hint in ["--real DIR", "ELF", "--rom FILE --entry ADDR", "--thumb", "--arm", "--project DIR",
            "project roots without --symbol", "directional slicing or specialization"] {
            assert!(error.contains(hint) && !error.contains("--function"), "{error}");
        }
    }
    Ok(())
}

#[test]
fn cartridge_command_selectors_never_treat_a_checkout_file_as_a_raw_rom() -> Result<(), String> {
    let dir = TestDir::new();
    cartridge_fixture_with_code(&dir.0, &[0x07, 0x20, 0x70, 0x47], &[0x70, 0x47]);
    let raw = dir.0.join("pokeemerald.gba");
    let file = raw.to_str().expect("fixture path");
    for (command, query) in [
        ("read-bytes", &["--address", "0x08000100", "--length", "4"][..]),
        ("inspect", &["--entry", "0x08000100", "--thumb"][..]),
    ] {
        let invoke = |options: &[&str]| custom_ir(&[&[command][..], options, query].concat());
        let direct = invoke(&["--real", file])?;
        if command == "read-bytes" {
            assert_eq!(direct, invoke(&["--real", dir.path()])?);
        } else {
            assert_eq!(direct, invoke(&["--rom", file])?);
        }
        for flags in [&["--real", "--checkout", file][..], &["--real", file, "--checkout", file], &["--checkout", file, "--real", file]] {
            let error = invoke(flags).expect_err("explicit checkout requires a directory");
            assert!(error.contains(file), "{command} {flags:?}: {error}");
        }
        let output = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .args([command, "--real"]).args(query).env(gba_image::CHECKOUT_ENV, file).output().map_err(|error| error.to_string())?;
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(!output.status.success() && error.contains(file), "{command}: {error}");
    }
    Ok(())
}

#[test]
fn cartridge_numeric_consumers_bind_nonempty_symbol_extents() -> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    // push {lr}; movs r0,7; bl odd_load; pop {pc}; pool; adds r0,1; bx lr
    cartridge_fixture_with_code(&dir.0, &[0x00,0xb5,0x07,0x20,0x00,0xf0,0x03,0xf8,0x00,0xbd],
        &[0x01,0x30,0x70,0x47]);
    let index = dir.0.join("scoped.idx");
    let path = index.to_str().ok_or("non-UTF8 path")?;
    run(&["--real", "--checkout", dir.path(), "--index-all", "--index-out", path])?;
    let report: Value = serde_json::from_slice(&custom_ir(&["check","--real","--checkout",dir.path(),
        "--symbol","odd_load","--index",path,"--use-caller-ranges","--bounds","return:r0","--format","json"])?)?;
    assert_eq!(report["observations"][0]["outer"]["unsigned"], json!([8,8]), "{report}");
    assert_eq!(report["contract"]["caller_ranges"]["scope"], "observed_callers_only");
    let audit: Value = serde_json::from_slice(&custom_ir(&["audit",path,"--real",dir.path(),
        "--arithmetic-anomalies","--function","odd_load","--format","json"])?)?;
    assert_eq!(audit["numeric_admitted"], true, "{audit}");
    let aligned = dir.0.join("aligned.idx");
    let aligned = aligned.to_str().ok_or("non-UTF8 path")?;
    let mut altered = ir_index::Index::read(std::io::BufReader::new(fs::File::open(path)?))?;
    altered.header.semantic_contract.assumptions.assume_aligned_loads = true;
    altered.write(fs::File::create(aligned)?)?;
    let audit: Value = serde_json::from_slice(&custom_ir(&["audit",aligned,"--real",dir.path(),
        "--arithmetic-anomalies","--format","json"])?)?;
    assert_eq!(audit["numeric_admitted"],false,"{audit}");
    assert_eq!(audit["return_ranges"],json!([]));
    assert_eq!(audit["range_inspections"],json!([]));
    Ok(())
}

#[test]
fn cartridge_index_binds_decode_ranges_not_rom_file_mapping() -> Result<(), String> {
    let dir = TestDir::new();
    let index = dir.0.join("decode.idx");
    let path = index.to_str().ok_or("non-UTF8 path")?;
    let text = [0x70, 0x47, 0x00, 0x00, 0x70, 0x47];
    let symbols = [("$t", ROOT, 0, 0), ("$t.2", ROOT + 4, 0, 0),
        ("first", ROOT | 1, 2, 0x12), ("second", (ROOT + 4) | 1, 2, 0x12)];
    let build = || -> Result<_, String> {
        run(&["--real", "--checkout", dir.path(), "--index-all", "--index-out", path])?;
        let reader = fs::File::open(&index).map_err(|e| e.to_string())?;
        Ok(ir_index::Index::read(std::io::BufReader::new(reader))?.header.semantic_contract)
    };
    write_cartridge_fixture(&dir.0, &text, &symbols);
    let all_code = build()?;
    let mut with_data = symbols.to_vec();
    with_data.push(("$d", ROOT + 2, 0, 0));
    write_cartridge_fixture(&dir.0, &text, &with_data);
    let split = build()?;
    assert_eq!(all_code.sha1, split.sha1);
    assert_eq!(all_code.admission.readonly_sha256, split.admission.readonly_sha256);
    assert_ne!(all_code.admission.code_sha256, split.admission.code_sha256);
    Ok(())
}

fn raw_thumb_call_index(dir: &TestDir, leaf: &[u8]) -> Result<(PathBuf, PathBuf, String), String> {
    let mut bytes = vec![0; (ROOT as u64 - gba_image::ROM) as usize];
    // push {lr}; movs r1,#9; bl ROOT+12; adds r0,r1,#0; pop {pc}
    bytes.extend([0x00, 0xb5, 0x09, 0x21, 0x00, 0xf0, 0x02, 0xf8, 0x08, 0x1c, 0x00, 0xbd]);
    bytes.extend_from_slice(leaf);
    let file = dir.0.join("call.gba");
    let index = dir.0.join("call.idx");
    fs::write(&file, &bytes).map_err(|e| e.to_string())?;
    run(&["--rom", file.to_str().ok_or("non-UTF8 path")?, "--thumb", "--entry", &format!("{ROOT:#x}"),
        "--entry", &format!("{LOAD:#x}"), "--index-all", "--index-out", index.to_str().ok_or("non-UTF8 path")?])?;
    let sha1 = arch_common::image_sha1(&bytes).iter().map(|byte| format!("{byte:02x}")).collect();
    Ok((file, index, sha1))
}

#[test]
fn root_only_index_does_not_import_overwrite_from_a_locally_replaced_callee() -> Result<(), String> {
    let dir = TestDir::new();
    let (file, index, sha1) = raw_thumb_call_index(&dir, &[0x03, 0x21, 0x70, 0x47])?; // movs r1,#3; bx lr
    let entry = format!("{ROOT:#x}");
    let args = ["--rom", file.to_str().ok_or("non-UTF8 path")?, "--thumb", "--entry", &entry,
        "--root-only", "--format", "pseudo", "--index", index.to_str().ok_or("non-UTF8 path")?];
    let native = String::from_utf8(run(&args)?).map_err(|e| e.to_string())?;
    assert!(!native.contains("r1:bv32 = 0x9:bv32;"), "{native}");
    let manifest = serde_json::json!({"version": 1, "sha1": sha1, "isa": "gba", "abi": "aapcs",
        "contracts": ["declared-callee-contracts"]});
    fs::write(dir.0.join("manifest.json"), manifest.to_string()).map_err(|e| e.to_string())?;
    fs::create_dir(dir.0.join("facts")).map_err(|e| e.to_string())?;
    let replaces_leaf = serde_json::json!({"address": [arch_gba::THUMB.0, LOAD], "evidence": "preserves r1",
        "reads": [], "writes": [], "memory_reads": "none", "memory_writes": "none"});
    fs::write(dir.0.join("facts/contracts.jsonl"), format!("{replaces_leaf}\n")).map_err(|e| e.to_string())?;
    let declared = String::from_utf8(run(&[&args[..], &["--project", dir.path()]].concat())?)
        .map_err(|e| e.to_string())?;
    assert!(declared.contains("r1:bv32 = 0x9:bv32;"), "{declared}");
    Ok(())
}

const PRESERVATION_LEAF: u32 = ROOT + 0x30;

fn preservation_fixture(dir: &TestDir) -> Result<(Vec<u8>, PathBuf), String> {
    let mut code = [0; 0x34];
    // Both roots return r4 after the call, one directly and one through a wrapper.
    code[..10].copy_from_slice(&[0x00, 0xb5, 0x00, 0xf0, 0x15, 0xf8, 0x20, 0x00, 0x00, 0xbd]);
    code[0x10..0x1a].copy_from_slice(&[0x00, 0xb5, 0x00, 0xf0, 0x05, 0xf8, 0x20, 0x00, 0x00, 0xbd]);
    code[0x20..0x28].copy_from_slice(&[0x00, 0xb5, 0x00, 0xf0, 0x05, 0xf8, 0x00, 0xbd]);
    code[0x30..].copy_from_slice(&[0x05, 0x20, 0x70, 0x47]); // movs r0,#5; bx lr
    let rom = write_cartridge_fixture(&dir.0, &code, &[
        ("$t", ROOT, 0, 0),
        ("direct_caller", ROOT | 1, 10, 0x12),
        ("wrapped_caller", (ROOT + 0x10) | 1, 10, 0x12),
        ("wrapper", (ROOT + 0x20) | 1, 8, 0x12),
        ("leaf", PRESERVATION_LEAF | 1, 4, 0x12),
    ]);
    let index = dir.0.join("preservation.index");
    run(&["--real", dir.path(), "--index-all", "--index-out", index.to_str().ok_or("non-UTF8 index path")?])?;
    Ok((rom, index))
}

fn pseudo_call_line<'a>(text: &'a str, callee: &str) -> Result<&'a str, String> {
    let call = format!("{callee}(");
    text.lines().find(|line| line.contains(&call) && !line.trim_start().starts_with("fn "))
        .ok_or_else(|| format!("missing call to {callee}: {text}"))
}

fn call_writes_r4(line: &str) -> bool {
    line.split_once(" = ").is_some_and(|(outputs, _)| {
        outputs.trim().trim_matches(['(', ')']).split(", ").any(|lane| lane == "r4")
    })
}

fn write_clobbering_preservation_declaration(dir: &TestDir, rom: &[u8]) -> std::io::Result<()> {
    fs::create_dir(dir.0.join("facts"))?;
    fs::write(dir.0.join("manifest.json"), serde_json::json!({
        "version": 1, "sha1": rom_digest(rom), "isa": "gba", "abi": "aapcs",
        "contracts": ["declared-callee-contracts"],
    }).to_string())?;
    fs::write(dir.0.join("facts/contracts.jsonl"), serde_json::json!({
        "address": [arch_gba::THUMB.0, PRESERVATION_LEAF], "evidence": "may change r4",
        "reads": [], "writes": [4], "memory_reads": "none", "memory_writes": "none",
    }).to_string())
}

#[test]
fn pseudo_does_not_assume_preservation_for_a_clobbering_declaration() -> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    let (rom, index) = preservation_fixture(&dir)?;
    let index = index.to_str().ok_or("non-UTF8 index path")?;
    let base = ["--real", dir.path(), "--symbol", "direct_caller", "--format", "pseudo", "--index", index];
    let native = String::from_utf8(run(&[&base[..], &["--root-only"]].concat())?)?;
    assert!(pseudo_call_line(&native, "leaf")?.contains("ABI preservation assumed"), "{native}");

    write_clobbering_preservation_declaration(&dir, &rom)?;
    for mode in [&[][..], &["--root-only"]] {
        let text = String::from_utf8(run(&[&base[..], &["--project", dir.path()], mode].concat())?)?;
        let call = pseudo_call_line(&text, "leaf")?;
        assert!(call_writes_r4(call) && !call.contains("ABI preservation assumed"), "{text}");
    }
    Ok(())
}

#[test]
fn root_only_pseudo_does_not_assume_preservation_through_an_incomplete_wrapper() -> Result<(), Box<dyn std::error::Error>> {
    use ir_index::{Completeness, EdgeKind, FunctionSummary, Index, IndirectRecord, SiteKind, SiteOrigin};

    let dir = TestDir::new();
    let (rom, index_file) = preservation_fixture(&dir)?;
    let index = index_file.to_str().ok_or("non-UTF8 index path")?;
    let base = ["--real", dir.path(), "--symbol", "wrapped_caller", "--format", "pseudo", "--index", index, "--root-only"];
    let mut snapshot = Index::read(std::io::BufReader::new(fs::File::open(&index_file)?))?;
    let wrapper = snapshot.functions.iter().position(|row| row.name == "wrapper").ok_or("missing wrapper row")?;
    let row = &snapshot.functions[wrapper];
    let mut edge = row.calls.iter().find(|edge| edge.kind == EdgeKind::Direct && edge.target.1 == u64::from(PRESERVATION_LEAF))
        .ok_or("missing wrapper-to-leaf call")?.clone();
    edge.reads = None;
    edge.args.clear();
    let open = IndirectRecord {
        block: None, source: Some(edge.source), kind: SiteKind::ComputedCall, origin: SiteOrigin::Unclassified,
        completeness: Completeness::Open, location: None, reason: None, targets: vec![], evidence: Default::default(),
    };
    let bare = FunctionSummary { entry: row.entry, name: row.name.clone(), blocks: row.blocks, ops: row.ops,
        direct_globals: ir_index::GlobalFootprint::unknown(),
        transitive_globals: ir_index::GlobalFootprint { reads: vec![ir_index::GlobalSpan::UnknownGlobal],
            writes: vec![ir_index::GlobalSpan::UnknownGlobal] }, ..Default::default() };
    write_clobbering_preservation_declaration(&dir, &rom)?;
    for (case, row) in [
        ("failed with retained call", Some(FunctionSummary { failure: Some("wrapper analysis failed".into()), calls: vec![edge], ..bare.clone() })),
        ("open", Some(FunctionSummary { indirect_sites: Some(vec![open]), ..bare })),
        ("missing", None),
    ] {
        if let Some(row) = row {
            snapshot.functions[wrapper] = row;
        } else {
            snapshot.functions.remove(wrapper);
        }
        snapshot.write(fs::File::create(&index_file)?)?;
        let native = String::from_utf8(run(&base)?)?;
        assert!(pseudo_call_line(&native, "wrapper")?.contains("ABI preservation assumed"), "{case}: {native}");
        let declared = String::from_utf8(run(&[&base[..], &["--project", dir.path()]].concat())?)?;
        let call = pseudo_call_line(&declared, "wrapper")?;
        assert!(call_writes_r4(call) && !call.contains("ABI preservation assumed"), "{case}: {declared}");
    }
    Ok(())
}

#[test]
fn root_only_pseudo_does_not_assume_preservation_through_an_incompatible_wrapper() -> Result<(), Box<dyn std::error::Error>> {
    use ir_index::{FunctionSummary, Index};

    let dir = TestDir::new();
    let (rom, index_file) = preservation_fixture(&dir)?;
    let index = index_file.to_str().ok_or("non-UTF8 index path")?;
    let base = ["--real", dir.path(), "--symbol", "wrapped_caller", "--format", "pseudo", "--index", index, "--root-only"];
    let mut snapshot = Index::read(std::io::BufReader::new(fs::File::open(&index_file)?))?;
    // The alternate decode produced a complete call inventory for its own
    // view of the wrapper, with no witness for the live call to leaf.
    snapshot.header.semantic_contract.admission.code_sha256 = Some([0; 32]);
    let wrapper = snapshot.functions.iter_mut().find(|row| row.name == "wrapper").ok_or("missing wrapper row")?;
    assert!(wrapper.calls.iter().any(|edge| edge.target.1 == u64::from(PRESERVATION_LEAF)));
    *wrapper = FunctionSummary { entry: wrapper.entry, name: wrapper.name.clone(), blocks: wrapper.blocks,
        ops: wrapper.ops, indirect_sites: Some(vec![]), ..Default::default() };
    snapshot.write(fs::File::create(&index_file)?)?;

    let native = String::from_utf8(run(&base)?)?;
    assert!(pseudo_call_line(&native, "wrapper")?.contains("ABI preservation assumed"), "{native}");
    write_clobbering_preservation_declaration(&dir, &rom)?;
    let declared = String::from_utf8(run(&[&base[..], &["--project", dir.path()]].concat())?)?;
    let call = pseudo_call_line(&declared, "wrapper")?;
    assert!(call_writes_r4(call) && !call.contains("ABI preservation assumed"), "{declared}");
    Ok(())
}

#[test]
fn root_only_pseudo_does_not_assume_preservation_for_a_receipt_replacement() -> Result<(), Box<dyn std::error::Error>> {
    use arch_gba::AAPCS;
    use ir_analysis::project::{RegisterBinding, SummaryBus, SummaryContract, SummaryFootprint, SummaryStack, Verification, VerifiedSummary};

    let dir = TestDir::new();
    let (rom, index) = preservation_fixture(&dir)?;
    let index = index.to_str().ok_or("non-UTF8 index path")?;
    let spec = "fn @constant() -> bv32 { entry: ret 5:bv32 }";
    let receipt = VerifiedSummary::seal(ir_analysis::Pc(arch_gba::THUMB.0, u64::from(PRESERVATION_LEAF)),
        &rom, &rom[0x130..], "specs/constant.ir".into(), spec, SummaryContract {
            domain: "constant result".into(), test_domain: "fixture".into(), parameters: vec![],
            results: vec![RegisterBinding { register: 0, width: 32 }],
            preserved: AAPCS.callee_saved.iter().map(|reg| reg.0).collect(),
            clobbers: vec![16, 17], preconditions: vec![], stack: SummaryStack::None, bus: SummaryBus::Gba,
        }, Verification::ExactSmtUnsat,
        SummaryFootprint { register_writes: vec![0, 16, 17], ..Default::default() }, &AAPCS)?
        .with_executable_map(cartridge_fixture_fingerprint(&dir.0, &rom)?)?;
    fs::create_dir_all(dir.0.join("facts/specs"))?;
    fs::write(dir.0.join("manifest.json"), serde_json::json!({
        "version": 1, "sha1": receipt.image_sha1, "isa": "gba", "abi": "aapcs",
    }).to_string())?;
    fs::write(dir.0.join("facts/specs/constant.ir"), spec)?;
    fs::write(dir.0.join("facts/summaries.jsonl"), serde_json::to_string(&receipt)?)?;
    for (root, callee) in [("direct_caller", "leaf"), ("wrapped_caller", "wrapper")] {
        let base = ["--real", dir.path(), "--symbol", root, "--format", "pseudo", "--index", index, "--root-only"];
        let native = String::from_utf8(run(&base)?)?;
        assert!(pseudo_call_line(&native, callee)?.contains("ABI preservation assumed"), "{native}");
        let text = String::from_utf8(run(&[&base[..], &["--project", dir.path()]].concat())?)?;
        let call = pseudo_call_line(&text, callee)?;
        assert!(call_writes_r4(call) && !call.contains("ABI preservation assumed"), "{text}");
    }
    Ok(())
}

#[test]
fn indexed_thumb_return_control_is_not_a_displayed_argument() -> Result<(), String> {
    let dir = TestDir::new();
    let (file, index, _) = raw_thumb_call_index(&dir, &[0x70, 0x47])?; // bx lr
    let reader = fs::File::open(&index).map_err(|e| e.to_string())?;
    let snapshot = ir_index::Index::read(std::io::BufReader::new(reader))?;
    let row = snapshot.functions.iter().find(|row| row.entry == ir_analysis::Pc(arch_gba::THUMB.0, u64::from(LOAD)))
        .ok_or("missing indexed leaf")?;
    assert!(row.direct_inputs.contains(&14), "{row:?}");
    let text = String::from_utf8(run(&["--rom", file.to_str().ok_or("non-UTF8 path")?, "--thumb",
        "--entry", &format!("{ROOT:#x}"), "--root-only", "--format", "pseudo", "--index",
        index.to_str().ok_or("non-UTF8 path")?])?).map_err(|e| e.to_string())?;
    let call = text.lines().find(|line| line.contains("thumb_entry_0800010c(")).ok_or_else(|| text.clone())?;
    assert!(call.contains("()") && !call.contains("(lr)"), "{text}");
    Ok(())
}

#[test]
fn compact_cartridge_reports_admit_scoped_v20_register_evidence() -> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    // nop; movs r1,#9; bl odd_load; b .; nop
    let caller = [0xc0, 0x46, 0x09, 0x21, 0x00, 0xf0, 0x04, 0xf8, 0xfe, 0xe7, 0xc0, 0x46];
    cartridge_fixture_with_code(&dir.0, &caller, &[0x70, 0x47]); // bx lr
    let file = dir.0.join("cartridge.index");
    let index = file.to_str().ok_or("non-UTF8 index path")?;
    run(&["--real", dir.path(), "--index-all", "--index-out", index])?;
    let snapshot = ir_index::Index::read(std::io::BufReader::new(fs::File::open(&file)?))?;
    let callee = snapshot.functions.iter().position(|row| row.name == "odd_load").ok_or("missing indexed callee")?;
    assert!(snapshot.functions[callee].direct_inputs.contains(&14), "{:?}", snapshot.functions[callee]);
    assert!(!snapshot.functions[callee].effects.arch_host_observer);
    let args = ["--real", dir.path(), "--symbol", "arbitrary_root", "--root-only", "--format", "pseudo", "--index", index];
    let render = || String::from_utf8(run(&args)?).map_err(|error| error.to_string());
    let compact = render()?;
    assert!(pseudo_call_line(&compact, "odd_load")?.contains("odd_load()"), "{compact}");
    assert!(compact.contains("rest on the matched canonical snapshot"), "{compact}");
    assert!(!compact.contains("r1:bv32 = 0x9:bv32;"), "{compact}");

    let mut mcp = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["mcp", "--real", dir.path(), "--index", index])
        .stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn()?;
    {
        use std::io::Write;
        writeln!(mcp.stdin.take().ok_or("MCP stdin")?, "{}", json!({
            "jsonrpc":"2.0","id":1,"method":"tools/call",
            "params":{"name":"decompile_pseudo","arguments":{"target":"arbitrary_root"}}
        }))?;
    }
    let reply = mcp.wait_with_output()?;
    assert!(reply.status.success(), "{}", String::from_utf8_lossy(&reply.stderr));
    let replies = rows(&reply.stdout);
    let result = &replies[0]["result"];
    assert_eq!(result["isError"], false, "{replies:?}");
    let body: Value = serde_json::from_str(result["content"][0]["text"].as_str().ok_or("MCP text")?)?;
    assert_eq!(body["output"].as_str().ok_or("MCP output")?, compact);

    // A positive architectural observer must keep the pre-call write.
    let mut observing = snapshot.clone();
    let row = &mut observing.functions[callee];
    row.effects.arch_host_observer = true;
    row.effects.host_observer = true;
    if let Some(mode) = &mut row.effects_mode {
        mode.arch_host_observer = true;
        mode.host_observer = true;
    }
    observing.write(fs::File::create(&file)?)?;
    let text = render()?;
    assert!(text.contains("r1:bv32 = 0x9:bv32;"), "{text}");

    // A different decode cannot prove a kill. Unlike positive host evidence
    // it does not demand a materialized register write: the open ABI call
    // must still observe the value as an argument.
    let mut incompatible = snapshot;
    incompatible.header.semantic_contract.admission.code_sha256 = Some([0; 32]);
    incompatible.write(fs::File::create(&file)?)?;
    let text = render()?;
    assert!(!text.contains("rest on the matched canonical snapshot"), "{text}");
    assert!(pseudo_call_line(&text, "odd_load")?.contains("r1 = 0x9:bv32"), "{text}");
    Ok(())
}

fn write_cartridge_fixture(dir: &Path, text_bytes: &[u8], symbols: &[(&str, u32, u32, u8)]) -> Vec<u8> {
    let mut strings = vec![0];
    for (name, ..) in symbols {
        strings.extend_from_slice(name.as_bytes());
        strings.push(0);
    }
    let section_names = b"\0.text\0.strtab\0.symtab\0.shstrtab\0";
    let offset = |buf: &[u8], name: &str| buf.split_inclusive(|&byte| byte == 0)
        .scan(0usize, |offset, word| { let n = *offset; *offset += word.len(); Some((n, word)) })
        .find_map(|(offset, word)| (word.strip_suffix(&[0]) == Some(name.as_bytes())).then_some(offset as u32))
        .expect("fixture symbol is in string table");
    let u16 = |data: &mut [u8], at: usize, n: u16| data[at..at + 2].copy_from_slice(&n.to_le_bytes());
    let u32 = |data: &mut [u8], at: usize, n: u32| data[at..at + 4].copy_from_slice(&n.to_le_bytes());
    let mut elf = vec![0; 52];
    elf[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
    u16(&mut elf, 16, 2); // ET_EXEC
    u16(&mut elf, 18, 40); // EM_ARM
    u32(&mut elf, 20, 1);
    u32(&mut elf, 24, ROOT | 1);
    u16(&mut elf, 40, 52);
    u16(&mut elf, 46, 40);
    u16(&mut elf, 48, 5);
    u16(&mut elf, 50, 4);
    let text = elf.len() as u32;
    elf.extend_from_slice(text_bytes);
    let strtab = elf.len() as u32;
    elf.extend_from_slice(&strings);
    elf.resize(elf.len().next_multiple_of(4), 0);
    let symtab = elf.len() as u32;
    elf.extend_from_slice(&[0; 16]);
    for &(name, value, size, info) in symbols {
        let mut sym = [0; 16];
        u32(&mut sym, 0, offset(&strings, name));
        u32(&mut sym, 4, value);
        u32(&mut sym, 8, size);
        sym[12] = info;
        u16(&mut sym, 14, 1);
        elf.extend_from_slice(&sym);
    }
    let shstr = elf.len() as u32;
    elf.extend_from_slice(section_names);
    elf.resize(elf.len().next_multiple_of(4), 0);
    let section_headers = elf.len() as u32;
    u32(&mut elf, 32, section_headers);
    elf.extend_from_slice(&[0; 40]);
    for (name, ty, flags, address, at, size, link, info, align, entsize) in [
        (".text", 1, 6, ROOT, text, text_bytes.len() as u32, 0, 0, 4, 0),
        (".strtab", 3, 0, 0, strtab, strings.len() as u32, 0, 0, 1, 0),
        (".symtab", 2, 0, 0, symtab, shstr - symtab, 2, 4, 4, 16),
        (".shstrtab", 3, 0, 0, shstr, section_names.len() as u32, 0, 0, 1, 0),
    ] {
        let mut section = [0; 40];
        for (i, n) in [offset(section_names, name), ty, flags, address, at, size, link, info, align, entsize].into_iter().enumerate() {
            u32(&mut section, i * 4, n);
        }
        elf.extend_from_slice(&section);
    }
    let mut rom = vec![0; 0x100];
    rom.extend_from_slice(text_bytes);
    fs::write(dir.join("pokeemerald.elf"), elf).expect("write fixture ELF");
    fs::write(dir.join("pokeemerald.gba"), &rom).expect("write fixture cartridge");
    rom
}

fn cartridge_fixture_fingerprint(dir: &Path, rom: &[u8]) -> Result<String, String> {
    let bytes = fs::read(dir.join("pokeemerald.elf")).map_err(|e| e.to_string())?;
    let elf = gba_image::parse_elf(&bytes)?;
    let cartridge = gba_image::ExecutableRom::new(&elf, rom)?;
    let map = ir_analysis::view::ExecutableMap::new(cartridge.image_bytes(), cartridge.code_windows())?;
    Ok(map.fingerprint())
}

#[test]
fn check_project_preserves_non_abi_return_register_writes() -> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    // Thumb-1 low-register move (lsls r0,r2,#0); movs r2,#5; bx lr.
    let rom = cartridge_fixture_with_code(&dir.0, &[0x10, 0x00, 0x05, 0x22, 0x70, 0x47], &[0x70, 0x47, 0, 0]);
    fs::write(dir.0.join("manifest.json"), serde_json::json!({
        "version": 1, "sha1": arch_common::image_sha1(&rom).iter().map(|b| format!("{b:02x}")).collect::<String>(),
        "isa": "gba", "abi": "aapcs",
    }).to_string())?;
    let base = ["check", "--real", "--checkout", dir.path(), "--symbol", "arbitrary_root",
        "--project", dir.path(), "--format", "json", "--assert"];
    for (predicate, code, verdict) in [("return:r2 == r0", 1, "refuted"), ("return:r2 == 5", 0, "proved")] {
        let out = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(base).arg(predicate).output()?;
        assert_eq!(out.status.code(), Some(code), "{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        let result: Value = serde_json::from_slice(&out.stdout)?;
        assert_eq!(result["observations"][0]["verdict"], verdict, "{result}");
    }
    Ok(())
}

#[test]
fn check_project_observes_volatile_outputs_of_a_substituted_receipt() -> Result<(), Box<dyn std::error::Error>> {
    use ir_core::ast::{Op, RegId, Term};
    use arch_gba::AAPCS;
    use ir_analysis::project::{RegisterBinding, SummaryBus, SummaryContract, SummaryFootprint, SummaryStack, Verification, VerifiedSummary};
    use serde_json::json;

    let dir = TestDir::new();
    // Save entry r2 in r5, set r2 to 9, then branch on the saved value after
    // the call. The branch and the merged return must both observe r2 = 5.
    let caller = [
        0x74, 0x46, // mov r4,lr
        0x15, 0x00, // lsls r5,r2,#0
        0x09, 0x22, // movs r2,#9
        0x07, 0x23, // movs r3,#7
        0x00, 0xf0, 0x06, 0xf8, // bl odd_load
        0x00, 0x2d, // cmp r5,#0
        0x00, 0xd0, // beq merged return
        0x01, 0x26, // movs r6,#1
        0x20, 0x47, // bx r4
    ];
    // lsls r0,r2,#0; movs r2,#5; bx lr
    let callee = [0x10, 0x00, 0x05, 0x22, 0x70, 0x47];
    let rom = cartridge_fixture_with_code(&dir.0, &caller, &callee);
    let offset = 0x104 + caller.len();
    let entry = ir_analysis::Pc(arch_gba::THUMB.0, 0x0800_0000 + offset as u64);
    let spec = "fn @copy(%x: bv32) -> bv32 { entry: ret %x }";
    let receipt = VerifiedSummary::seal(entry, &rom, &rom[offset..], "specs/copy.ir".into(), spec, SummaryContract {
        domain: "r0 result".into(), test_domain: "fixture".into(),
        parameters: vec![RegisterBinding { register: 2, width: 32 }],
        results: vec![RegisterBinding { register: 0, width: 32 }],
        preserved: AAPCS.callee_saved.iter().map(|reg| reg.0).chain([1]).collect(),
        clobbers: vec![2, 16, 17], preconditions: vec![], stack: SummaryStack::None, bus: SummaryBus::Gba,
    }, Verification::ExactSmtUnsat, SummaryFootprint { register_reads: vec![2], register_writes: vec![0, 2, 16, 17],
        ..Default::default() }, &AAPCS)?.with_executable_map(cartridge_fixture_fingerprint(&dir.0, &rom)?)?;
    fs::create_dir_all(dir.0.join("facts/specs"))?;
    fs::write(dir.0.join("manifest.json"), serde_json::to_vec(&json!({
        "version": 1, "sha1": receipt.image_sha1, "isa": "gba", "abi": AAPCS.name,
    }))?)?;
    fs::write(dir.0.join("facts/specs/copy.ir"), spec)?;
    fs::write(dir.0.join("facts/summaries.jsonl"), serde_json::to_vec(&receipt)?)?;

    let base = ["check", "--real", "--checkout", dir.path(), "--symbol", "arbitrary_root", "--format", "json"];
    for mode in [
        &["--project", dir.path()][..],
        &["--callee-summary", dir.path(), "--private-stack"],
        &["--callee-summary", dir.path(), "--ram"],
    ] {
        let listing = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(base).args(mode).arg("--emit-ir").output()?;
        assert!(listing.status.success(), "{}", String::from_utf8_lossy(&listing.stdout));
        let listing: Value = serde_json::from_slice(&listing.stdout)?;
        let text = listing["report"].as_str().ok_or("missing report")?;
        let start = text.find("\nfn ").ok_or("missing emitted function")? + 1;
        let end = start + text[start..].find("\n}").ok_or("missing function end")? + 2;
        let body = ir_core::text::parse(&text[start..end])?;
        let branch = body.blocks.iter().position(|b| matches!(b.term, Term::BranchIf { .. }))
            .ok_or_else(|| format!("missing post-call branch: {text}"))?;
        let saved = body.blocks[0].insts.iter().find(|i| matches!(i.op, Op::ReadReg(RegId(2), _)))
            .ok_or("missing entry r2 read")?.results[0].id.0;
        let predicate = format!("bb{branch}:r2 == %{saved}");
        let out = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(base).args(mode)
            .args(["--assert", "return:r2 == 9", "--assert", "return:r0 == 9", "--assert", &predicate]).output()?;
        assert_eq!(out.status.code(), Some(2), "{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        let result: Value = serde_json::from_slice(&out.stdout)?;
        assert_eq!(result["receipt_applications"][0]["entry"], serde_json::to_value(entry)?, "{result}");
        assert_eq!(result["observations"][0]["verdict"], "refuted", "{result}");
        assert_eq!(result["observations"][0]["witness"]["values"], json!(["0x5"]), "{result}");
        assert_eq!(result["observations"][1]["verdict"], "unknown", "{result}");
        assert_eq!(result["observations"][1]["lifted_cfg_verdict"], "proved", "{result}");
        let branch = &result["observations"][2];
        assert_eq!(branch["verdict"], "refuted", "{result}");
        let witness = &branch["witness"];
        let entry_r2 = witness["registers"].as_array().and_then(|regs| regs.iter().find(|pair| pair[0] == 2))
            .ok_or("counterexample omitted entry r2")?;
        assert_eq!(witness["values"], json!(["0x5", entry_r2[1]]), "{result}");
        assert_ne!(entry_r2[1], "0x5", "{result}");

        let out = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(base).args(mode)
            .args(["--assert", "return:r3 == 7"]).output()?;
        assert_eq!(out.status.code(), Some(2), "{}\n{}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
        let result: Value = serde_json::from_slice(&out.stdout)?;
        assert_eq!(result["observations"][0]["verdict"], "unknown", "{result}");
    }
    let request = |name, query| serde_json::json!({"jsonrpc":"2.0","id":name,"method":"tools/call",
        "params":{"name":name,"arguments":{"target":"arbitrary_root","query":query}}});
    let mut child = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["mcp","--real",dir.path(),"--project",dir.path()])
        .stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).spawn()?;
    use std::io::{BufRead, BufReader, Write};
    let mut input = child.stdin.take().ok_or("MCP stdin")?;
    let mut output = BufReader::new(child.stdout.take().ok_or("MCP stdout")?);
    let read = |output: &mut BufReader<_>| -> Result<Value, Box<dyn std::error::Error>> {
        let mut line = String::new();
        output.read_line(&mut line)?;
        Ok(serde_json::from_str(&line)?)
    };
    writeln!(input, "{}", json!({"jsonrpc":"2.0","id":"ready","method":"ping"}))?;
    assert_eq!(read(&mut output)?["id"], "ready");
    // The active receipt is a startup capability, not a path re-opened on the first or later request.
    fs::remove_dir_all(dir.0.join("facts"))?;
    fs::remove_file(dir.0.join("manifest.json"))?;
    let mut checks: Vec<Value> = Vec::new();
    for (name, query) in [
        ("check_bounds", "return:r0"), ("check_assert", "return:r2 == 9"), ("check_depends_on", "return:r0:r3"),
    ] {
        writeln!(input, "{}", request(name, query))?;
        let response = read(&mut output)?;
        assert_eq!(response["result"]["isError"], false, "{response}");
        let tool: Value = serde_json::from_str(response["result"]["content"][0]["text"].as_str().ok_or("tool text")?)?;
        checks.push(serde_json::from_str(tool["output"].as_str().ok_or("tool output")?)?);
    }
    drop(input);
    assert!(child.wait()?.success());
    let [bounds, assertion, dependence] = checks.as_slice() else { return Err("expected three MCP check results".into()); };
    assert_eq!(bounds["receipt_applications"][0]["entry"], serde_json::to_value(entry)?);
    assert_eq!(bounds["observations"][0]["verdict"], "unknown", "{bounds}");
    assert_eq!(bounds["observations"][0]["lifted_cfg_verdict"], "complete_bounds", "{bounds}");
    assert_eq!(bounds["observations"][0]["lifted_cfg_outer"]["unsigned"], json!([9,9]));
    assert_eq!(assertion["observations"][0]["replayed"], true, "{assertion}");
    assert_eq!(assertion["observations"][0]["witness"]["values"], json!(["0x5"]));
    assert_eq!(dependence["observations"][0]["verdict"], "unknown", "{dependence}");
    assert_eq!(dependence["observations"][0]["lifted_cfg_verdict"], "independent", "{dependence}");
    Ok(())
}

#[test]
fn shadowed_receipts_are_filtered_before_cli_and_mcp_bind_the_project() -> Result<(), Box<dyn std::error::Error>> {
    use arch_gba::AAPCS;
    use ir_analysis::project::{RegisterBinding, SummaryBus, SummaryContract, SummaryFootprint, SummaryStack, Verification, VerifiedSummary};

    let dir = TestDir::new();
    let caller = [0x00, 0xf0, 0x04, 0xf8, 0xfe, 0xe7, 0xc0, 0x46]; // bl LOAD; b .; nop
    let rom = cartridge_fixture_with_code(&dir.0, &caller, &[0x05, 0x20, 0x70, 0x47]); // movs r0,#5; bx lr
    let fingerprint = cartridge_fixture_fingerprint(&dir.0, &rom)?;
    let entry = ir_analysis::Pc(1, u64::from(LOAD));
    let spec = "fn @constant() -> bv32 { entry: ret 5:bv32 }";
    let seal = |body: &[u8]| VerifiedSummary::seal(entry, &rom, body, "specs/constant.ir".into(), spec, SummaryContract {
        domain: "constant result".into(), test_domain: "fixture".into(), parameters: vec![],
        results: vec![RegisterBinding { register: 0, width: 32 }],
        preserved: AAPCS.callee_saved.iter().map(|reg| reg.0).collect(),
        clobbers: vec![16, 17], preconditions: vec![], stack: SummaryStack::None, bus: SummaryBus::Gba,
    }, Verification::ExactSmtUnsat, SummaryFootprint { register_writes: vec![0, 16, 17], ..Default::default() }, &AAPCS)?
        .with_executable_map(fingerprint.clone());
    let receipt = seal(&rom[0x10c..0x110])?;
    fs::create_dir_all(dir.0.join("facts/specs"))?;
    fs::write(dir.0.join("manifest.json"), serde_json::json!({
        "version": 1, "sha1": receipt.image_sha1, "isa": "gba", "abi": "aapcs",
        "contracts": ["declared-callee-contracts"],
    }).to_string())?;
    fs::write(dir.0.join("facts/contracts.jsonl"), serde_json::json!({
        "address": entry, "evidence": "separate human declaration", "reads": [], "writes": [],
        "memory_reads": "none", "memory_writes": "none",
    }).to_string())?;
    fs::write(dir.0.join("facts/specs/constant.ir"), spec)?;
    let receipts = dir.0.join("facts/summaries.jsonl");
    fs::write(&receipts, serde_json::to_string(&receipt)?)?;
    let check_args = ["check", "--real", "--checkout", dir.path(), "--symbol", "arbitrary_root",
        "--project", dir.path(), "--reach", "bb0", "--format", "json"];
    let check = custom_ir(&check_args)?;
    let row: Value = serde_json::from_slice(&check)?;
    assert_eq!(row["contract"]["callee_summary"], false, "{row}");

    // Keep the correct image hash and extent, but seal against a different range.
    fs::write(&receipts, serde_json::to_string(&seal(&rom[0x108..0x10c])?)?)?;
    let invalid_shadowed_check = custom_ir(&check_args)?;
    assert_eq!(check, invalid_shadowed_check);

    let why_bytes = custom_ir(&["why", "--real", "--checkout", dir.path(), "--symbol", "arbitrary_root",
        "--project", dir.path(), "--l3-projection", "--format", "json"])?;
    let why: Value = serde_json::from_slice(&why_bytes)?;
    let calls = why["observations"].as_array().ok_or("missing L3 explanation")?;
    assert_eq!(calls.len(), 2, "{why}");
    assert!(calls.iter().all(|row| row["decision"] == "refused" && row["receipt"].is_null()), "{why}");

    let mut mcp = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["mcp", "--real", dir.path(), "--project", dir.path()])
        .stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).stderr(std::process::Stdio::piped()).spawn()?;
    {
        use std::io::Write;
        let mut input = mcp.stdin.take().ok_or("MCP stdin")?;
        for (id, name, arguments) in [
            (1, "explain_why", json!({"target":"arbitrary_root","kind":"l3_projection","format":"json"})),
            (2, "check_reach", json!({"target":"arbitrary_root","query":"bb0","format":"json"})),
        ] {
            writeln!(input, "{}", json!({"jsonrpc":"2.0","id":id,"method":"tools/call","params":{"name":name,"arguments":arguments}}))?;
        }
    }
    let reply = mcp.wait_with_output()?;
    assert!(reply.status.success(), "{}", String::from_utf8_lossy(&reply.stderr));
    let replies = rows(&reply.stdout);
    assert_eq!(replies.len(), 2, "{replies:?}");
    for (reply, expected) in replies.iter().zip([why_bytes, invalid_shadowed_check]) {
        let result = &reply["result"];
        assert_eq!(result["isError"], false, "{reply}");
        let body: Value = serde_json::from_str(result["content"][0]["text"].as_str().ok_or("MCP text")?)?;
        assert_eq!(body["output"].as_str().ok_or("MCP output")?.as_bytes(), expected);
    }
    fs::remove_file(dir.0.join("facts/contracts.jsonl"))?;
    let error = custom_ir(&check_args).expect_err("an unshadowed receipt still binds its exact target");
    assert!(error.contains("summary target SHA-1 mismatch"), "{error}");

    let l3 = ["why", "--real", "--checkout", dir.path(), "--symbol", "arbitrary_root",
        "--project", dir.path(), "--l3-projection", "--format", "json"];
    fs::write(&receipts, serde_json::to_string(&receipt)?)?;
    let report: Value = serde_json::from_slice(&custom_ir(&l3)?)?;
    assert!(report["observations"].as_array().ok_or("missing L3 explanation")?
        .iter().any(|row| row["decision"] == "eligible"), "{report}");
    let mismatched = receipt.with_executable_map("0".repeat(40))?;
    fs::write(&receipts, serde_json::to_string(&mismatched)?)?;
    let error = custom_ir(&l3).expect_err("L3 should reject a receipt sealed for a different map");
    assert!(error.contains("different executable mapping"), "{error}");
    Ok(())
}

#[test]
fn why_reports_a_machine_reentry_source_after_receipt_projection() -> Result<(), Box<dyn std::error::Error>> {
    // Cover both an explicit re-entry edge and a visit erased by substitution.
    check_reentry_diagnostic(false)?;
    check_reentry_diagnostic(true)
}

fn check_reentry_diagnostic(helper_reenters: bool) -> Result<(), Box<dyn std::error::Error>> {
    use arch_gba::AAPCS;
    use ir_analysis::project::{RegisterBinding, SummaryBus, SummaryContract, SummaryFootprint, SummaryStack, Verification, VerifiedSummary};

    let dir = TestDir::new();
    let caller: &[u8] = if helper_reenters {
        &[0x00, 0x29, 0x02, 0xd0, 0x00, 0xf0, 0x05, 0xf8, 0xfe, 0xe7,
          0x01, 0x30, 0x70, 0x47] // cmp r1,#0; beq suffix; bl helper; b .; suffix: adds r0,#1; bx lr
    } else { &[
        0x00, 0xf0, 0x06, 0xf8, // bl unconditionally summarized helper
        0x01, 0x30, // adds r0,#1, also the local call target
        0xff, 0xf7, 0xfd, 0xff, // bl -6 (0x08000104)
        0xfe, 0xe7, // b .
    ] };
    let helper = if helper_reenters {
        [0x04, 0x20, 0xf9, 0xe7] // movs r0,#4; b caller+10, which returns 5
    } else { [0x05, 0x20, 0x70, 0x47] };
    let rom = cartridge_fixture_with_code(&dir.0, caller, &helper);
    let entry = ir_analysis::Pc(1, u64::from(ROOT) + caller.len() as u64 + 4);
    let fingerprint = cartridge_fixture_fingerprint(&dir.0, &rom)?;
    let spec = "fn @constant() -> bv32 { entry: ret 5:bv32 }";
    let helper_offset = usize::try_from(entry.1 - gba_image::ROM)?;
    let receipt = VerifiedSummary::seal(entry, &rom, &rom[helper_offset..helper_offset + helper.len()], "specs/constant.ir".into(), spec, SummaryContract {
        domain: "constant result".into(), test_domain: "fixture".into(), parameters: vec![],
        results: vec![RegisterBinding { register: 0, width: 32 }],
        preserved: AAPCS.callee_saved.iter().map(|reg| reg.0).collect(),
        clobbers: vec![16, 17], preconditions: vec![], stack: SummaryStack::None, bus: SummaryBus::Gba,
    }, Verification::ExactSmtUnsat, SummaryFootprint { register_writes: vec![0, 16, 17], ..Default::default() }, &AAPCS)?
        .with_executable_map(fingerprint)?;
    fs::create_dir_all(dir.0.join("facts/specs"))?;
    fs::write(dir.0.join("manifest.json"), json!({"version":1,"sha1":receipt.image_sha1,"isa":"gba","abi":"aapcs"}).to_string())?;
    fs::write(dir.0.join("facts/specs/constant.ir"), spec)?;
    fs::write(dir.0.join("facts/summaries.jsonl"), serde_json::to_string(&receipt)?)?;
    let args = ["why", "--real", "--checkout", dir.path(), "--symbol", "arbitrary_root",
        "--private-stack", "--bounds", if helper_reenters { "0x800010c:r0" } else { "0x8000106:r0" }, "--format", "json"];
    let plain: Value = serde_json::from_slice(&custom_ir(&args)?)?;
    let projected: Value = serde_json::from_slice(&custom_ir(&[args.as_slice(), &["--project", dir.path()]].concat())?)?;
    assert_eq!(projected["contract"]["scalar_receipt_projection"], true, "{projected}");
    if helper_reenters {
        let row = &projected["observations"][0];
        assert_eq!(projected["contract"]["open_cfg_reason"], "substituted receipt does not rule out re-entry", "{projected}");
        assert_eq!(row["decision"], "open_cfg", "{projected}");
        assert!(row["outer"].is_null() && row["lifted_cfg_outer"].is_object(), "{projected}");
        return Ok(());
    }
    assert_ne!(plain["observations"][0]["block"], projected["observations"][0]["block"], "{plain}\n{projected}");
    for report in [plain, projected] {
        assert_eq!(report["contract"]["open_cfg_at"], json!([1,0x08000106]), "{report}");
        assert_eq!(report["contract"]["open_cfg_target"], json!([1,0x08000104]), "{report}");
        assert_eq!(report["observations"][0]["decision"], "open_cfg", "{report}");
    }
    Ok(())
}

#[test]
fn cold_queries_resolve_hardware_on_the_stored_isa_without_a_rom() -> Result<(), String> {
    let dir = TestDir::new();
    let rom_path = dir.0.join("keys.gba");
    let index = dir.0.join("keys.index");
    let mut rom = vec![0; 0x100];
    // ldr r0, [pc, #4]; ldrh r0, [r0]; bx lr; padding; .word REG_KEYINPUT
    rom.extend([1, 0x48, 0, 0x88, 0x70, 0x47, 0, 0, 0x30, 1, 0, 4]);
    fs::write(&rom_path, rom).map_err(|e| e.to_string())?;
    let live = String::from_utf8(run(&["--rom", rom_path.to_str().ok_or("non-UTF8 ROM")?, "--entry", "08000100",
        "--thumb", "--format", "brief"])?).map_err(|e| e.to_string())?;
    assert!(live.lines().any(|line| line.contains("0x4000130:bv16") && line.contains("KEYINPUT")), "{live}");
    let file = index.to_str().ok_or("non-UTF8 index")?;
    run(&["--rom", rom_path.to_str().ok_or("non-UTF8 ROM")?, "--entry", "08000100", "--thumb",
        "--index-all", "--index-out", file])?;
    fs::remove_file(rom_path).map_err(|e| e.to_string())?;
    for (flag, selector) in [("--who-touches", "KEYINPUT..KEYCNT"), ("--global-struct", "KEYINPUT"), ("--top-globals", "10")] {
        let text = String::from_utf8(run(&["--query-index", file, flag, selector])?).map_err(|e| e.to_string())?;
        assert!(text.contains("KEYINPUT"), "{text}");
    }
    let query = |direction| String::from_utf8(run(&["--query-index", file, "--who-touches",
        "0x04000130..0x04000132", direction, "--witness-limit", "1"])?).map_err(|e| e.to_string());
    let reads = query("--reads-only")?;
    assert!(reads.contains("8000102"), "{reads}");
    assert!(!query("--writes-only")?.contains("8000102"));
    Ok(())
}

#[test]
fn elf_arbitrary_symbols_entries_modes_and_callees() -> Result<(), String> {
    let dir = TestDir::new();
    cartridge_fixture(&dir.0);
    let out = rows(&run(&[
        "--real", "--checkout", dir.path(), "--format", "dossier", "--symbol", "arbitrary_root",
        "--symbol", "arbitrary_root", "--entry", "0x08000101", "--thumb",
    ])?);
    let names: Vec<_> = out.iter().filter(|r| r["kind"] == "function").map(|r| r["name"].as_str().expect("function name")).collect();
    assert_eq!(names, ["arbitrary_root", "odd_load"]);
    let mappings = out[0]["image"]["mappings"].as_array().expect("image mappings");
    assert_eq!(mappings.len(), 1);
    assert_eq!(mappings[0]["guest_start"]["pc"], "0x8000000");
    for (flag, value, reason) in [
        ("--symbol", "pool_name", "not mapped executable"),
        ("--entry", "08000108", "not in an executable ELF"),
        ("--entry", "08000102/ctx0", "misaligned"),
        ("--entry", "08000102/ctx2", "invalid"),
    ] {
        let args = ["--real", "--checkout", dir.path(), flag, value];
        let error = run(&args).expect_err("invalid ELF entry");
        assert!(error.contains(reason), "{args:?}: {error}");
    }
    for (pc, mode) in [("08000102", "--arm"), ("08000100/ctx1", "--arm"), ("08000100/ctx0", "--thumb")] {
        let error = run(&["--real", "--checkout", dir.path(), "--entry", pc, mode]).expect_err("incompatible GBA mode");
        assert!(error.contains("misaligned") || error.contains("conflicting instruction context"), "{error}");
    }
    let entry = rows(&run(&["--dossier", "--real", "--checkout", dir.path(), "--entry", "800010c", "--max-functions", "1"])?);
    assert!(entry.iter().any(|r| r["kind"] == "function" && r["name"] == "odd_load"));
    let limited = rows(&run(&["--real", "--checkout", dir.path(), "--dossier", "--symbol", "arbitrary_root", "--max-functions", "1"])?);
    assert!(limited.iter().any(|r| r["kind"] == "diagnostic" && r["code"] == "function_limit"));
    let brief = String::from_utf8(run(&["--real", "--checkout", dir.path(), "--format", "brief", "--symbol",
        "arbitrary_root", "--max-functions", "1"])?).map_err(|e| e.to_string())?;
    assert!(brief.lines().any(|line| line.starts_with("  target 0x800010c/1 \"odd_load\" (body unavailable):")
        && line.contains("direct-call") && line.contains("0x8000100/1 \"arbitrary_root\"")), "{brief}");
    let raw = dir.0.join("pokeemerald.gba");
    let raw = rows(&run(&["--rom", raw.to_str().ok_or("non-UTF-8 path")?, "--entry", "8000100", "--thumb", "--dossier"])?);
    assert_eq!(raw.iter().filter(|r| r["kind"] == "function").count(), 2);
    assert!(raw.iter().any(|r| r["kind"] == "function" && r["function"]["pc"] == "0x800010c"));
    Ok(())
}

#[test]
fn elf_index_still_answers_calls_without_the_rom_or_elf() -> Result<(),String> {
    use ir_index::{CallEdge, Index};
use ir_analysis::Pc;

    let dir = TestDir::new();
    cartridge_fixture(&dir.0);
    let index = dir.0.join("fixture.index");
    let path = index.to_str().ok_or("non-UTF8 path")?;
    let args = ["--real", "--checkout", dir.path(), "--index-all", "--index-out", path];
    run(&args)?;
    let first = fs::read(&index).map_err(|e| e.to_string())?;
    run(&args)?;
    assert_eq!(first, fs::read(&index).map_err(|e| e.to_string())?);
    let mut snapshot = Index::read(first.as_slice())?;
    let root = snapshot.functions.iter_mut().find(|f| f.name == "arbitrary_root").ok_or("missing index root")?;
    let branch = Pc(root.entry.0, root.entry.1 + 8);
    root.calls.push(CallEdge { target: branch, source: root.entry, kind: ir_index::EdgeKind::StaticLocal, reads: None, location: None, args: Vec::new() });
    snapshot.write(fs::File::create(&index).map_err(|e| e.to_string())?)?;
    fs::remove_file(dir.0.join("pokeemerald.gba")).map_err(|e|e.to_string())?;
    fs::remove_file(dir.0.join("pokeemerald.elf")).map_err(|e|e.to_string())?;
    let callers=String::from_utf8(run(&["--query-index",path,"--callers","odd_load"])?).map_err(|e|e.to_string())?;
    assert!(callers.contains("arbitrary_root"), "{callers}");
    let callees=String::from_utf8(run(&["--query-index",path,"--callees","arbitrary_root"])?).map_err(|e|e.to_string())?;
    assert!(callees.contains("odd_load"), "{callees}");
    let branch = branch.to_string();
    assert!(callees.contains("1 non-call transfer") && !callees.contains(&branch), "{callees}");
    let expanded = String::from_utf8(run(&["--query-index", path, "--callees", "arbitrary_root", "--include-local"])?)
        .map_err(|e| e.to_string())?;
    assert!(expanded.lines().any(|line| line.contains(&branch) && line.contains("not a call")), "{expanded}");
    let mut broken = first;
    *broken.last_mut().ok_or("empty snapshot")? ^= 1;
    fs::write(&index, broken).map_err(|e| e.to_string())?;
    assert!(run(&["--query-index",path,"--stats"]).is_err(), "damaged gzip trailer accepted");
    Ok(())
}

#[test]
fn live_index_enriches_unavailable_direct_callees_without_replacing_live_ir() -> Result<(), String> {
    use arch_gba::THUMB;
    use ir_index::{Access, Index};
use ir_analysis::Pc;

    let dir = TestDir::new();
    cartridge_fixture(&dir.0);
    let file = dir.0.join("live.index");
    let path = file.to_str().ok_or("non-UTF8 path")?;
    run(&["--real", "--checkout", dir.path(), "--index-all", "--index-out", path, "--index-private-stack-values"])?;
    let mut snapshot = Index::read(fs::read(&file).map_err(|e| e.to_string())?.as_slice())?;
    let entry = Pc(THUMB.0, u64::from(LOAD));
    let callee = snapshot.functions.iter_mut().find(|f| f.entry == entry).ok_or("missing fixture callee")?;
    callee.name = "index_load".into();
    callee.unknown_callers = true;
    callee.caller_dead = vec![0];
    callee.preserved = vec![4];
    callee.must_write_regs = vec![1];
    callee.effects.unknown_write = true;
    callee.transitive_globals = ir_index::GlobalFootprint::unknown();
    callee.direct_globals = ir_index::GlobalFootprint::unknown();
    let global = Access { base: 0x0400_012e, offset: 2, width: 16, address_bits: 32, ..Access::default() };
    let cell = Access { base: 0x0200_0004, offset: 8, write: true, cell: true, cell_width: Some(32),
        ..global.clone() };
    callee.accesses = vec![global.clone(), cell.clone(), Access { write: true, ..global }, Access { write: false, ..cell }];
    let save = |index: &Index| index.write(fs::File::create(&file).map_err(|e| e.to_string())?);
    save(&snapshot)?;

    let real = ["--real", "--checkout", dir.path(), "--symbol", "arbitrary_root", "--format", "brief",
        "--max-functions", "1", "--view", "clean", "--verbose"];
    let text = |args: &[&str]| String::from_utf8(run(args)?).map_err(|e| e.to_string());
    let before = text(&real)?;
    let with_index = [&real[..], &["--index", path]].concat();
    let after = text(&with_index)?;
    assert_eq!(text(&with_index)?, after);
    assert_eq!(before.split_once("\nL1 @").map(|(_, l1)| l1), after.split_once("\nL1 @").map(|(_, l1)| l1));
    assert!(after.contains("1 analyzed / 1 discovered functions"), "{after}");
    for evidence in [
        "snapshot view=\"canonical\"", ir_index::whole::PRIVATE_STACK_VALUE_CONTRACT,
        "indexed callee 0x800010c", "\"odd_load\"", "unknown-write", "preserved=[r4]",
        "must-write before read=[r1]", "open world; unknown callers possible", ": [r0]",
        "globals R=1 W=1; through pointer cells R=1 W=1",
        "global 0x4000130:bv16", "KEYINPUT", "pointer-cell 0x2000004:bv32 (referent accesses) R=1 W=1",
    ] {
        assert!(after.contains(evidence), "missing {evidence:?} in {after}");
    }
    assert_eq!(after.matches("indexed callee 0x800010c").count(), 1);

    let rom = dir.0.join("pokeemerald.gba");
    let rom = rom.to_str().ok_or("non-UTF8 path")?;
    let raw = ["--rom", rom, "--thumb", "--entry", "8000100", "--format", "brief",
        "--max-functions", "1", "--index", path];
    let after = text(&raw)?;
    assert!(after.contains("\"index_load\""), "{after}");
    let mut both = raw;
    both[8] = "2";
    let after = text(&both)?;
    assert!(after.contains("2 analyzed / 2 discovered functions") && !after.contains("    indexed callee "), "{after}");

    let mut mismatch = snapshot.clone();
    for f in &mut mismatch.functions {
        f.param_fields.clear();
        f.return_range = None;
        f.caller_ranges = None;
        f.call_observations.clear();
        f.entry_coverage = None;
        f.entry_witness = None;
        f.field_deps.clear();
        f.field_deps_truncated = f.accesses.iter().any(|a| a.write && a.site.is_some());
        f.field_payload_incomplete = false;
        f.method_slots.clear();
        f.delegated_accesses.clear();
        (f.param_fields_truncated, f.method_slots_truncated) = (false, false);
    }
    let header = mismatch.header.clone();
    for (field, value) in [("SHA-1", "0000000000000000000000000000000000000000"), ("ISA", "mips"), ("ABI", "eabi")] {
        match field {
            "SHA-1" => mismatch.header.semantic_contract.sha1 = value.into(),
            "ISA" => mismatch.header.semantic_contract.isa = value.into(),
            _ => mismatch.header.semantic_contract.abi = value.into(),
        }
        save(&mismatch)?;
        let mut out = Vec::new();
        let error = inspect::run_to(with_index.iter().copied().map(str::to_owned), &mut out)
            .expect_err("mismatched snapshot was accepted");
        assert!(out.is_empty() && error.contains(field), "{field}: {error}");
        mismatch.header = header.clone();
    }

    let callee = snapshot.functions.iter_mut().find(|f| f.entry == entry).ok_or("missing fixture callee")?;
    callee.failure = Some("unavailable body".into());
    callee.calls.clear();
    // A failed row may not carry register or field inventories.
    callee.return_range = None;
    callee.caller_ranges = None;
    callee.field_deps.clear();
    callee.field_payload_incomplete = false;
    callee.accesses.clear();
    callee.direct_inputs.clear();
    callee.param_fields.clear();
    callee.method_slots.clear();
    callee.delegated_accesses.clear();
    (callee.param_fields_truncated, callee.method_slots_truncated) = (false, false);
    (callee.returns, callee.returns_mode) = (vec![], None);
    (callee.caller_arguments, callee.caller_arguments_incomplete) = (vec![], false);
    callee.unlisted = Default::default();
    save(&snapshot)?;
    let after = text(&raw)?;
    assert!(after.contains("summary failed") && after.contains("caller-dead outputs unknown"), "{after}");
    assert!(!after.contains("preserved=[r4]") && !after.contains("pointer-cell 0x2000004"));

    let callee = snapshot.functions.iter_mut().find(|f| f.entry == entry).ok_or("missing fixture callee")?;
    callee.entry.0 = arch_gba::ARM.0;
    save(&snapshot)?;
    let after = text(&raw)?;
    assert!(after.contains("not recorded; effects, register facts and caller-dead outputs unknown"), "{after}");
    assert!(!after.contains("index_load") && !after.contains("summary failed"), "{after}");
    Ok(())
}

#[test]
fn live_fixture_index_enriches_multiple_functions_and_rejects_ignored_uses() -> Result<(), String> {
    let dir = TestDir::new();
    let file = dir.0.join("fixture.index");
    let path = file.to_str().ok_or("non-UTF8 path")?;
    run(&["--fixture", "thumb", "--index-all", "--index-out", path])?;
    let args = ["--fixture", "thumb", "--index", path, "--format", "brief", "--max-functions", "2"];
    let output = String::from_utf8(run(&args)?).map_err(|e| e.to_string())?;
    assert!(output.contains("2 analyzed / 2 discovered functions"), "{output}");
    assert!(output.matches("    indexed callee ").count() >= 2, "{output}");
    let root = String::from_utf8(run(&[&args[..], &["--root-only"]].concat())?).map_err(|e| e.to_string())?;
    assert_eq!(root.lines().filter(|line| line.starts_with("L1 @")).count(), 1, "{root}");
    assert!(root.contains("indexed callee "), "{root}");

    for (args, reason) in [
        (&["--index", path, "--fixture", "thumb"][..], "requires --format brief"),
        (&["--index", path, "--fixture", "x86", "--format", "brief"], "requires one GBA fixture"),
        (&["--index", path, "--format", "brief"], "requires one GBA fixture"),
        (&["--index", path, "--hardware", "trace"], "requires --format brief"),
        (&["--index", path, "--query-index", path, "--stats"], "takes no lifting, indexing or display option (--index)"),
        (&["--index", path, "--index-all", "--index-out", path], "--index cannot be combined"),
    ] {
        assert!(run(args).expect_err("ignored live index option").contains(reason), "{args:?}");
    }
    Ok(())
}

#[test]
fn check_uses_a_scoped_receipt_only_under_its_guard_and_checks_target_bytes() -> Result<(), Box<dyn std::error::Error>> {
    use arch_gba::{AAPCS, THUMB};
    use ir_analysis::{Pc, project::*};
    use serde_json::json;
    let dir = TestDir::new();
    let project = dir.0.join("receipts");
    fs::create_dir_all(project.join("facts/specs"))?;
    let spec = "fn @bound(%d: bv32) -> bv32 { entry: ret 1:bv32 }";
    fs::write(project.join("facts/specs/bound.ir"), spec)?;
    let callee = [0x00, 0x20, 0x70, 0x47]; // movs r0, #0; bx lr
    let body = |divisor: Option<u8>| {
        let [lo, hi] = divisor.map_or([0x01, 0x1c], |divisor| [divisor, 0x21]); // adds r1,r0,#0 or movs r1,#divisor
        [0x00, 0xb5, lo, hi, 0x00, 0xf0, 0x05, 0xf8, 0x40, 0x00, 0x08, 0xbc, 0x18, 0x47]
        // push {lr}; assign r1; bl callee; lsls r0,r0,#1; pop {r3}; bx r3
    };
    for (divisor, mismatched) in [(Some(25), false), (Some(3), false), (None, false), (Some(25), true)] {
        let caller = body(divisor);
        let rom = cartridge_fixture_with_code(&dir.0, &caller, &callee);
        let fingerprint = cartridge_fixture_fingerprint(&dir.0, &rom)?;
        let at = usize::try_from(ROOT - 0x0800_0000)? + caller.len() + 4;
        let bytes = if mismatched { &rom[at - 4..at] } else { &rom[at..] };
        let bound = VerifiedSummary::seal_with_readonly(
            Pc(THUMB.0, u64::from(ROOT) + caller.len() as u64 + 4), &rom, bytes, "specs/bound.ir".into(), spec,
            SummaryContract {
                domain: "guarded result".into(), test_domain: "fixture".into(),
                parameters: vec![RegisterBinding { register: 1, width: 32 }],
                results: vec![RegisterBinding { register: 0, width: 32 }],
                preserved: AAPCS.callee_saved.iter().map(|r| r.0).collect(),
                clobbers: vec![arch_gba::N.0, arch_gba::Z.0],
                preconditions: vec![ValuePrecondition { register: 1, width: 32,
                    constraint: ValueConstraint::UnsignedRange { min: 4, max: u32::MAX.into() } }],
                stack: SummaryStack::None, bus: SummaryBus::Gba,
            }, Verification::ExactSmtUnsat,
            SummaryFootprint { register_reads: vec![1], register_writes: vec![0, arch_gba::N.0, arch_gba::Z.0], ..Default::default() },
            &AAPCS, &ir_passes::ReadOnlyImage::new(&[])?,
        )?;
        if divisor == Some(25) && !mismatched {
            use std::{io::Write, process::Stdio};
            fs::write(project.join("manifest.json"), serde_json::to_vec(&json!({
                "version": 1, "sha1": bound.record.image_sha1, "isa": "gba", "abi": AAPCS.name
            }))?)?;
            let receipt = bound.record.clone().with_executable_map(fingerprint.clone())?;
            fs::write(project.join("facts/summaries.jsonl"), serde_json::to_vec(&receipt)?)?;
            let mut mcp = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
                .args(["mcp", "--real", dir.path(), "--project"]).arg(&project)
                .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
            writeln!(mcp.stdin.take().ok_or("MCP stdin")?, "{}", json!({
                "jsonrpc":"2.0","id":1,"method":"tools/call","params":{"name":"check_bounds",
                    "arguments":{"target":"arbitrary_root","query":"return:r0"}}
            }))?;
            let result = mcp.wait_with_output()?;
            assert!(result.status.success(), "{result:?}");
            let reply: Value = serde_json::from_slice(&result.stdout)?;
            assert_eq!(reply["result"]["isError"], false, "{reply}");
            let payload: Value = serde_json::from_str(reply["result"]["content"][0]["text"].as_str().ok_or("MCP text")?)?;
            let check: Value = serde_json::from_str(payload["output"].as_str().ok_or("MCP output")?)?;
            // Startup still binds the check view even when inspection cannot
            // substitute this preconditioned body.
            assert_eq!(check["contract"]["private_stack"], true, "{check}");
            assert_eq!(check["observations"][0]["verdict"], "unknown", "{check}");
            assert_eq!(check["observations"][0]["lifted_cfg_verdict"], "complete_bounds", "{check}");
        }
        let receipt = VerifiedSummary::seal_guarded(bound, GuardedReturnBound { result: 0, divisor: 1, min: 4 })?
            .record.with_executable_map(fingerprint)?;
        fs::write(project.join("manifest.json"), serde_json::to_vec(&json!({
            "version": 1, "sha1": receipt.image_sha1, "isa": "gba", "abi": AAPCS.name
        }))?)?;
        fs::write(project.join("facts/summaries.jsonl"), serde_json::to_vec(&receipt)?)?;
        let outcome = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .args(["check", "--real", "--checkout", dir.path(), "--symbol", "arbitrary_root", "--project"])
            .arg(&project).args(["--bounds", "return:r0", "--format", "json"]).output()?;
        let report: Value = serde_json::from_slice(&outcome.stdout)?;
        if mismatched {
            assert_eq!(outcome.status.code(), Some(2), "{outcome:?}");
            assert!(report["error"].as_str().ok_or("error detail")?.contains("summary target SHA-1 mismatch"), "{report}");
        } else {
            assert_eq!(outcome.status.code(), Some(2), "{report}");
            assert_eq!(report["observations"][0]["evidence_kind"], "inconclusive_open_cfg", "{report}");
            assert_eq!(report["guarded_receipt_calls"].as_array().ok_or("missing guarded calls")?.len(), 1, "{report}");
            assert_eq!(report["view"], "summary_l1", "{report}");
            assert_eq!(report["contract"]["callee_summary"], true, "{report}");
            let header = report["report"].as_str().ok_or("missing text report")?;
            assert!(header.contains("guarded receipt postconditions: 1") && !header.contains("calls stay calls"), "{header}");
            let upper = report["observations"][0]["lifted_cfg_outer"]["unsigned"][1].as_u64().ok_or("missing bound")?;
            if divisor == Some(25) { assert_eq!(upper, 48, "{report}"); }
            else { assert!(upper > 48, "{report}"); }
            assert_eq!(report["observations"][0]["values"], json!([]), "{report}");
        }
    }
    Ok(())
}

#[test]
fn summary_guard_unreachable_only_in_the_lifted_cfg_is_not_discharged() -> Result<(), Box<dyn std::error::Error>> {
    use arch_gba::AAPCS;
    use ir_analysis::project::*;
    use serde_json::json;
    let dir = TestDir::new();
    // The local path proves (x*x & 3) <= 1, but a substituted callee
    // does not rule out re-entry with a different argument.
    let caller = [
        0x74, 0x46, 0x01, 0x00, 0x41, 0x43, // mov r4,lr; movs r1,r0; muls r1,r0
        0x03, 0x22, 0x11, 0x40,             // movs r2,#3; ands r1,r2
        0x00, 0xf0, 0x03, 0xf8, 0x20, 0x47, // bl helper; bx r4
    ];
    let rom = cartridge_fixture_with_code(&dir.0, &caller, &[0x08, 0x00, 0x70, 0x47]);
    let at = 0x104 + caller.len();
    let spec = "fn @copy(%x: bv32) -> bv32 { entry: ret %x }";
    let receipt = VerifiedSummary::seal(ir_analysis::Pc(arch_gba::THUMB.0, 0x0800_0000 + at as u64), &rom, &rom[at..],
        "specs/copy.ir".into(), spec, SummaryContract {
            domain: "low residue".into(), test_domain: "fixture".into(),
            parameters: vec![RegisterBinding { register: 1, width: 32 }],
            results: vec![RegisterBinding { register: 0, width: 32 }],
            preserved: AAPCS.callee_saved.iter().map(|r| r.0).chain([1]).collect(),
            clobbers: vec![arch_gba::N.0, arch_gba::Z.0], stack: SummaryStack::None, bus: SummaryBus::Gba,
            preconditions: vec![ValuePrecondition { register: 1, width: 32,
                constraint: ValueConstraint::UnsignedRange { min: 0, max: 1 } }],
        }, Verification::ExactSmtUnsat,
        SummaryFootprint { register_reads: vec![1], register_writes: vec![0,arch_gba::N.0,arch_gba::Z.0], ..Default::default() }, &AAPCS)?
        .with_executable_map(cartridge_fixture_fingerprint(&dir.0, &rom)?)?;
    fs::create_dir_all(dir.0.join("facts/specs"))?;
    fs::write(dir.0.join("manifest.json"), json!({"version":1,"sha1":receipt.image_sha1,"isa":"gba","abi":AAPCS.name}).to_string())?;
    fs::write(dir.0.join("facts/specs/copy.ir"), spec)?;
    fs::write(dir.0.join("facts/summaries.jsonl"), serde_json::to_vec(&receipt)?)?;
    let out = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args(["check", "--real", "--checkout", dir.path(),
        "--symbol", "arbitrary_root", "--callee-summary", dir.path(), "--private-stack", "--reach", "bb0", "--format", "json"]).output()?;
    let report: Value = serde_json::from_slice(&out.stdout)?;
    assert_eq!(out.status.code(), Some(2), "{report}");
    let guard = &report["guards"][0];
    assert_eq!(guard["status"], "unknown", "{report}");
    assert_eq!(guard["lifted_cfg_status"], "unreachable", "{report}");
    assert!(guard["reason"].as_str().is_some_and(|s| s.contains("open CFG")), "{report}");
    Ok(())
}

#[test]
fn guarded_stack_forwarding_is_an_explicit_index_contract() -> Result<(), String> {
    let dir = TestDir::new();
    cartridge_fixture(&dir.0);
    let file = dir.0.join("snapshot.jsonl");
    let path = file.to_str().ok_or("non-UTF8 path")?;
    for enabled in [false, true] {
        let mut args = vec!["--real", "--checkout", dir.path(), "--index-all", "--index-out", path];
        if enabled { args.push("--index-private-stack-values"); }
        run(&args)?;
        let index = ir_index::Index::read(fs::read(&file).map_err(|e| e.to_string())?.as_slice())?;
        assert_eq!(index.header.contracts.iter().any(|c| c == ir_index::whole::PRIVATE_STACK_VALUE_CONTRACT), enabled);
    }
    Ok(())
}

#[test]
fn offline_project_receipt_replays_its_thumb_machine_return() -> Result<(),String> {
    use arch_common::{Lifter, Window};
    use arch_gba::{AAPCS,Gba,THUMB,LR,SP};
    use ir_analysis::project::{Project,Verification};
    use ir_core::{ast::{Bits,Width},provenance::Address};
    use ir_sat::spec::{BinaryExit, Contract, DifferentialOptions, Verdict, WordInit, differential};
    let path=Path::new(concat!(env!("CARGO_MANIFEST_DIR"),"/../ir-analysis/tests/fixtures/project"));
    let bytes=fs::read(path.join("image.gba")).map_err(|e|e.to_string())?;
    let project=Project::load(path)?;
    let summaries=project.bind_summaries(&bytes,"gba","aapcs",&AAPCS,|at,len| {
        if !project.admits_code(at,len) {return Err("not admitted".into());}
        gba_image::rom_bytes(&bytes,at.pc,len as usize)
    })?;
    let (&at,bound)=summaries.iter().next().ok_or("missing fixture summary")?;
    let code=gba_image::rom_bytes(&bytes,at.pc,bound.record.body_len as usize)?;
    let binary=Gba.lift(Window {address:at,bytes:code})?.function;
    let ret=Address {context:THUMB,pc:0x0800_ff00};
    let c=Contract {
        registers:[(LR,WordInit::Fixed(Bits::from_u64(Width::B32,ret.pc|1))),
            (SP,WordInit::Fixed(Bits::from_u64(Width::B32,0x0300_7f00)))].into(),
        preserved:vec![SP],binary_exit:BinaryExit::Indirect(ret),..Contract::default()
    };
    let Verification::CraneliftDifferential {cases,seed}=bound.record.verification else {return Err("expected differential fixture evidence".into());};
    assert!(matches!(differential(&binary,&bound.spec,&c,DifferentialOptions {cases,seed,block_budget:8})?,
        Verdict::DifferentialPassed {cases:n,..} if n==cases));
    Ok(())
}

#[test]
fn live_project_brief_counts_actual_inline_and_retained_call_sites() -> Result<(), String> {
    use arch_gba::AAPCS;
    use ir_analysis::project::{RegisterBinding, ValueConstraint, ValuePrecondition, VerifiedSummary};

    let dir = TestDir::new();
    let mut rom = vec![0; 0x122];
    rom[0x100..0x106].copy_from_slice(&[0x00, 0xf0, 0x0e, 0xf8, 0xfe, 0xe7]); // bl helper; b .
    rom[0x110..0x116].copy_from_slice(&[0x00, 0xf0, 0x06, 0xf8, 0x00, 0x47]); // bl helper; bx r0
    rom[0x120..].copy_from_slice(&[0x70, 0x47]); // helper: bx lr
    let spec = include_str!("../../ir-analysis/tests/fixtures/project/facts/specs/fixture.ir");
    let receipt: VerifiedSummary = serde_json::from_str(include_str!(
        "../../ir-analysis/tests/fixtures/project/facts/summaries.jsonl"
    )).map_err(|e| e.to_string())?;
    // The test callee is exactly bx lr: it preserves all callee-saved
    // registers without producing any modeled result.
    let mut contract = receipt.contract;
    contract.preserved.extend(AAPCS.callee_saved.iter().map(|reg| reg.0));
    contract.preserved.sort_unstable();
    contract.preserved.dedup();
    let receipt = VerifiedSummary::seal(
        ir_analysis::Pc(1, 0x0800_0120), &rom, &rom[0x120..], receipt.spec, spec,
        contract, receipt.verification, receipt.footprint, &AAPCS,
    )?;
    let manifest = serde_json::json!({
        "version": 1, "sha1": receipt.image_sha1, "isa": "gba", "abi": "aapcs",
        "contracts": ["abi-private-locals", "normal"],
        "code": [{"context": 1, "start": 0x0800_0100, "end": 0x0800_0122}],
    });
    fs::create_dir_all(dir.0.join("facts/specs")).map_err(|e| e.to_string())?;
    let save = |path, text: &str| fs::write(dir.0.join(path), text).map_err(|e| e.to_string());
    save("manifest.json", &manifest.to_string())?;
    save("facts/specs/fixture.ir", spec)?;
    save("facts/summaries.jsonl", &serde_json::to_string(&receipt).map_err(|e| e.to_string())?)?;
    save("facts/annotations.jsonl", &serde_json::json!({
        "type": "fn", "address": [1, 0x0800_0120], "name": "fixture_helper",
    }).to_string())?;
    let image = dir.0.join("projection.gba");
    fs::write(&image, &rom).map_err(|e| e.to_string())?;
    let rom_path = image.to_str().ok_or("non-UTF8 ROM")?;
    let index = dir.0.join("projection.index");
    let index_path = index.to_str().ok_or("non-UTF8 index")?;
    run(&["--rom", rom_path, "--entry", "08000100", "--entry", "08000110", "--thumb",
        "--project", dir.path(), "--index-all", "--index-out", index_path])?;
    let base = ["--rom", rom_path, "--entry", "08000100", "--thumb", "--project", dir.path(),
        "--use-summaries", "--format", "brief", "--index", index_path, "--max-functions"];
    let brief = |more: &[&str]| String::from_utf8(run(&[&base[..], more].concat())?).map_err(|e| e.to_string());
    let mixed = brief(&["2", "--entry", "08000110"])?;
    let target = |text: &str| text.lines().find(|line| line.starts_with("  target 0x8000120/1"))
        .map(str::to_owned).ok_or_else(|| format!("missing discovery target: {text}"));
    let description = target(&mixed)?;
    for evidence in ["\"fixture_helper\" [project]", "body unavailable", "1 inlined", "1 retained"] {
        assert!(description.contains(evidence), "{description}");
    }
    let indexed = "    indexed callee 0x8000120/1";
    assert!(mixed.lines().any(|line| line.starts_with(indexed)), "{mixed}");

    let fully_inlined = brief(&["1"])?;
    let description = target(&fully_inlined)?;
    assert!(description.contains("1 inlined") && description.contains("0 retained"), "{description}");
    assert!(!fully_inlined.lines().any(|line| line.starts_with(indexed)), "{fully_inlined}");

    let guarded_spec = "fn @fixture(%value: bv32) -> () {\nentry:\n    ret\n}\n";
    let mut contract = receipt.contract;
    contract.parameters.push(RegisterBinding { register: 0, width: 32 });
    contract.preconditions.push(ValuePrecondition { register: 0, width: 32, constraint: ValueConstraint::NonZero });
    let mut footprint = receipt.footprint;
    footprint.register_reads.push(0);
    let guarded = VerifiedSummary::seal(
        receipt.entry, &rom, &rom[0x120..], receipt.spec, guarded_spec,
        contract, receipt.verification, footprint, &AAPCS,
    )?;
    save("facts/specs/fixture.ir", guarded_spec)?;
    save("facts/summaries.jsonl", &serde_json::to_string(&guarded).map_err(|e| e.to_string())?)?;
    let guarded = brief(&["1"])?;
    let description = target(&guarded)?;
    for evidence in ["1 inlined", "1 retained", "guard fallback"] {
        assert!(description.contains(evidence), "{description}");
    }
    assert!(guarded.lines().any(|line| line.starts_with(indexed)), "{guarded}");

    // A matched byte receipt no longer describes the selected body once the
    // project declares a replacement, and an older index is still report-only.
    let mut manifest = manifest;
    manifest["contracts"].as_array_mut().ok_or("missing contracts")?.push("declared-callee-contracts".into());
    save("manifest.json", &manifest.to_string())?;
    save("facts/contracts.jsonl", &serde_json::json!({
        "address": receipt.entry, "evidence": "overrides the byte receipt",
        "reads": [], "writes": [], "memory_reads": "none",
        "memory_writes": {"ranges": [{"start": 0x0200_3f00, "end": 0x0200_3f01}]},
    }).to_string())?;
    let declared = brief(&["2"])?;
    assert!(declared.contains("declared-contract via callee 0x8000120/ctx1: overrides the byte receipt")
        && declared.contains("0x2003f00"), "{declared}");
    assert!(target(&declared)?.contains("0 inlined, 1 retained") && !declared.contains(indexed), "{declared}");
    Ok(())
}

#[test]
fn raw_project_exposes_annotations_not_invented_accesses() -> Result<(),String> {
    let project = concat!(env!("CARGO_MANIFEST_DIR"),"/../ir-analysis/tests/fixtures/project");
    let image = format!("{project}/image.gba");
    let dir = TestDir::new();
    let index = dir.0.join("raw.index");
    let path=index.to_str().ok_or("non-UTF8 path")?;
    run(&["--rom",&image,"--project",project,"--index-all","--index-out",path])?;
    let layout=String::from_utf8(run(&["--query-index",path,"--global-struct","02000000"])?)
        .map_err(|e| e.to_string())?;
    let l3 = rows(&run(&["--rom",&image,"--project",project,"--use-summaries","--format","dossier"])?);
    assert_eq!(l3[0]["analyzed_ir"], "l3_conditional_projection");
    assert_eq!(l3[0]["base_ir"], "canonical_discovery_l1");
    for label in ["fixture_state","counter"] {assert!(layout.contains(label),"{layout}");}
    let span=String::from_utf8(run(&["--query-index",path,"--who-touches","02000001..02000004"])?)
        .map_err(|e|e.to_string())?;
    assert!(span.contains("overlay_root") && span.contains("observed direct access"),"{span}");
    let brief=String::from_utf8(run(&["--rom",&image,"--project",project,"--format","brief"])?)
        .map_err(|e|e.to_string())?;
    assert!(brief.contains("overlay_root") && brief.contains("FixtureState"),"{brief}");
    Ok(())
}

#[test]
fn rom_does_not_authorize_an_inferred_indirect_target() -> Result<(), String> {
    // ldr r0, literal; bx r0; readonly Thumb pointer; then a valid Thumb opcode
    // at its destination. The file alone doesn't make that destination code.
    let dir = TestDir::new();
    let path = dir.0.join("raw.gba");
    let mut rom = vec![0; 0x100];
    rom.extend_from_slice(&[
        0x00, 0x48, 0x00, 0x47, 0x09, 0x01, 0x00, 0x08, 0x70, 0x47, 0x00, 0x00,
        // A separate entry: ldr r0, 0x8000114; ldrh r0,[r0]; bx lr; pad; literal.
        0x01, 0x48, 0x00, 0x88, 0x70, 0x47, 0x00, 0x00, 0x30, 0x01, 0x00, 0x04,
    ]);
    fs::write(&path, rom).map_err(|e| e.to_string())?;
    let path = path.to_str().ok_or("non-UTF-8 path")?;
    let out = rows(&run(&["--rom", path, "--thumb", "--entry", "8000101", "--format", "dossier", "--emit-ir"])?);
    // With the entry stack pointer and return address in place, the constant
    // jump is a tail call to an address the decoder refuses: unavailable code.
    let refused = |r: &serde_json::Value| r["target"]["pc"] == "0x8000108";
    assert!(out.iter().any(|r| r["kind"] == "edge" && r["transfer"] == "call" && refused(r)
        && r["target_is_discovered_function_entry"] == false), "{out:?}");
    assert!(out.iter().any(|r| r["kind"] == "diagnostic" && r["code"] == "unavailable" && refused(r)), "{out:?}");
    let ir = row(&out, "annotated_l1")["ir"].as_str().ok_or("missing IR text")?;
    assert!(!ir.contains("@0x8000108/"), "raw pointer target did not authorize a decode: {ir}");
    assert!(run(&["--rom", path, "--thumb", "--entry", "100"]).expect_err("relative entry").contains("absolute Game Pak"));
    assert!(run(&["--rom", path, "--arm", "--entry", "8000101"]).expect_err("wrong mode").contains("Thumb tag"));
    let mmio = rows(&run(&["--rom", path, "--thumb", "--entry", "800010c", "--dossier", "--slice", "mmio"])?);
    assert!(mmio.iter().any(|r| r["kind"] == "mmio_touch" && r["label"] == "KEYINPUT"));
    let seed = mmio.iter().find(|r| r["kind"] == "focus_slice" && r["label"] == "hardware read").ok_or("missing hardware slice")?;
    assert_eq!(seed["direction"], "forward");
    assert_eq!(seed["seed"]["pcs"][0]["pc"], "0x800010e");
    for view in ["guided", "clean"] {
        let selected = rows(&run(&[
            "--rom", path, "--thumb", "--entry", "800010c", "--dossier", "--slice", "mmio",
            "--view", view,
        ])?);
        let seed = selected.iter().find(|r| r["kind"] == "focus_slice" && r["label"] == "hardware read")
            .ok_or("missing transformed-view hardware slice")?;
        assert_eq!(seed["seed"]["pcs"][0]["pc"], "0x800010e");
    }
    Ok(())
}

fn rom_digest(rom: &[u8]) -> String {
    arch_common::image_sha1(rom).iter().map(|byte| format!("{byte:02x}")).collect()
}

fn hardware_load_trace(dir: &Path, rom: &[u8]) -> Result<PathBuf, String> {
    let trace = dir.join("offline.trace");
    let digest = rom_digest(rom);
    // The odd LDRH rotates 0x03fe to 0xfe000003. Replay with an aligned-only
    // model would reject the recorded result even though the static query is opt-in.
    fs::write(&trace, format!("\
mgba-trace 1 gba-le\n\
meta offline {digest} 1 1\n\
initial 3f 04000131 0 0 0 0 0 0 0 0 0 0 0 0 03000080 08000111 0800010c\n\
ram 02000000 00\n\
step 0800010c t 8800\n\
read 2 04000130 03fe\n\
state 3f fe000003 0 0 0 0 0 0 0 0 0 0 0 0 03000080 08000111 0800010e\n\
final 3f fe000003 0 0 0 0 0 0 0 0 0 0 0 0 03000080 08000111 0800010e\n\
endram 02000000 00\n\
end\n")).map_err(|e| e.to_string())?;
    Ok(trace)
}

#[test]
fn hardware_replays_unaligned_access_independently_of_opt_in_query() -> Result<(), String> {
    let dir = TestDir::new();
    let rom = cartridge_fixture(&dir.0);
    let trace = hardware_load_trace(&dir.0, &rom)?;
    let out = rows(&run(&[
        "--hardware", "--checkout", dir.path(), trace.to_str().ok_or("non-UTF-8 trace path")?, "--format", "dossier",
        "--assume-aligned-loads", "--max-functions", "1", "--emit-ir", "--slice", "reg:r0", "--mem2reg",
    ])?);
    let headers: Vec<_> = out.iter().filter(|r| r["kind"] == "header").collect();
    assert_eq!(headers.len(), 2);
    assert!(headers.iter().all(|header| header["analyzed_ir"] == "clean_private_stack_l1"
        && header["contracts"]["private_stack_mem2reg"].is_string()));
    assert_eq!(headers[0]["contracts"]["aligned_dynamic_loads_assumed"], false);
    assert_eq!(headers[1]["contracts"]["aligned_dynamic_loads_assumed"], true);
    for selected in out.split(|r| r["kind"] == "header").skip(1) {
        assert!(selected.iter().any(|r| r["kind"] == "annotated_l1"));
        assert!(selected.iter().any(|r| r["kind"] == "focus_slice"));
    }
    let capture = row(&out, "gba_capture");
    assert_eq!(capture["verification"]["steps"], 1);
    assert_eq!(capture["verification"]["scope"], "recorded_execution_only_not_static_assumptions");
    let bus = row(&out, "gba_cpu_bus");
    assert_eq!(bus["event"]["bus"]["label"], "KEYINPUT");
    assert_eq!(bus["cpu_memory_site"]["aligned_dynamic_loads_assumed"], false);
    assert_eq!(bus["cpu_memory_site"]["ir_view"], "canonical_discovery_l1");
    assert_eq!(bus["cpu_memory_site"]["scope"], "capture_correlation_not_selected_report");
    Ok(())
}

#[test]
fn hardware_text_streams_analysis_and_correlation_to_the_supplied_writer() -> Result<(), String> {
    use std::io::{self, Write};
    use ir_cli::output::CliOutput;

    struct Cutoff { remaining: usize, error: io::ErrorKind }
    impl Write for Cutoff {
        fn write(&mut self, data: &[u8]) -> io::Result<usize> {
            if self.remaining == 0 { return Err(io::Error::new(self.error, "hardware output stopped")); }
            let written = data.len().min(self.remaining);
            self.remaining -= written;
            Ok(written)
        }
        fn flush(&mut self) -> io::Result<()> { Ok(()) }
    }

    let dir = TestDir::new();
    let rom = cartridge_fixture(&dir.0);
    let trace = hardware_load_trace(&dir.0, &rom)?;
    let args = ["--hardware", "--checkout", dir.path(), trace.to_str().ok_or("non-UTF-8 trace path")?,
        "--assume-aligned-loads", "--slice", "reg:r0", "--format", "text"];
    let render_args = || args.iter().copied().map(str::to_owned);
    let text = String::from_utf8(run(&args)?).map_err(|error| error.to_string())?;
    assert!(text.contains("KEYINPUT") && text.contains("Replay does not validate aligned loads"), "{text}");
    for marker in ["Call graph (", "Machine-edge evidence from capture correlation", "Observed CPU hardware bus events"] {
        let remaining = text.find(marker).ok_or_else(|| format!("missing {marker:?} in writer output"))?;
        let mut rejected = Cutoff { remaining, error: io::ErrorKind::PermissionDenied };
        assert_eq!(inspect::run_to(render_args(), &mut rejected).expect_err("writer failed"), "hardware output stopped");
        let broken = Cutoff { remaining, error: io::ErrorKind::BrokenPipe };
        assert_eq!(CliOutput::run(broken, |out| inspect::run_to(render_args(), out)), Ok(()));
    }
    Ok(())
}

#[test]
fn hardware_project_restricts_both_static_reports_but_not_capture_correlation() -> Result<(), String> {
    let dir = TestDir::new();
    let rom = cartridge_fixture(&dir.0);
    let trace = hardware_load_trace(&dir.0, &rom)?;
    let args = ["--hardware", "--checkout", dir.path(), trace.to_str().ok_or("non-UTF-8 trace path")?,
        "--project", dir.path(), "--assume-aligned-loads", "--format", "dossier"];
    let mut manifest = serde_json::json!({
        "version": 1, "sha1": rom_digest(&rom), "isa": "gba", "abi": "aapcs",
        "contracts": ["strict-flat-memory", "normal"],
        "code": [{"context": 1, "start": ROOT, "end": POOL}],
        "memory": [{"kind": "immutable", "start": POOL, "end": LOAD}],
    });
    let save = |manifest: &Value| fs::write(dir.0.join("manifest.json"), manifest.to_string()).map_err(|e| e.to_string());
    save(&manifest)?;
    let output = rows(&run(&args)?);
    let headers: Vec<_> = output.iter().filter(|r| r["kind"] == "header").collect();
    assert_eq!(headers.len(), 2);
    for header in headers {
        assert_eq!(header["discovery_counts"]["functions"], 0);
        assert_eq!(header["image"]["readonly_ranges"], serde_json::json!([{
            "start": format!("{POOL:#x}"), "end_exclusive": format!("{LOAD:#x}"), "byte_len": 4
        }]));
    }
    assert_eq!(row(&output, "gba_cpu_bus")["correlation"], "unique_pc_context_width_direction");
    assert!(run(&[args.as_slice(), &["--mem2reg"]].concat()).expect_err("strict frame forbids promotion").contains("strict flat memory"));
    manifest["contracts"] = serde_json::json!(["precise-faults"]);
    save(&manifest)?;
    assert!(run(&args).expect_err("project requires precise faults").contains("requires precise faults"));
    manifest["contracts"] = serde_json::json!(["normal"]);
    manifest["sha1"] = "0000000000000000000000000000000000000000".into();
    save(&manifest)?;
    assert!(run(&args).expect_err("wrong project image").contains("project SHA-1 mismatch"));
    manifest["sha1"] = rom_digest(&rom).into();
    manifest["isa"] = "x86".into();
    manifest["abi"] = "sysv".into();
    let obj = manifest.as_object_mut().expect("manifest object");
    obj.remove("code");
    obj.remove("memory");
    save(&manifest)?;
    assert!(run(&args).expect_err("wrong project target").contains("project ISA/ABI mismatch"));
    Ok(())
}

#[test]
fn hardware_forwards_matched_index_and_byte_bound_summaries_to_both_views() -> Result<(), String> {
    use arch_gba::{AAPCS, THUMB};
    use ir_index::Index;
use ir_analysis::{Pc, project::VerifiedSummary};

    let dir = TestDir::new();
    // Both halfwords are bx lr; the first returns and the ELF extent is four bytes.
    let rom = cartridge_fixture_with_callee(&dir.0, [0x70, 0x47, 0x70, 0x47]);
    let fingerprint = cartridge_fixture_fingerprint(&dir.0, &rom)?;
    let digest = rom_digest(&rom);
    let trace = dir.0.join("caller.trace");
    // Only the caller is sampled. Neither static report may pull in the
    // unsampled callee body; indexed facts and the byte-bound receipt are separate.
    let regs = "0 0 0 0 0 0 0 0 0 0 0 0 0";
    fs::write(&trace, format!("\
mgba-trace 1 gba-le\n\
meta offline {digest} 1 1\n\
initial 3f {regs} 03000080 08000111 08000100\n\
ram 0300007c 00000000\n\
step 08000100 t b500\n\
write 4 0300007c 08000111\n\
state 3f {regs} 0300007c 08000111 08000102\n\
final 3f {regs} 0300007c 08000111 08000102\n\
endram 0300007c 11010008\n\
end\n")).map_err(|e| e.to_string())?;
    let hardware = ["--hardware", "--checkout", dir.path(), trace.to_str().ok_or("non-UTF-8 trace path")?,
        "--assume-aligned-loads", "--max-functions", "1"];
    let index_file = dir.0.join("hardware.index");
    let path = index_file.to_str().ok_or("non-UTF-8 index path")?;
    run(&["--real", "--checkout", dir.path(), "--index-all", "--index-out", path])?;
    let brief_args = [hardware.as_slice(), &["--format", "brief", "--index", path, "--slice", "site:b0:term", "--slice-only"]].concat();
    let brief = String::from_utf8(run(&brief_args)?).map_err(|error| error.to_string())?;
    for selected in brief.split("Brief \"GBA hardware").skip(1) {
        assert!(selected.contains("indexed callee 0x800010c") && selected.contains("not executable IR"), "{selected}");
    }
    assert_eq!(brief.matches("indexed callee 0x800010c").count(), 2, "{brief}");

    let snapshot = Index::read(fs::read(&index_file).map_err(|e| e.to_string())?.as_slice())?;
    for (field, invalid) in [("SHA-1", "0000000000000000000000000000000000000000"), ("ISA", "mips"), ("ABI", "eabi")] {
        let mut bad = snapshot.clone();
        match field {
            "SHA-1" => bad.header.semantic_contract.sha1 = invalid.into(),
            "ISA" => bad.header.semantic_contract.isa = invalid.into(),
            _ => bad.header.semantic_contract.abi = invalid.into(),
        }
        bad.write(fs::File::create(&index_file).map_err(|e| e.to_string())?)?;
        let mut out = Vec::new();
        let error = inspect::run_to(brief_args.iter().copied().map(str::to_owned), &mut out)
            .expect_err("mismatched hardware index was accepted");
        assert!(out.is_empty() && error.contains(field), "{field}: {error}");
    }

    let spec = include_str!("../../ir-analysis/tests/fixtures/project/facts/specs/fixture.ir");
    let template: VerifiedSummary = serde_json::from_str(include_str!(
        "../../ir-analysis/tests/fixtures/project/facts/summaries.jsonl"
    )).map_err(|e| e.to_string())?;
    let mut contract = template.contract.clone();
    contract.preserved.extend(AAPCS.callee_saved.iter().map(|reg| reg.0));
    contract.preserved.sort_unstable();
    contract.preserved.dedup();
    let seal = |bytes| VerifiedSummary::seal(Pc(THUMB.0, u64::from(LOAD)), &rom, bytes, template.spec.clone(), spec,
        contract.clone(), template.verification.clone(), template.footprint.clone(), &AAPCS)?
        .with_executable_map(fingerprint.clone());
    let manifest = serde_json::json!({
        "version": 1, "sha1": digest, "isa": "gba", "abi": "aapcs",
        "contracts": ["abi-private-locals", "normal"],
        "code": [{"context": THUMB.0, "start": ROOT, "end": LOAD + 4}],
    });
    fs::create_dir_all(dir.0.join("facts/specs")).map_err(|e| e.to_string())?;
    let save = |path, text: &str| fs::write(dir.0.join(path), text).map_err(|e| e.to_string());
    save("manifest.json", &manifest.to_string())?;
    save("facts/specs/fixture.ir", spec)?;
    let save_receipt = |receipt: &VerifiedSummary| {
        save("facts/summaries.jsonl", &serde_json::to_string(receipt).map_err(|e| e.to_string())?)
    };
    let receipt = seal(&rom[0x10c..])?;
    save_receipt(&receipt)?;
    let project_args = [hardware.as_slice(), &["--project", dir.path(), "--use-summaries", "--format", "dossier"]].concat();
    let dossier = rows(&run(&project_args)?);
    let headers: Vec<_> = dossier.iter().filter(|record| record["kind"] == "header").collect();
    assert_eq!(headers.len(), 2);
    for (header, aligned) in headers.into_iter().zip([false, true]) {
        assert_eq!(header["contracts"]["aligned_dynamic_loads_assumed"], aligned);
        assert_eq!(header["discovery_counts"]["functions"], 1);
        assert_eq!(header["analyzed_ir"], "l3_conditional_projection");
        assert_eq!(header["l3_callees"][0]["receipt"]["body_sha1"], receipt.body_sha1);
        assert!(header["l3_projection_contract"].is_string());
    }
    for (wrong_body, diagnostic) in [(&rom[0x100..0x104], "summary target SHA-1 mismatch"),
        (&rom[0x10c..0x10e], "summary extent does not match executable ELF function")] {
        save_receipt(&seal(wrong_body)?)?;
        assert!(run(&project_args).expect_err("invalid summary project").contains(diagnostic), "{diagnostic}");
    }
    Ok(())
}

#[test]
fn ir_json_is_deterministic_and_preserves_defs_uses_and_provenance() -> Result<(), Box<dyn std::error::Error>> {
    let args = ["--fixture", "thumb", "--format", "ir-json", "--root-only"];
    let bytes = run(&args)?;
    let ir: Value = serde_json::from_slice(&bytes)?;
    assert_eq!(serde_json::from_slice::<Value>(&serde_json::to_vec(&ir)?)?, ir);
    assert_eq!(run(&args)?, bytes);
    assert_eq!(ir["ir_json_version"], 1);
    assert_eq!(ir["contracts"]["view"], "Canonical");
    let functions = ir["functions"].as_array().ok_or("missing functions")?;
    let mut use_count = 0;
    let mut source_count = 0;
    for function in functions {
        let blocks = function["blocks"].as_array().ok_or("missing blocks")?;
        let mut widths = std::collections::BTreeMap::new();
        let mut record = |binding: &Value| {
            assert!(widths.insert(binding["id"].as_u64().expect("SSA ID"), binding["width_bits"].as_u64().expect("width")).is_none());
        };
        for binding in function["parameters"].as_array().ok_or("missing params")? { record(binding); }
        for block in blocks {
            for binding in block["parameters"].as_array().ok_or("missing block params")? { record(binding); }
            for inst in block["instructions"].as_array().ok_or("missing insts")? {
                for binding in inst["results"].as_array().ok_or("missing results")? { record(binding); }
            }
        }
        for block in blocks {
            for inst in block["instructions"].as_array().ok_or("missing insts")? {
                for arg in inst["args"].as_array().ok_or("missing operands")? {
                    if arg["kind"] == "value" {
                        assert_eq!(widths.get(&arg["id"].as_u64().expect("use SSA ID")).copied(), arg["width_bits"].as_u64());
                        use_count += 1;
                    }
                }
                for original in inst["provenance"].as_array().ok_or("missing provenance")? {
                    let pc = original["pc"].as_str().ok_or("missing PC")?;
                    assert!(u64::from_str_radix(pc.trim_start_matches("0x"), 16)? != 0);
                    assert_eq!(original["bytes_hex"].as_str().ok_or("missing bytes")?.len(), 4);
                    source_count += 1;
                }
            }
        }
    }
    assert!(use_count > 0 && source_count > 0);
    Ok(())
}

#[test]
fn all_architecture_fixture_ir_json_is_one_document() -> Result<(), Box<dyn std::error::Error>> {
    let all: Value = serde_json::from_slice(&run(&["--fixture", "--format", "ir-json"])?)?;
    assert_eq!(all["ir_json_version"], 1);
    let fixtures = all["fixtures"].as_array().ok_or("missing fixture array")?;
    assert_eq!(fixtures.len(), 3);
    for mode in ["arm", "thumb", "x86"] {
        let one: Value = serde_json::from_slice(&run(&["--fixture", mode, "--format", "ir-json"])?)?;
        assert!(fixtures.contains(&one), "missing {mode} fixture");
    }
    Ok(())
}

#[test]
fn ir_json_does_not_count_a_project_hint_for_bl_as_an_indirect_edge() -> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    let rom = cartridge_fixture_with_callee(&dir.0, [0x05, 0x20, 0x70, 0x47]);
    let sha1: String = arch_common::image_sha1(&rom).iter().map(|b| format!("{b:02x}")).collect();
    fs::create_dir(dir.0.join("facts"))?;
    fs::write(dir.0.join("manifest.json"), serde_json::json!({"version":1,"isa":"gba","abi":"aapcs","sha1":sha1}).to_string())?;
    fs::write(dir.0.join("facts/targets.jsonl"), serde_json::json!({
        "source":[1, ROOT + 4],"target":[1, LOAD],"origin":"human","kind":"call"
    }).to_string())?;
    let args = ["--real", dir.path(), "--symbol", "arbitrary_root", "--project", dir.path()];
    let dossier = rows(&run(&[args.as_slice(), &["--format", "dossier"]].concat())?);
    assert!(dossier.iter().any(|row| row["kind"] == "edge" && row["evidence"] == "project_hint"), "{dossier:?}");
    let ir: Value = serde_json::from_slice(&run(&[args.as_slice(), &["--format", "ir-json", "--root-only"]].concat())?)?;
    assert_eq!(ir["functions"][0]["live_indirect_edges"], serde_json::json!([]));
    Ok(())
}

#[test]
fn check_reach_pc_keeps_caller_provenance_after_inlining() -> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    cartridge_fixture_with_callee(&dir.0, [0x01, 0x20, 0x70, 0x47]);
    let caller_pc = format!("{ROOT:#x}");
    let out = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args([
        "check", "--real", "--checkout", dir.path(), "--symbol", "arbitrary_root", "--inline-depth", "1",
        "--private-stack", "--format", "json", "--reach", &caller_pc,
    ]).output()?;
    assert!(out.status.success(), "stdout={} stderr={}", String::from_utf8_lossy(&out.stdout), String::from_utf8_lossy(&out.stderr));
    let checks: Value = serde_json::from_slice(&out.stdout)?;
    assert_eq!(checks["view"], "inlined_l1", "{checks}");
    assert_eq!(checks["observations"][0]["pc"], caller_pc);
    assert_eq!(checks["observations"][0]["verdict"], "reachable", "{checks}");
    Ok(())
}

#[test]
fn check_solver_calls_are_shared_with_indirect_discovery() -> Result<(), Box<dyn std::error::Error>> {
    use std::io::Write;
    let dir = TestDir::new();
    // movs r2,#5; bx r0: the computed exit needs discovery search, but the
    // verdict only needs to reach the original site's block terminator.
    cartridge_fixture_with_code(&dir.0, &[0x05, 0x22, 0x00, 0x47], &[0x70, 0x47]);
    let cli = Command::new(env!("CARGO_BIN_EXE_custom-ir")).args([
        "check", "--real", "--checkout", dir.path(), "--symbol", "arbitrary_root",
        "--max-calls", "1", "--format", "json", "--reach", "bb0",
    ]).output()?;
    assert_eq!(cli.status.code(), Some(2), "{cli:?}");
    let cli: Value = serde_json::from_slice(&cli.stdout)?;
    assert_eq!(cli["solver_work"]["calls"], 1, "{cli}");
    assert_eq!(cli["observations"][0]["verdict"], "unknown", "{cli}");
    let mut child = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["mcp", "--real", dir.path()]).stdin(std::process::Stdio::piped()).stdout(std::process::Stdio::piped()).spawn()?;
    {
        let mut input = child.stdin.take().ok_or("MCP stdin")?;
        for max_calls in [1, 128] {
            writeln!(input, "{}", serde_json::json!({"jsonrpc":"2.0","id":max_calls,"method":"tools/call",
                "params":{"name":"check_reach","arguments":{"target":"arbitrary_root","query":"bb0","max_calls":max_calls}}}))?;
        }
    }
    let run = child.wait_with_output()?;
    assert!(run.status.success(), "{run:?}");
    let records = rows(&run.stdout);
    let check = |n: usize| -> Result<Value, Box<dyn std::error::Error>> {
        let payload: Value = serde_json::from_str(records[n]["result"]["content"][0]["text"].as_str().ok_or("tool text")?)?;
        Ok(serde_json::from_str(payload["output"].as_str().ok_or("tool output")?)?)
    };
    let limited = check(0)?;
    assert_eq!(limited["solver_work"]["calls"], 1, "{limited}");
    assert_eq!(limited["observations"][0]["verdict"], "unknown", "{limited}");
    assert!(limited["observations"][0]["detail"].as_str().is_some_and(|s| s.contains("call limit")), "{limited}");
    let ample = check(1)?;
    assert_eq!(ample["observations"][0]["verdict"], "reachable", "{ample}");
    Ok(())
}

#[test]
fn bound_cartridge_reports_use_proved_receipts_and_neutral_identity() -> Result<(), Box<dyn std::error::Error>> {
    use std::{io::Write, process::Stdio};
    use arch_gba::AAPCS;
    use ir_analysis::project::{RegisterBinding, SummaryBus, SummaryContract, SummaryFootprint, SummaryStack, Verification, VerifiedSummary};
    use serde_json::json;

    let dir = TestDir::new();
    let rom = cartridge_fixture_with_callee(&dir.0, [0x05, 0x20, 0x70, 0x47]); // movs r0,#5; bx lr
    let fingerprint = cartridge_fixture_fingerprint(&dir.0, &rom)?;
    let spec = "fn @constant() -> bv32 { entry: ret 5:bv32 }";
    let receipt = VerifiedSummary::seal(ir_analysis::Pc(1, u64::from(LOAD)), &rom, &rom[0x10c..0x110],
        "specs/constant.ir".into(), spec, SummaryContract {
            domain: "constant result".into(), test_domain: "fixture".into(), parameters: vec![],
            results: vec![RegisterBinding { register: 0, width: 32 }],
            preserved: AAPCS.callee_saved.iter().map(|reg| reg.0).collect(),
            clobbers: vec![16, 17], preconditions: vec![], stack: SummaryStack::None, bus: SummaryBus::Gba,
        }, Verification::ExactSmtUnsat,
        SummaryFootprint { register_writes: vec![0, 16, 17], ..Default::default() }, &AAPCS)?
        .with_executable_map(fingerprint.clone())?;
    fs::create_dir_all(dir.0.join("facts/specs"))?;
    fs::write(dir.0.join("manifest.json"), json!({"version":1,"sha1":receipt.image_sha1,"isa":"gba","abi":"aapcs"}).to_string())?;
    fs::write(dir.0.join("facts/specs/constant.ir"), spec)?;
    fs::write(dir.0.join("facts/summaries.jsonl"), serde_json::to_string(&receipt)?)?;
    let base = ["--real", dir.path(), "--symbol", "odd_load", "--project", dir.path()];
    let mut child = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["mcp","--real",dir.path(),"--project",dir.path()])
        .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
    let tools = [
        ("decompile_pseudo", json!({"target":"odd_load","verbose":true})),
        ("export_ir", json!({"target":"odd_load"})),
        ("slice_function", json!({"target":"odd_load","direction":"backward","seed":"return"})),
        ("specialize_function", json!({"target":"odd_load","regs":{"r0":42}})),
    ];
    {
        let mut input = child.stdin.take().ok_or("MCP stdin")?;
        for (i, (name, args)) in tools.iter().enumerate() {
            writeln!(input, "{}", json!({"jsonrpc":"2.0","id":i,"method":"tools/call",
                "params":{"name":name,"arguments":args}}))?;
        }
    }
    let result = child.wait_with_output()?;
    assert!(result.status.success(), "{result:?}");
    let records = rows(&result.stdout);
    for (i, flags) in [&["--root-only","--format","pseudo","--verbose"][..], &["--root-only","--format","ir-json"],
        &["--slice-to","return"], &["--specialize","r0=42"]].into_iter().enumerate()
    {
        let result = &records[i]["result"];
        let payload: Value = serde_json::from_str(result["content"][0]["text"].as_str().ok_or("tool text")?)?;
        let output = payload["output"].as_str().ok_or("tool output")?;
        if i < 2 {
            assert_eq!(result["isError"], false, "{output}");
            assert_eq!(output.as_bytes(), run(&[&base[..], flags].concat())?);
            assert!(output.contains("proved-receipt") || output.contains("\"proved_receipt\":"), "{output}");
            if i == 1 {
                let report: Value = serde_json::from_str(output)?;
                assert_eq!(report["module"], "GBA cartridge ELF");
                assert!(report["functions"][0]["proved_receipt"].is_string(), "{report}");
                assert!(!output.to_ascii_lowercase().contains("emerald"), "{output}");
            }
        } else {
            let failure = run(&[&base[..], flags].concat()).expect_err("receipt is not a lifted body");
            assert_eq!(result["isError"], true, "{output}");
            assert!(output.contains("receipt replacement") && failure.contains(output), "{failure}: {output}");
        }
    }
    let mut footprint = receipt.footprint;
    footprint.memory_writes.push(ir_analysis::project::ByteRange { start: 0x0200_0000, end: 0x0200_0004 });
    let receipt = VerifiedSummary::seal(ir_analysis::Pc(1, u64::from(LOAD)), &rom, &rom[0x10c..0x110],
        "specs/constant.ir".into(), spec, receipt.contract, Verification::ExactSmtUnsat, footprint, &AAPCS)?
        .with_executable_map(fingerprint)?;
    fs::write(dir.0.join("facts/summaries.jsonl"), serde_json::to_string(&receipt)?)?;
    let mut child = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["mcp","--real",dir.path(),"--project",dir.path()])
        .stdin(Stdio::piped()).stdout(Stdio::piped()).spawn()?;
    {
        let mut input = child.stdin.take().ok_or("MCP stdin")?;
        for (i, (name, args)) in [
            ("check_reach", json!({"target":"odd_load","query":"bb0"})),
            ("export_ir", json!({"target":"odd_load"})),
        ].into_iter().enumerate() {
            writeln!(input, "{}", json!({"jsonrpc":"2.0","id":i,"method":"tools/call",
                "params":{"name":name,"arguments":args}}))?;
        }
    }
    let result = child.wait_with_output()?;
    assert!(result.status.success(), "{result:?}");
    let records = rows(&result.stdout);
    assert_eq!(records[0]["result"]["isError"], false, "{}", records[0]);
    assert_eq!(records[1]["result"]["isError"], true, "{}", records[1]);
    let failure = records[1]["result"]["content"][0]["text"].as_str().ok_or("inspection error")?;
    assert!(failure.contains("nonprivate memory or observable effects"), "{failure}");
    Ok(())
}
