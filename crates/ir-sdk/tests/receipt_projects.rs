//! Original-coordinate queries, guarded projections and transitive control.
#[path = "receipt_support/export.rs"]
mod export;
use export::prove;
use ir_sdk::{
    Gba, MxcsrPolicy, Program as Image,
    verify::{ElfEntry, Guest, Input, LoadOptions, ReceiptSession},
};
use ir_workbench::claim::{publication::GuardedReturn, receipts::binding_report};

use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    process::Command,
    sync::atomic::{AtomicUsize, Ordering},
};
struct TestDir(PathBuf);

impl TestDir {
    fn new() -> Self {
        static NEXT: AtomicUsize = AtomicUsize::new(0);
        loop {
            let id = NEXT.fetch_add(1, Ordering::Relaxed);
            let path =
                std::env::temp_dir().join(format!("inspect-module-{}-{id}", std::process::id()));
            match fs::create_dir(&path) {
                Ok(()) => return Self(path),
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => (),
                Err(error) => panic!("{}: {error}", path.display()),
            }
        }
    }
}

impl Drop for TestDir {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const ROOT: u32 = 0x0800_0100;
const LOAD: u32 = ROOT + 12;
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
    write_cartridge_fixture(
        dir,
        &text_bytes,
        &[
            ("$t", ROOT, 0, 0),
            ("$d", pool, 0, 0),
            ("$t.2", load, 0, 0),
            ("arbitrary_root", ROOT | 1, caller.len() as u32, 0x12),
            ("odd_load", load | 1, callee.len() as u32, 0x12),
            ("pool_name", pool, 4, 0x11),
        ],
    )
}
#[path = "../../ir-image/tests/support/cartridge.rs"]
mod cartridge;

fn write_cartridge_fixture(
    dir: &Path,
    text_bytes: &[u8],
    symbols: &[(&str, u32, u32, u8)],
) -> Vec<u8> {
    let (elf, rom) = cartridge::cartridge(text_bytes, symbols);
    fs::write(dir.join("pokeemerald.elf"), elf).expect("write fixture ELF");
    fs::write(dir.join("pokeemerald.gba"), &rom).expect("write fixture cartridge");
    rom
}
fn rom_digest(rom: &[u8]) -> String {
    arch_common::image_sha1(rom)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}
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
use ir_analysis::project::Project;
use ir_sdk::{Elf64, verify::StackEntry};
type Test = Result<(), Box<dyn std::error::Error>>;
fn open(dir: &TestDir) -> Result<Image<Gba>, ir_sdk::SdkError> {
    Image::<Gba>::open_gba(
        dir.0.join("pokeemerald.gba"),
        Some(&dir.0.join("pokeemerald.elf")),
    )
}
fn export_helper(
    dir: &TestDir,
    spec: &str,
    input: Option<u16>,
    guarded: bool,
) -> Result<PathBuf, Box<dyn std::error::Error>> {
    let elf = dir.0.join("pokeemerald.elf");
    let rom = dir.0.join("pokeemerald.gba");
    let spec_path = dir.0.join("helper.ir");
    let contract_path = dir.0.join("contract.json");
    let project = dir.0.join("proof");
    let bytes = fs::read(&elf)?;
    let parsed = gba_image::parse_elf(&bytes)?;
    let image = fs::read(&rom)?;
    let cart = gba_image::ExecutableRom::new(&parsed, &image)?;
    let mut contract =
        ir_sdk::verify::scaffold::cartridge(&cart, ElfEntry::Symbol("odd_load"), None)?;
    contract["spec_args"] =
        Value::Array(input.into_iter().map(|r| json!({"register":r})).collect());
    if guarded {
        contract["registers"][1]["init"]["range"]["lo"] = 4.into();
    }
    fs::write(&spec_path, spec)?;
    fs::write(&contract_path, contract.to_string())?;
    prove(
        Input::Files {
            guest: Guest::Elf {
                elf: &elf,
                rom: &rom,
                entry: ElfEntry::Symbol("odd_load"),
                mode: None,
            },
            spec: &spec_path,
            contract: &contract_path,
        },
        LoadOptions {
            guarded_return: guarded.then_some(GuardedReturn {
                result: 0,
                divisor: 1,
                min: 4,
            }),
            ..Default::default()
        },
        &project,
    )?;
    Ok(project)
}
fn package_options(project: &Path) -> ir_sdk::workspace::WorkspaceOptions {
    use ir_workbench::workspace::{Capabilities, Capability};
    ir_sdk::workspace::WorkspaceOptions {
        project: Some(project.into()),
        capabilities: Capabilities::default().with(Capability::Proof),
        ..Default::default()
    }
}
fn report(p: &Image<Gba>, project: &Path) -> Result<Value, Box<dyn std::error::Error>> {
    let session = ReceiptSession::load_program(project, p, MxcsrPolicy::Checked)?;
    Ok(checked_view(p, session.inner())?)
}
fn checked_view(
    p: &Image<Gba>,
    session: &ir_workbench::claim::receipts::Session<'_>,
) -> ir_sdk::Result<Value> {
    let (checked, calls) = p
        .function_by_name("arbitrary_root")?
        .check()
        .with_receipts(session)
        .bounds("return", "r0")
        .run_with_subject(|s, limits| binding_report(s, limits, None))?;
    let observations: Vec<_> = checked
        .into_results()
        .into_iter()
        .map(|r| r.into_record())
        .collect();
    Ok(json!({"receipt_applications":calls,"observations":observations}))
}
#[test]
fn check_project_preserves_non_abi_return_register_writes() -> Result<(), Box<dyn std::error::Error>>
{
    let dir = TestDir::new();
    // Thumb-1 low-register move (lsls r0,r2,#0); movs r2,#5; bx lr.
    let rom = cartridge_fixture_with_code(
        &dir.0,
        &[0x10, 0x00, 0x05, 0x22, 0x70, 0x47],
        &[0x70, 0x47, 0, 0],
    );
    fs::write(dir.0.join("manifest.json"), serde_json::json!({
        "version": 1, "sha1": arch_common::image_sha1(&rom).iter().map(|b| format!("{b:02x}")).collect::<String>(),
        "isa": "gba", "abi": "aapcs",
    }).to_string())?;
    let p = open(&dir)?;
    let project = Project::load(&dir.0)?;
    for (query, verdict) in [("r2 == r0", "refuted"), ("r2 == 5", "proved")] {
        let row = p
            .function_by_name("arbitrary_root")?
            .check()
            .project(&project)
            .assert("return", query)
            .run_one()?
            .into_record();
        assert_eq!(row["verdict"], verdict, "{row}");
    }
    Ok(())
}
#[test]
fn check_project_observes_volatile_outputs_of_an_original_application()
-> Result<(), Box<dyn std::error::Error>> {
    use ir_core::ast::Term;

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
    cartridge_fixture_with_code(&dir.0, &caller, &callee);
    let offset = 0x104 + caller.len();
    let entry = ir_analysis::Pc(
        arch_common::registers::gba::THUMB.0,
        0x0800_0000 + offset as u64,
    );
    let spec = "fn @copy(%x: bv32) -> bv32 { entry: ret %x }";
    let project = export_helper(&dir, spec, Some(2), false)?;
    let p = open(&dir)?;
    let f = p.function_by_name("arbitrary_root")?;
    let session = ReceiptSession::load_program(&project, &p, Default::default())?;
    let (_, branch) = f
        .check()
        .with_receipts(session.inner())
        .assert("return", "r0 == 9")
        .run_with_subject(|s, _| {
            s.prepared
                .function()
                .blocks
                .iter()
                .position(|b| matches!(b.term, Term::BranchIf { .. }))
                .ok_or_else(|| "missing branch".into())
        })?;
    for mode in [0, 1, 2] {
        let query = f.check().with_receipts(session.inner());
        let query = match mode {
            1 => query.private_stack(),
            2 => query.ordinary_ram(),
            _ => query,
        };
        let (r, calls) = query
            .assert("return", "r2 == 9")
            .assert("return", "r0 == 9")
            .assert(format!("bb{branch}"), "r2 == r5")
            .assert("return", "r3 == 7")
            .run_with_subject(|s, limits| binding_report(s, limits, None))?;
        let rows: Vec<_> = r
            .into_results()
            .into_iter()
            .map(|r| r.into_record())
            .collect();
        let result = json!({"receipt_applications":calls,"observations":rows});
        assert_eq!(
            result["receipt_applications"][0]["entry"],
            serde_json::to_value(entry)?,
            "{result}"
        );
        assert_eq!(result["observations"][0]["verdict"], "refuted", "{result}");
        assert_eq!(
            result["observations"][0]["witness"]["values"],
            json!(["0x5"]),
            "{result}"
        );
        assert_eq!(
            result["receipt_applications"][0]["proof_scope"], "closed_cfg",
            "{result}"
        );
        assert_eq!(result["observations"][1]["verdict"], "proved", "{result}");
        let branch = &result["observations"][2];
        assert_eq!(branch["verdict"], "refuted", "{result}");
        let witness = &branch["witness"];
        let entry_r2 = witness["registers"]
            .as_array()
            .and_then(|regs| regs.iter().find(|pair| pair[0] == 2))
            .ok_or("counterexample omitted entry r2")?;
        assert_eq!(witness["values"], json!(["0x5", entry_r2[1]]), "{result}");
        assert_ne!(entry_r2[1], "0x5", "{result}");
        assert_eq!(rows[3]["verdict"], "proved", "{result}");
    }
    // Deleting the package after admission must not change the live capability.
    let program = ir_sdk::Program::<ir_sdk::Gba>::open_gba(
        dir.0.join("pokeemerald.gba"),
        Some(&dir.0.join("pokeemerald.elf")),
    )?;
    let receipts =
        ir_sdk::verify::ReceiptSession::load_program(&project, &program, Default::default())?;
    fs::remove_dir_all(&project)?;
    assert!(receipts.plan().receipt(entry.into()).is_some());
    let report = program
        .function_by_name("arbitrary_root")?
        .check()
        .with_receipts(&receipts)
        .bounds("return", "r0")
        .assert("return", "r2 == 9")
        .depends_on("return", "r0", "r3")
        .run()?;
    let mut rows = report
        .into_results()
        .into_iter()
        .map(ir_workbench::claim::CheckResult::into_record);
    let bounds = rows.next().ok_or("bounds")?;
    assert_eq!(bounds["verdict"], "complete_bounds", "{bounds}");
    assert_eq!(bounds["outer"]["unsigned"], json!([9, 9]));
    let assertion = rows.next().ok_or("assertion")?;
    assert_eq!(assertion["replayed"], true, "{assertion}");
    assert_eq!(assertion["witness"]["values"], json!(["0x5"]));
    let dependence = rows.next().ok_or("dependence")?;
    assert_eq!(dependence["verdict"], "independent", "{dependence}");
    Ok(())
}

#[test]
fn legacy_summaries_do_not_authorize_guest_checks_even_when_shadowed()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    let caller = [0x00, 0xf0, 0x04, 0xf8, 0xfe, 0xe7, 0xc0, 0x46]; // bl LOAD; b .; nop
    let rom = cartridge_fixture_with_code(&dir.0, &caller, &[0x05, 0x20, 0x70, 0x47]); // movs r0,#5; bx lr
    let entry = ir_analysis::Pc(1, u64::from(LOAD));
    fs::create_dir_all(dir.0.join("facts"))?;
    fs::write(
        dir.0.join("manifest.json"),
        serde_json::json!({
            "version": 1, "sha1": rom_digest(&rom), "isa": "gba", "abi": "aapcs",
            "contracts": ["declared-callee-contracts"],
        })
        .to_string(),
    )?;
    fs::write(
        dir.0.join("facts/contracts.jsonl"),
        serde_json::json!({
            "address": entry, "evidence": "separate human declaration", "reads": [], "writes": [],
            "memory_reads": "none", "memory_writes": "none",
        })
        .to_string(),
    )?;
    let receipts = dir.0.join("facts/summaries.jsonl");
    fs::write(
        &receipts,
        json!({"entry":entry,"verification":"exact_smt_unsat"}).to_string(),
    )?;
    let message = Project::load(&dir.0)
        .err()
        .ok_or("accepted legacy summaries")?;
    assert!(message.contains("legacy summary receipts"), "{message}");
    Ok(())
}
#[test]
fn why_reports_a_machine_reentry_source_with_original_calls()
-> Result<(), Box<dyn std::error::Error>> {
    // Cover both an explicit re-entry edge and a visit inside a callee.
    check_reentry_diagnostic(false)?;
    check_reentry_diagnostic(true)
}

fn check_reentry_diagnostic(helper_reenters: bool) -> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    let caller: &[u8] = if helper_reenters {
        &[
            0x00, 0x29, 0x02, 0xd0, 0x00, 0xf0, 0x05, 0xf8, 0xfe, 0xe7, 0x01, 0x30, 0x70, 0x47,
        ] // cmp r1,#0; beq suffix; bl helper; b .; suffix: adds r0,#1; bx lr
    } else {
        &[
            0x00, 0xf0, 0x06, 0xf8, // bl unconditionally summarized helper
            0x01, 0x30, // adds r0,#1, also the local call target
            0xff, 0xf7, 0xfd, 0xff, // bl -6 (0x08000104)
            0xfe, 0xe7, // b .
        ]
    };
    let helper = if helper_reenters {
        [0x04, 0x20, 0xf9, 0xe7] // movs r0,#4; b caller+10, which returns 5
    } else {
        [0x05, 0x20, 0x70, 0x47]
    };
    cartridge_fixture_with_code(&dir.0, caller, &helper);
    let project = export_helper(
        &dir,
        "fn @constant() -> bv32 { entry: ret 5:bv32 }",
        None,
        false,
    )?;
    let p = open(&dir)?;
    let f = p.function_by_name("arbitrary_root")?;
    let receipts = ReceiptSession::load_program(&project, &p, Default::default())?;
    let at = if helper_reenters {
        "0x800010c"
    } else {
        "0x8000106"
    };
    for projected in [false, true] {
        use ir_workbench::claim::{
            MachineMemory, MachinePreparation, explain_bounds, prepare_machine,
        };
        let memory = MachineMemory::new(p.image(), None)?;
        let mut req = MachinePreparation::new(&memory, f.address());
        req.private_stack = true;
        req.observe = ir_core::observation::CommitPoint::Terminator;
        if projected {
            req.receipts = Some(receipts.inner());
            req.ordinary_ram = true;
        }
        let subject = prepare_machine(p.image(), req).map_err(|e| e.to_string())?;
        let block = subject.resolve_query_block(at)?;
        let row = explain_bounds(&subject, block, "r0", Default::default())?.row;
        let issue = subject
            .control_issue()
            .ok_or("reentry was treated as closed")?;
        if helper_reenters && projected {
            assert_eq!(
                issue.reason(),
                "receipt has no transitive control proof excluding re-entry"
            );
            assert_eq!(row["decision"], "open_cfg");
            assert!(
                row["outer"].is_null() && row["lifted_cfg"]["property"]["outer"].is_object(),
                "{row}"
            );
            assert_eq!(row["status"], "unknown");
            assert_eq!(row["lifted_cfg"]["status"], "proved");
            assert_eq!(row["reasons"][0]["kind"], "receipt_without_closed_control");
        }
        if !helper_reenters {
            if !projected {
                assert_eq!(issue.source.map(|a| a.pc), Some(0x08000106));
                assert_eq!(issue.call.map(|c| c.original_target.pc), Some(0x08000104));
            }
            assert_eq!(row["status"], "unknown", "{row}");
        }
    }
    Ok(())
}
#[test]
fn check_uses_a_scoped_receipt_only_under_its_guard_and_checks_target_bytes()
-> Result<(), Box<dyn std::error::Error>> {
    for (divisor, mismatched) in [
        (Some(25), false),
        (Some(3), false),
        (None, false),
        (Some(25), true),
    ] {
        let dir = TestDir::new();
        let [lo, hi] = divisor.map_or([0x01, 0x1c], |n| [n, 0x21]);
        let caller = [
            0x00, 0xb5, lo, hi, 0x00, 0xf0, 0x05, 0xf8, 0x40, 0x00, 0x08, 0xbc, 0x18, 0x47,
        ];
        cartridge_fixture_with_code(&dir.0, &caller, &[0x00, 0x20, 0x70, 0x47]);
        let project = export_helper(
            &dir,
            "fn @bound(%d: bv32) -> bv32 { entry: ret 1:bv32 }",
            Some(1),
            true,
        )?;
        if mismatched {
            cartridge_fixture_with_code(&dir.0, &caller, &[0x09, 0x20, 0x70, 0x47]);
        }
        let p = open(&dir)?;
        if mismatched {
            assert!(matches!(
                ReceiptSession::load_program(&project, &p, Default::default()),
                Err(ir_sat::receipt::Refusal::ImageMismatch)
            ));
            continue;
        }
        let report = report(&p, &project)?;
        assert_eq!(
            report["observations"][0]["evidence_kind"], "bounded_proof",
            "{report}"
        );
        let call = &report["receipt_applications"][0];
        if divisor == Some(25) {
            assert_eq!(call["discharge"], "proved");
            assert_eq!(
                report["observations"][0]["outer"]["unsigned"],
                json!([0, 48])
            );
        } else {
            assert_eq!(call["discharge"], "residual_required");
            assert_eq!(call["complement"], "original_body");
        }
    }
    Ok(())
}

#[test]
fn closed_control_does_not_discharge_a_false_guard() -> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    // (x*x & 3) <= 1 excludes the guard even with re-entry ruled out.
    let caller = [
        0x74, 0x46, 0x01, 0x00, 0x41, 0x43, // mov r4,lr; movs r1,r0; muls r1,r0
        0x03, 0x22, 0x11, 0x40, // movs r2,#3; ands r1,r2
        0x00, 0xf0, 0x03, 0xf8, 0x20, 0x47, // bl helper; bx r4
    ];
    cartridge_fixture_with_code(&dir.0, &caller, &[0x00, 0x20, 0x70, 0x47]);
    let project = export_helper(
        &dir,
        "fn @bound(%d: bv32) -> bv32 { entry: ret 1:bv32 }",
        Some(1),
        true,
    )?;
    let report = report(&open(&dir)?, &project)?;
    let guard = &report["receipt_applications"][0];
    assert_eq!(guard["discharge"], "residual_required", "{guard}");
    assert_eq!(guard["proof_scope"], "closed_cfg");
    assert_eq!(guard["complement"], "original_body");
    Ok(())
}
#[test]
fn check_reach_pc_keeps_caller_provenance_after_inlining() -> Result<(), Box<dyn std::error::Error>>
{
    let dir = TestDir::new();
    cartridge_fixture_with_callee(&dir.0, [0x01, 0x20, 0x70, 0x47]);
    let caller_pc = format!("{ROOT:#x}");
    let p = open(&dir)?;
    let (r, inlined) = p
        .function_by_name("arbitrary_root")?
        .check()
        .inline_depth(1)
        .private_stack()
        .reach(&caller_pc)
        .run_with_subject(|s, _| Ok(!s.inlined.is_empty()))?;
    assert!(inlined);
    let row = r.into_results().remove(0).into_record();
    assert_eq!(row["pc"], caller_pc);
    assert_eq!(row["verdict"], "reachable", "{row}");
    Ok(())
}

#[test]
fn check_solver_calls_are_shared_with_indirect_discovery() -> Result<(), Box<dyn std::error::Error>>
{
    let dir = TestDir::new();
    // movs r2,#5; bx r0: the computed exit needs discovery search, but the
    // verdict only needs to reach the original site's block terminator.
    cartridge_fixture_with_code(&dir.0, &[0x05, 0x22, 0x00, 0x47], &[0x70, 0x47]);
    let p = open(&dir)?;
    let f = p.function_by_name("arbitrary_root")?;
    let check = |max_calls| {
        f.check()
            .reach("bb0")
            .limits(ir_sat::path::Limits {
                max_calls,
                ..Default::default()
            })
            .run()
    };
    let limited = check(1)?;
    assert_eq!(limited.solver_calls(), 1);
    let row = limited.into_results().remove(0).into_record();
    assert_eq!(row["verdict"], "unknown", "{row}");
    assert!(
        row["detail"]
            .as_str()
            .is_some_and(|s| s.contains("call limit"))
    );
    assert_eq!(
        check(128)?.into_results().remove(0).into_record()["verdict"],
        "reachable"
    );
    Ok(())
}
#[test]
fn checked_cartridge_project_keeps_original_machine_views() -> Result<(), Box<dyn std::error::Error>>
{
    use serde_json::json;

    let dir = TestDir::new();
    let rom = cartridge_fixture_with_callee(&dir.0, [0x05, 0x20, 0x70, 0x47]); // movs r0,#5; bx lr
    let spec = "fn @constant() -> bv32 { entry: ret 5:bv32 }";
    export_helper(&dir, spec, None, false)?;
    let mut manifest = json!({"version":1,"sha1":rom_digest(&rom),"isa":"gba","abi":"aapcs",
        "receipt_package":{"format":"custom-ir-receipts-v5","path":"proof"}});
    let file = dir.0.join("manifest.json");
    fs::write(&file, manifest.to_string())?;
    let program = open(&dir)?;
    let from_project = || {
        program.with_workspace(package_options(&dir.0), |workspace| {
            let (_, calls) = program
                .function_by_name("arbitrary_root")?
                .check()
                .with_receipts(workspace.receipts().expect("project receipts"))
                .reach("bb0")
                .run_with_subject(|s, limits| binding_report(s, limits, None))?;
            Ok(json!({"receipt_applications":calls}))
        })
    };
    let r = from_project()?;
    assert_eq!(
        r["receipt_applications"][0]["receipt"]["trust"], "Closed",
        "{r}"
    );
    manifest["code"] = json!([{"context":1,"start":ROOT,"end":ROOT+8}]);
    fs::write(&file, manifest.to_string())?;
    assert!(from_project().is_err());
    Ok(())
}
#[test]
fn n64_local_exact_result_cannot_authorize_a_legacy_receipt() -> Result<(), String> {
    use arch_common::abi::O32;
    use arch_common::registers::mips::MIPS;
    use ir_core::{
        ast::{Bits, RegId, Width},
        provenance::Address,
        text::parse,
    };
    use ir_sat::spec::{BinaryExit, Contract, ExactLimits, Output, Verdict, WordInit, exact};

    let dir = TestDir::new();
    let mut rom = vec![0u8; 0x1008];
    for (offset, word) in [
        (0, 0x8037_1240u32),
        (8, 0x8000_4200),
        (0x1000, 0x03e0_0008),
        (0x1004, 0x2402_1234),
    ] {
        rom[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    let image = ir_image::n64::Image::parse(rom)?;
    let guest = image
        .decode(image.entry, None)?
        .ok_or("missing fixture function")?;
    let spec_text = "fn @constant() -> bv64 { entry:\n ret 0x1234:bv64\n}";
    let spec = parse(spec_text)?;
    let link = RegId(31);
    let ret = Address {
        context: MIPS,
        pc: image.entry.pc + 0x100,
    };
    let preserved = O32.callee_saved.to_vec();
    let input = WordInit::Full(Width::B64);
    let c = Contract {
        registers: preserved
            .iter()
            .map(|&reg| (reg, input.clone()))
            .chain([(link, WordInit::Fixed(Bits::from_u64(Width::B64, ret.pc)))])
            .collect(),
        preserved: preserved.clone(),
        binary_exit: BinaryExit::Indirect(ret),
        outputs: vec![(Output::Register(RegId(2)), Output::Return(0))],
        ..Default::default()
    };
    let verdict = exact(&guest.function, &spec, &c, ExactLimits::default())?;
    assert!(
        matches!(verdict, Verdict::ProvedEquivalent { .. }),
        "{verdict:?}"
    );
    fs::create_dir(dir.0.join("facts")).map_err(|e| e.to_string())?;
    let save =
        |path: &str, bytes: &[u8]| fs::write(dir.0.join(path), bytes).map_err(|e| e.to_string());
    save(
        "manifest.json",
        json!({"version":1,"sha1":rom_digest(&image.normalized),"isa":"mips","abi":"o32"})
            .to_string()
            .as_bytes(),
    )?;
    save(
        "facts/summaries.jsonl",
        br#"{"verification":"exact_smt_unsat"}"#,
    )?;
    save("image.z64", &image.normalized)?;
    let rom_path = dir.0.join("image.z64");
    let index = dir.0.join("image.index");
    let program = Image::<ir_sdk::N64>::open_n64(&rom_path).map_err(|e| e.to_string())?;
    let mut req = ir_sdk::index::IndexBuildRequest::new(&program);
    req.project = Some(dir.0.clone());
    req.output = Some(ir_sdk::index::IndexOutput::new(&index));
    let e = req
        .build()
        .err()
        .ok_or("accepted legacy fixed link")?
        .to_string();
    assert!(e.contains("legacy summary receipts"), "{e}");
    assert!(!index.exists());
    Ok(())
}
#[test]
fn check_resolves_x86_register_names_past_the_register_id_gap() -> Test {
    let image = Image::<Elf64>::from_elf_bytes(x86_executable(
        0x401000,
        &[0x0f, 0x57, 0xc0, 0x0f, 0x57, 0xf6, 0xc3],
    ))?;
    let row = image
        .function(0x401000)?
        .check()
        .assert("return", "xmm0 == xmm6")
        .run_one()?
        .into_record();
    assert_eq!(row["verdict"], "proved", "{row}");
    Ok(())
}
#[test]
fn executable_dependence_distinguishes_unread_input_from_unavailable_output() -> Test {
    let image =
        Image::<Elf64>::from_elf_bytes(x86_executable(0x401000, &[0x48, 0x89, 0xf0, 0xc3]))?;
    let f = image.function(0x401000)?;
    let check = |operand, input| {
        f.check()
            .private_stack()
            .depends_on("return", operand, input)
            .run_one()
    };
    let row = check("rax", "rdi")?.into_record();
    assert_eq!(row["verdict"], "independent", "{row}");
    let row = check("rax", "rsi")?.into_record();
    assert_eq!(row["verdict"], "dependent", "{row}");
    assert!(
        check("reg7", "rax")
            .err()
            .ok_or("unavailable output")?
            .to_string()
            .contains("register rdi is not read or written")
    );
    for name in ["reg65535", "missing", "rdi[63+2]"] {
        assert!(check("rax", name).is_err());
    }
    Ok(())
}
#[test]
fn x86_stack_return_receipt_proves_restored_caller_stack_and_rejects_bad_exits()
-> Result<(), Box<dyn std::error::Error>> {
    use serde_json::json;

    let dir = TestDir::new();
    let asm = dir.0.join("return.s");
    let path = dir.0.join("return.elf");
    fs::write(
        &asm,
        "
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
    ",
    )?;
    let assembled = Command::new("cc")
        .args([
            "-nostdlib",
            "-static",
            "-no-pie",
            "-Wl,--build-id=none,-e,receipt_caller",
            "-o",
        ])
        .arg(&path)
        .arg(&asm)
        .output()?;
    assert!(
        assembled.status.success(),
        "{}",
        String::from_utf8_lossy(&assembled.stderr)
    );
    let spec = dir.0.join("receipt.ir");
    let contract = dir.0.join("receipt.json");
    let receipts = dir.0.join("receipts");
    fs::write(
        &spec,
        "fn @leaf(%x: bv64) -> bv64 {
        entry: %result: bv64 = add %x, 5:bv64
        ret %result
    }",
    )?;
    fs::write(
        &contract,
        serde_json::to_vec(&json!({
            "registers": ([3,7].map(|id| json!({"id":id, "init":{"range":{"width":64,"lo":0,"hi":"0xffffffffffffffff"}}}))),
            "preserved": [2], "binary_args": [], "spec_args": [{"register":7}],
            "outputs": [{"binary":{"register":0},"spec":{"return":0}}],
            "binary_exit":"return", "binary_bus":"flat", "spec_bus":"flat"
        }))?,
    )?;
    let verify = |name| {
        prove(
            Input::Files {
                guest: Guest::StackElf {
                    elf: &path,
                    entry: StackEntry::Symbol(name),
                },
                spec: &spec,
                contract: &contract,
            },
            Default::default(),
            &receipts,
        )
    };
    for (symbol, reason) in [
        ("bad_slot", "return-address slot is not proved intact"),
        ("bad_sp", "SP = entry SP + 8"),
    ] {
        let err = verify(symbol)
            .err()
            .ok_or("accepted wrong return")?
            .to_string();
        assert!(err.contains(reason), "{err}");
        assert!(!receipts.exists(), "rejected receipt left a project");
        println!("{symbol} rejected: {reason}");
    }
    let original = fs::read(&contract)?;
    let mut invalid: serde_json::Value = serde_json::from_slice(&original)?;
    invalid["preserved"] = json!([65535]);
    fs::write(&contract, serde_json::to_vec(&invalid)?)?;
    let error = verify("receipt_leaf")
        .err()
        .ok_or("accepted nonexistent register")?;
    assert!(
        error.to_string().contains("unknown register RegId(65535)"),
        "{error}"
    );
    assert!(
        !receipts.exists(),
        "an unknown untouched register left a project"
    );
    fs::write(&contract, original)?;
    verify("receipt_leaf")?;

    let raw = fs::read(&path)?;
    let image = ir_image::elf::Executable::load(&raw, None)?;
    let mappings = image.mappings();
    let abi = &arch_common::abi::SYSV;
    let (&leaf, (_, len)) = image
        .functions
        .iter()
        .find(|(_, (name, _))| name == "receipt_leaf")
        .ok_or("leaf")?;
    let code = mappings
        .iter()
        .find_map(|m| {
            let d = leaf.pc.checked_sub(m.guest.pc)?;
            if d.checked_add(*len)? > m.len {
                return None;
            }
            let start = usize::try_from(m.file_offset + d).ok()?;
            raw.get(start..start.checked_add(usize::try_from(*len).ok()?)?)
        })
        .ok_or("leaf bytes")?;
    let starts: Vec<_> = arch_x86::instruction_starts(code, leaf.pc)
        .map(|pc| ir_core::provenance::Address { pc, ..leaf })
        .collect();
    use ir_sat::receipt::{self, MachineKind, Program};
    let subject = Program::mapped(
        MachineKind::X86SysVElf64,
        abi,
        &arch_x86::X86,
        leaf.pc,
        (&raw, image.base, code),
        leaf,
        &starts,
    )?;
    let requests = receipt::proposals(&receipts, &subject, |_| Ok(subject.clone()))?;
    let admitted = receipt::admit(&receipts, &requests)?;
    assert!(admitted.receipt(leaf).is_some());
    let elf = Image::<Elf64>::open_elf(&path)?;
    let build = |project: Option<&Path>, out: &Path| {
        let mut req = ir_sdk::index::IndexBuildRequest::new(&elf);
        req.project = project.map(Path::to_owned);
        req.output = Some(ir_sdk::index::IndexOutput::new(out));
        req.build()
    };
    {
        use ir_workbench::workspace::{
            Capabilities, Capability, OpenOptions, Package, WorkspaceGeneration,
        };
        let archive = dir.0.join("original.index");
        build(None, &archive)?;
        let image = ir_image::admit(
            ir_image::ImageSource::Elf(&raw),
            Default::default(),
            Default::default(),
        )?;
        let options = OpenOptions {
            capabilities: Capabilities::default().with(Capability::Proof),
            input: Some(Package::Summary(&receipts)),
            index: Some(ir_index::WorkspaceSession::open(&archive)?),
            ..Default::default()
        };
        WorkspaceGeneration::open(
            Some(image),
            Some(raw.clone()),
            options,
            |generation, sessions| {
                let mut index = sessions.index.expect("archive");
                let snapshot = index.report_snapshot().expect("pinned snapshot");
                assert_eq!(
                    snapshot.header.semantic_contract.sha1,
                    generation.image().expect("ELF").digest()
                );
                let receipt = sessions
                    .receipts
                    .as_ref()
                    .expect("proof session")
                    .plan()
                    .receipt(leaf)
                    .expect("checked leaf");
                assert_eq!(
                    receipt.root(),
                    admitted.receipt(leaf).expect("original admission").root()
                );
            },
        )
        .map_err(|e| e.to_string())?;
    }
    let explain = |s: &ir_workbench::claim::receipts::Session<'_>| -> ir_sdk::Result<Value> {
        let (_, rows) = elf
            .function_by_name("receipt_caller")?
            .check()
            .with_receipts(s)
            .bounds("return", "rax")
            .run_with_subject(|s, limits| binding_report(s, limits, None))?;
        Ok(json!({"observations":rows}))
    };
    let project_report = || {
        elf.with_workspace(package_options(&dir.0), |workspace| {
            explain(workspace.receipts().expect("project receipts"))
        })
    };
    let receipt_session = ReceiptSession::load_program(&receipts, &elf, Default::default())?;
    let explanation = explain(receipt_session.inner())?;
    let call = &explanation["observations"][0];
    assert_eq!(call["receipt"]["method"], "ExactSatDrat", "{explanation}");
    assert!(
        call["control"]
            .as_str()
            .is_some_and(|s| s.starts_with("Closed(")),
        "{explanation}"
    );
    assert_eq!(call["proof_scope"], "closed_cfg", "{explanation}");
    let artifact = |ext: &str| -> Result<_, Box<dyn std::error::Error>> {
        fs::read_dir(receipts.join("artifacts"))?
            .filter_map(Result::ok)
            .map(|e| e.path())
            .find(|p| p.extension().is_some_and(|s| s == ext))
            .ok_or_else(|| "missing proof".into())
    };
    let dimacs = fs::read(artifact("cnf")?)?;
    let proof_file = artifact("drat")?;
    assert!(!dimacs.is_empty() && !fs::read(&proof_file)?.is_empty());
    let manifest = json!({"version":1,"sha1":rom_digest(&raw),"isa":"x86","abi":"sysv",
        "receipt_package":{"format":"custom-ir-receipts-v5","path":"receipts"}});
    fs::write(dir.0.join("manifest.json"), manifest.to_string())?;
    assert_eq!(project_report()?, explanation);
    // Round 59.3 Trap B: receipt-bearing workspaces can build a static V32 index
    // via the workspace static-only projection (producing identical static bytes
    // to the same project without `receipt_package` and zero proved_receipt rows),
    // while passing a raw Project with `receipt_package: Some(...)` directly into
    // `ir-index` remains fail-closed.
    let raw_project = ir_analysis::project::Project::load(&dir.0)?;
    assert!(raw_project.receipt_package.is_some());
    let preflight_err =
        ir_index::driver::header_preflight(&ir_index::Header::default(), Some(&raw_project))
            .expect_err("raw receipt-bearing Project must still be refused by ir-index");
    assert!(
        preflight_err.contains(&format!("Schema V{}", ir_index::CURRENT_SCHEMA_VERSION)),
        "{preflight_err}"
    );
    let index = dir.0.join("assisted.index");
    build(Some(&dir.0), &index)?;
    let assisted_index = ir_index::Index::read(std::io::BufReader::new(
        fs::File::open(&index).map_err(|e| e.to_string())?,
    ))?;
    assert!(
        assisted_index
            .functions
            .iter()
            .all(|f| !f.local().proved_receipt)
    );
    let plain_dir = TestDir::new();
    let plain_manifest = json!({"version":1,"sha1":rom_digest(&raw),"isa":"x86","abi":"sysv"});
    fs::write(
        plain_dir.0.join("manifest.json"),
        plain_manifest.to_string(),
    )
    .map_err(|e| e.to_string())?;
    let plain_index_path = plain_dir.0.join("plain.index");
    build(Some(&plain_dir.0), &plain_index_path)?;
    let plain_index = ir_index::Index::read(std::io::BufReader::new(
        fs::File::open(&plain_index_path).map_err(|e| e.to_string())?,
    ))?;
    assert_eq!(assisted_index.functions, plain_index.functions);
    assert_eq!(
        assisted_index.header.semantic_contract,
        plain_index.header.semantic_contract
    );
    assert_eq!(assisted_index.annotations, plain_index.annotations);
    assert_eq!(
        fs::read(&index).map_err(|e| e.to_string())?,
        fs::read(&plain_index_path).map_err(|e| e.to_string())?,
        "receipt-bearing workspace static V32 bytes must match plain project"
    );
    fs::write(&proof_file, b"0\n0\n")?;
    assert!(
        receipt::admit(&receipts, &requests).is_err(),
        "damaged stack proof admitted"
    );
    assert!(
        project_report().is_err(),
        "v1 reference bypassed damaged proof"
    );
    Ok(())
}
#[test]
fn split_elf_text_unlikely_receipt_roundtrip_matches() -> Result<(), Box<dyn std::error::Error>> {
    let dir = TestDir::new();
    let asm = dir.0.join("split.s");
    let path = dir.0.join("split.elf");
    fs::write(
        &asm,
        "
        .text
        .globl split_caller
        .type split_caller,@function
    split_caller:
        call hot_entry
        ret
        .size split_caller,.-split_caller
        .globl hot_entry
        .type hot_entry,@function
    hot_entry:
        test %edi,%edi
        je .Lcold_entry
        lea 1(%rdi),%eax
        ret
        .size hot_entry,.-hot_entry
        .section .text.unlikely,\"ax\",@progbits
        .type hot_entry.cold,@function
    hot_entry.cold:
    .Lcold_entry:
        mov $99,%eax
        ret
        .size hot_entry.cold,.-hot_entry.cold
    ",
    )?;
    let assembled = Command::new("cc")
        .args([
            "-nostdlib",
            "-static",
            "-no-pie",
            "-Wl,--build-id=none,-e,split_caller",
            "-o",
        ])
        .arg(&path)
        .arg(&asm)
        .output()?;
    assert!(
        assembled.status.success(),
        "{}",
        String::from_utf8_lossy(&assembled.stderr)
    );
    let spec = dir.0.join("split.ir");
    let contract = dir.0.join("split.json");
    let receipts = dir.0.join("receipts");
    fs::write(
        &spec,
        "fn @split(%x: bv64) -> bv64 {
        entry:
        %z: bv1 = eq %x, 0:bv64
        %y: bv64 = add %x, 1:bv64
        %r: bv64 = select %z, 99:bv64, %y
        ret %r
    }",
    )?;
    fs::write(
        &contract,
        serde_json::to_vec(&serde_json::json!({
            "registers": [{"id": 7, "init": {"range": {"width": 64, "lo": 0, "hi": "0xfffffffe"}}}],
            "binary_args": [],
            "spec_args": [{"register": 7}],
            "outputs": [{"binary": {"register": 0}, "spec": {"return": 0}}],
            "binary_exit": "return",
            "binary_bus": "flat",
            "spec_bus": "flat"
        }))?,
    )?;
    prove(
        Input::Files {
            guest: Guest::StackElf {
                elf: &path,
                entry: StackEntry::Symbol("hot_entry"),
            },
            spec: &spec,
            contract: &contract,
        },
        Default::default(),
        &receipts,
    )?;
    let program = Image::<Elf64>::open_elf(&path)?;
    let session = ReceiptSession::load_program(&receipts, &program, Default::default())?;
    let f = program.function_by_name("split_caller")?;
    let verdict = f
        .compare(f)
        .with_receipts(Some(session.inner()), Some(session.inner()))
        .private_stack(ir_sdk::X86Reg::RSP, ir_sdk::StackLayout::new(64, 16, 0))
        .run()?
        .into_verdict();
    assert_eq!(verdict.exit_code(), 0, "{verdict:?}");
    Ok(())
}
