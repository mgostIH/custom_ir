//! End-to-end inspection on admitted images, no subprocesses or command adapters.
use EmbeddedFixture::{Arm, Thumb, X86};
use InspectionFormat::{self as Format, Brief, Dossier, IrJson, Pseudo, Text};
use InspectionView::{self as View, Canonical, Clean, Guided};
use arch_common::registers::gba::THUMB;
use ir_analysis::project::Project;
use ir_index::{Index, QueryPresentation, QueryRequest};
use ir_report::brief::CalleeIndex;
use ir_sdk::{
    Elf64, Gba, N64, Program, Target,
    index::{self, IndexBuildRequest, IndexOutput},
    inspect::*,
};
use serde_json::{Value, json};
use std::{
    fs,
    path::{Path, PathBuf},
    sync::atomic::{AtomicUsize, Ordering},
};
type Test<T = ()> = Result<T, Box<dyn std::error::Error>>;
fn rows(out: &[u8]) -> Vec<Value> {
    std::str::from_utf8(out)
        .expect("UTF-8 dossier")
        .lines()
        .map(|line| serde_json::from_str(line).expect("JSON record"))
        .collect()
}

fn row<'a>(items: &'a [Value], kind: &str) -> &'a Value {
    items
        .iter()
        .find(|r| r["kind"] == kind)
        .unwrap_or_else(|| panic!("missing {kind} record"))
}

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
#[test]
fn interworking_preserves_thumb_call_and_fault_addresses() -> Test {
    use ir_core::ast::{Bits, RegId, Width};
    use ir_sdk::eval::{EvalStop, GuestEvalSpec, eval_image_ir, execute_eval};
    let dir = TestDir::new();
    let mut image = vec![0; 0x100];
    // ARM add r3,pc,#1; bx r3. Thumb bl +4; ldr r0,[r0]; bx lr; bx lr.
    image.extend(
        [0xe28f_3001u32, 0xe12f_ff13]
            .into_iter()
            .flat_map(u32::to_le_bytes),
    );
    image.extend(
        [0xf000u16, 0xf802, 0x6800, 0x4770, 0x4770]
            .into_iter()
            .flat_map(u16::to_le_bytes),
    );
    let p =
        Program::<Gba>::from_gba_bytes(image, None, ir_image::AdmissionPolicy::AllowRawCartridge)?;
    fs::write(
        dir.0.join("manifest.json"),
        json!({
            "version":1,"sha1":p.image().digest(),"isa":"gba","abi":"aapcs",
            "code":[{"context":0,"start":0x08000100,"end":0x08000108},
                    {"context":1,"start":0x08000108,"end":0x08000112}]
        })
        .to_string(),
    )?;
    fs::create_dir(dir.0.join("facts"))?;
    fs::write(
        dir.0.join("facts/entries.jsonl"),
        "{\"address\":[0,134217984],\"name\":\"mixed\"}\n",
    )?;
    let proj = Project::load(&dir.0)?;
    let entry = p.arm_function(0x08000100)?.address();
    let body = inspect_image(
        p.image(),
        entry,
        &project(
            &proj,
            InspectionOptions {
                specialize: Some(Specialization::default()),
                ..opts(Format::Ir)
            },
        ),
    )?;
    assert!(
        body.contains("0x8000108/ctx1") && body.contains("0x800010c/ctx1"),
        "{body}"
    );
    let spec = GuestEvalSpec {
        entry,
        registers: [(RegId(0), Bits::from_u64(Width::B32, 0x900000))].into(),
        ..Default::default()
    };
    let native = execute_eval(p.image(), spec.clone(), None)?;
    let replay = eval_image_ir(p.image(), spec.clone(), &body, Default::default())?;
    assert!(matches!(native.stop, EvalStop::UnmappedRead{pc:Some(at),..} if at == thumb(LOAD)));
    assert_eq!(native.stop, replay.stop);
    assert_eq!(native.defined_registers(), replay.defined_registers());
    assert!(
        eval_image_ir(
            p.image(),
            spec,
            &body.replace("/ctx1", "/ctx2"),
            Default::default()
        )
        .is_err()
    );
    Ok(())
}

fn rom_digest(rom: &[u8]) -> String {
    arch_common::image_sha1(rom)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect()
}

fn one(format: Format) -> InspectionOptions<'static> {
    InspectionOptions {
        format,
        limits: Limits {
            max_functions: 1,
            ..Default::default()
        },
        ..Default::default()
    }
}
fn opts(format: Format) -> InspectionOptions<'static> {
    InspectionOptions {
        format,
        ..Default::default()
    }
}
fn thumb(addr: u32) -> Address {
    Address {
        context: THUMB,
        pc: u64::from(addr),
    }
}
fn brief() -> InspectionOptions<'static> {
    one(Brief)
}
fn compact() -> InspectionOptions<'static> {
    InspectionOptions {
        root_only: true,
        ..opts(Pseudo)
    }
}
fn fixture(options: &InspectionOptions<'_>) -> Result<String, String> {
    inspect_fixture(Thumb, None, options)
}
fn cart(dir: &TestDir) -> Test<Program<Gba>> {
    Ok(Program::<Gba>::open_gba(
        dir.0.join("pokeemerald.gba"),
        Some(&dir.0.join("pokeemerald.elf")),
    )?)
}
fn publish(mut request: IndexBuildRequest<'_>, path: &Path) -> Test {
    request.output = Some(IndexOutput::new(path));
    request.build()?;
    Ok(())
}
fn archive(path: &Path) -> Test<Index> {
    Ok(Index::read(std::io::BufReader::new(fs::File::open(path)?))?)
}
fn cold(file: &Path, flag: &str, selector: &str) -> Test<String> {
    let mut source = index::open_index(file)?;
    let mut output = Vec::new();
    let hardware = indexed_hardware(&source.header().semantic_contract.isa);
    source.query_with_presentation(
        flag,
        Some(selector),
        &mut output,
        QueryPresentation {
            hardware,
            ..Default::default()
        },
    )?;
    Ok(String::from_utf8(output)?)
}
fn query(file: &Path, req: QueryRequest) -> Test<String> {
    let mut source = index::open_index(file)?;
    let mut out = Vec::new();
    let hardware = indexed_hardware(&source.header().semantic_contract.isa);
    source.execute_bound(
        &req.validate()?,
        QueryPresentation {
            hardware,
            ..Default::default()
        },
        &mut out,
    )?;
    Ok(String::from_utf8(out)?)
}
fn indexed(
    program: &Program<impl Target>,
    entry: Address,
    path: &Path,
    options: InspectionOptions<'_>,
) -> Test<String> {
    let source = read_index(program.image(), path, &options)?;
    let resources = InspectionResources {
        index: Some(&source),
        ..options.resources
    };
    Ok(inspect_image(
        program.image(),
        entry,
        &InspectionOptions {
            resources,
            ..options
        },
    )?)
}
fn project<'a>(project: &'a Project, options: InspectionOptions<'a>) -> InspectionOptions<'a> {
    InspectionOptions {
        resources: InspectionResources {
            project: Some(project),
            ..options.resources
        },
        ..options
    }
}
#[test]
fn sysv_index_reports_fp_and_integer_functions_in_separate_banks() -> Test {
    let dir = TestDir::new();
    let mut floating = Vec::new();
    for lane in 0..8u8 {
        // movss [rdi+4*lane], xmm<lane>
        floating.extend([0xf3, 0x0f, 0x11, 0x47 | lane << 3, 4 * lane]);
    }
    floating.extend([0xf3, 0x0f, 0x10, 0x07, 0xc3]); // movss xmm0, [rdi]; ret
    let integer = [0x48, 0x89, 0xf8, 0x48, 0x01, 0xf0, 0xc3]; // mov rax,rdi; add rax,rsi; ret
    for (name, body, inputs, outputs) in [
        (
            "float",
            floating.as_slice(),
            "rdi, xmm0, xmm1, xmm2, xmm3, xmm4, xmm5, xmm6, xmm7",
            "xmm0",
        ),
        ("integer", integer.as_slice(), "rsi, rdi", "rax"),
    ] {
        let index = dir.0.join(format!("{name}.index"));
        let p = Program::<Elf64>::from_elf_bytes(x86_executable(0x401000, body))?;
        publish(IndexBuildRequest::new(&p), &index)?;
        let compact = cold(&index, "--function", "0x401000")?;
        assert!(
            compact.contains("  inputs: ") && compact.contains("  outputs: "),
            "{compact}"
        );
        if name == "integer" {
            assert!(!compact.contains("xmm"), "{compact}");
        }
        let summary = query(
            &index,
            QueryRequest::Function {
                selector: "0x401000".into(),
                verbose: true,
            },
        )?;
        assert!(
            summary.contains(&format!("  inputs [{inputs}] {{")),
            "{summary}"
        );
        assert!(
            summary.contains(&format!("  outputs [{outputs}] {{")),
            "{summary}"
        );
        if name == "integer" {
            assert!(!summary.contains("xmm"), "{summary}");
        }
    }
    Ok(())
}

#[test]
fn x86_inspect_reports_realigned_locals_without_an_unresolved_return() -> Test {
    let dir = TestDir::new();
    let entry = 0x401000;
    let body = [
        0x55, 0x48, 0x89, 0xe5, 0x48, 0x83, 0xe4, 0xe0, 0x48, 0x83, 0xec, 0x40, 0x48, 0xc7, 0x44,
        0x24, 0x38, 42, 0, 0, 0, // movq $42, 0x38(%rsp)
        0x48, 0x8b, 0x44, 0x24, 0x38, 0xc9, 0xc3, // mov 0x38(%rsp),%rax; leave; ret
    ];
    let p = Program::<Elf64>::from_elf_bytes(x86_executable(entry, &body))?;
    let brief = inspect_image(p.image(), p.function(entry)?.address(), &opts(Brief))?;
    assert!(brief.contains("realigned-SP-8:bv64"), "{brief}");
    let index = dir.0.join("frame.index");
    publish(IndexBuildRequest::new(&p), &index)?;
    let index = ir_index::Index::read(fs::read(index)?.as_slice())?;
    let row = index
        .functions
        .iter()
        .find(|row| row.entry.1 == entry)
        .ok_or("missing frame row")?;
    assert_eq!(row.local().machine_returns, 1, "{row:?}");
    assert!(
        !row.machine().local_unresolved && !row.local().inputs.contains(&5),
        "{row:?}"
    );
    Ok(())
}
#[test]
fn elf_mxcsr_view_is_explicit_in_reports_and_matched_to_snapshots() -> Test {
    let dir = TestDir::new();
    let image = dir.0.join("fp.elf");
    fs::write(
        &image,
        x86_executable(0x401000, &[0xf3, 0x0f, 0x58, 0xc1, 0xc3]),
    ) // addss xmm0,xmm1; ret
    .map_err(|e| e.to_string())?;
    let p = Program::<Elf64>::open_elf(&image)?;
    let paths = [dir.0.join("guarded.index"), dir.0.join("assumed.index")];
    let mut origins = Vec::new();
    for (n, path) in paths.iter().enumerate() {
        let assume = n == 1;
        let mut build = IndexBuildRequest::new(&p);
        build.options.assume_default_mxcsr = assume;
        publish(build, path)?;
        let file = std::io::BufReader::new(fs::File::open(path).map_err(|e| e.to_string())?);
        let index = ir_index::Index::read(file)?;
        assert_eq!(index.functions.len(), 1);
        assert!(!index.functions[0].local().unmodeled_here);
        assert_eq!(
            index.functions[0].local().mxcsr_guard_sites,
            u32::from(!assume)
        );
        assert!(
            index.functions[0]
                .diagnostics()
                .iter()
                .all(|d| !d.contains("MxcsrControlGuard"))
        );
        let stats = query(path, QueryRequest::Stats { top_globals: None })?;
        assert!(
            stats.contains(&format!(
                "unmodeled instructions: 0 functions; MXCSR-control guards: {} sites",
                usize::from(!assume)
            )),
            "{stats}"
        );
        assert_eq!(index.functions[0].machine().effects.trap, !assume);
        let origin = &index.header.contracts[0];
        assert_eq!(
            origin.contains("assumes default MXCSR controls"),
            assume,
            "{origin}"
        );
        origins.push(origin.clone());

        let options = InspectionOptions {
            assume_default_mxcsr: assume,
            ..opts(Brief)
        };
        let brief = indexed(&p, p.function(0x401000)?.address(), path, options)?;
        assert_eq!(
            brief
                .lines()
                .next()
                .unwrap_or("")
                .contains("assumes default MXCSR controls"),
            assume,
            "{brief}"
        );
        assert_eq!(
            brief.contains("MXCSR-control guards: 1 sites"),
            !assume,
            "{brief}"
        );
        assert!(!brief.contains("unsupported instruction"), "{brief}");
        let error = read_index(
            p.image(),
            path,
            &InspectionOptions {
                assume_default_mxcsr: !assume,
                ..opts(Brief)
            },
        )
        .err()
        .ok_or("mixed ELF analysis contracts")?;
        assert!(error.contains("assume_default_mxcsr"), "{error}");
        assert_eq!(
            index
                .header
                .semantic_contract
                .assumptions
                .assume_default_mxcsr,
            if assume {
                ir_index::MxcsrAssumption::DefaultControlsAtOpSites
            } else {
                ir_index::MxcsrAssumption::Checked
            }
        );
    }
    assert!(origins[1].starts_with(&origins[0]));
    Ok(())
}

#[test]
fn mxcsr_guard_does_not_hide_unmodeled_opcodes() -> Test {
    let dir = TestDir::new();
    let image = dir.0.join("mixed.elf");
    // ADDSS xmm0,xmm1; PXOR mm0,mm1 (unmodeled MMX).
    fs::write(
        &image,
        x86_executable(0x401000, &[0xf3, 0x0f, 0x58, 0xc1, 0x0f, 0xef, 0xc1]),
    )
    .map_err(|e| e.to_string())?;
    let p = Program::<Elf64>::open_elf(image)?;
    let root = p.function(0x401000)?.address();
    let path = dir.0.join("mixed.index");
    publish(IndexBuildRequest::new(&p), &path)?;
    let snapshot = archive(&path)?;
    assert!(
        snapshot.functions[0].local().unmodeled_here
            && snapshot.functions[0].local().mxcsr_guard_sites == 1
    );
    let stats = query(&path, QueryRequest::Stats { top_globals: None })?;
    assert!(
        stats.contains("unmodeled instructions: 1 functions; MXCSR-control guards: 1 sites"),
        "{stats}"
    );
    let brief = inspect_image(p.image(), root, &opts(Brief))?;
    assert!(
        brief.contains("unsupported instruction")
            && brief.contains("MXCSR-control guards: 1 sites"),
        "{brief}"
    );
    let root = inspect_image(
        p.image(),
        root,
        &InspectionOptions {
            summary_only: true,
            root_only: true,
            ..opts(Brief)
        },
    )?;
    assert!(
        root.contains("Unsupported instruction sites: 1")
            && root.contains("MXCSR-control guards: 1 sites"),
        "{root}"
    );
    Ok(())
}
#[test]
fn sysv_frame_contract_keeps_the_fs_thread_pointer_but_not_gs() -> Test {
    use arch_common::abi::SYSV;
    use arch_common::registers::x86::{FS_BASE, GS_BASE};
    use ir_analysis::frame::recover;
    use ir_core::text::parse;

    // The standalone frame contract assumes the unavailable callee conforms
    // to the ABI; this is not a value or memory-origin proof about that callee.
    let body = |reg: ir_core::ast::RegId, value: &str| {
        parse(&format!(
            "\
        fn @base() -> () {{
        entry:
            call 0:bv32, 0x401000:bv64, resume
        resume:
            %base: bv64 = read_reg[{id}, bv64]
            write_reg[{id}, bv64] {value}
            ret
        }}",
            id = reg.0
        ))
    };
    let callee_saved = SYSV
        .callee_saved
        .iter()
        .copied()
        .filter(|&r| r != FS_BASE)
        .collect::<Vec<_>>();
    let previous_abi = arch_common::Abi {
        callee_saved: &callee_saved,
        ..SYSV
    };
    let preserved = body(FS_BASE, "%base")?;
    assert!(
        recover(&preserved, &SYSV)?
            .preserved_registers
            .contains(&FS_BASE)
    );
    assert!(
        !recover(&preserved, &previous_abi)?
            .preserved_registers
            .contains(&FS_BASE)
    );
    assert!(
        !recover(&body(FS_BASE, "0:bv64")?, &SYSV)?
            .preserved_registers
            .contains(&FS_BASE)
    );
    // User code may move GS across a call: writing back the post-call value restores nothing.
    assert!(
        !recover(&body(GS_BASE, "%base")?, &SYSV)?
            .preserved_registers
            .contains(&GS_BASE)
    );
    Ok(())
}

#[test]
fn embedded_fixture_uses_selected_output_contract_and_focus() -> Test {
    let baseline = fixture(&InspectionOptions {
        emit_ir: true,
        ..one(Dossier)
    })?
    .into_bytes();
    let aligned = fixture(&InspectionOptions {
        emit_ir: true,
        assume_aligned_loads: true,
        slices: vec!["return".into(), "reg:r0".into(), "site:b0:0".into()],
        ..one(Dossier)
    })?
    .into_bytes();
    let baseline = rows(&baseline);
    let aligned = rows(&aligned);
    assert_eq!(
        baseline[0]["contracts"]["aligned_dynamic_loads_assumed"],
        false
    );
    assert_eq!(
        aligned[0]["contracts"]["aligned_dynamic_loads_assumed"],
        true
    );
    assert_eq!(aligned[0]["reg_names"]["13"], "sp");
    assert_eq!(aligned[0]["reg_names"]["14"], "lr");
    assert_eq!(
        aligned
            .iter()
            .filter(|row| row["kind"] == "function")
            .count(),
        1
    );
    assert!(
        aligned
            .iter()
            .any(|row| row["kind"] == "diagnostic" && row["code"] == "function_limit")
    );
    assert!(
        row(&aligned, "annotated_l1")["ir"]
            .as_str()
            .expect("mnemonic IR")
            .contains("inspect_fixture")
    );
    let slices: Vec<_> = aligned
        .iter()
        .filter(|row| row["kind"] == "focus_slice")
        .collect();
    assert!(slices.iter().any(|row| row["label"] == "queried L1 site"));
    assert!(
        slices
            .iter()
            .any(|row| row["label"] == "register read" || row["label"] == "register write")
    );
    assert!(
        slices
            .iter()
            .any(|row| row["label"] == "ABI return control/target")
    );
    assert!(
        fixture(&InspectionOptions {
            slices: vec!["site:b999:0".into()],
            ..opts(Dossier)
        })
        .expect_err("invalid request must be rejected")
        .contains("does not exist")
    );
    let brief = inspect_fixture(
        X86,
        None,
        &InspectionOptions {
            slices: vec!["reg:rax".into()],
            ..brief()
        },
    )?;
    assert!(brief.contains("rsp"));
    assert!(brief.contains("Focused may-dependence"));
    assert!(brief.contains("inspect_fixture"));
    let text = fixture(&InspectionOptions {
        emit_ir: true,
        ..one(Text)
    })?;
    assert!(text.contains("inspect_fixture"));
    Ok(())
}

#[test]
fn declared_fixture_root_replaces_lifted_effects_in_all_reports() -> Test {
    let dir = TestDir::new();
    let manifest = |contracts: &[&str]| {
        Thumb.visit(|fixture| {
            fs::write(
                dir.0.join("manifest.json"),
                serde_json::json!({
                    "version": 1, "sha1": fixture.digest, "isa": "gba", "abi": "aapcs",
                    "contracts": contracts,
                })
                .to_string(),
            )
            .map_err(|e| e.to_string())
        })
    };
    let report = |o: InspectionOptions<'_>| fixture(&project(&Project::load(&dir.0)?, o));
    manifest(&[])?;
    let lifted = report(brief())?;
    assert!(
        lifted.contains("direct-call") && !lifted.contains("declared-contract"),
        "{lifted}"
    );
    assert!(!lifted.contains("0x2003f00"), "{lifted}");

    manifest(&["declared-callee-contracts"])?;
    fs::create_dir(dir.0.join("facts")).map_err(|e| e.to_string())?;
    let evidence = "fixture declares one byte written and a zero return";
    let mut entry = ir_analysis::Pc::default();
    Thumb.visit( |fixture| {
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
    let contract = format!(
        "{}{entry}: {evidence}",
        ir_index::whole::DECLARED_BODY_PREFIX
    );
    for options in [
        brief(),
        InspectionOptions {
            view: Clean {
                private_stack: false,
            },
            summary_only: true,
            ..brief()
        },
    ] {
        let declared = report(options)?;
        assert!(
            declared
                .lines()
                .any(|line| line.trim_start().starts_with("W ") && line.contains("0x2003f00")),
            "missing declared write: {declared}"
        );
        for expected in [
            declaration.as_str(),
            &contract,
            ir_index::whole::DECLARED_BODY_CONTRACT,
        ] {
            assert!(
                declared.contains(expected),
                "missing {expected:?}: {declared}"
            );
        }
        assert!(!declared.contains("direct-call"), "{declared}");
        // Round 16: a compact brief names only the declared bodies it uses.
        assert!(!declared.contains("unrelated body")
            && declared.contains("Contract: 1 more declared bodies of the project, neither analyzed nor called here"), "{declared}");
    }
    let verbose = report(InspectionOptions {
        verbose: true,
        ..brief()
    })?;
    assert!(
        verbose.contains("unrelated body") && !verbose.contains("more declared bodies"),
        "{verbose}"
    );
    let pseudo = report(one(Pseudo))?;
    let (header, _) = pseudo
        .split_once("\nfn ")
        .ok_or("missing pseudo function")?;
    for expected in [
        evidence,
        "declared-contract at",
        "Live body assumptions:",
        "Image contract:",
        "frame=AbiPrivateLocals",
    ] {
        assert!(header.contains(expected), "missing {expected:?}: {pseudo}");
    }
    let verbose_pseudo = report(InspectionOptions {
        verbose: true,
        ..one(Pseudo)
    })?;
    assert!(verbose_pseudo.contains(&contract), "{verbose_pseudo}");
    let dossier = rows(
        report(InspectionOptions {
            emit_ir: true,
            ..one(Dossier)
        })?
        .as_bytes(),
    );
    let contracts = dossier[0]["contracts"]["declared_callee_bodies"]
        .as_array()
        .ok_or("missing declaration contracts")?;
    assert!(contracts.iter().any(|line| line == &contract));
    let function = row(&dossier, "function");
    assert_eq!(function["declared_contract"], true);
    assert_eq!(function["declared_here"], true);
    assert_eq!(function["declared_bodies"][0]["evidence"], evidence);
    assert_eq!(function["effects"]["memory_write_count"], 1);
    assert_eq!(function["effects"]["read_input"], "absent_in_modeled_ir");
    let listing = row(&dossier, "annotated_l1")["ir"]
        .as_str()
        .ok_or("missing annotated IR")?;
    let text = report(one(Text))?;
    assert!(
        listing.lines().skip(1).all(|line| !line.contains(" @0x")),
        "{listing}"
    );
    assert!(
        text.contains(&declaration) && text.contains("0x2003f00"),
        "{text}"
    );
    Ok(())
}

/// A body standing in for a callee cannot model a return that pops the
/// stack: live inspection refuses the declaration as indexing does.
#[test]
fn live_inspection_refuses_declarations_the_abi_return_cannot_model() -> Test {
    let dir = TestDir::new();
    fs::create_dir(dir.0.join("facts")).map_err(|e| e.to_string())?;
    let mut entry = ir_analysis::Pc::default();
    X86.visit(|fixture| {
        entry = fixture.roots[0].into();
        fs::write(
            dir.0.join("manifest.json"),
            serde_json::json!({
                "version": 1, "sha1": fixture.digest, "isa": "x86", "abi": "sysv",
                "load_base": 0, "contracts": ["declared-callee-contracts"],
            })
            .to_string(),
        )
        .map_err(|e| e.to_string())
    })?;
    fs::write(
        dir.0.join("facts/contracts.jsonl"),
        serde_json::json!({
            "address": entry, "evidence": "a helper", "reads": [], "writes": [], "must_write": [],
            "memory_reads": "none", "memory_writes": "none", "returns": [],
        })
        .to_string(),
    )
    .map_err(|e| e.to_string())?;
    let error = inspect_fixture(X86, None, &project(&Project::load(&dir.0)?, brief()))
        .expect_err("a declaration the return cannot model was inspected");
    assert!(
        error.contains("declared bodies:") && error.contains("moves the stack pointer by 8 bytes"),
        "{error}"
    );
    Ok(())
}

#[test]
fn n64_declared_callee_is_live_or_indexed_according_to_discovery_limit() -> Test {
    let mut rom = vec![0; 0x1200];
    // Big endian O32: save link; jal helper; restore and return. Include each delay slot.
    for (offset, word) in [
        (0, 0x80371240u32),
        (8, 0x80001000),
        (0x1000, 0x03e08021),
        (0x1004, 0x0c000440),
        (0x100c, 0x02000008),
        (0x1100, 0x03e00008),
    ] {
        rom[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    let p = Program::<N64>::from_n64_bytes(rom)?;
    let entry = p.fr0_function(0xffff_ffff_8000_1000)?.address();
    let helper = p.fr0_function(0xffff_ffff_8000_1100)?.address();
    let dir = TestDir::new();
    fs::create_dir(dir.0.join("facts")).map_err(|e| e.to_string())?;
    fs::write(
        dir.0.join("manifest.json"),
        serde_json::json!({
            "version": 1, "sha1": p.image().digest(), "isa": "mips", "abi": "o32",
            "contracts": ["declared-callee-contracts"],
        })
        .to_string(),
    )
    .map_err(|e| e.to_string())?;
    let callee = ir_analysis::Pc::from(helper);
    let evidence = "offline helper declaration";
    let address = 0xffff_ffff_8000_4000u64 + 0xff0;
    fs::write(dir.0.join("facts/contracts.jsonl"), serde_json::json!({
        "address": callee, "evidence": evidence, "reads": [], "writes": [2], "must_write": [2],
        "memory_reads": "none", "memory_writes": {"ranges": [{"start": address, "end": address + 1}]},
        "returns": [{"register": 2, "max": 0}],
    }).to_string()).map_err(|e| e.to_string())?;
    let file = dir.0.join("fixture.index");
    let mut request = IndexBuildRequest::new(&p);
    request.project = Some(dir.0.clone());
    request.options.roots = vec![entry, helper];
    publish(request, &file)?;
    let proj = Project::load(&dir.0)?;
    let render = |limit| {
        indexed(
            &p,
            entry,
            &file,
            project(
                &proj,
                InspectionOptions {
                    limits: Limits {
                        max_functions: limit,
                        ..Default::default()
                    },
                    ..opts(Brief)
                },
            ),
        )
    };
    let live = render(2)?;
    for expected in [
        format!("declared-contract via callee {callee}: {evidence}"),
        format!("declared-contract {callee}: {evidence}"),
        format!("{address:#x}"),
    ] {
        assert!(live.contains(&expected), "missing {expected:?}: {live}");
    }
    let indexed = render(1)?;
    assert!(
        indexed.contains("recorded effect flags: [declared-contract]"),
        "{indexed}"
    );
    assert!(
        !indexed.contains("declared-contract via callee"),
        "{indexed}"
    );
    assert!(
        !indexed.contains(&format!("  declared-contract {callee}:")),
        "{indexed}"
    );
    assert!(
        !indexed
            .lines()
            .any(|line| line.trim_start().starts_with("W ")
                && line.contains(&format!("{address:#x}"))),
        "{indexed}"
    );
    let text = inspect_image(p.image(), helper, &project(&proj, one(Text)))?;
    assert!(
        text.contains(&format!("declared-contract {callee}: {evidence}"))
            && text.contains(&format!("{address:#x}")),
        "{text}"
    );
    Ok(())
}

#[test]
fn n64_local_exact_result_cannot_authorize_a_legacy_receipt() -> Test {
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
    let refused = Project::load(&dir.0)
        .err()
        .ok_or("a legacy fixed-link proof was admitted")?;
    assert!(refused.contains("legacy summary receipts"), "{refused}");
    let p = Program::<N64>::open_n64(rom_path)?;
    let mut request = IndexBuildRequest::new(&p);
    request.project = Some(dir.0.clone());
    assert!(
        publish(request, &index)
            .expect_err("invalid request must be rejected")
            .to_string()
            .contains("legacy summary receipts")
    );
    assert!(!index.exists(), "a refused admission wrote an index");
    Ok(())
}

#[test]
fn brief_slice_only_preserves_reported_sites_and_handles_no_matches() -> Test {
    let render = |seed: &str| {
        fixture(&InspectionOptions {
            slices: vec![seed.into()],
            slice_only: true,
            ..brief()
        })
    };
    let only = render("site:b0:term")?;
    assert!(
        only.contains("not executable IR") && only.contains("in-slice bb0.term"),
        "{only}"
    );
    let unmatched = render("reg:65535")?;
    assert!(
        unmatched.contains("Focus reg:65535: no matching site"),
        "{unmatched}"
    );
    // The summary sections and function evidence remain; no block is listed.
    assert!(
        unmatched.contains("L1 blocks omitted (no available slice)")
            && !unmatched.contains("  bb0:"),
        "{unmatched}"
    );
    assert!(
        unmatched.contains("Discovery") && unmatched.contains("L1 @"),
        "{unmatched}"
    );
    Ok(())
}

#[test]
fn selected_views_keep_discovery_and_label_their_contracts() -> Test {
    let render = |view| {
        fixture(&InspectionOptions {
            view,
            emit_ir: true,
            ..one(Dossier)
        })
        .map(String::into_bytes)
    };
    let default = render(View::default())?;
    assert_eq!(default, render(Canonical)?);
    let canonical = rows(&default);
    let discovery = |items: &[Value]| {
        items
            .iter()
            .filter(|row| row["kind"] == "edge" || row["kind"] == "diagnostic")
            .cloned()
            .collect::<Vec<_>>()
    };
    assert!(!discovery(&canonical).is_empty());
    for (view, name, seeded, promoted) in [
        (Guided, "fact_guided_l1", false, false),
        (
            Clean {
                private_stack: false,
            },
            "clean_l1",
            true,
            false,
        ),
        (
            Clean {
                private_stack: true,
            },
            "clean_private_stack_l1",
            true,
            true,
        ),
    ] {
        let output = rows(&render(view)?);
        assert_eq!(output[0]["analyzed_ir"], name);
        assert_eq!(
            output[0]["contracts"]["abi_entry_sp_alignment_seeded"],
            seeded
        );
        assert_eq!(
            output[0]["contracts"]["private_stack_mem2reg"].is_string(),
            promoted
        );
        assert_eq!(discovery(&output), discovery(&canonical));
        let count = &row(&output, "function")["l1_ops"];
        assert_eq!(
            count["canonical"],
            row(&canonical, "function")["l1_ops"]["canonical"]
        );
        if seeded {
            assert!(count["analyzed"].is_u64() && count["guided"].is_null());
        } else {
            assert!(count["guided"].is_u64());
        }
        assert_ne!(
            row(&output, "annotated_l1")["ir"],
            row(&canonical, "annotated_l1")["ir"]
        );
    }
    let text = fixture(&InspectionOptions {
        view: Clean {
            private_stack: true,
        },
        ..one(Text)
    })?;
    assert!(text.contains("ABI entry SP alignment seeded: true"));
    assert!(
        text.contains(
            "Private-stack mem2reg: private stack bytes are mapped, nonfaulting, plain RAM"
        )
    );
    Ok(())
}

#[test]
fn mem2reg_promotes_a_real_thumb_stack_spill_without_relabeling_it() -> Test {
    let mut rom = vec![0; 0x100];
    rom.extend_from_slice(&[
        0x81, 0xb0, // sub sp, #4
        0x00, 0x90, // str r0, [sp]
        0x00, 0x20, // movs r0, #0
        0x00, 0x98, // ldr r0, [sp]
        0x01, 0xb0, // add sp, #4
        0x70, 0x47, // bx lr
    ]);
    let p =
        Program::<Gba>::from_gba_bytes(rom, None, ir_image::AdmissionPolicy::AllowRawCartridge)?;
    let render = |private_stack| {
        inspect_image(
            p.image(),
            thumb(ROOT),
            &InspectionOptions {
                view: Clean { private_stack },
                emit_ir: true,
                ..opts(Dossier)
            },
        )
        .map(|s| rows(s.as_bytes()))
    };
    let clean = render(false)?;
    let promoted = render(true)?;
    let access_at = |items: &[Value], operation: &str, pc: &str| {
        row(items, "annotated_l1")["ir"]
            .as_str()
            .expect("L1 text")
            .lines()
            .any(|line| line.contains(operation) && line.contains(pc))
    };
    for (operation, pc) in [("write_mem[", "@0x8000102"), ("read_mem[", "@0x8000106")] {
        assert!(access_at(&clean, operation, pc));
        assert!(!access_at(&promoted, operation, pc));
    }
    let ops = |items: &[Value]| {
        row(items, "function")["l1_ops"]["analyzed"]
            .as_u64()
            .expect("L1 count")
    };
    assert!(ops(&promoted) < ops(&clean));
    Ok(())
}

#[test]
fn brief_header_is_compact_unless_verbose_without_narrowing_dossier() -> Test {
    let compact = fixture(&brief())?;
    assert!(
        compact.starts_with("Brief \"fixture thumb\" — canonical discovery L1"),
        "{compact}"
    );
    assert!(
        compact.contains("details: --verbose or --format dossier"),
        "{compact}"
    );
    for detail in ["Contracts:", "caller-readonly", "Limits:", "Notation:"] {
        assert!(!compact.contains(detail), "{detail}: {compact}");
    }
    let verbose = fixture(&InspectionOptions {
        verbose: true,
        ..brief()
    })?;
    for detail in [
        "Contracts: memory=normal",
        "caller-readonly",
        "Limits:",
        "Notation:",
        "callee-saved=",
    ] {
        assert!(verbose.contains(detail), "{detail}: {verbose}");
    }
    let dossier = rows(fixture(&one(Dossier))?.as_bytes());
    assert!(dossier[0]["contracts"]["frame_isolation"].is_string());
    assert!(
        !dossier[0]["image"]["readonly_ranges"]
            .as_array()
            .ok_or("missing readonly ranges")?
            .is_empty()
    );
    Ok(())
}
#[test]
fn real_inspection_defaults_to_an_executable_elf_entry_without_known_symbols() -> Test {
    let dir = TestDir::new();
    cartridge_fixture_with_code(&dir.0, &[0x70, 0x47], &[0x70, 0x47]);
    let p = cart(&dir)?;
    let selected = inspect_image(
        p.image(),
        p.function_by_name("arbitrary_root")?.address(),
        &opts(IrJson),
    )?
    .into_bytes();
    let automatic = inspect_image(p.image(), thumb(ROOT), &opts(IrJson))?.into_bytes();
    assert_eq!(automatic, selected);
    let report: Value = serde_json::from_slice(&automatic)?;
    assert_eq!(report["ir_json_version"], 1);
    let functions = report["functions"].as_array().ok_or("missing functions")?;
    assert_eq!(functions.len(), 1);
    assert_eq!(functions[0]["name"], "arbitrary_root");
    Ok(())
}
#[test]
fn cartridge_paths_are_typed_and_numeric_contracts_are_scoped() -> Test {
    let dir = TestDir::new();
    // push {lr}; movs r0,7; bl odd_load; pop {pc}; pool; adds r0,1; bx lr
    cartridge_fixture_with_code(
        &dir.0,
        &[0x00, 0xb5, 0x07, 0x20, 0x00, 0xf0, 0x03, 0xf8, 0x00, 0xbd],
        &[0x01, 0x30, 0x70, 0x47],
    );
    let index = dir.0.join("scoped.idx");
    let p = cart(&dir)?;
    let raw = Program::<Gba>::open_gba(dir.0.join("pokeemerald.gba"), None)?;
    assert!(raw.function_by_name("odd_load").is_err());
    assert!(Program::<Gba>::open_gba(&dir.0, None).is_err());
    assert!(Program::<Gba>::open_gba(dir.0.join("pokeemerald.gba"), Some(&dir.0)).is_err());
    assert_eq!(
        inspect_image(p.image(), thumb(ROOT), &opts(IrJson))?,
        inspect_image(
            p.image(),
            p.function_by_name("arbitrary_root")?.address(),
            &opts(IrJson)
        )?
    );
    publish(IndexBuildRequest::new(&p), &index)?;
    let snapshot = archive(&index)?;
    assert!(!p.image().executable().scopes().is_empty());
    let callee = snapshot
        .functions
        .iter()
        .find(|f| f.name == "odd_load")
        .ok_or("missing scoped callee")?;
    assert!(callee.joined().caller_ranges.is_some());
    let native = read_index(p.image(), &index, &compact())?;
    assert!(native.contract().admission.code_sha256.is_some());
    let mut altered = snapshot;
    altered
        .header
        .semantic_contract
        .assumptions
        .assume_aligned_loads = true;
    altered.write(fs::File::create(&index)?)?;
    let changed = read_index(p.image(), &index, &compact())?;
    assert_ne!(
        native.contract().assumptions,
        changed.contract().assumptions
    );
    Ok(())
}
#[test]
fn cartridge_index_binds_decode_ranges_not_rom_file_mapping() -> Test {
    let dir = TestDir::new();
    let index = dir.0.join("decode.idx");
    let text = [0x70, 0x47, 0x00, 0x00, 0x70, 0x47];
    let symbols = [
        ("$t", ROOT, 0, 0),
        ("$t.2", ROOT + 4, 0, 0),
        ("first", ROOT | 1, 2, 0x12),
        ("second", (ROOT + 4) | 1, 2, 0x12),
    ];
    let build = || -> Test<_> {
        publish(IndexBuildRequest::new(&cart(&dir)?), &index)?;
        let reader = fs::File::open(&index).map_err(|e| e.to_string())?;
        Ok(ir_index::Index::read(std::io::BufReader::new(reader))?
            .header
            .semantic_contract)
    };
    write_cartridge_fixture(&dir.0, &text, &symbols);
    let all_code = build()?;
    let mut with_data = symbols.to_vec();
    with_data.push(("$d", ROOT + 2, 0, 0));
    write_cartridge_fixture(&dir.0, &text, &with_data);
    let split = build()?;
    assert_eq!(all_code.sha1, split.sha1);
    assert_eq!(
        all_code.admission.readonly_sha256,
        split.admission.readonly_sha256
    );
    assert_ne!(all_code.admission.code_sha256, split.admission.code_sha256);
    Ok(())
}

fn raw_thumb_call_index(dir: &TestDir, leaf: &[u8]) -> Test<(PathBuf, PathBuf, String)> {
    let mut bytes = vec![0; (ROOT as u64 - 0x0800_0000) as usize];
    // push {lr}; movs r1,#9; bl ROOT+12; adds r0,r1,#0; pop {pc}
    bytes.extend([
        0x00, 0xb5, 0x09, 0x21, 0x00, 0xf0, 0x02, 0xf8, 0x08, 0x1c, 0x00, 0xbd,
    ]);
    bytes.extend_from_slice(leaf);
    let file = dir.0.join("call.gba");
    let index = dir.0.join("call.idx");
    fs::write(&file, &bytes).map_err(|e| e.to_string())?;
    let raw = Program::<Gba>::open_gba(&file, None)?;
    let mut request = IndexBuildRequest::new(&raw);
    request.options.roots = vec![thumb(ROOT), thumb(LOAD)];
    publish(request, &index)?;
    let sha1 = arch_common::image_sha1(&bytes)
        .iter()
        .map(|byte| format!("{byte:02x}"))
        .collect();
    Ok((file, index, sha1))
}

#[test]
fn root_only_index_does_not_import_overwrite_from_a_locally_replaced_callee() -> Test {
    let dir = TestDir::new();
    let (file, index, sha1) = raw_thumb_call_index(&dir, &[0x03, 0x21, 0x70, 0x47])?; // movs r1,#3; bx lr
    let p = Program::<Gba>::open_gba(file, None)?;
    let native = indexed(&p, thumb(ROOT), &index, compact())?;
    assert!(
        !native.contains("r1 = 0x9;") && !native.contains("r1:bv32 = 0x9:bv32;"),
        "{native}"
    );
    let manifest = serde_json::json!({"version": 1, "sha1": sha1, "isa": "gba", "abi": "aapcs",
        "contracts": ["declared-callee-contracts"]});
    fs::write(dir.0.join("manifest.json"), manifest.to_string()).map_err(|e| e.to_string())?;
    fs::create_dir(dir.0.join("facts")).map_err(|e| e.to_string())?;
    let replaces_leaf = serde_json::json!({"address": [arch_common::registers::gba::THUMB.0, LOAD], "evidence": "preserves r1",
        "reads": [], "writes": [], "memory_reads": "none", "memory_writes": "none"});
    fs::write(
        dir.0.join("facts/contracts.jsonl"),
        format!("{replaces_leaf}\n"),
    )
    .map_err(|e| e.to_string())?;
    let declared = indexed(
        &p,
        thumb(ROOT),
        &index,
        project(&Project::load(&dir.0)?, compact()),
    )?;
    assert!(declared.contains("r1 = 0x9;"), "{declared}");
    Ok(())
}

const PRESERVATION_LEAF: u32 = ROOT + 0x30;

fn preservation_fixture(dir: &TestDir) -> Test<(Vec<u8>, PathBuf)> {
    let mut code = [0; 0x34];
    // Both roots return r4 after the call, one directly and one through a wrapper.
    code[..10].copy_from_slice(&[0x00, 0xb5, 0x00, 0xf0, 0x15, 0xf8, 0x20, 0x00, 0x00, 0xbd]);
    code[0x10..0x1a].copy_from_slice(&[0x00, 0xb5, 0x00, 0xf0, 0x05, 0xf8, 0x20, 0x00, 0x00, 0xbd]);
    code[0x20..0x28].copy_from_slice(&[0x00, 0xb5, 0x00, 0xf0, 0x05, 0xf8, 0x00, 0xbd]);
    code[0x30..].copy_from_slice(&[0x05, 0x20, 0x70, 0x47]); // movs r0,#5; bx lr
    let rom = write_cartridge_fixture(
        &dir.0,
        &code,
        &[
            ("$t", ROOT, 0, 0),
            ("direct_caller", ROOT | 1, 10, 0x12),
            ("wrapped_caller", (ROOT + 0x10) | 1, 10, 0x12),
            ("wrapper", (ROOT + 0x20) | 1, 8, 0x12),
            ("leaf", PRESERVATION_LEAF | 1, 4, 0x12),
        ],
    );
    let index = dir.0.join("preservation.index");
    publish(IndexBuildRequest::new(&cart(dir)?), &index)?;
    Ok((rom, index))
}

fn pseudo_call_line<'a>(text: &'a str, callee: &str) -> Result<&'a str, String> {
    let call = format!("{callee}(");
    text.lines()
        .find(|line| line.contains(&call) && !line.trim_start().starts_with("fn "))
        .ok_or_else(|| format!("missing call to {callee}: {text}"))
}

fn call_writes_r4(line: &str) -> bool {
    line.split_once(" = ").is_some_and(|(outputs, _)| {
        outputs
            .trim()
            .trim_matches(['(', ')'])
            .split(", ")
            .any(|lane| lane == "r4")
    })
}

fn write_clobbering_preservation_declaration(dir: &TestDir, rom: &[u8]) -> std::io::Result<()> {
    fs::create_dir(dir.0.join("facts"))?;
    fs::write(
        dir.0.join("manifest.json"),
        serde_json::json!({
            "version": 1, "sha1": rom_digest(rom), "isa": "gba", "abi": "aapcs",
            "contracts": ["declared-callee-contracts"],
        })
        .to_string(),
    )?;
    fs::write(dir.0.join("facts/contracts.jsonl"), serde_json::json!({
        "address": [arch_common::registers::gba::THUMB.0, PRESERVATION_LEAF], "evidence": "may change r4",
        "reads": [], "writes": [4], "memory_reads": "none", "memory_writes": "none",
    }).to_string())
}

#[test]
fn pseudo_does_not_assume_preservation_for_a_clobbering_declaration() -> Test {
    let dir = TestDir::new();
    let (rom, index) = preservation_fixture(&dir)?;
    let p = cart(&dir)?;
    let native = indexed(&p, thumb(ROOT), &index, compact())?;
    assert!(
        pseudo_call_line(&native, "leaf")?.contains("ABI preservation assumed"),
        "{native}"
    );

    write_clobbering_preservation_declaration(&dir, &rom)?;
    let proj = Project::load(&dir.0)?;
    for options in [opts(Pseudo), compact()] {
        let text = indexed(&p, thumb(ROOT), &index, project(&proj, options))?;
        let call = pseudo_call_line(&text, "leaf")?;
        assert!(
            call_writes_r4(call) && !call.contains("ABI preservation assumed"),
            "{text}"
        );
    }
    Ok(())
}

#[test]
fn root_only_pseudo_does_not_assume_preservation_through_an_incomplete_wrapper() -> Test {
    use ir_index::{
        Completeness, EdgeKind, Index, IndirectRecord, PublishedSummary, SiteKind, SiteOrigin,
    };

    let dir = TestDir::new();
    let (rom, index_file) = preservation_fixture(&dir)?;
    let p = cart(&dir)?;
    let mut snapshot = Index::read(std::io::BufReader::new(fs::File::open(&index_file)?))?;
    let wrapper = snapshot
        .functions
        .iter()
        .position(|row| row.name == "wrapper")
        .ok_or("missing wrapper row")?;
    let row = &snapshot.functions[wrapper];
    let mut edge = row
        .joined()
        .calls
        .iter()
        .find(|edge| edge.kind == EdgeKind::Direct && edge.target.1 == u64::from(PRESERVATION_LEAF))
        .ok_or("missing wrapper-to-leaf call")?
        .clone();
    edge.reads = None;
    edge.args.clear();
    let open = IndirectRecord {
        block: None,
        source: Some(edge.source),
        kind: SiteKind::ComputedCall,
        origin: SiteOrigin::Unclassified,
        completeness: Completeness::Open,
        location: None,
        reason: None,
        targets: vec![],
        evidence: Default::default(),
    };
    let bare = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = row.entry;
        fixture.edit_identity().name = row.name.clone();
        fixture.edit_identity().blocks = row.blocks;
        fixture.edit_identity().ops = row.ops;
        fixture.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
        fixture.edit_joined().transitive_globals = ir_index::GlobalFootprint {
            reads: vec![ir_index::GlobalSpan::UnknownGlobal],
            writes: vec![ir_index::GlobalSpan::UnknownGlobal],
        };
        fixture
    };
    write_clobbering_preservation_declaration(&dir, &rom)?;
    for (case, row) in [
        (
            "failed with retained call",
            Some({
                let mut fixture = bare.clone();
                fixture.edit_joined().calls = vec![edge];
                fixture.fixture_failure("wrapper analysis failed".into());
                fixture
            }),
        ),
        (
            "open",
            Some({
                let mut fixture = bare;
                fixture.edit_joined().indirect_sites = Some(vec![open]);
                fixture
            }),
        ),
        ("missing", None),
    ] {
        if let Some(row) = row {
            snapshot.functions[wrapper] = row;
        } else {
            snapshot.functions.remove(wrapper);
        }
        snapshot.write(fs::File::create(&index_file)?)?;
        let native = indexed(&p, thumb(ROOT + 0x10), &index_file, compact())?;
        assert!(
            pseudo_call_line(&native, "wrapper")?.contains("ABI preservation assumed"),
            "{case}: {native}"
        );
        let declared = indexed(
            &p,
            thumb(ROOT + 0x10),
            &index_file,
            project(&Project::load(&dir.0)?, compact()),
        )?;
        let call = pseudo_call_line(&declared, "wrapper")?;
        assert!(
            call_writes_r4(call) && !call.contains("ABI preservation assumed"),
            "{case}: {declared}"
        );
    }
    Ok(())
}

#[test]
fn root_only_pseudo_does_not_assume_preservation_through_an_incompatible_wrapper() -> Test {
    use ir_index::{Index, PublishedSummary};

    let dir = TestDir::new();
    let (rom, index_file) = preservation_fixture(&dir)?;
    let p = cart(&dir)?;
    let mut snapshot = Index::read(std::io::BufReader::new(fs::File::open(&index_file)?))?;
    // The alternate decode produced a complete call inventory for its own
    // view of the wrapper, with no witness for the live call to leaf.
    snapshot.header.semantic_contract.admission.code_sha256 = Some([0; 32]);
    let wrapper = snapshot
        .functions
        .iter_mut()
        .find(|row| row.name == "wrapper")
        .ok_or("missing wrapper row")?;
    assert!(
        wrapper
            .joined()
            .calls
            .iter()
            .any(|edge| edge.target.1 == u64::from(PRESERVATION_LEAF))
    );
    *wrapper = {
        let mut fixture = PublishedSummary::fixture();
        fixture.edit_identity().entry = wrapper.entry;
        fixture.edit_identity().name = wrapper.name.clone();
        fixture.edit_identity().blocks = wrapper.blocks;
        fixture.edit_identity().ops = wrapper.ops;
        fixture.edit_joined().indirect_sites = Some(vec![]);
        fixture
    };
    snapshot.write(fs::File::create(&index_file)?)?;

    let native = indexed(&p, thumb(ROOT + 0x10), &index_file, compact())?;
    assert!(
        pseudo_call_line(&native, "wrapper")?.contains("ABI preservation assumed"),
        "{native}"
    );
    write_clobbering_preservation_declaration(&dir, &rom)?;
    let declared = indexed(
        &p,
        thumb(ROOT + 0x10),
        &index_file,
        project(&Project::load(&dir.0)?, compact()),
    )?;
    let call = pseudo_call_line(&declared, "wrapper")?;
    assert!(
        call_writes_r4(call) && !call.contains("ABI preservation assumed"),
        "{declared}"
    );
    Ok(())
}

#[test]
fn indexed_thumb_return_control_is_not_a_displayed_argument() -> Test {
    let dir = TestDir::new();
    let (file, index, _) = raw_thumb_call_index(&dir, &[0x70, 0x47])?; // bx lr
    let reader = fs::File::open(&index).map_err(|e| e.to_string())?;
    let snapshot = ir_index::Index::read(std::io::BufReader::new(reader))?;
    let row = snapshot
        .functions
        .iter()
        .find(|row| {
            row.entry == ir_analysis::Pc(arch_common::registers::gba::THUMB.0, u64::from(LOAD))
        })
        .ok_or("missing indexed leaf")?;
    assert!(row.local().direct_inputs.contains(&14), "{row:?}");
    let p = Program::<Gba>::open_gba(file, None)?;
    let text = indexed(&p, thumb(ROOT), &index, compact())?;
    let call = text
        .lines()
        .find(|line| line.contains("thumb_entry_0800010c("))
        .ok_or_else(|| text.clone())?;
    assert!(call.contains("()") && !call.contains("(lr)"), "{text}");
    Ok(())
}

#[test]
fn compact_cartridge_reports_admit_scoped_v20_register_evidence() -> Test {
    let dir = TestDir::new();
    // nop; movs r1,#9; bl odd_load; b .; nop
    let caller = [
        0xc0, 0x46, 0x09, 0x21, 0x00, 0xf0, 0x04, 0xf8, 0xfe, 0xe7, 0xc0, 0x46,
    ];
    cartridge_fixture_with_code(&dir.0, &caller, &[0x70, 0x47]); // bx lr
    let file = dir.0.join("cartridge.index");
    let p = cart(&dir)?;
    publish(IndexBuildRequest::new(&p), &file)?;
    let snapshot = ir_index::Index::read(std::io::BufReader::new(fs::File::open(&file)?))?;
    let callee = snapshot
        .functions
        .iter()
        .position(|row| row.name == "odd_load")
        .ok_or("missing indexed callee")?;
    assert!(
        snapshot.functions[callee]
            .local()
            .direct_inputs
            .contains(&14),
        "{:?}",
        snapshot.functions[callee]
    );
    assert!(
        !snapshot.functions[callee]
            .machine()
            .effects
            .arch_host_observer
    );
    let render = || indexed(&p, thumb(ROOT), &file, compact());
    let compact = render()?;
    assert!(
        pseudo_call_line(&compact, "odd_load")?.contains("odd_load()"),
        "{compact}"
    );
    assert!(
        compact.contains("rest on the matched canonical snapshot"),
        "{compact}"
    );
    assert!(
        !compact.contains("r1 = 0x9;") && !compact.contains("r1:bv32 = 0x9:bv32;"),
        "{compact}"
    );

    // A positive architectural observer must keep the pre-call write.
    let mut observing = snapshot.clone();
    let row = &mut observing.functions[callee];
    row.edit_machine().effects.arch_host_observer = true;
    row.edit_machine().effects.host_observer = true;
    if let Some(mode) = &mut row.edit_local().effects_mode {
        mode.arch_host_observer = true;
        mode.host_observer = true;
    }
    observing.write(fs::File::create(&file)?)?;
    let text = render()?;
    assert!(text.contains("r1 = 0x9;"), "{text}");

    // A different decode cannot prove a kill. Unlike positive host evidence
    // it does not demand a materialized register write: the open ABI call
    // must still observe the value as an argument.
    let mut incompatible = snapshot;
    incompatible.header.semantic_contract.admission.code_sha256 = Some([0; 32]);
    incompatible.write(fs::File::create(&file)?)?;
    let text = render()?;
    assert!(
        !text.contains("rest on the matched canonical snapshot"),
        "{text}"
    );
    assert!(
        pseudo_call_line(&text, "odd_load")?.contains("r1 = 0x9:bv32"),
        "{text}"
    );
    Ok(())
}
#[test]
fn cold_queries_resolve_hardware_on_the_stored_isa_without_a_rom() -> Test {
    let dir = TestDir::new();
    let rom_path = dir.0.join("keys.gba");
    let index = dir.0.join("keys.index");
    let mut rom = vec![0; 0x100];
    // ldr r0, [pc, #4]; ldrh r0, [r0]; bx lr; padding; .word REG_KEYINPUT
    rom.extend([1, 0x48, 0, 0x88, 0x70, 0x47, 0, 0, 0x30, 1, 0, 4]);
    fs::write(&rom_path, rom).map_err(|e| e.to_string())?;
    let p = Program::<Gba>::open_gba(&rom_path, None)?;
    let live = inspect_image(p.image(), thumb(ROOT), &opts(Brief))?;
    assert!(
        live.lines()
            .any(|line| line.contains("0x4000130:bv16") && line.contains("KEYINPUT")),
        "{live}"
    );
    let mut request = IndexBuildRequest::new(&p);
    request.options.roots = vec![thumb(ROOT)];
    publish(request, &index)?;
    drop(p);
    fs::remove_file(rom_path).map_err(|e| e.to_string())?;
    for (flag, selector) in [
        ("--who-touches", "KEYINPUT..KEYCNT"),
        ("--global-struct", "KEYINPUT"),
        ("--top-globals", "10"),
    ] {
        let text = cold(&index, flag, selector)?;
        assert!(text.contains("KEYINPUT"), "{text}");
    }
    let access = |reads_only| {
        query(
            &index,
            QueryRequest::WhoTouches {
                selector: "0x04000130..0x04000132".into(),
                reads_only,
                writes_only: !reads_only,
                offset: None,
                include_possible: false,
                selector_breakdown: false,
                witness_limit: Some(1),
            },
        )
    };
    let reads = access(true)?;
    assert!(reads.contains("8000102"), "{reads}");
    assert!(!access(false)?.contains("8000102"));
    Ok(())
}

#[test]
fn elf_arbitrary_symbols_entries_modes_and_callees() -> Test {
    let dir = TestDir::new();
    cartridge_fixture(&dir.0);
    let p = cart(&dir)?;
    let out = rows(inspect_image(p.image(), thumb(ROOT), &opts(Dossier))?.as_bytes());
    let names: Vec<_> = out
        .iter()
        .filter(|r| r["kind"] == "function")
        .map(|r| r["name"].as_str().expect("function name"))
        .collect();
    assert_eq!(names, ["arbitrary_root", "odd_load"]);
    let mappings = out[0]["image"]["mappings"]
        .as_array()
        .expect("image mappings");
    assert_eq!(mappings.len(), 1);
    assert_eq!(mappings[0]["guest_start"]["pc"], "0x8000000");
    assert!(p.function_by_name("pool_name").is_err());
    for invalid in [
        thumb(POOL),
        Address {
            pc: u64::from(ROOT + 2),
            context: ContextId(0),
        },
        Address {
            pc: u64::from(ROOT + 2),
            context: ContextId(2),
        },
    ] {
        assert!(
            inspect_image(p.image(), invalid, &opts(Text)).is_err(),
            "{invalid:?}"
        );
    }
    let entry = rows(inspect_image(p.image(), thumb(LOAD), &one(Dossier))?.as_bytes());
    assert!(
        entry
            .iter()
            .any(|r| r["kind"] == "function" && r["name"] == "odd_load")
    );
    let limited = rows(inspect_image(p.image(), thumb(ROOT), &one(Dossier))?.as_bytes());
    assert!(
        limited
            .iter()
            .any(|r| r["kind"] == "diagnostic" && r["code"] == "function_limit")
    );
    let brief = inspect_image(p.image(), thumb(ROOT), &brief())?;
    assert!(
        brief.lines().any(|line| line
            .starts_with("  target 0x800010c/1 \"odd_load\" (body unavailable):")
            && line.contains("direct-call")
            && line.contains("0x8000100/1 \"arbitrary_root\"")),
        "{brief}"
    );
    let raw = Program::<Gba>::open_gba(dir.0.join("pokeemerald.gba"), None)?;
    let raw = rows(inspect_image(raw.image(), thumb(ROOT), &opts(Dossier))?.as_bytes());
    assert_eq!(raw.iter().filter(|r| r["kind"] == "function").count(), 2);
    assert!(
        raw.iter()
            .any(|r| r["kind"] == "function" && r["function"]["pc"] == "0x800010c")
    );
    Ok(())
}

#[test]
fn elf_index_still_answers_calls_without_the_rom_or_elf() -> Test {
    use ir_analysis::Pc;
    use ir_index::{CallEdge, Index};

    let dir = TestDir::new();
    cartridge_fixture(&dir.0);
    let index = dir.0.join("fixture.index");
    let p = cart(&dir)?;
    publish(IndexBuildRequest::new(&p), &index)?;
    let first = fs::read(&index)?;
    publish(IndexBuildRequest::new(&p), &index)?;
    drop(p);
    assert_eq!(first, fs::read(&index).map_err(|e| e.to_string())?);
    let mut snapshot = Index::read(first.as_slice())?;
    let root = snapshot
        .functions
        .iter_mut()
        .find(|f| f.name == "arbitrary_root")
        .ok_or("missing index root")?;
    let branch = Pc(root.entry.0, root.entry.1 + 8);
    let entry = root.entry;
    root.edit_joined().calls.push(CallEdge {
        target: branch,
        source: entry,
        kind: ir_index::EdgeKind::StaticLocal,
        reads: None,
        location: None,
        args: Vec::new(),
    });
    snapshot.write(fs::File::create(&index).map_err(|e| e.to_string())?)?;
    fs::remove_file(dir.0.join("pokeemerald.gba")).map_err(|e| e.to_string())?;
    fs::remove_file(dir.0.join("pokeemerald.elf")).map_err(|e| e.to_string())?;
    let callers = cold(&index, "--callers", "odd_load")?;
    assert!(callers.contains("arbitrary_root"), "{callers}");
    let callees = cold(&index, "--callees", "arbitrary_root")?;
    assert!(callees.contains("odd_load"), "{callees}");
    let branch = branch.to_string();
    assert!(
        callees.contains("1 non-call transfer") && !callees.contains(&branch),
        "{callees}"
    );
    let expanded = query(
        &index,
        QueryRequest::Callees {
            selector: "arbitrary_root".into(),
            include_local: true,
            include_possible: false,
            witness_limit: None,
        },
    )?;
    assert!(
        expanded
            .lines()
            .any(|line| line.contains(&branch) && line.contains("not a call")),
        "{expanded}"
    );
    let mut broken = first;
    *broken.last_mut().ok_or("empty snapshot")? ^= 1;
    fs::write(&index, broken).map_err(|e| e.to_string())?;
    assert!(
        query(&index, QueryRequest::Stats { top_globals: None }).is_err(),
        "damaged gzip trailer accepted"
    );
    Ok(())
}

#[test]
fn live_index_enriches_unavailable_direct_callees_without_replacing_live_ir() -> Test {
    use ir_analysis::Pc;
    use ir_index::Access;

    let dir = TestDir::new();
    cartridge_fixture(&dir.0);
    let file = dir.0.join("live.index");
    let p = cart(&dir)?;
    let mut request = IndexBuildRequest::new(&p);
    request.options.private_stack_values = true;
    publish(request, &file)?;
    let mut snapshot = Index::read(fs::read(&file).map_err(|e| e.to_string())?.as_slice())?;
    let entry = Pc(THUMB.0, u64::from(LOAD));
    let callee = snapshot
        .functions
        .iter_mut()
        .find(|f| f.entry == entry)
        .ok_or("missing fixture callee")?;
    callee.edit_identity().name = "index_load".into();
    callee.edit_joined().unknown_callers = true;
    callee.edit_joined().caller_dead = vec![0];
    callee.edit_transfers().preserved = vec![4];
    callee.edit_transfers().must_write_regs = vec![1];
    callee.edit_machine().effects.unknown_write = true;
    callee.edit_joined().transitive_globals = ir_index::GlobalFootprint::unknown();
    callee.edit_joined().direct_globals = ir_index::GlobalFootprint::unknown();
    let global = Access {
        base: 0x0400_012e,
        offset: 2,
        width: 16,
        address_bits: 32,
        ..Access::default()
    };
    let cell = Access {
        base: 0x0200_0004,
        offset: 8,
        write: true,
        cell: true,
        cell_width: Some(32),
        ..global.clone()
    };
    callee.edit_local().accesses = vec![
        global.clone(),
        cell.clone(),
        Access {
            write: true,
            ..global
        },
        Access {
            write: false,
            ..cell
        },
    ];
    let save = |index: &Index| index.write(fs::File::create(&file).map_err(|e| e.to_string())?);
    save(&snapshot)?;

    let options = || InspectionOptions {
        view: Clean {
            private_stack: false,
        },
        verbose: true,
        ..brief()
    };
    let before = inspect_image(p.image(), thumb(ROOT), &options())?;
    let joined = || indexed(&p, thumb(ROOT), &file, options());
    let after = joined()?;
    assert_eq!(after, joined()?);
    assert_eq!(
        before.split_once("\nL1 @").map(|(_, l1)| l1),
        after.split_once("\nL1 @").map(|(_, l1)| l1)
    );
    assert!(
        after.contains("1 analyzed / 1 discovered functions"),
        "{after}"
    );
    for evidence in [
        "snapshot view=\"canonical\"",
        ir_index::whole::PRIVATE_STACK_VALUE_CONTRACT,
        "indexed callee 0x800010c",
        "\"odd_load\"",
        "unknown-write",
        "preserved=[r4]",
        "must-write before read=[r1]",
        "open world; unknown callers possible",
        ": [r0]",
        "globals R=1 W=1; through pointer cells R=1 W=1",
        "global 0x4000130:bv16",
        "KEYINPUT",
        "pointer-cell 0x2000004:bv32 (referent accesses) R=1 W=1",
    ] {
        assert!(after.contains(evidence), "missing {evidence:?} in {after}");
    }
    assert_eq!(after.matches("indexed callee 0x800010c").count(), 1);

    let raw = Program::<Gba>::open_gba(dir.0.join("pokeemerald.gba"), None)?;
    let after = indexed(&raw, thumb(ROOT), &file, brief())?;
    assert!(after.contains("\"index_load\""), "{after}");
    let after = indexed(&raw, thumb(ROOT), &file, opts(Brief))?;
    assert!(
        after.contains("2 analyzed / 2 discovered functions")
            && !after.contains("    indexed callee "),
        "{after}"
    );

    let mut mismatch = snapshot.clone();
    for f in &mut mismatch.functions {
        f.edit_local().param_fields.clear();
        f.edit_transfers().return_range = None;
        f.edit_joined().caller_ranges = None;
        f.edit_call_observations().clear();
        f.edit_joined().entry_coverage = None;
        f.edit_joined().entry_witness = None;
        f.edit_local().field_deps.clear();
        f.edit_local().field_deps_truncated = f
            .local()
            .accesses
            .iter()
            .any(|a| a.write && a.site.is_some());
        f.edit_local().field_payload_incomplete = false;
        f.edit_joined().method_slots.clear();
        f.edit_local().delegated_accesses.clear();
        (
            f.edit_local().param_fields_truncated,
            f.edit_joined().method_slots_truncated,
        ) = (false, false);
    }
    let header = mismatch.header.clone();
    for (field, value) in [
        ("SHA-1", "0000000000000000000000000000000000000000"),
        ("ISA", "mips"),
        ("ABI", "eabi"),
    ] {
        match field {
            "SHA-1" => mismatch.header.semantic_contract.sha1 = value.into(),
            "ISA" => mismatch.header.semantic_contract.isa = value.into(),
            _ => mismatch.header.semantic_contract.abi = value.into(),
        }
        save(&mismatch)?;
        let error = joined().expect_err("mismatched snapshot").to_string();
        assert!(error.contains(field), "{error}");
        mismatch.header = header.clone();
    }

    let callee = snapshot
        .functions
        .iter_mut()
        .find(|f| f.entry == entry)
        .ok_or("missing fixture callee")?;
    // `fixture_failure` replaces the component with `Failed`, clearing local/transfer fields.
    callee.fixture_failure("unavailable body".into());
    callee.edit_joined().calls.clear();
    callee.edit_joined().caller_ranges = None;
    callee.edit_joined().method_slots.clear();
    callee.edit_joined().method_slots_truncated = false;
    (
        callee.edit_joined().caller_arguments,
        callee.edit_joined().caller_arguments_incomplete,
    ) = (vec![], false);
    save(&snapshot)?;
    let after = indexed(&raw, thumb(ROOT), &file, brief())?;
    assert!(
        after.contains("summary failed") && after.contains("caller-dead outputs unknown"),
        "{after}"
    );
    assert!(!after.contains("preserved=[r4]") && !after.contains("pointer-cell 0x2000004"));

    let callee = snapshot
        .functions
        .iter_mut()
        .find(|f| f.entry == entry)
        .ok_or("missing fixture callee")?;
    callee.edit_identity().entry.0 = arch_common::registers::gba::ARM.0;
    save(&snapshot)?;
    let after = indexed(&raw, thumb(ROOT), &file, brief())?;
    assert!(
        after.contains("not recorded; effects, register facts and caller-dead outputs unknown"),
        "{after}"
    );
    assert!(
        !after.contains("index_load") && !after.contains("summary failed"),
        "{after}"
    );
    Ok(())
}

#[test]
fn live_fixture_index_enriches_multiple_functions_and_rejects_ignored_uses() -> Test {
    let dir = TestDir::new();
    let file = dir.0.join("fixture.index");
    publish(IndexBuildRequest::fixture(Thumb), &file)?;
    let snapshot = archive(&file)?;
    let index =
        Thumb.visit(|f| CalleeIndex::from_snapshot(&snapshot, &f.digest, "gba", "aapcs"))?;
    let render = |root_only| {
        fixture(&InspectionOptions {
            limits: Limits {
                max_functions: 2,
                ..Default::default()
            },
            resources: InspectionResources {
                index: Some(&index),
                ..Default::default()
            },
            root_only,
            ..opts(Brief)
        })
    };
    let output = render(false)?;
    assert!(
        output.contains("2 analyzed / 2 discovered functions"),
        "{output}"
    );
    assert!(
        output.matches("    indexed callee ").count() >= 2,
        "{output}"
    );
    let root = render(true)?;
    assert_eq!(
        root.lines().filter(|line| line.starts_with("L1 @")).count(),
        1,
        "{root}"
    );
    assert!(root.contains("indexed callee "), "{root}");
    for options in [
        InspectionOptions {
            resources: InspectionResources {
                index: Some(&index),
                ..Default::default()
            },
            ..opts(Text)
        },
        InspectionOptions {
            slice_only: true,
            ..brief()
        },
        InspectionOptions {
            slices: vec!["return".into()],
            slice_only: true,
            ..opts(Dossier)
        },
    ] {
        assert!(fixture(&options).is_err());
    }
    assert!(
        inspect_fixture(
            X86,
            None,
            &InspectionOptions {
                resources: InspectionResources {
                    index: Some(&index),
                    ..Default::default()
                },
                ..brief()
            }
        )
        .is_err()
    );
    Ok(())
}
#[test]
fn guarded_stack_forwarding_is_an_explicit_index_contract() -> Test {
    let dir = TestDir::new();
    cartridge_fixture(&dir.0);
    let file = dir.0.join("snapshot.jsonl");
    for enabled in [false, true] {
        let p = cart(&dir)?;
        let mut request = IndexBuildRequest::new(&p);
        request.options.private_stack_values = enabled;
        publish(request, &file)?;
        let index = ir_index::Index::read(fs::read(&file).map_err(|e| e.to_string())?.as_slice())?;
        assert_eq!(
            index
                .header
                .contracts
                .iter()
                .any(|c| c == ir_index::whole::PRIVATE_STACK_VALUE_CONTRACT),
            enabled
        );
    }
    Ok(())
}

#[test]
fn raw_project_exposes_annotations_not_invented_accesses() -> Test {
    let project = concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../ir-analysis/tests/fixtures/project"
    );
    let image = format!("{project}/image.gba");
    let dir = TestDir::new();
    let index = dir.0.join("raw.index");
    let p = Program::<Gba>::open_gba(&image, None)?;
    let mut request = IndexBuildRequest::new(&p);
    request.project = Some(project.into());
    publish(request, &index)?;
    let proj = Project::load(Path::new(project))?;
    let entry = *proj.entries.keys().next().ok_or("entry")?;
    let layout = cold(&index, "--global-struct", "02000000")?;
    let report = rows(
        inspect_image(
            p.image(),
            entry,
            &InspectionOptions {
                resources: InspectionResources {
                    project: Some(&proj),
                    ..Default::default()
                },
                ..opts(Dossier)
            },
        )?
        .as_bytes(),
    );
    assert_eq!(report[0]["analyzed_ir"], "canonical_discovery_l1");
    assert_eq!(report[0]["l3_projection_contract"], Value::Null);
    for label in ["fixture_state", "counter"] {
        assert!(layout.contains(label), "{layout}");
    }
    let span = cold(&index, "--who-touches", "02000001..02000004")?;
    assert!(
        span.contains("overlay_root") && span.contains("observed direct access"),
        "{span}"
    );
    let brief = inspect_image(
        p.image(),
        entry,
        &InspectionOptions {
            resources: InspectionResources {
                project: Some(&proj),
                ..Default::default()
            },
            ..opts(Brief)
        },
    )?;
    assert!(
        brief.contains("overlay_root") && brief.contains("FixtureState"),
        "{brief}"
    );
    Ok(())
}

#[test]
fn rom_does_not_authorize_an_inferred_indirect_target() -> Test {
    // ldr r0, literal; bx r0; readonly Thumb pointer; then a valid Thumb opcode
    // at its destination. The file alone doesn't make that destination code.
    let mut rom = vec![0; 0x100];
    rom.extend_from_slice(&[
        0x00, 0x48, 0x00, 0x47, 0x09, 0x01, 0x00, 0x08, 0x70, 0x47, 0x00, 0x00,
        // A separate entry: ldr r0, 0x8000114; ldrh r0,[r0]; bx lr; pad; literal.
        0x01, 0x48, 0x00, 0x88, 0x70, 0x47, 0x00, 0x00, 0x30, 0x01, 0x00, 0x04,
    ]);
    let p =
        Program::<Gba>::from_gba_bytes(rom, None, ir_image::AdmissionPolicy::AllowRawCartridge)?;
    let out = rows(
        inspect_image(
            p.image(),
            thumb(ROOT),
            &InspectionOptions {
                emit_ir: true,
                ..opts(Dossier)
            },
        )?
        .as_bytes(),
    );
    // With the entry stack pointer and return address in place, the constant
    // jump is a tail call to an address the decoder refuses: unavailable code.
    let refused = |r: &serde_json::Value| r["target"]["pc"] == "0x8000108";
    assert!(
        out.iter().any(|r| r["kind"] == "edge"
            && r["transfer"] == "call"
            && refused(r)
            && r["target_is_discovered_function_entry"] == false),
        "{out:?}"
    );
    assert!(
        out.iter()
            .any(|r| r["kind"] == "diagnostic" && r["code"] == "unavailable" && refused(r)),
        "{out:?}"
    );
    let ir = row(&out, "annotated_l1")["ir"]
        .as_str()
        .ok_or("missing IR text")?;
    assert!(
        !ir.contains("@0x8000108/"),
        "raw pointer target did not authorize a decode: {ir}"
    );
    assert!(inspect_image(p.image(), thumb(0x100), &opts(Text)).is_err());
    assert!(p.arm_function(0x08000101).is_err());
    let render = |view| {
        inspect_image(
            p.image(),
            thumb(LOAD),
            &InspectionOptions {
                view,
                slices: vec!["mmio".into()],
                ..opts(Dossier)
            },
        )
        .map(|s| rows(s.as_bytes()))
    };
    let mmio = render(Canonical)?;
    assert!(
        mmio.iter()
            .any(|r| r["kind"] == "mmio_touch" && r["label"] == "KEYINPUT")
    );
    let seed = mmio
        .iter()
        .find(|r| r["kind"] == "focus_slice" && r["label"] == "hardware read")
        .ok_or("missing hardware slice")?;
    assert_eq!(seed["direction"], "forward");
    assert_eq!(seed["seed"]["pcs"][0]["pc"], "0x800010e");
    for view in [
        Guided,
        Clean {
            private_stack: false,
        },
    ] {
        let selected = render(view)?;
        let seed = selected
            .iter()
            .find(|r| r["kind"] == "focus_slice" && r["label"] == "hardware read")
            .ok_or("missing transformed-view hardware slice")?;
        assert_eq!(seed["seed"]["pcs"][0]["pc"], "0x800010e");
    }
    Ok(())
}
#[cfg(feature = "gba-replay")]
mod replay {
    use super::*;
    fn capture(
        p: &Program<Gba>,
        trace: &Path,
        o: &InspectionOptions<'_>,
    ) -> Result<Vec<u8>, String> {
        let mut out = Vec::new();
        inspect_captures(p.image(), [trace.to_owned()], o, &mut out)?;
        Ok(out)
    }
    fn hardware_load_trace(dir: &Path, rom: &[u8]) -> Result<PathBuf, String> {
        let trace = dir.join("offline.trace");
        let digest = rom_digest(rom);
        // The odd LDRH rotates 0x03fe to 0xfe000003. Replay with an aligned-only
        // model would reject the recorded result even though the static query is opt-in.
        fs::write(
            &trace,
            format!(
                "\
mgba-trace 1 gba-le\n\
meta offline {digest} 1 1\n\
initial 3f 04000131 0 0 0 0 0 0 0 0 0 0 0 0 03000080 08000111 0800010c\n\
ram 02000000 00\n\
step 0800010c t 8800\n\
read 2 04000130 03fe\n\
state 3f fe000003 0 0 0 0 0 0 0 0 0 0 0 0 03000080 08000111 0800010e\n\
final 3f fe000003 0 0 0 0 0 0 0 0 0 0 0 0 03000080 08000111 0800010e\n\
endram 02000000 00\n\
end\n"
            ),
        )
        .map_err(|e| e.to_string())?;
        Ok(trace)
    }

    #[test]
    fn hardware_replays_unaligned_access_independently_of_opt_in_query() -> Test {
        let dir = TestDir::new();
        let rom = cartridge_fixture(&dir.0);
        let trace = hardware_load_trace(&dir.0, &rom)?;
        let p = cart(&dir)?;
        let out = rows(&capture(
            &p,
            &trace,
            &InspectionOptions {
                assume_aligned_loads: true,
                emit_ir: true,
                slices: vec!["reg:r0".into()],
                view: Clean {
                    private_stack: true,
                },
                ..one(Dossier)
            },
        )?);
        let headers: Vec<_> = out.iter().filter(|r| r["kind"] == "header").collect();
        assert_eq!(headers.len(), 2);
        assert!(
            headers
                .iter()
                .all(|header| header["analyzed_ir"] == "clean_private_stack_l1"
                    && header["contracts"]["private_stack_mem2reg"].is_string())
        );
        assert_eq!(
            headers[0]["contracts"]["aligned_dynamic_loads_assumed"],
            false
        );
        assert_eq!(
            headers[1]["contracts"]["aligned_dynamic_loads_assumed"],
            true
        );
        for selected in out.split(|r| r["kind"] == "header").skip(1) {
            assert!(selected.iter().any(|r| r["kind"] == "annotated_l1"));
            assert!(selected.iter().any(|r| r["kind"] == "focus_slice"));
        }
        let capture = row(&out, "gba_capture");
        assert_eq!(capture["verification"]["steps"], 1);
        assert_eq!(
            capture["verification"]["scope"],
            "recorded_execution_only_not_static_assumptions"
        );
        let bus = row(&out, "gba_cpu_bus");
        assert_eq!(bus["event"]["bus"]["label"], "KEYINPUT");
        assert_eq!(
            bus["cpu_memory_site"]["aligned_dynamic_loads_assumed"],
            false
        );
        assert_eq!(bus["cpu_memory_site"]["ir_view"], "canonical_discovery_l1");
        assert_eq!(
            bus["cpu_memory_site"]["scope"],
            "capture_correlation_not_selected_report"
        );
        Ok(())
    }

    #[test]
    fn hardware_text_streams_analysis_and_correlation_to_the_supplied_writer() -> Test {
        use std::io::{self, Write};

        struct Cutoff {
            remaining: usize,
            error: io::ErrorKind,
        }
        impl Write for Cutoff {
            fn write(&mut self, data: &[u8]) -> io::Result<usize> {
                if self.remaining == 0 {
                    return Err(io::Error::new(self.error, "hardware output stopped"));
                }
                let written = data.len().min(self.remaining);
                self.remaining -= written;
                Ok(written)
            }
            fn flush(&mut self) -> io::Result<()> {
                Ok(())
            }
        }

        let dir = TestDir::new();
        let rom = cartridge_fixture(&dir.0);
        let trace = hardware_load_trace(&dir.0, &rom)?;
        let p = cart(&dir)?;
        let options = InspectionOptions {
            assume_aligned_loads: true,
            slices: vec!["reg:r0".into()],
            ..opts(Text)
        };
        let text = String::from_utf8(capture(&p, &trace, &options)?)?;
        assert!(
            text.contains("KEYINPUT") && text.contains("Replay does not validate aligned loads"),
            "{text}"
        );
        for marker in [
            "Call graph (",
            "Machine-edge evidence from capture correlation",
            "Observed CPU hardware bus events",
        ] {
            let remaining = text
                .find(marker)
                .ok_or_else(|| format!("missing {marker:?} in writer output"))?;
            for error in [io::ErrorKind::PermissionDenied, io::ErrorKind::BrokenPipe] {
                let mut out = Cutoff { remaining, error };
                assert_eq!(
                    inspect_captures(p.image(), [trace.clone()], &options, &mut out)
                        .expect_err("invalid request must be rejected"),
                    "hardware output stopped"
                );
            }
        }
        Ok(())
    }

    #[test]
    fn hardware_project_restricts_both_static_reports_but_not_capture_correlation() -> Test {
        let dir = TestDir::new();
        let rom = cartridge_fixture(&dir.0);
        let trace = hardware_load_trace(&dir.0, &rom)?;
        let p = cart(&dir)?;
        let render = |view| {
            capture(
                &p,
                &trace,
                &project(
                    &Project::load(&dir.0)?,
                    InspectionOptions {
                        assume_aligned_loads: true,
                        view,
                        ..opts(Dossier)
                    },
                ),
            )
        };
        assert!(inspect_captures(p.image(), [], &opts(Text), &mut Vec::new()).is_err());
        let mut manifest = serde_json::json!({
            "version": 1, "sha1": rom_digest(&rom), "isa": "gba", "abi": "aapcs",
            "contracts": ["strict-flat-memory", "normal"],
            "code": [{"context": 1, "start": ROOT, "end": POOL}],
            "memory": [{"kind": "immutable", "start": POOL, "end": LOAD}],
        });
        let save = |manifest: &Value| {
            fs::write(dir.0.join("manifest.json"), manifest.to_string()).map_err(|e| e.to_string())
        };
        save(&manifest)?;
        let output = rows(&render(Canonical)?);
        let headers: Vec<_> = output.iter().filter(|r| r["kind"] == "header").collect();
        assert_eq!(headers.len(), 2);
        for header in headers {
            assert_eq!(header["discovery_counts"]["functions"], 0);
            assert_eq!(
                header["image"]["readonly_ranges"],
                serde_json::json!([{
                    "start": format!("{POOL:#x}"), "end_exclusive": format!("{LOAD:#x}"), "byte_len": 4
                }])
            );
        }
        assert_eq!(
            row(&output, "gba_cpu_bus")["correlation"],
            "unique_pc_context_width_direction"
        );
        assert!(
            render(Clean {
                private_stack: true
            })
            .expect_err("invalid request must be rejected")
            .contains("strict flat memory")
        );
        manifest["contracts"] = serde_json::json!(["precise-faults"]);
        save(&manifest)?;
        assert!(
            render(Canonical)
                .expect_err("project requires precise faults")
                .contains("requires precise faults")
        );
        manifest["contracts"] = serde_json::json!(["normal"]);
        manifest["sha1"] = "0000000000000000000000000000000000000000".into();
        save(&manifest)?;
        assert!(
            render(Canonical)
                .expect_err("wrong project image")
                .contains("project SHA-1 mismatch")
        );
        manifest["sha1"] = rom_digest(&rom).into();
        manifest["isa"] = "x86".into();
        manifest["abi"] = "sysv".into();
        let obj = manifest.as_object_mut().expect("manifest object");
        obj.remove("code");
        obj.remove("memory");
        save(&manifest)?;
        assert!(
            render(Canonical)
                .expect_err("wrong project target")
                .contains("project ISA/ABI mismatch")
        );
        Ok(())
    }

    #[test]
    fn hardware_forwards_matched_index_to_both_views() -> Test {
        use ir_index::Index;

        let dir = TestDir::new();
        // Both halfwords are bx lr; the first returns and the ELF extent is four bytes.
        let rom = cartridge_fixture_with_callee(&dir.0, [0x70, 0x47, 0x70, 0x47]);
        let digest = rom_digest(&rom);
        let trace = dir.0.join("caller.trace");
        // Only the caller is sampled. Neither static report may pull in the
        // unsampled callee body; indexed facts are descriptive only.
        let regs = "0 0 0 0 0 0 0 0 0 0 0 0 0";
        fs::write(
            &trace,
            format!(
                "\
mgba-trace 1 gba-le\n\
meta offline {digest} 1 1\n\
initial 3f {regs} 03000080 08000111 08000100\n\
ram 0300007c 00000000\n\
step 08000100 t b500\n\
write 4 0300007c 08000111\n\
state 3f {regs} 0300007c 08000111 08000102\n\
final 3f {regs} 0300007c 08000111 08000102\n\
endram 0300007c 11010008\n\
end\n"
            ),
        )
        .map_err(|e| e.to_string())?;
        let p = cart(&dir)?;
        let index_file = dir.0.join("hardware.index");
        publish(IndexBuildRequest::new(&p), &index_file)?;
        let index = read_index(p.image(), &index_file, &brief())?;
        let options = InspectionOptions {
            assume_aligned_loads: true,
            slice_only: true,
            slices: vec!["site:b0:term".into()],
            resources: InspectionResources {
                index: Some(&index),
                ..Default::default()
            },
            ..brief()
        };
        let brief = String::from_utf8(capture(&p, &trace, &options)?)?;
        for selected in brief.split("Brief \"GBA hardware").skip(1) {
            assert!(
                selected.contains("indexed callee 0x800010c")
                    && selected.contains("not executable IR"),
                "{selected}"
            );
        }
        assert_eq!(
            brief.matches("indexed callee 0x800010c").count(),
            2,
            "{brief}"
        );

        let snapshot = Index::read(fs::read(&index_file).map_err(|e| e.to_string())?.as_slice())?;
        for (field, invalid) in [
            ("SHA-1", "0000000000000000000000000000000000000000"),
            ("ISA", "mips"),
            ("ABI", "eabi"),
        ] {
            let mut bad = snapshot.clone();
            match field {
                "SHA-1" => bad.header.semantic_contract.sha1 = invalid.into(),
                "ISA" => bad.header.semantic_contract.isa = invalid.into(),
                _ => bad.header.semantic_contract.abi = invalid.into(),
            }
            bad.write(fs::File::create(&index_file).map_err(|e| e.to_string())?)?;
            let error = read_index(p.image(), &index_file, &options)
                .err()
                .ok_or("mismatched hardware index was accepted")?;
            assert!(error.contains(field), "{error}");
        }
        Ok(())
    }
}
#[test]
fn ir_json_is_deterministic_and_preserves_defs_uses_and_provenance() -> Test {
    let options = InspectionOptions {
        root_only: true,
        ..opts(IrJson)
    };
    let bytes = fixture(&options)?.into_bytes();
    let ir: Value = serde_json::from_slice(&bytes)?;
    assert_eq!(
        serde_json::from_slice::<Value>(&serde_json::to_vec(&ir)?)?,
        ir
    );
    assert_eq!(fixture(&options)?.into_bytes(), bytes);
    assert_eq!(ir["ir_json_version"], 1);
    assert_eq!(ir["contracts"]["view"], "Canonical");
    let functions = ir["functions"].as_array().ok_or("missing functions")?;
    let mut use_count = 0;
    let mut source_count = 0;
    for function in functions {
        let blocks = function["blocks"].as_array().ok_or("missing blocks")?;
        let mut widths = std::collections::BTreeMap::new();
        let mut record = |binding: &Value| {
            assert!(
                widths
                    .insert(
                        binding["id"].as_u64().expect("SSA ID"),
                        binding["width_bits"].as_u64().expect("width")
                    )
                    .is_none()
            );
        };
        for binding in function["parameters"].as_array().ok_or("missing params")? {
            record(binding);
        }
        for block in blocks {
            for binding in block["parameters"]
                .as_array()
                .ok_or("missing block params")?
            {
                record(binding);
            }
            for inst in block["instructions"].as_array().ok_or("missing insts")? {
                for binding in inst["results"].as_array().ok_or("missing results")? {
                    record(binding);
                }
            }
        }
        for block in blocks {
            for inst in block["instructions"].as_array().ok_or("missing insts")? {
                for arg in inst["args"].as_array().ok_or("missing operands")? {
                    if arg["kind"] == "value" {
                        assert_eq!(
                            widths
                                .get(&arg["id"].as_u64().expect("use SSA ID"))
                                .copied(),
                            arg["width_bits"].as_u64()
                        );
                        use_count += 1;
                    }
                }
                for original in inst["provenance"].as_array().ok_or("missing provenance")? {
                    let pc = original["pc"].as_str().ok_or("missing PC")?;
                    assert!(u64::from_str_radix(pc.trim_start_matches("0x"), 16)? != 0);
                    assert_eq!(
                        original["bytes_hex"].as_str().ok_or("missing bytes")?.len(),
                        4
                    );
                    source_count += 1;
                }
            }
        }
    }
    assert!(use_count > 0 && source_count > 0);
    Ok(())
}

#[test]
fn all_architecture_fixture_ir_json_is_one_document() -> Test {
    let all: Value =
        serde_json::from_str(&inspect_fixture_set(&[Arm, Thumb, X86], &opts(IrJson))?)?;
    assert_eq!(all["ir_json_version"], 1);
    let fixtures = all["fixtures"].as_array().ok_or("missing fixture array")?;
    assert_eq!(fixtures.len(), 3);
    for mode in [Arm, Thumb, X86] {
        let one: Value = serde_json::from_str(&inspect_fixture(mode, None, &opts(IrJson))?)?;
        assert!(fixtures.contains(&one), "{mode:?}");
    }
    Ok(())
}

#[test]
fn ir_json_does_not_count_a_project_hint_for_bl_as_an_indirect_edge() -> Test {
    let dir = TestDir::new();
    let rom = cartridge_fixture_with_callee(&dir.0, [0x05, 0x20, 0x70, 0x47]);
    let sha1: String = arch_common::image_sha1(&rom)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::create_dir(dir.0.join("facts"))?;
    fs::write(
        dir.0.join("manifest.json"),
        serde_json::json!({"version":1,"isa":"gba","abi":"aapcs","sha1":sha1}).to_string(),
    )?;
    fs::write(
        dir.0.join("facts/targets.jsonl"),
        serde_json::json!({
            "source":[1, ROOT + 4],"target":[1, LOAD],"origin":"human","kind":"call"
        })
        .to_string(),
    )?;
    let p = cart(&dir)?;
    let proj = Project::load(&dir.0)?;
    let dossier =
        rows(inspect_image(p.image(), thumb(ROOT), &project(&proj, opts(Dossier)))?.as_bytes());
    assert!(
        dossier
            .iter()
            .any(|row| row["kind"] == "edge" && row["evidence"] == "project_hint"),
        "{dossier:?}"
    );
    let ir: Value = serde_json::from_str(&inspect_image(
        p.image(),
        thumb(ROOT),
        &project(
            &proj,
            InspectionOptions {
                root_only: true,
                ..opts(IrJson)
            },
        ),
    )?)?;
    assert_eq!(
        ir["functions"][0]["live_indirect_edges"],
        serde_json::json!([])
    );
    assert_eq!(ir["module"], "GBA cartridge ELF");
    assert_eq!(ir["functions"][0]["proved_receipt"], Value::Null);
    assert!(!ir.to_string().to_ascii_lowercase().contains("emerald"));
    Ok(())
}
#[test]
fn annotations_only_unrestricted_project_preserves_all_image_roots() -> Test {
    let dir = TestDir::new();
    let elf_path = dir.0.join("plain.elf");
    let raw = x86_executable(0x401000, &[0xb8, 0x07, 0x00, 0x00, 0x00, 0xc3]); // mov eax, 7; ret
    fs::write(&elf_path, &raw).map_err(|e| e.to_string())?;
    let bare_idx = dir.0.join("bare.index");
    let proj_idx = dir.0.join("proj.index");
    let proj_dir = dir.0.join("proj");
    fs::create_dir_all(proj_dir.join("facts")).map_err(|e| e.to_string())?;
    fs::write(
        proj_dir.join("manifest.json"),
        serde_json::json!({"version": 1, "sha1": rom_digest(&raw), "isa": "x86", "abi": "sysv"})
            .to_string(),
    )
    .map_err(|e| e.to_string())?;
    fs::write(
        proj_dir.join("facts/annotations.jsonl"),
        serde_json::json!({"type": "global", "base": 0x402000, "name": "g_demo"}).to_string()
            + "\n",
    )
    .map_err(|e| e.to_string())?;
    let p = Program::<Elf64>::open_elf(elf_path)?;
    publish(IndexBuildRequest::new(&p), &bare_idx)?;
    let mut request = IndexBuildRequest::new(&p);
    request.project = Some(proj_dir);
    publish(request, &proj_idx)?;
    let bare = ir_index::Index::read(std::io::BufReader::new(
        fs::File::open(&bare_idx).map_err(|e| e.to_string())?,
    ))?;
    let proj = ir_index::Index::read(std::io::BufReader::new(
        fs::File::open(&proj_idx).map_err(|e| e.to_string())?,
    ))?;
    assert_eq!(bare.functions, proj.functions);
    assert_eq!(bare.header.semantic_contract, proj.header.semantic_contract);
    assert_eq!(bare.header.contracts, proj.header.contracts);
    Ok(())
}
