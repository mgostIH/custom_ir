// Exercise the actual example adapter under ordinary workspace tests without spawning Cargo.
#[path = "../examples/inspect_module.rs"]
mod inspect_driver;

use std::{fs, path::{Path, PathBuf}, sync::atomic::{AtomicUsize, Ordering}};
use serde_json::Value;

fn run(args: &[&str]) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    inspect_driver::run_to(args.iter().copied().map(str::to_owned), &mut out)?;
    Ok(out)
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
fn dossier_cli_rejects_missing_hardware_inputs() {
    for args in [["--dossier", "--hardware", ""], ["--dossier", "--hardware", "checkout"]] {
        let result = run(&args.into_iter().filter(|arg| !arg.is_empty()).collect::<Vec<_>>());
        assert!(result.expect_err("incomplete hardware arguments").starts_with("inspect_module [--dossier]"));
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
        (&["--real", "--entry", "0x100000000"], "32-bit hexadecimal"),
        (&["--real", "--entry", "--thumb"], "requires a value"),
        (&["--real", "--entry", "8000100", "--thumb", "--arm"], "mutually exclusive"),
        (&["--fixture", "x86", "--assume-aligned-loads"], "GBA-only contract"),
        (&["--fixture", "thumb", "--max-functions", "0"], "positive integer"),
        (&["--fixture", "thumb", "--symbol", "entry"], "select roots only"),
        (&["--hardware", "checkout", "trace", "--entry", "8000100"], "trace entry roots"),
        (&["--hardware", "checkout", "trace", "--view", "canonical"], "correlation view are fixed"),
        (&["--hardware", "checkout", "trace", "--view", "clean"], "correlation view are fixed"),
        (&["--hardware", "checkout", "trace", "--mem2reg"], "correlation view are fixed"),
        (&["--rom", "missing.gba", "--entry", "8000100"], "explicit"),
        (&["--rom", "missing.gba", "--symbol", "entry"], "no symbol table"),
    ] {
        let error = run(args).expect_err("invalid query options");
        assert!(error.contains(reason), "{args:?}: {error}");
    }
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
    assert!(brief.contains("SysV AMD64"));
    assert!(brief.contains("rsp"));
    assert!(brief.contains("Focused may-dependence"));
    assert!(brief.contains("inspect_fixture"));
    let text = String::from_utf8(run(&["--fixture", "thumb", "--format", "text", "--max-functions", "1", "--emit-ir"])?).map_err(|e| e.to_string())?;
    assert!(text.contains("inspect_fixture"));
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

// Linked ARM/Thumb ELF plus matching cartridge: main calls a non-default
// symbol, then returns. An explicit data mapping separates them.
const ROOT: u32 = 0x0800_0100;
const POOL: u32 = ROOT + 8;
const LOAD: u32 = ROOT + 12;

fn cartridge_fixture(dir: &Path) -> Vec<u8> {
    const TEXT: [u8; 16] = [
        0x00, 0xb5, 0x00, 0xf0, 0x03, 0xf8, 0x00, 0xbd, // push {lr}; bl LOAD; pop {pc}
        0x30, 0x01, 0x00, 0x04, // $d literal
        0x00, 0x88, 0x70, 0x47, // ldrh r0,[r0]; bx lr
    ];
    let strings = b"\0$t\0$d\0$t.2\0arbitrary_root\0odd_load\0pool_name\0";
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
    elf.extend_from_slice(&TEXT);
    let strtab = elf.len() as u32;
    elf.extend_from_slice(strings);
    elf.resize(elf.len().next_multiple_of(4), 0);
    let symtab = elf.len() as u32;
    elf.extend_from_slice(&[0; 16]);
    for (name, value, size, info) in [
        ("$t", ROOT, 0, 0),
        ("$d", POOL, 0, 0),
        ("$t.2", LOAD, 0, 0),
        ("arbitrary_root", ROOT | 1, 8, 0x12),
        ("odd_load", LOAD | 1, 4, 0x12),
        ("pool_name", POOL, 4, 0x11),
    ] {
        let mut sym = [0; 16];
        u32(&mut sym, 0, offset(strings, name));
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
        (".text", 1, 6, ROOT, text, TEXT.len() as u32, 0, 0, 4, 0),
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
    rom.extend_from_slice(&TEXT);
    fs::write(dir.join("pokeemerald.elf"), elf).expect("write fixture ELF");
    fs::write(dir.join("pokeemerald.gba"), &rom).expect("write fixture cartridge");
    rom
}

#[test]
fn elf_arbitrary_symbols_entries_modes_and_callees() -> Result<(), String> {
    let dir = TestDir::new();
    cartridge_fixture(&dir.0);
    let out = rows(&run(&[
        "--real", dir.path(), "--format", "dossier", "--symbol", "arbitrary_root",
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
        ("--entry", "08000102", "alignment"),
    ] {
        let mut args = vec!["--real", dir.path(), flag, value];
        if reason == "alignment" { args.push("--arm"); }
        assert!(run(&args).expect_err("invalid ELF entry").contains(reason));
    }
    let entry = rows(&run(&["--dossier", "--real", dir.path(), "--entry", "800010c", "--max-functions", "1"])?);
    assert!(entry.iter().any(|r| r["kind"] == "function" && r["name"] == "odd_load"));
    let limited = rows(&run(&["--real", dir.path(), "--dossier", "--symbol", "arbitrary_root", "--max-functions", "1"])?);
    assert!(limited.iter().any(|r| r["kind"] == "diagnostic" && r["code"] == "function_limit"));
    let raw = dir.0.join("pokeemerald.gba");
    let raw = rows(&run(&["--rom", raw.to_str().ok_or("non-UTF-8 path")?, "--entry", "8000100", "--thumb", "--dossier"])?);
    assert_eq!(raw.iter().filter(|r| r["kind"] == "function").count(), 2);
    assert!(raw.iter().any(|r| r["kind"] == "function" && r["function"]["pc"] == "0x800010c"));
    Ok(())
}

#[test]
fn elf_index_still_answers_calls_without_the_rom_or_elf() -> Result<(),String> {
    let dir = TestDir::new();
    cartridge_fixture(&dir.0);
    let index = dir.0.join("fixture.index");
    let path = index.to_str().ok_or("non-UTF8 path")?;
    let args = ["--real", dir.path(), "--index-all", "--index-out", path];
    run(&args)?;
    let first = fs::read(&index).map_err(|e| e.to_string())?;
    run(&args)?;
    assert_eq!(first, fs::read(&index).map_err(|e| e.to_string())?);
    fs::remove_file(dir.0.join("pokeemerald.gba")).map_err(|e|e.to_string())?;
    fs::remove_file(dir.0.join("pokeemerald.elf")).map_err(|e|e.to_string())?;
    let callers=String::from_utf8(run(&["--query-index",path,"--callers","odd_load"])?).map_err(|e|e.to_string())?;
    assert!(callers.contains("arbitrary_root"), "{callers}");
    let callees=String::from_utf8(run(&["--query-index",path,"--callees","arbitrary_root"])?).map_err(|e|e.to_string())?;
    assert!(callees.contains("odd_load"), "{callees}");
    let mut broken = first;
    *broken.last_mut().ok_or("empty snapshot")? ^= 1;
    fs::write(&index, broken).map_err(|e| e.to_string())?;
    assert!(run(&["--query-index",path,"--stats"]).is_err(), "damaged gzip trailer accepted");
    Ok(())
}

#[test]
fn guarded_stack_forwarding_is_an_explicit_index_contract() -> Result<(), String> {
    let dir = TestDir::new();
    cartridge_fixture(&dir.0);
    let file = dir.0.join("snapshot.jsonl");
    let path = file.to_str().ok_or("non-UTF8 path")?;
    for enabled in [false, true] {
        let mut args = vec!["--real", dir.path(), "--index-all", "--index-out", path];
        if enabled { args.push("--index-private-stack-values"); }
        run(&args)?;
        let index = ir_analysis::index::Index::read(fs::read(&file).map_err(|e| e.to_string())?.as_slice())?;
        assert_eq!(index.header.contracts.iter().any(|c| c == ir_analysis::whole::PRIVATE_STACK_VALUE_CONTRACT), enabled);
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
        emerald_save::cartridge::rom_bytes(&bytes,at.pc,len as usize)
    })?;
    let (&at,bound)=summaries.iter().next().ok_or("missing fixture summary")?;
    let code=emerald_save::cartridge::rom_bytes(&bytes,at.pc,bound.record.body_len as usize)?;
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
    assert!(out.iter().any(|r| r["kind"] == "diagnostic" && r["code"] == "residual_indirect"));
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

#[test]
fn hardware_replays_unaligned_access_independently_of_opt_in_query() -> Result<(), String> {
    let dir = TestDir::new();
    let rom = cartridge_fixture(&dir.0);
    let trace = dir.0.join("offline.trace");
    let digest: String = arch_common::image_sha1(&rom).iter().map(|byte| format!("{byte:02x}")).collect();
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
    let out = rows(&run(&[
        "--hardware", dir.path(), trace.to_str().ok_or("non-UTF-8 trace path")?, "--format", "dossier",
        "--assume-aligned-loads", "--max-functions", "1", "--emit-ir", "--slice", "reg:r0",
    ])?);
    let headers: Vec<_> = out.iter().filter(|r| r["kind"] == "header").collect();
    assert_eq!(headers.len(), 2);
    assert_eq!(headers[0]["contracts"]["aligned_dynamic_loads_assumed"], false);
    assert_eq!(headers[1]["contracts"]["aligned_dynamic_loads_assumed"], true);
    assert!(out.iter().any(|r| r["kind"] == "annotated_l1"));
    assert!(out.iter().any(|r| r["kind"] == "focus_slice"));
    let capture = row(&out, "gba_capture");
    assert_eq!(capture["verification"]["steps"], 1);
    let bus = row(&out, "gba_cpu_bus");
    assert_eq!(bus["event"]["bus"]["label"], "KEYINPUT");
    assert_eq!(bus["cpu_memory_site"]["aligned_dynamic_loads_assumed"], false);
    Ok(())
}
