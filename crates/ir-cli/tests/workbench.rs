#![cfg(test)]

use std::{fs, path::{Path, PathBuf}};

use arch_common::{Lifter, Window};
use ir_core::{ast::{Op, Operand, Term, ValueId}, provenance::Address};
use serde_json::{Value, json};

#[path = "support/eval_elf.rs"]
#[allow(dead_code, reason = "these tests do not use an index")]
mod fixture;
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
#[allow(dead_code, reason = "this integration test only needs a rebased entry")]
mod pe_fixture;

struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        let dir = (0..).map(|n| parent.join(format!("custom-ir-workbench-{}-{n}", std::process::id())))
            .find(|path| match fs::create_dir(path) {
                Ok(()) => true,
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(err) => panic!("temporary directory: {err}"),
            }).expect("temporary directory");
        Self(dir)
    }
    fn write(&self, name: &str, data: impl AsRef<[u8]>) -> PathBuf {
        let path = self.0.join(name);
        fs::write(&path, data).expect("write fixture");
        path
    }
}
impl Drop for Temp {
    fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); }
}
fn path(p: &Path) -> &str { p.to_str().expect("UTF-8 path") }
fn checked(args: &[&str]) -> Vec<u8> {
    let run = fixture::invoke(args);
    assert!(run.status.success(), "{args:?}: {}", String::from_utf8_lossy(&run.stderr));
    run.stdout
}
fn rejected(args: &[&str], reason: &str) {
    let run = fixture::invoke(args);
    assert!(!run.status.success() && run.stdout.is_empty(), "{args:?}: {run:?}");
    assert!(String::from_utf8_lossy(&run.stderr).contains(reason), "{args:?}: {run:?}");
}
fn json_output(args: &[&str]) -> Value { serde_json::from_slice(&checked(args)).expect("JSON response") }

const OPT_INPUT: &str = "fn @workbench(%a: bv32, %7: bv32) -> bv32 {
entry:
    %x: bv32 = xor %a, %7
    %y: bv32 = and %a, %7
    %twice: bv32 = mul 2:bv32, %y
    %sum: bv32 = add %x, %twice
    %succ: bv32 = add %a, 1:bv32
    %product: bv32 = mul %a, %succ
    %low: bv32 = and %product, 1:bv32
    %odd: bv1 = ne %low, 0:bv32
    br_if %odd, dead, good
 dead:
    ret 99:bv32
 good:
    ret %sum
}";

#[test]
fn opt_rewrites_mba_and_prunes_opaque_branch_with_identical_eval() {
    let dir = Temp::new();
    let mut f = ir_core::text::parse(OPT_INPUT).expect("workbench fixture");
    let mut lift = arch_x86::X86.lift(Window {
        address: Address { context: ir_core::ast::ContextId(0), pc: 0 }, bytes: &[0x40, 0x0f, 0xb6, 0xc7], // movzx eax,dil
    }).expect("relift bytecode snippet");
    // Bind the snippet's architectural ports separately from the workbench's SSA parameters.
    let mut relifted = std::mem::take(&mut lift.function.blocks[0].insts);
    for i in &mut relifted {
        for binding in &mut i.results { binding.id = ValueId(binding.id.0 + 1000); }
        for operand in &mut i.args {
            if let Operand::Value(id) = operand { id.0 += 1000; }
        }
    }
    f.blocks[2].insts = relifted;
    let input = dir.write("input.ir", f.to_string());
    let original = checked(&["opt", path(&input)]);
    assert!(original.starts_with(b"// Contract: standalone-ir; verified L1"));
    let parse = |bytes| ir_core::text::parse(std::str::from_utf8(bytes).expect("output UTF-8")).expect("output IR");
    assert_eq!(parse(&original), f);
    let simplified = checked(&["opt", path(&input), "--simplify", "--cse", "--saturate", "--smt-prune"]);
    let optimized = parse(&simplified);
    let insts = || optimized.blocks.iter().flat_map(|b| &b.insts);
    assert!(insts().any(|i| i.op == Op::Binary(ir_core::ast::Binary::Add) && i.args == f.params.iter().map(|p| Operand::Value(p.id)).collect::<Vec<_>>()) || {
        let args: Vec<_> = f.params.iter().rev().map(|p| Operand::Value(p.id)).collect();
        insts().any(|i| i.op == Op::Binary(ir_core::ast::Binary::Add) && i.args == args)
    }, "{}", String::from_utf8_lossy(&simplified));
    assert!(!optimized.blocks.iter().any(|b| matches!(b.term, Term::BranchIf { .. })));
    assert!(insts().filter(|i| matches!(i.op, Op::ZExt(_))).count() <= 1, "{}", String::from_utf8_lossy(&simplified));
    let optimized = dir.write("opt.ir", &simplified);
    for (a, b, result) in [("0xf5", "0x80", "0x175"), ("0xffffffff", "1", "0x0")] {
        let evaluate = |file| json_output(&["eval", "--ir", path(file), "--arg", &format!("p0={a}"), "--arg", &format!("%7={b}"),
            "--abi", "sysv", "--reg", "rdi=0xbeef", "--format", "json"]);
        let before = evaluate(&input);
        let after = evaluate(&optimized);
        assert_eq!(before["source"], "standalone-ir");
        assert_eq!(before["verdict"]["kind"], "Returned", "{before}");
        assert_eq!(after["verdict"], before["verdict"]);
        assert_eq!(after["return_values"], before["return_values"]);
        assert_eq!(after["return_values"], json!([result]));
        assert_eq!(after["final_regs"]["rax"], "0xef");
    }
    let pseudo = checked(&["opt", path(&optimized), "--format", "pseudo"]);
    assert!(String::from_utf8_lossy(&pseudo).contains("Image contract: standalone-ir"));
    let exported = json_output(&["opt", path(&optimized), "--format", "ir-json"]);
    assert_eq!(exported["ir_json_version"], 1);
    assert_eq!(exported["contracts"]["image"]["origin"], "standalone-ir");
    assert_eq!(exported["functions"].as_array().expect("functions").len(), 1);
}

#[test]
fn standalone_eval_and_check_share_parameter_selectors() {
    let dir = Temp::new();
    let input = dir.write("identity.ir", "fn @identity(%input_byte: bv8) -> bv8 { entry:\nret %input_byte\n}");
    let input = path(&input);
    for name in ["p0", "%0", "%input_byte", "input_byte"] {
        let args = format!("{name}=0x2a");
        let evaluated = json_output(&["eval","--ir",input,"--arg",&args,"--format","json"]);
        assert_eq!(evaluated["return_values"], json!(["0x2a"]), "{name}");
        let dependence = format!("entry:{name}:{name}[0+1]");
        let checked = fixture::invoke(&["check","--ir",input,"--depends-on",&dependence,"--format","json"]);
        assert_eq!(checked.status.code(), Some(1), "{name}: {checked:?}");
        let report: Value = serde_json::from_slice(&checked.stdout).expect("dependence verdict");
        assert_eq!(report["observations"][0]["dependence_kind"], "value", "{name}: {report}");
    }
}

#[test]
fn check_distinguishes_registers_parameters_and_unsigned_aliases() {
    let dir = Temp::new();
    let input = dir.write("selectors.ir", "fn @selectors(%reg0: bv8, %u_limit: bv8, %_limit: bv8, %u-0: bv8, %u7: bv8) -> bv8 {
entry:
    write_reg[0, bv8] 7:bv8
    ret %reg0
}");
    let input = path(&input);
    let base = ["check", "--ir", input];
    let run = |args: &[&str]| fixture::invoke(&[&base[..], args].concat());
    let result = run(&["--assert", "entry:reg0 == 7 && %reg0 == p0 && u_limit<=u_limit",
        "--bounds", "entry:reg0", "--depends-on", "entry:%reg0:reg0", "--format", "json"]);
    assert!(result.status.success(), "{result:?}");
    let report: Value = serde_json::from_slice(&result.stdout).expect("check report");
    let rows = report["observations"].as_array().expect("observations");
    assert_eq!(rows[0]["verdict"], "proved");
    assert_eq!(rows[1]["outer"]["unsigned"], json!([7, 7]));
    assert_eq!(rows[2]["verdict"], "independent");
    assert_eq!(run(&["--assert", "entry:reg0 == %reg0"]).status.code(), Some(1));
    for formula in ["p0>=u-0", "p0 >= u-0", "p0>=u7"] {
        let result = run(&["--assert", &format!("entry:{formula}")]);
        assert_eq!(result.status.code(), Some(1), "{formula}: {result:?}");
    }
    let result = run(&["--assert", "entry:p0 >=u 0"]);
    assert!(result.status.success(), "{result:?}");
    rejected(&["check", "--ir", input, "--project", dir.0.to_str().expect("UTF-8"), "--reach", "entry"],
        "--project cannot be combined with --ir");
}

#[test]
fn eval_standalone_scratch_and_budgets() {
    let dir = Temp::new();
    let buffer = dir.write("buffer.ir", "fn @buffer(%byte: bv8) -> bv8 { entry:
        %ptr: bv32 = read_reg[0, bv32]
        %old: bv8 = read_mem[bv8, le, align=1] %ptr
        %next: bv8 = add %old, %byte
        write_mem[bv8, le, align=1] %ptr, %next
        ret %next
    }");
    let eval = |opts: &[&str]| json_output(&[&["eval", "--ir", path(&buffer), "--arg", "%byte=3", "--format", "json"], opts].concat());
    let buf = eval(&["--buf-hex", "r0=0501", "--inspect-mem", "0:2"]);
    assert_eq!(buf["return_values"], json!(["0x8"]));
    assert_eq!(buf["buffers"]["r0"]["preview"]["hex"], "0801");
    assert_eq!(buf["inspected_memory"][0]["preview"]["hex"], "0801");
    assert_eq!(eval(&["--buf", "r0=2", "--max-steps", "1"])["verdict"]["kind"], "StepLimit");
    for (flag, val, diagnostic) in [
        ("--buf", "r0=65537", "buffer size"),
        ("--buf-hex", "r0=00x", "hexadecimal byte pairs"),
        ("--max-steps", "1000001", "max_steps"),
        ("--elf", "not-opened", "cannot be combined"),
        ("--arg", "bad", "expects NAME=VALUE"),
        ("--format", "pseudo", "expects text or json"),
    ] {
        rejected(&["eval", "--ir", path(&buffer), flag, val], diagnostic);
    }
    rejected(&["eval", "--ir", path(&buffer), "--arg", "%byte=3", "--arg", "0=1"], "duplicate binding");
    let text = checked(&["eval", "--ir", path(&buffer), "--arg", "0=1", "--buf", "0=1"]);
    assert!(String::from_utf8_lossy(&text).contains("return_values: [\"0x1\"]"));
    let invalid = dir.write("bad.ir", "this is not IR");
    rejected(&["eval", "--ir", path(&invalid)], "bad.ir");
    rejected(&["opt", path(&invalid)], "bad.ir");
    let invalid = dir.write("wrong-type.ir", "fn @bad() -> bv8 { entry: ret 1:bv32\n}");
    rejected(&["opt", path(&invalid), "--simplify"], "wrong-type.ir");
    rejected(&["opt", path(&buffer), "--cse", "--cse"], "repeated --cse");
}

#[test]
fn learn_x86_dispatch_table_and_nested_stack_returns() {
    let dir = Temp::new();
    let mut elf = fixture::image();
    for (off, bytes) in [
        (0x1360, &[0x8b, 0x47, 0xf8, 0x83, 0xf8, 1, 0x77, 7, 0xff, 0x24, 0xc5, 0x40, 0x20, 0x40, 0, 0xc3][..]),
        (0x1380, &[0x31, 0xc0, 0x40, 0x80, 0xfe, 0x7e, 0x0f, 0x94, 0xc0, 0x89, 0x47, 0xf8, 0xc3]),
        (0x13a0, &[0x48, 0x83, 0xec, 8, 0xe8, 0x27, 0, 0, 0, 0x48, 0x83, 0xc4, 8, 0xc3]),
        (0x13d0, &[0x31, 0xc0, 0x89, 0x47, 0xf8, 0xc3]),
    ] {
        elf[off..off+bytes.len()].copy_from_slice(bytes);
    }
    elf[0x2040..0x2048].copy_from_slice(&0x401380u64.to_le_bytes());
    elf[0x2048..0x2050].copy_from_slice(&0x4013a0u64.to_le_bytes());
    let image = dir.write("fixture.elf", elf);
    let base = json!({
        "initial":0, "state":{"reg":"rdi","offset":-8,"width":32}, "registers":{"rdi":"0x500008"},
        "inputs":[{"name":"byte","register":"rsi","width":8,"domain":"full"}]
    });
    let learn = |contract: &Value| {
        let file = dir.write("machine.json", contract.to_string());
        json_output(&["learn", path(&file), "--elf", path(&image), "--format", "json"])
    };
    let mut table = base.clone();
    table["table"] = json!({"address":"0x402040","count":2});
    let result = learn(&table);
    assert_eq!(result["contract"]["abi"], "sysv");
    assert_eq!(result["equivalence"], "unsat-lifted-ir");
    assert_eq!(result["machine"]["states"], json!([0,1]));
    let assert_transitions = |m: &Value| {
        assert_eq!(m["equivalence"], "unsat-lifted-ir");
        let rows = m["machine"]["transitions"].as_array().expect("transition rows");
        for state in 0..=1 {
            for byte in 0..=255 {
                let agrees = |guard: &Value| {
                    let signed = guard["signed"] == true;
                    let word = |n| if signed && n >= 128 { n - 256 } else { n };
                    let (a, b) = (word(byte), word(guard["value"].as_i64().expect("guard bound")));
                    match guard["operator"].as_str().expect("guard operator") {
                        "==" => a == b, "!=" => a != b, "<" => a < b, ">=" => a >= b,
                        op => panic!("unexpected guard operator {op}"),
                    }
                };
                let matches: Vec<_> = rows.iter().filter(|row| row["state"] == state
                    && row["guard"].as_array().expect("row guard").iter().all(agrees))
                    .map(|r| r["output"].clone()).collect();
                let expected = if state == 0 { json!({"next":u32::from(byte == 0x7e),"emits":[]}) }
                    else { json!({"next":0,"emits":["call 0x4013d0"]}) };
                assert_eq!(matches, [expected], "state {state}, byte {byte}: {m}");
            }
        }
    };
    assert_transitions(&result);
    table["entry"] = json!("0x401360");
    assert_transitions(&learn(&table));
    let mut single = base.clone();
    single["handlers"] = json!(["0x401360"]);
    assert_transitions(&learn(&single));
    let mut live_flags = base;
    live_flags["entry"] = json!("undefined_branch");
    let file = dir.write("live-flags.json", live_flags.to_string());
    rejected(&["learn", path(&file), "--elf", path(&image)], "reachable trap");
}

#[test]
fn learn_initial_image_data_is_opt_in_and_resets_each_tick() {
    let dir = Temp::new();
    let elf = dir.write("fixture.elf", fixture::image());
    let machine = dir.write("state.json", json!({
        "initial":0, "entry":"mutate_initial", "state":{"register":"rax","width":8},
        "inputs":[{"name":"byte","register":"rdi","width":8,"domain":"full"}]
    }).to_string());
    let flags = ["learn", path(&machine), "--elf", path(&elf), "--format", "json"];
    assert_eq!(json_output(&flags)["machine"]["states"], json!([0,1]));
    assert_eq!(json_output(&[&flags[..], &["--include-initial-data", "--assume-default-mxcsr"]].concat())
        ["machine"]["states"], json!([0,18]));
}

#[test]
fn learn_reserves_stack_sentinel_even_in_unadmitted_image_segments() {
    let dir = Temp::new();
    let machine = dir.write("state.json", json!({
        "initial":0, "entry":"mutate_initial", "state":{"register":"rax","width":8}
    }).to_string());
    for (flags, name) in [(7u32, "rwx.elf"), (6, "rw.elf"), (1, "x.elf")] {
        let mut elf = fixture::image();
        let header = 64 + 56; // Move the unrelated second PT_LOAD to just below the sentinel.
        let pc = 0x7fff_ff00_0000u64 - 0x1000;
        elf[header + 4..header + 8].copy_from_slice(&flags.to_le_bytes());
        elf[header + 16..header + 24].copy_from_slice(&pc.to_le_bytes());
        elf[header + 24..header + 32].copy_from_slice(&pc.to_le_bytes());
        elf[header + 40..header + 48].copy_from_slice(&0x2000u64.to_le_bytes()); // Sentinel in zero fill.
        let elf = dir.write(name, elf);
        rejected(&["learn", path(&machine), "--elf", path(&elf)], "sentinel overlaps the mapped image");
    }
}

#[test]
fn learn_raw_boot_image_infers_o32_and_executes_return_delay_slot() {
    let dir = Temp::new();
    let mut rom = vec![0; 0x1008];
    rom[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    rom[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    rom[0x1000..0x1004].copy_from_slice(&0x03e0_0008u32.to_be_bytes()); // jr $ra
    rom[0x1004..].copy_from_slice(&0x3082_0001u32.to_be_bytes()); // andi $v0,$a0,1
    let rom = dir.write("fixture.z64", rom);
    let machine = dir.write("state.json", json!({
        "initial":0, "entry":"0x80000400", "state":{"register":"v0","width":1},
        "inputs":[{"name":"byte","register":"a0","width":1,"domain":"full"}]
    }).to_string());
    let learned = json_output(&["learn", path(&machine), "--n64", path(&rom), "--format", "json"]);
    assert_eq!(learned["contract"]["abi"], "o32");
    assert_eq!(learned["equivalence"], "unsat-lifted-ir");
    assert_eq!(learned["machine"]["states"], json!([0,1]));
    for old in [&["--rom", path(&rom)][..], &["--n64", "--rom", path(&rom)]] {
        rejected(&[&["learn", path(&machine)][..], old].concat(), "use --n64 PATH");
    }
    let index = dir.0.join("fixture.index");
    let base = ["n64", "--n64", path(&rom)];
    checked(&[&base[..], &["--index-all", "--index-out", path(&index)]].concat());
    for format in ["brief", "pseudo"] {
        let run = |flag| checked(&[&base[..], &["--root-only", flag, path(&index), "--format", format]].concat());
        assert_eq!(run("--query-index"), run("--index"));
    }
}

#[test]
fn learn_o32_relative_cell_uses_the_lifted_memory_address() {
    let dir = Temp::new();
    let mut rom = vec![0; 0x1010];
    for (at, word) in [(0, 0x8037_1240u32), (8, 0x8000_0400), (0x1000, 0x30a2_0001), // andi $v0,$a1,1
        (0x1004, 0x03e0_0008), (0x1008, 0xa082_0001)] { // jr $ra; sb $v0,1($a0)
        rom[at..at + 4].copy_from_slice(&word.to_be_bytes());
    }
    let rom = dir.write("fixture.z64", rom);
    for base in ["0x80000500", "0xffffffff80000500"] {
        let machine = dir.write("relative.json", json!({
            "initial":0, "entry":"0x80000400", "state":{"reg":"a0","offset":1,"width":8},
            "registers":{"a0":base}, "inputs":[{"name":"byte","register":"a1","width":8,"range":[0,1]}]
        }).to_string());
        let learned = json_output(&["learn", path(&machine), "--n64", path(&rom), "--format", "json"]);
        assert_eq!(learned["equivalence"], "unsat-lifted-ir");
        assert_eq!(learned["machine"]["states"], json!([0,1]));
    }
}

#[test]
fn learn_rebased_pe_infers_win64_and_returns_via_stack() {
    let dir = Temp::new();
    let mut image = pe_fixture::fixture(false);
    let offset = pe_fixture::file_offset(&image, pe_fixture::ENTRY_RVA);
    image[offset..offset+4].copy_from_slice(&[0x0f, 0xb6, 0xc1, 0xc3]); // movzx eax,cl; ret
    let pe = dir.write("fixture.exe", image);
    let machine = dir.write("state.json", json!({
        "initial":0, "entry":"entry_probe", "state":{"register":"rax","width":1},
        "inputs":[{"name":"byte","register":"rcx","width":1,"domain":"full"}]
    }).to_string());
    let learned = json_output(&["learn", path(&machine), "--pe", path(&pe), "--base", "0x180000000", "--format", "json"]);
    assert_eq!(learned["contract"]["abi"], "win64");
    assert_eq!(learned["equivalence"], "unsat-lifted-ir");
    assert_eq!(learned["machine"]["states"], json!([0,1]));
}

#[test]
fn learn_rejects_a_loader_bound_import_at_the_stack_sentinel() {
    let dir = Temp::new();
    let image = pe_fixture::fixture(false);
    let size = u32::from_le_bytes(image[0x98 + 56..0x98 + 60].try_into().expect("PE SizeOfImage"));
    // The PE loader puts its first eager import just after SizeOfImage.
    let base = format!("{:#x}", 0x7fff_ff00_0000u64 - u64::from(size));
    let pe = dir.write("fixture.exe", image);
    let machine = dir.write("state.json", json!({
        "initial":0, "entry":"entry_probe", "state":{"register":"rax","width":8}
    }).to_string());
    rejected(&["learn", path(&machine), "--pe", path(&pe), "--base", &base], "sentinel overlaps a loader-bound import");
}

fn thumb_pair() -> (Vec<u8>, Vec<u8>) {
    let mut elf = vec![0; 0x258];
    let word = |bytes: &mut [u8], at, value: u32| bytes[at..at + 4].copy_from_slice(&value.to_le_bytes());
    let code = [1, 0x20, 0x70, 0x47]; // movs r0,#1; bx lr
    elf[..7].copy_from_slice(b"\x7fELF\x01\x01\x01");
    elf[16..20].copy_from_slice(&[2, 0, 40, 0]); // ET_EXEC, EM_ARM
    word(&mut elf, 20, 1);
    word(&mut elf, 24, 0x0800_0101);
    word(&mut elf, 32, 0x190);
    elf[40..52].copy_from_slice(&[52, 0, 0, 0, 0, 0, 40, 0, 5, 0, 4, 0]);
    elf[0x80..0x84].copy_from_slice(&code);
    word(&mut elf, 0xa0, 1);
    word(&mut elf, 0xa4, 0x0800_0100);
    elf[0xae] = 1;
    elf[0xc0..0xc4].copy_from_slice(b"\0$t\0");
    let section_names = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
    elf[0xd0..0xd0+section_names.len()].copy_from_slice(section_names);
    for (i, section) in [
        [1, 1, 6, 0x0800_0100, 0x80, 4, 0, 0, 2, 0],
        [7, 2, 0, 0, 0x90, 32, 3, 2, 4, 16],
        [15, 3, 0, 0, 0xc0, 4, 0, 0, 1, 0],
        [23, 3, 0, 0, 0xd0, section_names.len() as u32, 0, 0, 1, 0],
    ].into_iter().enumerate() {
        for (j, value) in section.into_iter().enumerate() { word(&mut elf, 0x190 + (i + 1) * 40 + j * 4, value); }
    }
    let mut rom = vec![0; 0x2_0000];
    rom[0x100..0x104].copy_from_slice(&code);
    (elf, rom)
}

#[test]
fn project_clips_cartridge_discovery_and_numeric_admission() -> Result<(), String> {
    use ir_workbench::claim::{MachineMemory, MachinePreparation, prepare_machine};
    let (elf, rom) = thumb_pair();
    let image = ir_image::admit(ir_image::ImageSource::Gba { rom: &rom, symbols: Some(&elf) },
        Default::default(), Default::default()).map_err(|e| e.to_string())?;
    let dir = Temp::new();
    let code = ir_analysis::project::CodeRange { context: 1, start: 0x0800_0102, end: 0x0800_0104 };
    dir.write("manifest.json", json!({"version":1,"isa":"gba","abi":"aapcs","sha1":image.digest(),"code":[code]}).to_string());
    let project = ir_analysis::project::Project::load(&dir.0)?;
    let memory = MachineMemory::new(&image, Some(&project))?;
    let expected = ir_index::ImageAdmission::from_scoped_ranges(&[code], image.executable().scopes(), &[]);
    assert_eq!(memory.admission().expect("admission").code_sha256, expected.code_sha256);
    let at = |pc| Address { context: arch_common::registers::gba::THUMB, pc };
    assert!(prepare_machine(&image, MachinePreparation::new(&memory, at(code.start - 2))).is_err());
    let admitted = prepare_machine(&image, MachinePreparation::new(&memory, at(code.start))).map_err(|e| e.to_string())?;
    assert_eq!(admitted.entry, Some(at(code.start)));
    Ok(())
}

#[test]
fn learn_matched_cartridge_infers_aapcs_and_handles_thumb_interwork() {
    let dir = Temp::new();
    let (elf, rom) = thumb_pair();
    dir.write("pokeemerald.elf", elf);
    dir.write("pokeemerald.gba", rom);
    let machine = dir.write("state.json", json!({
        "initial":0, "entry":"0x08000101", "state":{"register":"r0","width":8},
        "inputs":[{"name":"byte","register":"r1","width":1,"domain":"full"}]
    }).to_string());
    let learned = json_output(&["learn", path(&machine), "--real", path(&dir.0), "--format", "json"]);
    assert_eq!(learned, json_output(&["learn", path(&machine), "--real", "--checkout", path(&dir.0), "--format", "json"]));
    rejected(&["learn", path(&machine), "--real", path(&dir.0), "--checkout", "other"], "conflicting image directories");
    rejected(&["learn", path(&machine), "--real", path(&dir.0.join("pokeemerald.gba"))], "matched cartridge directory");
    assert_eq!(learned["contract"]["abi"], "aapcs");
    assert_eq!(learned["equivalence"], "unsat-lifted-ir");
    assert_eq!(learned["machine"]["states"], json!([0,1]));
}

#[test]
fn learn_decimal_entry_string_matches_numeric_entry_in_both_source_modes() {
    let dir = Temp::new();
    let elf = dir.write("fixture.elf", fixture::image());
    dir.write("tick.ir", "fn @tick() -> () { entry:\n write_mem[bv8, le, align=1] 16:bv64, 1:bv8\n ret\n}");
    for (c, source) in [
        (json!({"initial":0, "state":{"register":"rax","width":8}}), vec!["--elf", path(&elf)]),
        (json!({"initial":0,"state":{"address":16,"width":8},"link_register":1,"result_register":0,"bodies":{"4198976":"tick.ir"}}), Vec::new()),
    ] {
        let run = |entry| {
            let mut cfg = c.clone();
            cfg["entry"] = entry;
            let machine = dir.write("decimal.json", cfg.to_string());
            let out = json_output(&[&["learn", path(&machine), "--format", "json"], source.as_slice()].concat());
            out["machine"].clone()
        };
        assert_eq!(run(json!(4198976)), run(json!("4198976")));
    }
}

#[test]
fn eval_standalone_has_no_guest_return_boundary_or_stack() {
    let dir = Temp::new();
    for (ir, verdict) in [
        ("fn @jump() -> () { entry:\n indirect_jump 0:bv32, 0x7ffefffffff0:bv64\n}", "UnmodeledCall"),
        ("fn @stack() -> bv64 { entry:\n %x: bv64 = read_mem[bv64, le, align=8] 0x7fff00000008:bv64\n ret %x\n}", "UnmappedRead"),
    ] {
        let file = dir.write("boundary.ir", ir);
        assert_eq!(json_output(&["eval","--ir",path(&file),"--format","json"])["verdict"]["kind"], verdict);
    }
}

#[test]
fn eval_standalone_position_has_precedence_and_bindings_share_the_register_cap() {
    let dir = Temp::new();
    let f = dir.write("args.ir", "fn @params(%p1: bv8, %p0: bv8) -> bv8 { entry:\n ret %p1\n}");
    let prefix = ["eval","--ir",path(&f),"--format","json"];
    for (keys, first) in [(["p0=1","p1=2"], "0x1"), (["0=1","1=2"], "0x1"), (["%p0=1","%p1=2"], "0x2")] {
        assert_eq!(json_output(&[&prefix[..], &["--arg",keys[0],"--arg",keys[1]]].concat())["return_values"], json!([first]));
    }
    let f = dir.write("bindings.ir", "fn @f() -> () { entry:\n write_reg[5, bv8] 1:bv8\n ret\n}");
    rejected(&["eval","--ir",path(&f),"--reg","r5=256"], "register r5:");
    rejected(&["eval","--ir",path(&f),"--buf","r5=1"], "requires a 32- or 64-bit pointer register");
    let bindings: Vec<_> = (0..64).map(|id| format!("r{id}=0")).collect();
    let args: Vec<_> = ["eval","--ir",path(&f),"--buf","r64=1"].into_iter()
        .chain(bindings.iter().flat_map(|b| ["--reg",b.as_str()])).collect();
    rejected(&args, "64 combined register bindings");
}

#[test]
fn opt_smt_prune_alone_preserves_surviving_join_arguments_and_emits_verified_l1() {
    let dir = Temp::new();
    let f = dir.write("join.ir", "fn @join(%x: bv8) -> bv8 { entry:
        %y: bv8 = add %x, 1:bv8
        %p: bv8 = mul %x, %y
        %odd: bv1 = trunc[bv1] %p
        br_if %odd, join(99:bv8), live
    live:
        jump join(%x)
    join(%v: bv8):
        ret %v
    }");
    let optimized = checked(&["opt",path(&f),"--smt-prune"]);
    let body = ir_core::text::parse(std::str::from_utf8(&optimized).expect("IR text")).expect("parse output");
    ir_core::verify::verify(&body).expect("verify output");
    assert!(!body.blocks.iter().any(|b| matches!(b.term, Term::BranchIf { .. })));
    let output = dir.write("pruned.ir", optimized);
    assert_eq!(json_output(&["eval","--ir",path(&output),"--arg","p0=5","--format","json"])["return_values"], json!(["0x5"]));
}
