use std::{collections::BTreeMap, fs, path::{Path, PathBuf}};

use arch_common::{Lifter, Window};
use ir_analysis::discover::{Limits, Tails, discover_scoped_phase};
use ir_core::{ast::{Bits, RegId}, provenance::{Address, Site}};
use ir_eval::{Event, Executable, MachineEnv, Step};
use serde_json::{Value, json};

#[path = "support/eval_elf.rs"]
#[allow(dead_code, reason = "only the executable fixture and its CLI runner are needed")]
mod fixture;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        Self((0..).map(|id| parent.join(format!("custom-ir-challenge-{}-{id}", std::process::id())))
            .find(|dir| match fs::create_dir(dir) {
                Ok(()) => true,
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(error) => panic!("create test workspace: {error}"),
            }).expect("temporary directory"))
    }
}
impl Drop for Scratch { fn drop(&mut self) { let _ = fs::remove_dir_all(&self.0); } }

const ROOT: u64 = 0x401150;

fn path(path: &Path) -> &str { path.to_str().expect("UTF-8 path") }

fn elf(code: &[u8]) -> Vec<u8> {
    let mut image = fixture::image();
    image[0x1150..0x1150 + code.len()].copy_from_slice(code);
    image
}

fn challenge(args: &[&str], exit: i32) -> Value {
    let mut command = vec!["challenge", "--format", "json"];
    command.extend(args);
    let result = fixture::invoke(&command);
    assert_eq!(result.status.code(), Some(exit), "stdout: {}\nstderr: {}",
        String::from_utf8_lossy(&result.stdout), String::from_utf8_lossy(&result.stderr));
    serde_json::from_slice(&result.stdout).expect("challenge report")
}

#[test]
fn proves_the_value_before_the_overwriting_instruction() {
    let scratch = Scratch::new();
    let image = scratch.0.join("phase.elf");
    fs::write(&image, elf(&[0xb8, 7, 0, 0, 0, 0xb8, 9, 0, 0, 0, 0xc3])).expect("image");
    let args = ["--elf", path(&image), "--entry", "0x401150", "--pc", "0x401155", "--require-reachable"];
    let args = |claim| [args.as_slice(), &["--claim", claim]].concat();
    let proved = challenge(&args("rax == 7"), 0);
    assert_eq!(proved["verdict"], "proved");
    assert_eq!(proved["phase"], "pre_effect");
    assert_eq!(proved["site_reachability"], "witnessed");
    assert_eq!(proved["reachability_requirement"], "met");
    assert!(proved["site"]["Inst"].is_array(), "{proved}");
    assert!(proved["reachability_witness"].is_object());

    let refuted = challenge(&args("rax == 9"), 1);
    assert_eq!(refuted["verdict"], "refuted");
    assert_eq!(refuted["counterexample"]["values"], json!(["0x7"]));
    let outside = challenge(&["--elf", path(&image), "--entry", "0x401150", "--pc", "0x401156", "--claim", "rax == 7"], 2);
    assert_eq!(outside["verdict"], "unmappable");
    assert!(outside["reason"].as_str().expect("reason").contains("no instruction phase retained"));
}

#[test]
fn refuses_the_annulled_delay_slot() {
    let scratch = Scratch::new();
    let rom = scratch.0.join("annulled.z64");
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    for word in [0x5400_0002u32, 0x2402_0007, 0x2402_0009, 0x03e0_0008, 0] {
        image.extend_from_slice(&word.to_be_bytes());
    }
    fs::write(&rom, image).expect("ROM");
    let report = challenge(&["--n64", path(&rom), "--entry", "0x80000400", "--pc", "0xffffffff80000404",
        "--claim", "$v0 == 7", "--observed-value", "0x7", "--source", "external sample"], 2);
    assert_eq!(report["verdict"], "unmappable");
    assert!(report["reason"].as_str().expect("reason").contains("annulled"), "{report}");
    assert_eq!(report["observation"]["payload"]["observed_value"], "0x7");
    assert_eq!(report["observation"]["payload"]["source"], "external sample");
    assert!(report["site"].is_null());
}

#[derive(Default)]
struct Registers(BTreeMap<RegId, Bits>);
impl MachineEnv for Registers {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(reg, _) => self.0.get(&reg).cloned().map(Some).ok_or_else(|| format!("missing witness register {reg:?}")),
            Event::WriteReg(reg, bits) => { self.0.insert(reg, bits.clone()); Ok(None) }
            Event::ReadMem(..) | Event::WriteMem(..) | Event::ReadInput(..) | Event::Trap(_) | Event::Barrier(_)
            | Event::DeviceRead(..) | Event::DeviceWrite(..) => Err(format!("unexpected event before the selected phase: {event:?}")),
        }
    }
}

fn parse_hex(value: &Value) -> u64 {
    u64::from_str_radix(value.as_str().expect("hex string").strip_prefix("0x").expect("hex prefix"), 16).expect("word")
}

#[test]
fn trace_refutation_replays_and_keeps_the_selected_record() -> Result<(), String> {
    let scratch = Scratch::new();
    let (image, trace, overlay_path) = (scratch.0.join("trace.elf"), scratch.0.join("trace.json"), scratch.0.join("overlay.json"));
    // mov eax,edi; mov eax,9; ret. RAX at the second instruction depends on entry RDI.
    let code = [0x89, 0xf8, 0xb8, 9, 0, 0, 0, 0xc3];
    let bytes = elf(&code);
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&image, bytes).expect("image");
    let observed = json!({"kind":"observation","entry_rva":"0x401150","site_rva":"0x401152", "reg_ranges":{"rax":[11,"0x13"]}, "non_null_regs":["rax"]});
    fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":"0x50000000", "truncated":true,
        "records":[{"kind":"hit", "rva":ROOT,"count":1}, observed]}).to_string()).expect("trace");
    let args = ["--elf", path(&image), "--entry", "0x401150", "--trace", path(&trace)];
    let result = challenge(&[args.as_slice(), &["--record", "1"]].concat(), 1);
    assert_eq!(result, challenge(&[args.as_slice(), &["--pc", "0x401152"]].concat(), 1));
    assert_eq!(result["verdict"], "refuted");
    assert_eq!(result["site_reachability"], "witnessed");
    assert_eq!(result["observation"]["record"], 1);
    assert_eq!(result["observation"]["payload"], observed);
    assert_eq!(result["observation"]["truncated"], true);

    let target: Site = serde_json::from_value(result["site"].clone()).expect("L1 site");
    let entry = Address { context: arch_x86::LONG, pc: ROOT };
    let discovery = discover_scoped_phase(&[entry], &arch_x86::SYSV, &[], Limits::default(), |_, address| {
        let offset = address.pc.checked_sub(ROOT).and_then(|offset| usize::try_from(offset).ok());
        offset.and_then(|offset| code.get(offset..)).filter(|bytes| !bytes.is_empty())
            .map(|bytes| arch_x86::X86.lift(Window { address, bytes })).transpose()
    }, None, Tails::REFUSED)?;
    let f = &discovery.functions[&entry];
    assert_eq!(discovery.provenance[&entry][&target][0].address.pc, 0x401152);
    let mut host = Registers::default();
    let witness = &result["counterexample"];
    assert_eq!(witness["value_registers"], json!([0]));
    for row in witness["registers"].as_array().expect("entry register list") {
        let reg = RegId(row[0].as_u64().expect("register id").try_into().expect("valid register ID"));
        let desc = arch_x86::X86.register(reg).expect("x86 register");
        host.0.insert(reg, Bits::from_u64(desc.width, parse_hex(&row[1])));
    }
    let executable = Executable::new(f)?;
    let mut machine = executable.start(&[])?;
    for _ in 0..16 {
        if machine.site() == Some(target) { break; }
        assert!(matches!(machine.step(&mut host)?, Step::Advanced(_)));
    }
    assert_eq!(machine.site(), Some(target));
    let actual = host.0[&RegId(0)].low_u64();
    assert_eq!(actual, parse_hex(&witness["values"][0]));
    assert!(actual == 0 || !(11..=19).contains(&actual));

    let hyp = json!({"id":"seen-range", "entry":"0x401150", "kind":"reg-range", "claim":{"site":"0x401152", "reg":"rax", "min":"0xb", "max":"0x13"},
        "status":"hypothesis", "provenance":"observed-hypothesis", "notes":"recorded without filtering"});
    fs::write(&overlay_path, json!({"overlay_version":1,"image_sha1":sha,"hypotheses":[hyp]}).to_string()).expect("overlay");
    let report = challenge(&["--elf", path(&image), "--entry", "0x401150", "--overlay", path(&overlay_path), "--record", "0"], 1);
    assert_eq!(report["observation"]["payload"], hyp);
    assert_eq!(report["verdict"], "refuted");
    Ok(())
}
