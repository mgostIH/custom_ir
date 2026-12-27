use std::{
    collections::BTreeMap,
    fs,
    path::{Path, PathBuf},
};

use arch_common::{Lifter, Window};
use ir_analysis::discover::{Limits, Tails, discover_scoped_observed};
use ir_core::{
    ast::{Bits, RegId},
    provenance::{Address, Site},
};
use ir_eval::{Event, Executable, MachineEnv, Step};
use serde_json::{Value, json};

use ir_image::AdmittedImage;
use ir_sdk::{
    Elf64, Gba, N64, Program,
    challenge::{Evidence, Observation, Options, Request, challenge},
};
#[path = "eval_support/elf.rs"]
#[allow(dead_code, reason = "shared executable fixture variants")]
mod fixture;

struct Scratch(PathBuf);
impl Scratch {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        Self(
            (0..)
                .map(|id| parent.join(format!("custom-ir-challenge-{}-{id}", std::process::id())))
                .find(|dir| match fs::create_dir(dir) {
                    Ok(()) => true,
                    Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => false,
                    Err(error) => panic!("create test workspace: {error}"),
                })
                .expect("temporary directory"),
        )
    }
}
impl Drop for Scratch {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}

const ROOT: u64 = 0x401150;

fn elf(code: &[u8]) -> Vec<u8> {
    let mut image = fixture::image();
    image[0x1150..0x1150 + code.len()].copy_from_slice(code);
    image
}

fn n64_rom(words: &[u32]) -> Vec<u8> {
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    image.extend(words.iter().flat_map(|word| word.to_be_bytes()));
    image
}

fn inline(pc: &str, claim: &str) -> Observation {
    Observation::Inline {
        pc: pc.into(),
        claim: claim.into(),
        source: None,
        observed_value: None,
    }
}
fn x86(path: &Path) -> Program<Elf64> {
    Program::<Elf64>::from_elf_bytes(fs::read(path).expect("ELF")).expect("admitted")
}
fn submit(
    image: &AdmittedImage,
    entry: Address,
    observation: Observation,
    evidence: Evidence<'_>,
) -> Value {
    challenge(
        image,
        entry,
        &Request {
            observation,
            require_reachable: true,
        },
        evidence,
        Options::default(),
    )
    .expect("bound claim")
    .record()
    .clone()
}
fn evaluate(path: &Path, pc: &str, claim: &str) -> Value {
    let p = x86(path);
    let f = p.function(ROOT).expect("function");
    f.challenge(
        &Request {
            observation: inline(pc, claim),
            require_reachable: true,
        },
        Evidence::default(),
        Options::default(),
    )
    .expect("phase")
    .record()
    .clone()
}
fn cartridge(dir: &Path) -> Program<Gba> {
    Program::<Gba>::from_gba_bytes(
        fs::read(dir.join("pokeemerald.gba")).expect("ROM"),
        Some(fs::read(dir.join("pokeemerald.elf")).expect("ELF")),
        ir_image::AdmissionPolicy::RequireMatchedCartridge,
    )
    .expect("pair")
}
fn from_overlay(
    image: &AdmittedImage,
    entry: Address,
    path: &Path,
    observation: Observation,
) -> Value {
    let (overlay, rows) =
        ir_workbench::workspace::tx::read_overlay_and_hypotheses(path).expect("overlay");
    submit(
        image,
        entry,
        observation,
        Evidence {
            overlay: Some(&overlay),
            hypotheses: &rows,
            ..Default::default()
        },
    )
}
fn from_trace(p: &Program<Elf64>, path: &Path, observation: Observation) -> Value {
    let trace = ir_workbench::workspace::Identity::image(p.image())
        .trace(path, None)
        .expect("bound trace");
    submit(
        p.image(),
        p.function(ROOT).expect("function").address(),
        observation,
        Evidence {
            trace: Some(&trace),
            ..Default::default()
        },
    )
}
fn record(index: usize) -> Observation {
    Observation::Overlay {
        record: Some(index),
        id: None,
        pc: None,
    }
}

#[test]
fn proves_the_value_before_the_overwriting_instruction() {
    let scratch = Scratch::new();
    let image = scratch.0.join("phase.elf");
    fs::write(&image, elf(&[0xb8, 7, 0, 0, 0, 0xb8, 9, 0, 0, 0, 0xc3])).expect("image");
    let proved = evaluate(&image, "0x401155", "rax == 7");
    assert_eq!(proved["verdict"], "proved");
    assert_eq!(proved["phase"], "pre_effect");
    assert_eq!(proved["site_reachability"], "witnessed");
    assert_eq!(proved["reachability_requirement"], "met");
    assert!(proved["site"]["Inst"].is_array(), "{proved}");
    assert!(proved["reachability_witness"].is_object());
    let aliases = evaluate(
        &image,
        "0x401155",
        "rax >u 6 && rax <u 8 && rax >=u 7 && rax <=u 7",
    );
    assert_eq!(aliases["verdict"], "proved", "{aliases}");

    let refuted = evaluate(&image, "0x401155", "rax == 9");
    assert_eq!(refuted["verdict"], "refuted");
    assert_eq!(refuted["counterexample"]["values"], json!(["0x7"]));
    let outside = evaluate(&image, "0x401156", "rax == 7");
    assert_eq!(outside["verdict"], "unmappable");
    assert!(
        outside["reason"]
            .as_str()
            .expect("reason")
            .contains("no instruction phase retained")
    );
}

#[test]
fn flat_memory_return_hint_does_not_close_the_cfg() {
    let scratch = Scratch::new();
    let image = scratch.0.join("return.elf");
    for (exit, hint) in [(&[0xc3][..], true), (&[0xff, 0xe7], false)] {
        // mov [rdi],esi may alias the return slot in flat memory.
        fs::write(
            &image,
            elf(&[&[0x89, 0x37, 0xb8, 7, 0, 0, 0][..], exit].concat()),
        )
        .expect("ELF");
        let report = evaluate(&image, "0x401157/ctx0", "rax == 7");
        assert_eq!(report["verdict"], "unknown");
        assert_eq!(
            report["reason"]
                .as_str()
                .expect("reason")
                .contains("private stack semantics"),
            hint,
            "{report}"
        );
    }
}

#[test]
fn open_transfer_blocks_universal_claims_but_retains_replayed_refutations() {
    let scratch = Scratch::new();
    let image = scratch.0.join("open.elf");
    let code = [
        0xb8, 7, 0, 0, 0, // mov eax,7
        0x85, 0xff, // test edi,edi
        0x75, 0x06, // jne .open
        0xb8, 9, 0, 0, 0,    // mov eax,9 (0x401159)
        0xc3, // ret
        0xb8, 8, 0, 0, 0, // .open: mov eax,8
        0xff, 0xe7, // jmp rdi
    ];
    fs::write(&image, elf(&code)).expect("image");
    let universal = evaluate(&image, "0x401159", "rax == 7");
    assert_eq!(universal["verdict"], "unknown", "{universal}");
    assert!(
        universal["reason"]
            .as_str()
            .expect("reason")
            .contains("open CFG"),
        "{universal}"
    );
    assert_eq!(universal["site_reachability"], "witnessed", "{universal}");
    assert_eq!(universal["reachability_requirement"], "met");

    let refuted = evaluate(&image, "0x401159", "rax == 9");
    assert_eq!(refuted["verdict"], "refuted", "{refuted}");
    assert_eq!(refuted["counterexample"]["values"], json!(["0x7"]));
}

#[test]
fn incomplete_machine_cfgs_do_not_prove_universal_observations() {
    let scratch = Scratch::new();
    let image = scratch.0.join("incomplete.elf");
    for (open, tail) in [
        ("synthetic lift exit", &[0x0f, 0x05][..]), // syscall
        (
            "direct call into retained code",
            &[0xe8, 0xf6, 0xff, 0xff, 0xff, 0xc3],
        ), // call 0x401159; ret
    ] {
        let mut code = vec![
            0xb8, 7, 0, 0, 0, // mov eax,7
            0x85, 0xff, 0x75, 0x03, // test edi,edi; jne .open
            0xb0, 9, 0xc3, // mov al,9 (0x401159); ret (0x40115b)
            0xb0, 8, // .open: mov al,8
        ];
        code.extend(tail);
        fs::write(&image, elf(&code)).expect("image");
        let result = evaluate(&image, "0x401159", "rax == 7");
        assert_eq!(result["verdict"], "unknown", "{result}");
        assert!(
            result["reason"].as_str().expect("reason").contains(open),
            "{result}"
        );
        assert_eq!(result["site_reachability"], "witnessed", "{result}");
        let refuted = evaluate(&image, "0x401159", "rax == 9");
        assert_eq!(
            refuted["counterexample"]["values"],
            json!(["0x7"]),
            "{refuted}"
        );
    }
}

#[test]
fn an_unadmitted_direct_thunk_is_open_even_when_the_modeled_path_proves_the_claim() {
    let scratch = Scratch::new();
    let image = scratch.0.join("thunk.elf");
    let mut bytes = elf(&[
        0xb8, 7, 0, 0, 0, // mov eax,7
        0x85, 0xff, 0x75, 0x03, // test edi,edi; jne .open
        0xb0, 9, 0xc3, // mov al,9 (0x401159); ret (0x40115b)
        0xb0, 8, 0xe8, 0x0d, 0, 0, 0, 0xc3, // .open: mov al,8; call 0x401170; ret
    ]);
    // Outside the selected ELF function: jump into its observed instruction.
    bytes[0x1170..0x1175].copy_from_slice(&[0xe9, 0xe4, 0xff, 0xff, 0xff]);
    fs::write(&image, bytes).expect("ELF");
    let report = evaluate(&image, "0x401159", "rax == 7");
    assert_eq!(report["verdict"], "unknown", "{report}");
    assert_eq!(report["site_reachability"], "witnessed", "{report}");
    assert_eq!(report["open_cfg_at"], json!([0, 0x40115e]), "{report}");
    assert_eq!(report["open_cfg_target"], json!([0, 0x401170]), "{report}");
    let witness = evaluate(&image, "0x401159", "rax == 9");
    assert_eq!(
        witness["counterexample"]["values"],
        json!(["0x7"]),
        "{witness}"
    );
}

#[test]
fn thumb_mode_and_overlay_entry_identity_are_not_inferred_from_a_site_query() {
    let scratch = Scratch::new();
    let fixture =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/two-build");
    fs::copy(fixture.join("B.elf"), scratch.0.join("pokeemerald.elf")).expect("ELF");
    let rom = fs::read(fixture.join("B.gba")).expect("ROM bytes");
    fs::write(scratch.0.join("pokeemerald.gba"), &rom).expect("ROM");
    let p = cartridge(&scratch.0);
    let image = p.image();
    let entry = p.thumb_function(0x08000400).expect("Thumb").address();
    // The Thumb function starts at 0x08000400; a later BX writes T in the lift.
    let mode = submit(
        image,
        entry,
        inline("0x08000400/ctx1", "t == 1"),
        Evidence::default(),
    );
    assert_eq!(mode["verdict"], "unmappable", "{mode}");
    assert!(
        mode["reason"]
            .as_str()
            .expect("reason")
            .contains("ARM/Thumb mode"),
        "{mode}"
    );
    assert!(mode["counterexample"].is_null());

    let overlay = scratch.0.join("mode.json");
    let arm = json!({"format_version":1, "id":"arm", "entry":"0x8000400", "kind":"reg-equals",
        "claim":{"site":"0x8000402/ctx1","reg":"r3","value":4}, "legacy_status":"hypothesis", "provenance":"observed-hypothesis"});
    let mut thumb = arm.clone();
    thumb["id"] = "thumb".into();
    thumb["entry"] = "0x8000400/ctx1".into();
    let sha: String = arch_common::image_sha1(&rom)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(
        &overlay,
        json!({"overlay_version":2,"image_sha1":sha}).to_string(),
    )
    .expect("overlay");
    fs::write(
        scratch.0.join("hypotheses.jsonl"),
        format!("{arm}\n{thumb}\n"),
    )
    .expect("hypotheses");
    let query = |obs| from_overlay(image, entry, &overlay, obs);
    let wrong = query(record(0));
    assert_eq!(wrong["verdict"], "unmappable", "{wrong}");
    assert!(
        wrong["reason"]
            .as_str()
            .expect("reason")
            .contains("not the selected function"),
        "{wrong}"
    );
    assert_eq!(wrong["observation"]["payload"], arm);
    let matched = query(Observation::Overlay {
        record: None,
        id: None,
        pc: Some("0x8000402".into()),
    });
    assert_eq!(matched["verdict"], "refuted", "{matched}");
    assert_eq!(matched["observation"]["payload"], thumb);
    let by_id = query(Observation::Overlay {
        record: None,
        id: Some("thumb".into()),
        pc: None,
    });
    assert_eq!(by_id["verdict"], "refuted", "{by_id}");
    assert_eq!(by_id["observation"]["id"], "thumb");
}

#[test]
fn a_trace_observation_imported_to_an_overlay_keeps_its_unknown_mode() {
    let scratch = Scratch::new();
    let fixture_path =
        Path::new(env!("CARGO_MANIFEST_DIR")).join("../ir-analysis/tests/fixtures/two-build");
    fs::copy(
        fixture_path.join("B.elf"),
        scratch.0.join("pokeemerald.elf"),
    )
    .expect("ELF");
    let rom = fs::read(fixture_path.join("B.gba")).expect("ROM");
    fs::write(scratch.0.join("pokeemerald.gba"), &rom).expect("ROM");
    let trace = scratch.0.join("trace.json");
    let overlay = scratch.0.join("observations.json");
    let sha: String = arch_common::image_sha1(&rom)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&trace, json!({"trace_version":1,"image_sha1":sha,"module_base":0x0800_0000,"records":[
        {"kind":"observation","entry_rva":"0x400","site_rva":"0x402","reg_ranges":{"r3":[4,4]},"non_null_regs":[]}
    ]}).to_string()).expect("trace");
    let p = cartridge(&scratch.0);
    let entry = p.thumb_function(0x08000400).expect("Thumb").address();
    let imported = ir_workbench::workspace::Identity::image(p.image())
        .trace(&trace, None)
        .expect("trace");
    let row = imported
        .observations
        .into_values()
        .next()
        .expect("observation");
    let [min, max] = row.reg_ranges["r3"];
    let observed = json!({"format_version":1,"id":"observed","entry":format!("{:#x}",row.entry),"entry_mode_unknown":true,"kind":"reg-range","claim":{"site":format!("{:#x}",row.site.expect("site")),"reg":"r3","min":min,"max":max},"provenance":"observed-hypothesis","legacy_status":"hypothesis"});
    fs::write(
        &overlay,
        json!({"overlay_version":2,"image_sha1":sha}).to_string(),
    )
    .expect("overlay");
    fs::write(scratch.0.join("hypotheses.jsonl"), format!("{observed}\n")).expect("observation");
    let report = from_overlay(p.image(), entry, &overlay, record(0));
    assert_eq!(report["verdict"], "refuted", "{report}");
    assert_eq!(report["entry"]["context"], 1, "{report}");
    let evidence = &report["observation"]["payload"];
    assert_eq!(evidence["entry_mode_unknown"], true, "{evidence}");
    assert_eq!(evidence["entry"], "0x8000400");
    assert_eq!(evidence["provenance"], "observed-hypothesis");
}

#[test]
fn refuses_the_annulled_delay_slot() {
    let scratch = Scratch::new();
    let rom = scratch.0.join("annulled.z64");
    fs::write(
        &rom,
        n64_rom(&[0x5400_0002, 0x2402_0007, 0x2402_0009, 0x03e0_0008, 0]),
    )
    .expect("ROM");
    let p = Program::<N64>::from_n64_bytes(fs::read(&rom).expect("ROM")).expect("image");
    let report = submit(
        p.image(),
        p.fr0_function(0xffff_ffff_8000_0400)
            .expect("boot")
            .address(),
        Observation::Inline {
            pc: "0xffffffff80000404".into(),
            claim: "$v0 == 7".into(),
            observed_value: Some("0x7".into()),
            source: Some("external sample".into()),
        },
        Evidence::default(),
    );
    assert_eq!(report["verdict"], "unmappable");
    assert!(
        report["reason"]
            .as_str()
            .expect("reason")
            .contains("annulled"),
        "{report}"
    );
    assert_eq!(report["observation"]["payload"]["observed_value"], "0x7");
    assert_eq!(
        report["observation"]["payload"]["source"],
        "external sample"
    );
    assert!(report["site"].is_null());
}

#[test]
fn n64_alignment_is_required_only_for_the_instruction_prefix() {
    let scratch = Scratch::new();
    let rom = scratch.0.join("prefix.z64");
    // addiu $v0,$zero,7; lw $v1,1($zero); addiu $v0,$v0,1; jr $ra; nop.
    fs::write(
        &rom,
        n64_rom(&[0x2402_0007, 0x8c03_0001, 0x2442_0001, 0x03e0_0008, 0]),
    )
    .expect("ROM");
    let p = Program::<N64>::from_n64_bytes(fs::read(&rom).expect("ROM")).expect("image");
    let f = p.fr0_function(0xffff_ffff_8000_0400).expect("boot");
    let run = |pc| {
        f.challenge(
            &Request {
                observation: inline(pc, "$v0 == 7"),
                require_reachable: false,
            },
            Evidence::default(),
            Options {
                assume_aligned_loads: true,
                ..Default::default()
            },
        )
        .expect("challenge")
        .record()
        .clone()
    };
    let before = run("0x80000404");
    assert_eq!(before["verdict"], "proved", "{before}");
    let after = run("0x80000408");
    assert_eq!(after["verdict"], "unknown", "{after}");
    assert!(
        after["reason"]
            .as_str()
            .expect("reason")
            .contains("load alignment"),
        "{after}"
    );
}

#[derive(Default)]
struct Registers(BTreeMap<RegId, Bits>);
impl MachineEnv for Registers {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        match event {
            Event::ReadReg(reg, _) => self
                .0
                .get(&reg)
                .cloned()
                .map(Some)
                .ok_or_else(|| format!("missing witness register {reg:?}")),
            Event::WriteReg(reg, bits) => {
                self.0.insert(reg, bits.clone());
                Ok(None)
            }
            Event::ReadMem(..)
            | Event::WriteMem(..)
            | Event::ReadInput(..)
            | Event::Trap(_)
            | Event::Barrier(_)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => Err(format!(
                "unexpected event before the selected phase: {event:?}"
            )),
        }
    }
}

fn parse_hex(value: &Value) -> u64 {
    u64::from_str_radix(
        value
            .as_str()
            .expect("hex string")
            .strip_prefix("0x")
            .expect("hex prefix"),
        16,
    )
    .expect("word")
}

#[test]
fn trace_refutation_replays_and_keeps_the_selected_record() -> Result<(), String> {
    let scratch = Scratch::new();
    let (image, trace, overlay_path) = (
        scratch.0.join("trace.elf"),
        scratch.0.join("trace.json"),
        scratch.0.join("overlay.json"),
    );
    // mov eax,edi; mov eax,9; ret. RAX at the second instruction depends on entry RDI.
    let code = [0x89, 0xf8, 0xb8, 9, 0, 0, 0, 0xc3];
    let bytes = elf(&code);
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&image, bytes).expect("image");
    let observed = json!({"kind":"observation","entry_rva":"0x401150","site_rva":"0x401152", "reg_ranges":{"rax":[11,"0x13"]}, "non_null_regs":["rax"]});
    fs::write(
        &trace,
        json!({"trace_version":1,"image_sha1":sha,"module_base":"0x50000000", "truncated":true,
        "records":[{"kind":"hit", "rva":ROOT,"count":1}, observed]})
        .to_string(),
    )
    .expect("trace");
    let p = x86(&image);
    let result = from_trace(
        &p,
        &trace,
        Observation::Trace {
            record: Some(1),
            pc: None,
        },
    );
    assert_eq!(
        result,
        from_trace(
            &p,
            &trace,
            Observation::Trace {
                record: None,
                pc: Some("0x401152".into())
            }
        )
    );
    assert_eq!(result["verdict"], "refuted");
    assert_eq!(result["site_reachability"], "witnessed");
    assert_eq!(result["observation"]["record"], 1);
    assert_eq!(result["observation"]["payload"], observed);
    assert_eq!(result["observation"]["truncated"], true);

    let target: Site = serde_json::from_value(result["site"].clone()).expect("L1 site");
    let entry = Address {
        context: arch_common::registers::x86::LONG,
        pc: ROOT,
    };
    let discovery = discover_scoped_observed(
        &[entry],
        &arch_common::abi::SYSV,
        &[],
        Limits::default(),
        |_, address| {
            let offset = address
                .pc
                .checked_sub(ROOT)
                .and_then(|offset| usize::try_from(offset).ok());
            offset
                .and_then(|offset| code.get(offset..))
                .filter(|bytes| !bytes.is_empty())
                .map(|bytes| arch_x86::X86.lift(Window { address, bytes }))
                .transpose()
        },
        None,
        Tails::REFUSED,
        &ir_analysis::view::INSTRUCTION,
    )?;
    let f = discovery.bodies[&entry].function();
    assert_eq!(
        discovery.bodies[&entry].provenance()[&target][0].address.pc,
        0x401152
    );
    let mut host = Registers::default();
    let witness = &result["counterexample"];
    assert_eq!(witness["value_registers"], json!([0]));
    for row in witness["registers"]
        .as_array()
        .expect("entry register list")
    {
        let reg = RegId(
            row[0]
                .as_u64()
                .expect("register id")
                .try_into()
                .expect("valid register ID"),
        );
        let desc = arch_x86::X86.register(reg).expect("x86 register");
        host.0
            .insert(reg, Bits::from_u64(desc.width, parse_hex(&row[1])));
    }
    let executable = Executable::new(f)?;
    let mut machine = executable.start(&[])?;
    for _ in 0..16 {
        if machine.site() == Some(target) {
            break;
        }
        assert!(matches!(machine.step(&mut host)?, Step::Advanced(_)));
    }
    assert_eq!(machine.site(), Some(target));
    let actual = host.0[&RegId(0)].low_u64();
    assert_eq!(actual, parse_hex(&witness["values"][0]));
    assert!(actual == 0 || !(11..=19).contains(&actual));

    let hyp = json!({"format_version":1, "id":"seen-range", "entry":"0x401150", "kind":"reg-range", "claim":{"site":"0x401152", "reg":"rax", "min":"0xb", "max":"0x13"},
        "legacy_status":"hypothesis", "provenance":"observed-hypothesis", "notes":"recorded without filtering"});
    fs::write(
        &overlay_path,
        json!({"overlay_version":2,"image_sha1":sha}).to_string(),
    )
    .expect("overlay");
    fs::write(scratch.0.join("hypotheses.jsonl"), format!("{hyp}\n")).expect("hypotheses");
    let report = from_overlay(p.image(), entry, &overlay_path, record(0));
    assert_eq!(report["observation"]["payload"], hyp);
    assert_eq!(report["verdict"], "refuted");
    Ok(())
}

#[test]
fn invalid_width_and_ineligible_provenance_preserve_the_selected_record() {
    let scratch = Scratch::new();
    let (image, trace, overlay) = (
        scratch.0.join("width.elf"),
        scratch.0.join("trace.json"),
        scratch.0.join("overlay.json"),
    );
    let bytes = elf(&[0x85, 0xc0, 0x0f, 0x94, 0xc0, 0xc3]); // test eax,eax; sete al; ret
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(&image, bytes).expect("image");
    let width_error = |report: &Value, payload: &Value| {
        assert_eq!(report["verdict"], "unmappable", "{report}");
        assert!(
            report["reason"]
                .as_str()
                .expect("reason")
                .contains("does not fit the 1-bit operand"),
            "{report}"
        );
        assert_eq!(&report["observation"]["payload"], payload);
    };
    let observed = json!({"kind":"observation", "entry_rva":"0x401150", "site_rva":"0x401152",
        "reg_ranges":{"zf":[0,"0x2"]}, "non_null_regs":[]});
    fs::write(
        &trace,
        json!({"trace_version":1,"image_sha1":sha,"module_base":"0x50000000","records":[observed]})
            .to_string(),
    )
    .expect("trace");
    let p = x86(&image);
    let report = from_trace(
        &p,
        &trace,
        Observation::Trace {
            record: Some(0),
            pc: None,
        },
    );
    width_error(&report, &observed);

    let observed = json!({"format_version":1, "id":"sample", "entry":"0x401150", "kind":"reg-equals", "claim":{"site":"0x401152", "reg":"zf", "value":"0x2"},
        "legacy_status":"hypothesis", "provenance":"observed-hypothesis"});
    let mut analyst = observed.clone();
    analyst["id"] = "note".into();
    analyst["provenance"] = "analyst".into();
    fs::write(
        &overlay,
        json!({"overlay_version":2,"image_sha1":sha}).to_string(),
    )
    .expect("overlay");
    fs::write(
        scratch.0.join("hypotheses.jsonl"),
        format!("{observed}\n{analyst}\n"),
    )
    .expect("hypotheses");
    let report = |index| {
        from_overlay(
            p.image(),
            p.function(ROOT).expect("entry").address(),
            &overlay,
            record(index),
        )
    };
    let invalid = report(1);
    width_error(&invalid, &observed);
    assert_eq!(invalid["observation"]["provenance"], "observed-hypothesis");
    let ineligible = report(0);
    assert_eq!(ineligible["verdict"], "unmappable", "{ineligible}");
    assert_eq!(ineligible["observation"]["payload"], analyst);
    assert_eq!(ineligible["observation"]["provenance"], "analyst");
}
