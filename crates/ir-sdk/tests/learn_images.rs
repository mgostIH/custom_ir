//! Admitted machine bytes, reset isolation, helper binding and SAT witness replay.
use ir_sdk::{
    Elf64, MxcsrPolicy, N64, Program,
    learn::{self, ImageOptions, scaffold::Selection},
};
use serde_json::{Value, json};
use std::{fs, path::PathBuf};
#[path = "eval_support/elf.rs"]
#[allow(dead_code, reason = "shared executable fixture variants")]
mod fixture;
struct Temp(PathBuf);
impl Temp {
    fn new() -> Self {
        let parent = std::env::temp_dir();
        let dir = (0..)
            .map(|n| parent.join(format!("sdk-guest-{}-{n}", std::process::id())))
            .find(|path| match fs::create_dir(path) {
                Ok(()) => true,
                Err(err) if err.kind() == std::io::ErrorKind::AlreadyExists => false,
                Err(err) => panic!("temporary directory: {err}"),
            })
            .expect("temporary directory");
        Self(dir)
    }
}
impl Drop for Temp {
    fn drop(&mut self) {
        let _ = fs::remove_dir_all(&self.0);
    }
}
fn boot_payload(words: &[u32]) -> Vec<u8> {
    let mut image = vec![0; 0x1000];
    image[..4].copy_from_slice(&0x8037_1240u32.to_be_bytes());
    image[8..12].copy_from_slice(&0x8000_4200u32.to_be_bytes());
    image.extend(words.iter().flat_map(|word| word.to_be_bytes()));
    image
}
fn learned(program: &Program<Elf64>, contract: Value) -> Result<Value, String> {
    let input = serde_json::from_value(contract).expect("reset contract");
    learn::from_image(program.image(), input, ImageOptions::default()).map(|r| r.report())
}
#[test]
fn scaffold_and_learn_tuple_and_mealy_outputs() -> Result<(), Box<dyn std::error::Error>> {
    let dir = Temp::new();
    let index = dir.0.join("machine.index");
    let mut image = fixture::image();
    let code = [
        0x8b, 0x07, 0x89, 0x07, 0x0f, 0xb7, 0x47, 8, 0x83, 0xf0, 1, 0x66, 0x89, 0x47, 8, 0x89,
        0xf0, 0xc3,
    ];
    image[0x1150..0x1150 + code.len()].copy_from_slice(&code);
    let program = Program::<Elf64>::from_elf_bytes(image)?;
    let mut snapshot = ir_sdk::index::IndexBuildRequest::new(&program)
        .build()?
        .artifact;
    let pc = snapshot
        .functions
        .iter()
        .find(|f| f.name == "opaque")
        .expect("state handler")
        .entry;
    let alias = "dispatch(int, int)";
    for name in [alias, "-h", "--named"] {
        snapshot.function_aliases.push((name.into(), pc));
    }
    snapshot.function_aliases.sort_unstable();
    snapshot.write(fs::File::create(&index)?)?;
    let mut session = ir_sdk::index::open_index(&index)?;
    let suggested =
        Selection::Handlers(&[alias.into(), "input_dependent".into()]).suggest(&mut session)?;
    assert_eq!(suggested.handlers, [0x401150, 0x401180]);
    for name in [alias, "-h", "--named", "opaque"] {
        let output = Selection::Handlers(&[name.into()]).suggest(&mut session)?;
        assert_eq!(output.handlers, [0x401150]);
        let starter = serde_json::to_value(output)?;
        assert_eq!(starter["abi"], "sysv");
        assert_eq!(starter["states"][1]["offset"], 8);
        assert_eq!(starter["inputs"][0]["register"], "rsi");
    }
    for name in ["x\nx", "  ", &"ü".repeat(513)] {
        assert!(Selection::Dispatcher(name).suggest(&mut session).is_err());
    }
    for domain in ["values", "range"] {
        let contract = json!({"initial":[0,"0x0"],"states":[{"name":"mode","reg":"rdi","offset":0,"width":32},
            {"name":"bit","reg":"rdi","offset":8,"width":16}],"registers":{"rdi":"0x200000"},"handlers":["0x401150"],
            "observe":[{"name":"ret","register":"rax","width":32},{"name":"copy","address":"0x200008","width":16}],
            "inputs":[{"name":"input","register":"rsi","width":8,(domain):[0,1]}],"max_states":2});
        let result = learned(&program, contract)?;
        assert_eq!(result["machine"]["states"], json!([[0, 0], [0, 1]]));
        let rows = result["machine"]["transitions"].as_array().expect("rows");
        for (src, dst) in [(0, 1), (1, 0)] {
            for input in 0..=1 {
                assert!(
                    rows.iter().any(|r| r["state"] == json!([0, src])
                        && r["output"]["next"] == json!([0, dst])
                        && r["output"]["observed"] == json!([input, dst])),
                    "{result}"
                );
            }
        }
    }
    Ok(())
}
#[test]
fn inline_machine_learning_symbolic_equivalence() -> Result<(), Box<dyn std::error::Error>> {
    let mut image = fixture::image();
    let code = [
        0x31, 0xc0, 0x40, 0x80, 0xfe, 0x7e, 0x0f, 0x94, 0xc0, 0x89, 0x47, 0xf8, 0xc3,
    ];
    image[0x1360..0x1360 + code.len()].copy_from_slice(&code);
    let contract = json!({
        "entry":"0x401360", "initial":0, "state":{"reg":"rdi","offset":-8,"width":32},"registers":{"rdi":"0x500008"},
        "inputs":[{"name":"byte","register":"rsi","width":8,"domain":"full"}],
    });
    let program = Program::<Elf64>::from_elf_bytes(image)?;
    let learned = learn::from_image(
        program.image(),
        serde_json::from_value(contract)?,
        ImageOptions {
            mxcsr: MxcsrPolicy::DefaultControlsAtOpSites,
            include_initial_data: true,
            ..Default::default()
        },
    )?;
    let result = learned.report();
    assert_eq!(result["equivalence"], "unsat-lifted-ir");
    assert_eq!(result["machine"]["states"], json!([0, 1]));
    assert!(
        result["machine"]["transitions"]
            .as_array()
            .expect("rows")
            .iter()
            .any(|row| row["guard"]
                .as_array()
                .expect("guard")
                .iter()
                .any(|atom| atom["input"] == "byte" && atom["value"] == 126))
    );
    Ok(())
}
#[test]
fn learning_refuses_elf_relocations_before_and_after_decoding()
-> Result<(), Box<dyn std::error::Error>> {
    let contract = json!({"initial":0,"entry":"decrypt","state":{"register":"rax","width":1}});
    for (offset, first) in [(0, 0x06), (2, 0x48)] {
        let mut bytes = fixture::relro_with_external_function();
        bytes[0x2300..0x2308].copy_from_slice(&(fixture::DECRYPT + 10 + offset).to_le_bytes());
        bytes[0x2308..0x2310].copy_from_slice(&37u64.to_le_bytes());
        bytes[0x10c0..0x10d5].copy_from_slice(&[
            0x85, 0xff, 0x75, 6, 0xb8, 1, 0, 0, 0, 0xc3, first, 0xb8, 0, 0, 0, 0, 0, 0, 0, 0, 0xc3,
        ]);
        let program =
            Program::<Elf64>::from_elf_bytes_at(bytes, ir_image::PlacementRequest::at(0))?;
        assert_eq!(
            learned(&program, contract.clone())?["machine"]["states"],
            json!([0, 1])
        );
        let mut bad = contract.clone();
        bad["registers"] = json!({"rdi":1});
        let error = learned(&program, bad).expect_err("reachable unverified relocation");
        assert!(error.contains("Unimplemented"), "{error}");
    }
    Ok(())
}
#[test]
fn learning_rejects_resets_and_finite_or_symbolic_stores_into_cached_boot_code() {
    let program =
        Program::<N64>::from_n64_bytes(boot_payload(&[0xac85_0000, 0x03e0_0008, 0])).expect("N64");
    let contract = json!({"entry":"0x80004200","initial":0,"state":{"register":"v0","width":8},
        "registers":{"a0":"0xffffffff80004208"}});
    let mut reset = contract.clone();
    reset["memory"] = json!([{"address":"0x80004204","width":8,"value":0}]);
    let mut symbolic = contract.clone();
    symbolic["inputs"] = json!([{"name":"byte","register":"a1","width":8,"domain":"full"}]);
    for (contract, reason) in [
        (reset, "overlaps decoded boot code"),
        (contract, "write to decoded boot code"),
        (symbolic, "write to immutable bytes or decoded boot code"),
    ] {
        let error = learn::from_image(
            program.image(),
            serde_json::from_value(contract).expect("contract"),
            Default::default(),
        )
        .err()
        .expect("self-modifying learned image");
        assert!(error.contains(reason), "{error}");
    }
}
#[test]
fn project_table_protects_handler_and_delay_slot_but_not_adjacent_data()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = Temp::new();
    let base = 0xffff_ffff_8000_4200u64;
    // sw a1, 0(a0); jr ra; nop; handler pointer; mutable data.
    let bytes = boot_payload(&[0xac85_0000, 0x03e0_0008, 0, 0x8000_4200, 0]);
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::write(
        dir.0.join("manifest.json"),
        json!({"version":1,"sha1":sha,"isa":"mips","abi":"o32",
            "code":[{"context":0,"start":base,"end":base+12}],
            "contracts":["immutable-boot-ranges"],
            "memory":[{"start":base+12,"end":base+16,"kind":"immutable"}]})
        .to_string(),
    )?;
    let program = Program::<N64>::from_n64_bytes(bytes)?;
    let run = |value| {
        let input = serde_json::from_value(value).expect("reset contract");
        learn::from_image(
            program.image(),
            input,
            ImageOptions {
                project: Some(&dir.0),
                ..Default::default()
            },
        )
        .map(|r| r.report())
    };
    let mut contract = json!({"big_endian":true,"table":{"address":"0x8000420c","count":1},
        "initial":0,"state":{"register":"v0","width":8},
        "registers":{"a0":base+16},"memory":[{"address":base+16,"width":32,"value":0}]});
    assert_eq!(run(contract.clone())?["machine"]["states"], json!([0]));
    let mut reset = contract.clone();
    reset["memory"][0]["address"] = json!("0x8000420b");
    reset["memory"][0]["width"] = json!(8);
    assert!(
        run(reset)
            .expect_err("reset into delay slot")
            .contains("overlaps decoded boot code")
    );
    for at in [base, base + 8, 0x8000_4208] {
        contract["registers"]["a0"] = json!(at);
        let reason = run(contract.clone()).expect_err("finite write into cached code");
        assert!(reason.contains("write to decoded boot code"), "{reason}");
    }
    contract["inputs"] = json!([{"name":"byte","register":"a1","width":8,"domain":"full"}]);
    let reason = run(contract).expect_err("symbolic write into cached code");
    assert!(
        reason.contains("write to immutable bytes or decoded boot code"),
        "{reason}"
    );
    Ok(())
}

#[test]
fn learning_binds_assumed_helpers_before_following_boot_calls()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = Temp::new();
    let project = dir.0.join("project");
    let bytes = boot_payload(&[
        0x27bd_ffe8,
        0xafbf_0014,
        0x0c00_108a,
        0,
        0x8fbf_0014,
        0,
        0x03e0_0008,
        0x27bd_0018,
        0,
        0,
        0x03e0_0008,
        0x2402_000f,
        0x8000_4200,
        0,
    ]);
    let sha: String = arch_common::image_sha1(&bytes)
        .iter()
        .map(|b| format!("{b:02x}"))
        .collect();
    fs::create_dir_all(&project).expect("project");
    let base = 0xffff_ffff_8000_4200u64;
    fs::write(
        project.join("manifest.json"),
        json!({"version":1,"sha1":sha,"isa":"mips","abi":"o32",
        "code":[{"context":0,"start":base,"end":base+48}],"contracts":["immutable-boot-ranges"],
        "memory":[{"start":base+48,"end":base+52,"kind":"immutable"}]})
        .to_string(),
    )
    .expect("manifest");
    let mut contract = json!({"big_endian":true,"table":{"address":"0x80004230","count":1},"initial":0,
        "state":{"address":16,"width":8},"registers":{"sp":"0x1000"}});
    let program = Program::<N64>::from_n64_bytes(bytes)?;
    let run = |value: &Value, project| {
        learn::from_image(
            program.image(),
            serde_json::from_value(value.clone()).expect("contract"),
            ImageOptions {
                project,
                ..Default::default()
            },
        )
        .map(|r| r.report())
    };
    for dir in [None, Some(project.as_path())] {
        for helpers in [
            json!(["0x80004228"]),
            json!(["0x80004228", "0xffffffff80004228"]),
        ] {
            contract["assume_disjoint"] = helpers;
            let report = run(&contract, dir)?;
            assert_eq!(report["contract"]["assume_disjoint"], json!([base + 40]));
            assert_eq!(
                report["helpers"]["0xffffffff80004228"],
                "assumed state-disjoint (explicit contract)"
            );
            assert_eq!(report["axes"][0][0], "call_ret@0xffffffff80004228");
        }
        contract["assume_disjoint"] = json!(["0x80004229"]);
        assert!(
            run(&contract, dir)
                .expect_err("unaligned helper")
                .contains("misaligned")
        );
    }
    contract["assume_disjoint"] = json!(["0x80004228"]);
    for (field, bad) in [
        ("big_endian", json!(false)),
        ("table", json!({"address":"0x80004231","count":1})),
        ("table", json!({"address":"0x80004230","count":2})),
        ("table", json!({"address":"0x80004230","count":65})),
    ] {
        let mut invalid = contract.clone();
        invalid[field] = bad;
        assert!(run(&invalid, Some(&project)).is_err(), "{invalid}");
    }
    let mut manifest: Value = serde_json::from_slice(&fs::read(project.join("manifest.json"))?)?;
    manifest["code"][0]["start"] = json!(base + 4);
    fs::write(project.join("manifest.json"), manifest.to_string())?;
    assert!(
        run(&contract, Some(&project))
            .expect_err("pointer outside code")
            .contains("outside admitted code")
    );
    Ok(())
}
#[test]
fn learn_decimal_entry_string_matches_numeric_entry_in_both_source_modes()
-> Result<(), Box<dyn std::error::Error>> {
    let dir = Temp::new();
    let elf = Program::<Elf64>::from_elf_bytes(fixture::image())?;
    fs::write(
        dir.0.join("tick.ir"),
        "fn @tick() -> () { entry:\n write_mem[bv8, le, align=1] 16:bv64, 1:bv8\n ret\n}",
    )?;
    for contract in [
        json!({"initial":0, "state":{"register":"rax","width":8}}),
        json!({"initial":0,"state":{"address":16,"width":8},"link_register":1,"result_register":0,"bodies":{"4198976":"tick.ir"}}),
    ] {
        let run = |entry| -> Result<Value, String> {
            let mut cfg = contract.clone();
            cfg["entry"] = entry;
            if cfg.get("bodies").is_some() {
                let path = dir.0.join("decimal.json");
                fs::write(&path, cfg.to_string()).expect("reset");
                Ok(learn::from_file(&path)?.report()["machine"].clone())
            } else {
                Ok(learned(&elf, cfg)?["machine"].clone())
            }
        };
        assert_eq!(run(json!(4198976))?, run(json!("4198976"))?);
    }
    Ok(())
}
