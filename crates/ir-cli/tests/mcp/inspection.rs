use std::fs::{self, File};
use std::io::BufReader;

use ir_analysis::Pc;
use ir_index::Index;
use serde_json::{Value, json};

use super::{eval_elf, pe_fixture};
use super::helpers::{Client, TempDir, assert_tool_bytes, cli_output, output, path_text};

#[test]
fn inspect_pseudo_ir_and_cfg_match_cli_on_elf_and_pe() {
    let dir = TempDir::new();
    for (kind, image, target) in [
        ("--elf", eval_elf::image(), "decrypt"),
        ("--pe", pe_fixture::fixture(false), "entry_probe"),
    ] {
        let image_path = dir.join(&format!("{target}.bin"));
        let index_path = dir.join(&format!("{target}.index"));
        let (image_path, index) = (path_text(&image_path), path_text(&index_path));
        fs::write(image_path, image).expect("write fixture");
        let build = eval_elf::invoke(&["inspect", kind, image_path, "--index-all", "--index-out", index]);
        assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
        let mut mcp = Client::start(&[kind, image_path, "--index", index]);
        for strict in [false, true] {
            let mut args = vec!["inspect", kind, image_path, "--symbol", target, "--root-only", "--index", index, "--format", "pseudo"];
            if strict { args.push("--pseudo-strict"); }
            let cli = cli_output(&args);
            let result = mcp.tool("inspect", json!({"target":target,"strict":strict}), false);
            assert_tool_bytes(&result, &cli);
        }
        let ir_cli = cli_output(&["inspect", kind, image_path, "--symbol", target, "--root-only", "--index", index, "--format", "ir-json"]);
        let ir_mcp = mcp.tool("inspect", json!({"target":target,"format":"ir"}), false);
        assert_tool_bytes(&ir_mcp, &ir_cli);

        let cfg_mcp = mcp.tool("inspect", json!({"target":target,"format":"cfg"}), false);
        let cfg: Value = serde_json::from_str(output(&cfg_mcp)).expect("cfg json");
        assert!(cfg["block_count"].as_u64().is_some_and(|n| n >= 1), "{cfg}");
        assert!(cfg["edge_count"].is_u64(), "{cfg}");
        assert_eq!(cfg["entry_block"], 0, "{cfg}");
        let blocks = cfg["blocks"].as_array().expect("cfg blocks");
        assert_eq!(blocks.len() as u64, cfg["block_count"].as_u64().expect("block_count"));
        for bb in blocks {
            assert!(bb["id"].is_u64() && bb["inst_count"].is_u64() && bb["terminator"].is_string() && bb["successors"].is_array(), "{bb}");
        }
        // Pseudo-only flags must be rejected for format=ir and format=cfg.
        for bad_fmt in ["ir", "cfg"] {
            let bad = mcp.request("tools/call", json!({"name":"inspect","arguments":{"target":target,"format":bad_fmt,"strict":true}}));
            assert_eq!(bad["error"]["code"], -32602, "{bad_fmt}: {bad}");
        }
        mcp.finish();
    }
}

#[test]
fn inspect_views_windowing_and_slice_match_cli_bytes() {
    let dir = TempDir::new();
    let path = dir.join("caller.elf");
    let image = path_text(&path);
    fs::write(image, eval_elf::image()).expect("write fixture");
    let mut mcp = Client::start(&["--elf", image, "--max-output-bytes", "4194304"]);
    for view in ["canonical", "guided", "clean"] {
        for root_only in [true, false] {
            let mut args = vec!["inspect", "--elf", image, "--symbol", "first_caller", "--format", "pseudo", "--view", view];
            if root_only { args.push("--root-only"); }
            let cli = cli_output(&args);
            assert_tool_bytes(&mcp.tool("inspect", json!({"target":"first_caller","view":view,"root_only":root_only}), false), &cli);
        }
    }
    let mem2reg = cli_output(&["inspect", "--elf", image, "--symbol", "first_caller", "--format", "pseudo", "--root-only", "--mem2reg"]);
    assert_tool_bytes(&mcp.tool("inspect", json!({"target":"first_caller","mem2reg":true}), false), &mem2reg);
    let ir_mem2reg = cli_output(&["inspect", "--elf", image, "--symbol", "first_caller", "--format", "ir-json", "--mem2reg", "--max-functions", "1"]);
    assert_tool_bytes(&mcp.tool("inspect", json!({"target":"first_caller","format":"ir","root_only":false,
        "options":{"view":"clean","mem2reg":true,"max_functions":1}}), false), &ir_mem2reg);
    for (direction, flag, seed) in [("backward", "--slice-to", "return"), ("forward", "--slice-from", "reg:rdi")] {
        for format in ["text", "json"] {
            let cli = cli_output(&["inspect", "--elf", image, "--function", "masked_result", flag, seed, "--format", format,
                "--mem2reg", "--assume-default-mxcsr"]);
            let tool = mcp.tool("slice", json!({"target":"masked_result","direction":direction,"seed":seed,
                "format":format,"mem2reg":true,"assume_default_mxcsr":true}), false);
            assert_tool_bytes(&tool, &cli);
        }
    }
    for (flag, reason) in [("strict_flat_memory", "strict flat memory"), ("full_memory", "non-normal memory contract")] {
        let mut args = json!({"target":"masked_result","direction":"backward","seed":"reg:rax","format":"text"});
        args[flag] = json!(true);
        let body = mcp.tool("slice", args, false);
        assert!(output(&body).contains(reason), "{}", output(&body));
    }
    for bad in [
        json!({"target":"masked_result","direction":"backward","seed":""}),
        json!({"target":"masked_result","direction":"backward","seed":"\u{0085}"}),
        json!({"target":"masked_result","direction":"backward","seed":"é".repeat(513)}),
        json!({"target":"masked_result","direction":"sideways","seed":"return"}),
    ] {
        assert_eq!(mcp.request("tools/call", json!({"name":"slice","arguments":bad}))["error"]["code"], -32602, "{bad}");
    }
    // `slice.target` UTF-8 byte boundary: 1024 bytes passes selector validation; 1025 fails with -32602.
    let ok_1024 = "é".repeat(512);
    assert_eq!(ok_1024.len(), 1024);
    let ok_reply = mcp.tool("slice", json!({"target": ok_1024, "direction": "backward", "seed": "return"}), true);
    assert!(!output(&ok_reply).contains("up to 1024 bytes"), "{ok_reply}");
    let too_long_1025 = format!("{ok_1024}a");
    assert_eq!(too_long_1025.len(), 1025);
    let bad_1025 = mcp.request("tools/call", json!({"name": "slice", "arguments": {"target": too_long_1025, "direction": "backward", "seed": "return"}}));
    assert_eq!(bad_1025["error"]["code"], -32602, "{bad_1025}");
    assert!(bad_1025["error"]["message"].as_str().is_some_and(|s| s.contains("1024 bytes")), "{bad_1025}");
    mcp.finish();

    let mut capped = Client::start(&["--elf", image, "--max-output-bytes", "32"]);
    let body = capped.tool("slice", json!({"target":"masked_result","direction":"backward","seed":"return"}), false);
    assert_eq!(body["truncated"], true);
    assert_eq!(output(&body).len(), 32);
    capped.finish();
}

#[test]
fn ir_json_locates_indexed_sites_and_disasm_supports_address_and_symbol() {
    use ir_index::{CodePtrConditions, Completeness, DispatchSlot, IndirectEvidence, IndirectRecord, SiteKind, SiteOrigin};
    let dir = TempDir::new();
    let elf = dir.join("fixture.elf");
    let index = dir.join("fixture.index");
    let (elf, index) = (path_text(&elf), path_text(&index));
    let mut bytes = eval_elf::image();
    bytes[0x1180..0x1184].copy_from_slice(&[0xff, 0xd7, 0xc3, 0x90]);
    fs::write(elf, bytes).expect("ELF fixture");
    eval_elf::build_index(elf, index);
    let mut archive = Index::read(BufReader::new(File::open(index).expect("index"))).expect("read index");
    let root = Pc(0, 0x401180);
    let site = IndirectRecord {
        block: Some(93), source: Some(root), kind: SiteKind::ComputedCall, origin: SiteOrigin::TableRun,
        completeness: Completeness::Corroborated, location: Some(0x402008), reason: None, targets: vec![Pc(0, 0x401140)],
        evidence: IndirectEvidence { conditions: CodePtrConditions { open_call_preservation: true, ..Default::default() },
            slot: Some(DispatchSlot { offset: 48, vptr: Some(8) }), ..Default::default() },
    };
    let function = archive.functions.iter_mut().find(|f| f.entry == root).expect("indexed body");
    function.edit_joined().indirect_sites = Some(vec![site]);
    function.edit_joined().flow_losses.clear();
    archive.write(File::create(index).expect("index")).expect("write corroboration");

    let cli = cli_output(&["inspect", "--elf", elf, "--entry", "0x401180", "--root-only", "--index", index, "--format", "ir-json"]);
    let mut client = Client::start(&["--elf", elf, "--index", index]);
    assert_tool_bytes(&client.tool("inspect", json!({"target":"0x401180","format":"ir"}), false), &cli);
    let d_sym = client.tool("disasm", json!({"symbol":"masked_result","include_l0":true,"format":"json"}), false);
    let d_doc: Value = serde_json::from_str(output(&d_sym)).expect("disasm json");
    assert!(d_doc["instructions"].as_array().is_some_and(|a| !a.is_empty()), "{d_doc}");
    let d_addr = client.tool("disasm", json!({"address":"0x401350","format":"json"}), false);
    assert!(output(&d_addr).contains("0x401350"), "{}", output(&d_addr));
    let bad = client.request("tools/call", json!({"name":"disasm","arguments":{"symbol":"masked_result","address":"0x401350"}}));
    assert_eq!(bad["error"]["code"], -32602, "{bad}");
    client.finish();
}

#[test]
fn console_images_match_native_inspect_and_slice() {
    let dir = TempDir::new();
    let gba = dir.join("raw.gba");
    let n64 = dir.join("boot.z64");
    let mut arm = vec![0; 0x108];
    arm[0x100..0x104].copy_from_slice(&0xe280_0001u32.to_le_bytes());
    arm[0x104..].copy_from_slice(&0xe12f_ff1eu32.to_le_bytes());
    fs::write(&gba, arm).expect("raw cartridge fixture");
    let mut mips = vec![0; 0x100c];
    for (offset, word) in [(0, 0x8037_1240u32), (8, 0x8000_4200), (0x1000, 0x2482_0001), (0x1004, 0x03e0_0008)] {
        mips[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    fs::write(&n64, mips).expect("boot payload fixture");
    for (kind, path, entry, reg, cli) in [
        ("--real", path_text(&gba), "0x08000100", "r0", vec!["inspect", "--rom", path_text(&gba), "--arm"]),
        ("--n64", path_text(&n64), "0x80004200", "$a0", vec!["n64", "--n64", path_text(&n64)]),
    ] {
        let mut mcp = Client::start(&[kind, path]);
        let exported = cli_output(&[&cli[..], &["--entry", entry, "--root-only", "--format", "ir-json", "--mem2reg", "--assume-aligned-loads"]].concat());
        assert_tool_bytes(&mcp.tool("inspect", json!({"target":entry,"format":"ir","mem2reg":true,"assume_aligned_loads":true}), false), &exported);
        let pseudo = cli_output(&[&cli[..], &["--entry", entry, "--root-only", "--format", "pseudo", "--mem2reg", "--assume-aligned-loads"]].concat());
        assert_tool_bytes(&mcp.tool("inspect", json!({"target":entry,"mem2reg":true,"assume_aligned_loads":true}), false), &pseudo);
        let seed = format!("reg:{reg}");
        let slice = cli_output(&[&cli[..], &["--entry", entry, "--slice-from", &seed, "--format", "json", "--assume-aligned-loads"]].concat());
        assert_tool_bytes(&mcp.tool("slice", json!({"target":entry,"direction":"forward","seed":seed,"format":"json","assume_aligned_loads":true}), false), &slice);
        mcp.finish();
    }
}
