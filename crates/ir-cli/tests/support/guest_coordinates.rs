use super::*;

fn run(args: &[&str], code: i32) -> Value {
    let result = eval_elf::invoke(args);
    assert_eq!(result.status.code(), Some(code), "{args:?}: {result:?}");
    serde_json::from_slice(&result.stdout).expect("CLI JSON")
}

fn paired(client: &mut Client, args: &[&str], code: i32, tool: &str, input: Value) -> Value {
    let report = run(args, code);
    let result = client.tool(tool, input, false);
    let mcp: Value = serde_json::from_str(output(&result)).expect("MCP JSON");
    assert_eq!(report, mcp, "{tool} {args:?}");
    report
}

#[test]
fn short_and_extended_guest_coordinates_select_identical_evidence() {
    let dir = TempDir::new();
    let (rom, index) = (dir.join("guest.z64"), dir.join("guest.index"));
    let (rom, index) = (path_text(&rom), path_text(&index));
    // Load then store via a constant KSEG address; a separate indirect jump
    // consumes the full-width argument register. Only the first body is indexed.
    fs::write(rom, boot_payload(&[0x3c01_8000, 0x8c22_4220, 0xac22_4224, 0x03e0_0008, 0,
        0x0080_0008, 0, 0, 0x2211_2211, 0])).expect("boot image");
    cli_output(&["n64", "--n64", rom, "--index-all", "--index-out", index]);
    let mut mcp = Client::start(&["--n64", rom, "--index", index]);
    let mut evidence = Vec::new();
    for high in ["", "ffffffff"] {
        let entry = format!("0x{high}80004200");
        let address = format!("0x{high}80004220");
        let mut reports = Vec::new();
        for (flag, kind, query, verdict, code) in [
            ("--depends-on", "depends_on", format!("return:$v0:mem:{address}:4"), "dependent", 1),
            ("--reach", "reach", format!("0x{high}80004208"), "reachable", 0),
        ] {
            let report = paired(&mut mcp, &["check", "--n64", rom, "--entry", &entry, "--ram", flag, &query, "--format", "json"], code,
                "check", json!({"kind":kind, "target":entry, "ram":true, "query":query, "format":"json"}));
            let row = &report["observations"][0];
            assert_eq!(row["verdict"], verdict);
            if code == 1 { assert_eq!(row["dependence_kind"], "value"); }
            reports.push(json!([row["verdict"], row["dependence_kind"], row["site_reachability"], row["pc"], row["witnesses"], row["witness"]]));
        }
        let mapping = format!("{address}=1234567800000000");
        let cli = cli_output(&["eval", "--n64", rom, "--index", index, "--entry", &entry, "--mem", &mapping,
            "--reg", "a0=0x80004220", "--format", "json"]);
        let guest = mcp.tool("eval", json!({"entry":entry,"memory":[mapping],"regs":{"a0":"0x80004220"}}), false);
        assert_tool_bytes(&guest, &cli);
        let eval: Value = serde_json::from_str(&cli).expect("eval JSON");
        assert_eq!(eval["verdict"]["kind"], "Returned", "{eval}");
        assert_eq!(eval["final_regs"]["$v0"], "0x12345678");
        assert_eq!(eval["final_regs"]["$a0"], "0x80004220", "architectural values must stay raw");
        reports.push(eval);
        let stop = run(&["eval", "--n64", rom, "--entry", &entry, "--stop-at", &format!("0x{high}80004204/ctx0"), "--format", "json"], 0);
        assert_eq!(stop["verdict"]["kind"], "StoppedAtPc");
        reports.push(stop);
        let unaligned = format!("0x{high}80004221");
        let preview = paired(&mut mcp, &["read-bytes", "--n64", rom, "--address", &unaligned, "--length", "3", "--format", "json"], 0,
            "read_image", json!({"mode":"bytes","address":unaligned,"length":3}));
        assert_eq!(preview["hex"], "112211");
        assert_eq!(preview["immutable"], false);
        reports.push(preview);
        let xrefs = paired(&mut mcp, &["query", index, "--n64", rom, "--xrefs", &address, "--format", "json"], 0,
            "query_index", json!({"option":"--xrefs", "arg":address, "format":"json"}));
        let refs = xrefs["references"].as_array().expect("references");
        assert_eq!((refs.len(), refs.iter().filter(|r| r["exact"] == true).count()), (1, 1));
        reports.push(xrefs);
        for (flag, direction) in [("--slice-to", "backward"), ("--slice-from", "forward")] {
            for (kind, pc, root) in [("pc:", "04", "00"), ("store@", "08", "00"), ("indirect@", "14", "14")] {
                let seed = format!("{kind}0x{high}800042{pc}");
                let target = format!("0x{high}800042{root}");
                let mut slice = paired(&mut mcp, &["n64", rom, "--entry", &target, flag, &seed, "--format", "json"], 0,
                    "slice", json!({"target":target, "direction":direction, "seed":seed, "format":"json"}));
                assert_eq!(slice["seed_sites"][0]["machine_pcs"][0]["pc"], format!("0xffffffff800042{pc}"));
                slice.as_object_mut().expect("slice").remove("seed"); // original spelling, not a result
                reports.push(slice);
            }
        }
        evidence.push(reports);
    }
    assert_eq!(evidence[0], evidence[1]);
    let ir = cli_output(&["n64", rom, "--entry", "0x80004214", "--specialize", "$a0=0x80004220", "--format", "ir"]);
    assert!(ir.contains("indirect_jump 0:bv32, 0x0000000080004220:bv64"), "{ir}");
    mcp.finish();
}

#[test]
fn explicit_coordinates_cannot_be_reinterpreted_as_project_names() {
    let dir = TempDir::new();
    let (rom, project) = (dir.join("names.z64"), dir.join("project"));
    let bytes = boot_payload(&[0x03e0_0008, 0x2402_0007, 0x03e0_0008, 0x2402_0009]);
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&rom, bytes).expect("ROM");
    fs::create_dir_all(project.join("facts")).expect("project");
    fs::write(project.join("manifest.json"), json!({"version":1,"sha1":sha,"isa":"mips","abi":"o32"}).to_string()).expect("manifest");
    let invalid = "0x80004200/ctx1";
    fs::write(project.join("facts/entries.jsonl"), json!({"address":[0,0xffff_ffff_8000_4208u64],"name":invalid}).to_string()).expect("entry");
    let (rom, project) = (path_text(&rom), path_text(&project));
    for (command, extra) in [("check", &["--bounds", "return:$v0"][..]), ("why", &["--bounds", "return:$v0"]),
        ("challenge", &["--pc", "0x80004208", "--claim", "$v0 == 9"])] {
        let result = eval_elf::invoke(&[&[command, "--n64", rom, "--project", project, "--entry", invalid][..], extra].concat());
        assert!(!result.status.success() && String::from_utf8_lossy(&result.stderr).contains("invalid instruction context"), "{command}: {result:?}");
    }
    let mut mcp = Client::start(&["--n64", rom, "--project", project]);
    let result = mcp.tool("check", json!({"kind":"assert","target":invalid,"query":"return:reg2==9"}), true);
    assert!(output(&result).contains("invalid instruction context"), "{result}");
    mcp.finish();
}

#[test]
fn live_image_rejects_abstract_named_contexts_and_accepts_unaligned_data() {
    let dir = TempDir::new();
    let (rom, index, overlay) = (dir.join("image.z64"), dir.join("image.idx"), dir.join("overlay.json"));
    let (rom, index, overlay) = (path_text(&rom), path_text(&index), path_text(&overlay));
    fs::write(rom, boot_payload(&[0x03e0_0008, 0x2402_0007])).expect("ROM");
    cli_output(&["n64", rom, "--index-all", "--index-out", index]);
    let mut archive = Index::read(fs::read(index).expect("index").as_slice()).expect("snapshot");
    archive.functions[0].edit_identity().entry.0 = 1;
    archive.functions[0].edit_identity().name = "other_context".into();
    archive.write(File::create(index).expect("index")).expect("archive");
    let result = eval_elf::invoke(&["why", "--n64", rom, "--index", index, "--function", "other_context", "--bounds", "return:$v0"]);
    assert!(!result.status.success() && String::from_utf8_lossy(&result.stderr).contains("invalid instruction context"), "{result:?}");
    let mut mcp = Client::start(&["--n64", rom, "--index", index, "--overlay", overlay, "--writable-overlay"]);
    let reply = mcp.request("tools/call", json!({"name":"annotate","arguments":{
        "action":"rename","kind":"function","target":"other_context","name":"wrong"}}));
    assert_eq!(reply["error"]["code"], -32602, "{reply}");
    mcp.tool("annotate", json!({"action":"rename","kind":"function","target":"0x80004204","name":"0x80004205"}), false);
    mcp.tool("annotate", json!({"action":"rename","kind":"global","target":"0x80004205","name":"byte"}), false);
    for addr in ["0x80004205", "0xffffffff80004205"] {
        let note = mcp.tool("query_index", json!({"option":"--address","arg":addr,"format":"json"}), false);
        let row: Value = serde_json::from_str(output(&note)).expect("address");
        assert_eq!(row["overlay_global"]["name"], json!({"value": "byte", "provenance": "agent"}));
        assert_eq!(row["address"], 0xffff_ffff_8000_4205u64);
    }
    mcp.finish();
}

#[test]
fn image_previews_cannot_reinterpret_an_archived_raw_address() {
    let dir = TempDir::new();
    let (rom, index) = (dir.join("preview.z64"), dir.join("preview.index"));
    let (rom, index) = (path_text(&rom), path_text(&index));
    fs::write(rom, boot_payload(&[0x03e0_0008, 0, 0x2211_2211])).expect("ROM");
    cli_output(&["n64", rom, "--index-all", "--index-out", index]);
    let preview = |at| run(&["query", index, "--n64", rom, "--global-struct", at, "--format", "json"], 0);
    let canonical = preview("0xffffffff80004208");
    assert_eq!(canonical["initial-image-bytes"]["hex"], "22112211", "{canonical}");
    assert_eq!(preview("0x80004208")["initial-image-bytes"], canonical["initial-image-bytes"]);
    let mut archive = Index::read(fs::read(index).expect("index").as_slice()).expect("snapshot");
    archive.functions[0].edit_local().data_refs.push(ir_index::DataRef { addr: 0x8000_4208, source: None });
    archive.write(File::create(index).expect("index")).expect("archive");
    let raw = preview("0x80004208");
    assert!(raw.get("initial-image-bytes").is_none(), "{raw}");
    assert_eq!(preview("0xffffffff80004208"), canonical);
}

#[test]
fn eval_numeric_and_text_entries_share_thumb_mapping() {
    let dir = TempDir::new();
    let (rom, index) = (dir.join("thumb.gba"), dir.join("thumb.index"));
    let (rom, index) = (path_text(&rom), path_text(&index));
    let mut bytes = vec![0; 0x102];
    bytes.extend([7,0x20,0x70,0x47,0,0]); // movs r0,#7; bx lr
    fs::write(rom, bytes).expect("cartridge");
    cli_output(&["inspect", "--rom", rom, "--thumb", "--entry", "08000102", "--index-all", "--index-out", index]);
    let mut mcp = Client::start(&["--real", rom, "--index", index]);
    let cli = cli_output(&["eval", "--real", rom, "--index", index, "--entry", "0x08000102", "--format", "json"]);
    let result: Value = serde_json::from_str(&cli).expect("eval");
    assert_eq!(result["entry"], json!([1,0x0800_0102]));
    assert_eq!(result["final_regs"]["r0"], "0x7");
    for entry in [json!(0x0800_0102), json!("0x08000102")] {
        assert_tool_bytes(&mcp.tool("eval", json!({"entry":entry}), false), &cli);
    }
    mcp.finish();
}

#[test]
fn learning_binds_assumed_helpers_before_following_boot_calls() {
    let dir = TempDir::new();
    let (rom, file, project) = (dir.join("helper.z64"), dir.join("contract.json"), dir.join("project"));
    let bytes = boot_payload(&[0x27bd_ffe8,0xafbf_0014,0x0c00_108a,0,0x8fbf_0014,0,0x03e0_0008,0x27bd_0018,
        0,0,0x03e0_0008,0x2402_000f,0x8000_4200,0]);
    let sha: String = arch_common::image_sha1(&bytes).iter().map(|b| format!("{b:02x}")).collect();
    fs::write(&rom, bytes).expect("ROM");
    fs::create_dir_all(&project).expect("project");
    let base = 0xffff_ffff_8000_4200u64;
    fs::write(project.join("manifest.json"), json!({"version":1,"sha1":sha,"isa":"mips","abi":"o32",
        "code":[{"context":0,"start":base,"end":base+48}],"contracts":["immutable-boot-ranges"],
        "memory":[{"start":base+48,"end":base+52,"kind":"immutable"}]}).to_string()).expect("manifest");
    let mut contract = json!({"big_endian":true,"table":{"address":"0x80004230","count":1},"initial":0,
        "state":{"address":16,"width":8},"registers":{"sp":"0x1000"}});
    for options in [&[][..], &["--project", path_text(&project)]] {
        let args = [&["learn", path_text(&file), "--n64", path_text(&rom), "--format", "json"][..], options].concat();
        for helpers in [json!(["0x80004228"]), json!(["0x80004228","0xffffffff80004228"])] {
            contract["assume_disjoint"] = helpers;
            fs::write(&file, contract.to_string()).expect("contract");
            let report = run(&args, 0);
            assert_eq!(report["contract"]["assume_disjoint"], json!([base+40]));
            assert_eq!(report["helpers"]["0xffffffff80004228"], "assumed state-disjoint (explicit contract)");
            assert_eq!(report["axes"][0][0], "call_ret@0xffffffff80004228");
        }
        contract["assume_disjoint"] = json!(["0x80004229"]);
        fs::write(&file, contract.to_string()).expect("contract");
        let rejected = eval_elf::invoke(&args);
        assert!(!rejected.status.success() && String::from_utf8_lossy(&rejected.stderr).contains("misaligned"), "{rejected:?}");
    }
}

#[test]
fn guest_limits_are_checked_before_mapping_or_execution() {
    let dir = TempDir::new();
    let (rom, index) = (dir.join("limited.z64"), dir.join("limited.index"));
    let (rom, index) = (path_text(&rom), path_text(&index));
    fs::write(rom, boot_payload(&[0x03e0_0008, 0x2402_0007, 0x8000_4200, 0])).expect("boot image");
    cli_output(&["n64", rom, "--immutable-boot-rodata", "80004208..8000420c", "--index-all", "--index-out", index]);
    let eval = ["eval", "--n64", rom, "--entry", "0x80004200"];
    let mut client = Client::start(&["--n64", rom, "--index", index]);
    for (flags, reason) in [
        (&["--stop-at", "0x80004204/ctx1"][..], "invalid instruction context"),
        (&["--stop-at", "0x80004202"], "misaligned"),
        (&["--mem", "0x100000000=ff"], "non-canonical"),
        (&["--mem", "0x7fffffff=ff00"], "gap"),
        (&["--mem", "0xffffffff=ff00"], "overflows"),
        (&["--mem", "0x80004207=00"], "executable code"),
        (&["--mem", "0x80004209=00", "--index", index], "immutable boot data"),
        (&["--mem", "0xffffffff8000420d=00", "--mem", "0x8000420c=0000"], "overlapping --mem"),
    ] {
        let run = eval_elf::invoke(&[eval.as_slice(), flags].concat());
        assert!(!run.status.success() && String::from_utf8_lossy(&run.stderr).contains(reason), "{flags:?}: {run:?}");
        if flags[0] == "--mem" {
            let memory: Vec<_> = flags.as_chunks::<2>().0.iter().filter_map(|&[flag, value]| (flag == "--mem").then_some(value)).collect();
            let failure = client.tool("eval", json!({"entry":"0x80004200", "memory":memory}), true);
            assert!(output(&failure).contains(reason), "{failure}");
        }
    }
    client.finish();
    for args in [
        &["read-bytes", "--n64", rom, "--address", "0x100000000"][..],
        &["check", "--n64", rom, "--entry", "0x80004200", "--depends-on", "return:$v0:mem:0x100000000:1"],
        &["check", "--n64", rom, "--entry", "0x80004200", "--reach", "0x80004200/ctx1"],
        &["n64", rom, "--slice-to", "pc:0x80004200/ctx1"],
        &["challenge", "--n64", rom, "--entry", "0x80004200", "--pc", "0x80004200/ctx1", "--claim", "$v0 == 0"],
        &["why", "--n64", rom, "--entry", "0x80004200", "--site", "0x80004200/ctx1", "--smt-prune"],
    ] {
        let run = eval_elf::invoke(args);
        let message = String::from_utf8_lossy(&run.stderr);
        assert!(!run.status.success() && (message.contains("non-canonical") || message.contains("invalid instruction context")), "{args:?}: {run:?}");
    }
    for address in ["0xa000420c", "0xffffffffa000420c"] {
        let report = run(&[&eval[..], &["--mem", &format!("{address}=ff"), "--format", "json"]].concat(), 0);
        assert_eq!(report["inputs"]["memory"][0]["address"], 0xffff_ffff_a000_420cu64);
    }
}
