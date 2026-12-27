use std::fs;

use ir_analysis::Pc;
use ir_index::{Header, Index, PublishedSummary};
use serde_json::{Value, json};

use super::eval_elf;
use super::helpers::{Client, TempDir, cli_output, output, path_text};

#[test]
fn annotate_is_opt_in_image_bound_and_reflects_updates_live() {
    let dir = TempDir::new();
    let elf = dir.join("presentation.elf");
    let archive = dir.join("presentation.index");
    let sidecar = dir.join("overlay.json");
    let (elf, archive, sidecar) = (path_text(&elf), path_text(&archive), path_text(&sidecar));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    eval_elf::build_index(elf, archive);
    let bytes = fs::read(archive).expect("index bytes");
    let rename = json!({"action": "rename", "kind": "function", "target": "decrypt", "name": "decoded_name", "param_names": {"rdi": "encoded"}});

    let mut unbound = Client::start(&["--index", archive]);
    let tools = unbound.request("tools/list", json!({}))["result"]["tools"].as_array().expect("tools").clone();
    assert!(!tools.iter().any(|t| t["name"] == "annotate"));
    assert_eq!(unbound.request("tools/call", json!({"name": "annotate", "arguments": rename}))["error"]["code"], -32602);
    unbound.finish();

    let no_overlay = eval_elf::invoke(&["mcp", "--elf", elf, "--writable-overlay"]);
    assert!(!no_overlay.status.success());

    let mut client = Client::start(&["--elf", elf, "--index", archive, "--overlay", sidecar, "--writable-overlay"]);
    assert!(client.request("tools/list", json!({}))["result"]["tools"].as_array().expect("tools").iter().any(|t| t["name"] == "annotate"));
    fs::remove_file(elf).expect("remove original image after startup");
    client.tool("annotate", rename.clone(), false);
    client.tool("annotate", json!({"action": "define_struct", "name": "Example", "size": 8,
        "fields": [{"offset": 4, "width": 32, "name": "payload"}, {"offset": 0, "width": 32, "name": "kind"}]}), false);
    client.tool("annotate", json!({"action": "note", "function": "decoded_name", "pc": "0x4010c0", "decoded_string": "café"}), false);
    assert!(output(&client.tool("find_symbols", json!({"pattern": "decoded_name"}), false)).contains("decrypt"));
    let listing = client.tool("inspect", json!({"target": "decoded_name", "strict": true}), false);
    for needle in ["fn decoded_name(", "encoded", "café", "struct Example", "payload"] {
        assert!(output(&listing).contains(needle), "{listing}");
    }

    // assumption_add with observed-hypothesis provenance and assumption_list.
    let added = client.tool("annotate", json!({
        "action": "assumption_add", "id": "hyp-1", "statement": "r0 != 0",
        "entry": "0x4010c0", "rationale": "observed in trace", "provenance": "observed-hypothesis"
    }), false);
    assert!(output(&added).contains("hyp-1"), "{added}");
    let listed = client.tool("annotate", json!({"action": "assumption_list"}), false);
    let doc: Value = serde_json::from_str(output(&listed)).expect("assumptions json");
    assert_eq!(doc["assumptions"][0]["id"], "hyp-1");
    assert_eq!(doc["assumptions"][0]["provenance"], "observed-hypothesis");

    // status, batch (dry_run + SetImageBase rejected + atomic commit), undo.
    let status: Value = serde_json::from_str(output(&client.tool("annotate", json!({"action": "status"}), false))).expect("status");
    let rev = status["revision"].as_u64().expect("revision");
    let bad_base = client.request("tools/call", json!({"name": "annotate", "arguments": {
        "action": "batch", "ops": [{"op": "set-image-base", "base": 0}]
    }}));
    assert_eq!(bad_base["error"]["code"], -32602, "{bad_base}");
    assert!(bad_base["error"]["message"].as_str().is_some_and(|s| s.contains("cannot change image_base")), "{bad_base}");
    let preview = client.tool("annotate", json!({
        "action": "batch", "dry_run": true,
        "ops": [{"op": "delete-struct", "name": "Example"}]
    }), false);
    assert!(output(&preview).contains("revision"), "{preview}");
    client.tool("annotate", json!({
        "action": "batch", "policy": "replace", "expected_revision": rev,
        "ops": [{"op": "set-global", "key": "0x403000", "name": {"value": "g0", "provenance": "analyst"}}]
    }), false);
    // External modification causes stale revision rejection on undo.
    cli_output(&["overlay", "set-global", "--overlay", sidecar, "--addr", "0x403008", "--name", "outside"]);
    let stale = client.request("tools/call", json!({"name": "annotate", "arguments": {"action": "undo", "expected_revision": rev + 1}}));
    assert_eq!(stale["error"]["code"], -32602, "{stale}");
    assert_eq!(fs::read(archive).expect("unchanged index"), bytes);
    client.finish();

    let mut readonly = Client::start(&["--index", archive, "--overlay", sidecar]);
    assert!(output(&readonly.tool("find_symbols", json!({"pattern": "decoded_name"}), false)).contains("[overlay:agent]"));
    assert_eq!(readonly.request("tools/call", json!({"name": "annotate", "arguments": rename}))["error"]["code"], -32602);
    readonly.finish();
}

#[test]
fn annotate_persists_typed_locals_checks_anchors_and_rejects_ambiguous_keys() {
    use ir_index::overlay::{LocalAnchor, Overlay, OverlayProvenance};
    let dir = TempDir::new();
    let elf = dir.join("locals.elf");
    let path = dir.join("overlay.json");
    fs::write(&elf, eval_elf::image()).expect("fixture");
    let mut client = Client::start(&["--elf", path_text(&elf), "--overlay", path_text(&path), "--writable-overlay"]);
    let param = json!({"anchor": {"kind": "abi-param", "reg": "rdi"}, "name": "encoded_buf", "type_hint": "Buffer", "enum_ref": "Kind"});
    let stack = json!({"anchor": {"kind": "frame", "entry_sp_offset": -16, "width_bits": 32}, "name": "counter", "body_id": "Aa01"});
    client.tool("annotate", json!({"action": "rename", "kind": "function", "target": "0x4010c0",
        "return_hint": {"name": "done", "type_hint": "u32", "enum_ref": "Status"}, "locals": [param, stack]}), false);
    let read = || Overlay::read(&path).expect("overlay");
    let first = read();
    let note = &first.functions["0x4010c0"];
    assert_eq!(note.locals.len(), 2);
    assert!(matches!(note.locals[1].anchor, LocalAnchor::Frame(f) if f.entry_sp_offset == -16 && f.width_bits == 32));
    client.tool("annotate", json!({"action": "rename", "kind": "global", "target": "0x403000", "type_hint": "Packet", "provenance": "analyst"}), false);
    assert_eq!(read().globals["0x403000"].type_hint.as_ref().expect("ty").provenance, OverlayProvenance::Analyst);
    for bad in [
        json!({"action": "rename", "kind": "function", "target": "0x4010c0", "type_hint": "Packet"}),
        json!({"action": "rename", "kind": "global", "target": "0x403000", "return_hint": {"name": "x"}}),
        json!({"action": "rename", "kind": "function", "target": "0x4010c0", "locals": [stack, {"anchor": stack["anchor"], "name": "dup", "body_id": "aa01"}]}),
        json!({"action": "rename", "kind": "function", "target": "0x4010c0", "locals": [{"anchor": {"kind": "frame", "entry_sp_offset": -8, "width_bits": 0}, "name": "x"}]}),
        json!({"action": "bogus"}),
        json!({"action": "rename", "kind": "global", "target": "0x403000", "comment": null}),
    ] {
        assert_eq!(client.request("tools/call", json!({"name": "annotate", "arguments": bad}))["error"]["code"], -32602, "{bad}");
    }
    client.tool("annotate", json!({"action": "undo", "expected_revision": read().revision}), false);
    assert!(read().globals.is_empty());
    client.finish();
}

#[test]
fn annotate_binds_base_and_handles_n64_and_mips_contexts() {
    let dir = TempDir::new();
    let elf = dir.join("pie.elf");
    let overlay = dir.join("overlay.json");
    let mut image = eval_elf::image();
    image[16..18].copy_from_slice(&3u16.to_le_bytes());
    fs::write(&elf, image).expect("PIE");
    let (elf_s, ov_s) = (path_text(&elf), path_text(&overlay));
    let mut pie = Client::start(&["--elf", elf_s, "--base", "0x100000", "--overlay", ov_s, "--writable-overlay"]);
    pie.tool("annotate", json!({"action": "rename", "kind": "global", "target": "0x503000", "name": "data"}), false);
    pie.finish();
    let bad_base = eval_elf::invoke(&["mcp", "--elf", elf_s, "--base", "0x200000", "--overlay", ov_s, "--writable-overlay"]);
    assert!(!bad_base.status.success() && String::from_utf8_lossy(&bad_base.stderr).contains("overlay image_base mismatch"));

    // Index-only overlay reopened at another load base must be rejected.
    let idx_orig = dir.join("original.index");
    let idx_rebased = dir.join("rebased.index");
    fs::create_dir_all(dir.join("idx_ov")).expect("idx_ov dir");
    let idx_ov = dir.join("idx_ov/overlay.json");
    for (path, base) in [(&idx_orig, "0x100000"), (&idx_rebased, "0x200000")] {
        let snapshot = Index {
            header: Header {
                semantic_contract: ir_index::SemanticContract::new(
                    &"a".repeat(40),
                    "x86",
                    "win64",
                    ir_index::ImagePlacement::Pe32Plus {
                        load_base: u64::from_str_radix(base.trim_start_matches("0x"), 16)
                            .expect("fixture base"),
                        loader: ir_index::PeLoaderModel::BoundIatMutableDelayAndLoaderSlots,
                    },
                ),
                contracts: vec![format!("Windows x86-64 PE32+ at base {base}: fixture")],
            },
            ..Default::default()
        };
        snapshot
            .write(fs::File::create(path).expect("index"))
            .expect("write index");
    }
    let idx_ov_s = path_text(&idx_ov);
    let mut idx_client = Client::start(&["--index", path_text(&idx_orig), "--overlay", idx_ov_s, "--writable-overlay"]);
    idx_client.tool(
        "annotate",
        json!({"action": "rename", "kind": "global", "target": "0x101000", "name": "data"}),
        false,
    );
    idx_client.finish();
    for (idx_path, success) in [(&idx_orig, true), (&idx_rebased, false)] {
        let reopen = eval_elf::invoke(&["mcp", "--index", path_text(idx_path), "--overlay", idx_ov_s, "--writable-overlay"]);
        let stderr = String::from_utf8_lossy(&reopen.stderr);
        assert_eq!(reopen.status.success(), success, "{stderr}");
        if !success {
            assert!(stderr.contains("overlay image_base mismatch"), "{stderr}");
        }
    }

    // N64 sign-extended keys.
    let rom = dir.join("boot.z64");
    fs::create_dir_all(dir.join("n64")).expect("n64 dir");
    let n64_ov = dir.join("n64/overlay.json");
    let mut boot = vec![0; 0x1008];
    for (offset, word) in [(0, 0x8037_1240u32), (8, 0x8000_4200), (0x1000, 0x03e0_0008)] {
        boot[offset..offset + 4].copy_from_slice(&word.to_be_bytes());
    }
    fs::write(&rom, boot).expect("N64");
    let mut n64 = Client::start(&["--n64", path_text(&rom), "--overlay", path_text(&n64_ov), "--writable-overlay"]);
    n64.tool("annotate", json!({"action": "rename", "kind": "function", "target": "0x80004200/ctx0", "name": "bootstrap"}), false);
    n64.tool("annotate", json!({"action": "rename", "kind": "global", "target": "0x80004204", "name": "constant"}), false);
    n64.tool("annotate", json!({"action": "note", "function": "bootstrap", "pc": "0x80004204/ctx0", "comment": "delay slot"}), false);
    n64.finish();
    let ov = ir_index::overlay::Overlay::read(&n64_ov).expect("n64 overlay");
    assert_eq!(ov.functions["0xffffffff80004200"].name_str(), Some("bootstrap"));
    assert_eq!(ov.globals["0xffffffff80004204"].name_str(), Some("constant"));
    assert_eq!(ov.site_notes["0xffffffff80004200@0xffffffff80004204"].comment_str(), Some("delay slot"));

    // MIPS index context disambiguation.
    let mips_idx = dir.join("context.index");
    fs::create_dir_all(dir.join("mips")).expect("mips dir");
    let mips_ov = dir.join("mips/overlay.json");
    let snapshot = Index {
        header: Header { semantic_contract: ir_index::SemanticContract::new(&"a".repeat(40), "mips", "o32", Default::default()), ..Default::default() },
        functions: [(1, 0xffff_ffff_8000_4200), (0, 0xffff_ffff_8000_4210), (1, 0xffff_ffff_8000_4210)].into_iter().map(|(ctx, addr)| {
            let mut f = PublishedSummary::fixture();
            f.edit_identity().entry = Pc(ctx, addr);
            f
        }).collect(),
        ..Default::default()
    };
    snapshot.write(fs::File::create(&mips_idx).expect("index")).expect("write");
    let mut mips = Client::start(&["--index", path_text(&mips_idx), "--overlay", path_text(&mips_ov), "--writable-overlay"]);
    mips.tool("annotate", json!({"action": "rename", "kind": "function", "target": "0x80004200", "name": "unique_ctx"}), false);
    let ambig = mips.request("tools/call", json!({"name": "annotate", "arguments": {"action": "rename", "kind": "function", "target": "0x80004210", "name": "ambig"}}));
    assert!(ambig["error"]["message"].as_str().is_some_and(|s| s.contains("ambiguous")), "{ambig}");
    mips.finish();
}

#[test]
fn annotate_refuses_duplicate_persisted_unbound_keys() {
    use ir_index::overlay::Overlay;
    let dir = TempDir::new();
    let elf = dir.join("legacy.elf");
    let path = dir.join("overlay.json");
    fs::write(&elf, eval_elf::image()).expect("fixture");
    let startup = ["--elf", path_text(&elf), "--overlay", path_text(&path), "--writable-overlay"];
    let mut client = Client::start(&startup);
    let anchor = json!({"kind": "frame", "entry_sp_offset": -16, "width_bits": 32});
    client.tool("annotate", json!({"action": "batch", "ops": [{"op": "set-function", "key": "0x4010c0", "locals": [{
        "anchor": anchor, "name": {"value": "original", "provenance": "analyst"}
    }]}]}), false);
    client.finish();
    // SetFunction coalesces identical keys, but a legacy sidecar can contain both.
    let mut overlay = Overlay::read(&path).expect("seeded overlay");
    let locals = &mut overlay.functions.get_mut("0x4010c0").expect("function").locals;
    let mut duplicate = locals[0].clone();
    duplicate.name.value = "second".into();
    locals.push(duplicate);
    overlay.write_replace_atomic(&path).expect("duplicate unbound keys");
    let saved = fs::read(&path).expect("ambiguous overlay");
    let mut client = Client::start(&startup);
    let update = json!({"action": "rename", "kind": "function", "target": "0x4010c0",
        "locals": [{"anchor": anchor, "name": "updated"}]});
    let response = client.request("tools/call", json!({"name": "annotate", "arguments": update}));
    assert_eq!(response["error"]["code"], -32602, "{response}");
    assert!(response["error"]["message"].as_str().is_some_and(|s| s.contains("ambiguous existing local")), "{response}");
    assert_eq!(fs::read(&path).expect("rejected overlay"), saved);
    client.finish();
}

#[test]
fn annotate_updates_original_digest_spelling_and_refuses_ambiguous_keys() {
    use ir_index::overlay::Overlay;
    let dir = TempDir::new();
    let elf = dir.join("legacy.elf");
    let path = dir.join("overlay.json");
    fs::write(&elf, eval_elf::image()).expect("fixture");
    let startup = ["--elf", path_text(&elf), "--overlay", path_text(&path), "--writable-overlay"];
    let mut client = Client::start(&startup);
    let anchor = json!({"kind": "frame", "entry_sp_offset": -16, "width_bits": 32});
    // Batch accepts durable keys verbatim, unlike rename's input normalization.
    let seed = |id: &str| json!({"action": "batch", "ops": [{"op": "set-function", "key": "0x4010c0", "locals": [{
        "anchor": anchor, "body_id": id, "name": {"value": "original", "provenance": "analyst"}
    }]}]});
    client.tool("annotate", seed("AA01"), false);
    client.finish();
    let mut client = Client::start(&startup);
    let read = || Overlay::read(&path).expect("canonical overlay");
    assert_eq!(read().functions["0x4010c0"].locals[0].body_id.as_deref(), Some("AA01"));
    let update = json!({"action": "rename", "kind": "function", "target": "0x4010c0",
        "locals": [{"anchor": anchor, "body_id": "aa01", "name": "updated"}]});
    client.tool("annotate", update.clone(), false);
    let after = read();
    let locals = &after.functions["0x4010c0"].locals;
    assert_eq!(locals.len(), 1);
    assert_eq!(locals[0].body_id.as_deref(), Some("AA01"));
    assert_eq!(locals[0].name.value, "updated");

    client.tool("annotate", seed("aa01"), false);
    client.finish();
    let mut client = Client::start(&startup);
    let ambiguous = read();
    assert_eq!(
        ambiguous.functions["0x4010c0"].locals.iter().map(|l| l.body_id.as_deref()).collect::<Vec<_>>(),
        [Some("AA01"), Some("aa01")]
    );
    let saved = fs::read(&path).expect("ambiguous overlay");
    let response = client.request("tools/call", json!({"name": "annotate", "arguments": update}));
    assert_eq!(response["error"]["code"], -32602, "{response}");
    assert!(response["error"]["message"].as_str().is_some_and(|s| s.contains("ambiguous existing local")), "{response}");
    assert_eq!(fs::read(&path).expect("rejected overlay"), saved);
    client.finish();
}

#[test]
fn annotate_escapes_terminal_controls_comment_terminators_and_injected_names() {
    let dir = TempDir::new();
    let elf = dir.join("escape.elf");
    let archive = dir.join("escape.index");
    let sidecar = dir.join("overlay.json");
    let (elf, archive, sidecar) = (path_text(&elf), path_text(&archive), path_text(&sidecar));
    fs::write(elf, eval_elf::image()).expect("write fixture");
    eval_elf::build_index(elf, archive);
    let mut client = Client::start(&["--elf", elf, "--index", archive, "--overlay", sidecar, "--writable-overlay"]);
    client.tool("annotate", json!({
        "action": "rename", "kind": "function", "target": "decrypt", "name": "decoded_name"
    }), false);
    client.tool("annotate", json!({
        "action": "note", "function": "decoded_name", "pc": "0x4010c0",
        "decoded_string": "café\u{1b}[2J\u{7}\u{85}*/"
    }), false);
    let safe = client.tool("inspect", json!({"target": "decoded_name"}), false);
    assert!(!output(&safe).contains(['\u{1b}', '\u{7}', '\u{85}']), "{safe}");
    assert!(output(&safe).contains(r"café\u{1b}[2J\u{7}\u{85}* /"), "{safe}");
    client.tool("annotate", json!({
        "action": "rename", "kind": "function", "target": "read_frame",
        "name": "f() { injected(); } */"
    }), false);
    let quoted = client.tool("inspect", json!({"target": "read_frame"}), false);
    assert!(output(&quoted).contains("fn \"f() { injected(); } * /\"("), "{quoted}");
    client.finish();
}
