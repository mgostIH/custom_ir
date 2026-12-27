//! Deterministic Round 70 tests covering zero-crate `disasm`,
//! `--around-pc` L1-folded fallback, standalone `--limit-blocks`, `Overlay v2`
//! dirty markers, patched `compare` validation, patch continuity, and
//! CLI `--patch` coverage across ELF, PE, GBA, and N64.
use std::{
    collections::BTreeSet,
    fs,
    path::Path,
    process::Command,
};

use ir_core::ast::ContextId;
use ir_image::{AdmissionPolicy, ImageSource, PatchEdit, PatchSet, PlacementRequest, admit};
use ir_index::overlay::{FunctionNote, GlobalNote, Overlay, OverlayProvenance, Stamped};
use ir_workbench::workspace::patches::rebind_overlay_for_revision;
use serde_json::{Value, json};

#[path = "support/live_gdb.rs"]
mod live_gdb;
use live_gdb::{McpClient, TempDir, hex};

fn run_cli(args: &[&str]) -> std::process::Output {
    Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(args)
        .output()
        .expect("run custom-ir")
}

fn minimal_x86_elf(code: &[u8]) -> Vec<u8> {
    let mut buf = vec![0u8; 0x2000];
    buf[0..4].copy_from_slice(b"\x7fELF");
    buf[4] = 2;
    buf[5] = 1;
    buf[6] = 1;
    buf[16..18].copy_from_slice(&2u16.to_le_bytes()); // ET_EXEC
    buf[18..20].copy_from_slice(&62u16.to_le_bytes()); // EM_X86_64
    buf[20..24].copy_from_slice(&1u32.to_le_bytes());
    buf[24..32].copy_from_slice(&0x401000u64.to_le_bytes());
    buf[32..40].copy_from_slice(&64u64.to_le_bytes());
    buf[52..54].copy_from_slice(&64u16.to_le_bytes());
    buf[54..56].copy_from_slice(&56u16.to_le_bytes());
    buf[56..58].copy_from_slice(&1u16.to_le_bytes());
    let ph = 64;
    buf[ph..ph + 4].copy_from_slice(&1u32.to_le_bytes());
    buf[ph + 4..ph + 8].copy_from_slice(&5u32.to_le_bytes());
    buf[ph + 8..ph + 16].copy_from_slice(&0x1000u64.to_le_bytes());
    buf[ph + 16..ph + 24].copy_from_slice(&0x401000u64.to_le_bytes());
    buf[ph + 24..ph + 32].copy_from_slice(&0x401000u64.to_le_bytes());
    buf[ph + 32..ph + 40].copy_from_slice(&0x1000u64.to_le_bytes());
    buf[ph + 40..ph + 48].copy_from_slice(&0x1000u64.to_le_bytes());
    buf[ph + 48..ph + 56].copy_from_slice(&0x1000u64.to_le_bytes());
    buf[0x1000..0x1000 + code.len()].copy_from_slice(code);
    buf
}

fn minimal_z64_rom(words: &[u32]) -> Vec<u8> {
    let mut rom = vec![0u8; 0x1000 + words.len().max(16) * 4];
    rom[0..4].copy_from_slice(&[0x80, 0x37, 0x12, 0x40]); // .z64 magic
    rom[8..12].copy_from_slice(&0x8000_0400u32.to_be_bytes());
    for (i, w) in words.iter().enumerate() {
        let off = 0x1000 + i * 4;
        rom[off..off + 4].copy_from_slice(&w.to_be_bytes());
    }
    rom
}

#[test]
fn disasm_cli_and_mcp_cover_elf_gba_n64_patched_and_unanchored_warning() {
    let dir = TempDir::new("ir-r70", "disasm");

    // 1. x86-64 ELF unanchored warning + include_l0 + patched disassembly + read-bytes/search-image --patch.
    let elf_path = dir.join("x.elf");
    let code = [0x48, 0x89, 0xf8, 0x90, 0xc3]; // mov rax, rdi; nop; ret
    fs::write(&elf_path, minimal_x86_elf(&code)).expect("write elf");
    let elf_s = elf_path.to_str().expect("utf8");

    let out = run_cli(&["disasm", "--elf", elf_s, "--address", "0x401003", "--include-l0", "--format", "json"]);
    assert!(out.status.success(), "{}", String::from_utf8_lossy(&out.stderr));
    let doc: Value = serde_json::from_slice(&out.stdout).expect("json");
    assert_eq!(doc["sync"], "unanchored_raw", "{doc}");
    assert!(doc["warning"].as_str().is_some_and(|w| w.contains("without guessing backward")), "{doc}");
    assert_eq!(doc["instructions"][0]["bytes_hex"], "90", "{doc}");
    assert_eq!(doc["instructions"][0]["text"], "nop", "{doc}");
    assert!(doc["instructions"][0]["l0_ops"].is_array(), "{doc}");

    // Patch nop (0x90) -> ret (0xc3) via workspace CLI!
    let ws = dir.join("ws");
    assert!(run_cli(&["patch", "init", "--workspace", ws.to_str().expect("utf8"), "--name", "p1", "--elf", elf_s]).status.success());
    assert!(run_cli(&[
        "patch", "add",
        "--workspace", ws.to_str().expect("utf8"),
        "--name", "p1",
        "--elf", elf_s,
        "--addr", "0x401003",
        "--original", "90",
        "--replacement", "c3",
    ]).status.success());
    // Add non-patch JSON into patches/ -> tolerant `patch list` skips & reports instead of aborting.
    fs::write(ws.join("patches").join("notes.json"), r#"{"hello":"world"}"#).expect("write notes");
    let list_out = run_cli(&["patch", "list", "--workspace", ws.to_str().expect("utf8"), "--format", "json"]);
    assert!(list_out.status.success(), "{}", String::from_utf8_lossy(&list_out.stderr));
    let list_doc: Value = serde_json::from_slice(&list_out.stdout).expect("list json");
    assert_eq!(list_doc["patches"].as_array().expect("patches").len(), 1, "{list_doc}");
    assert_eq!(list_doc["skipped"].as_array().expect("skipped").len(), 1, "{list_doc}");

    let patch_file = ws.join("patches").join("p1.json");
    let patch_s = patch_file.to_str().expect("utf8");
    let p_dis = run_cli(&["disasm", "--elf", elf_s, "--patch", patch_s, "--address", "0x401003", "--format", "json"]);
    assert!(p_dis.status.success(), "{}", String::from_utf8_lossy(&p_dis.stderr));
    let p_doc: Value = serde_json::from_slice(&p_dis.stdout).expect("p_doc");
    assert_eq!(p_doc["patched"], true, "{p_doc}");
    assert_eq!(p_doc["instructions"][0]["bytes_hex"], "c3", "{p_doc}");

    let rb = run_cli(&["read-bytes", "--elf", elf_s, "--patch", patch_s, "--address", "0x401003", "--length", "1", "--format", "json"]);
    assert!(rb.status.success(), "{}", String::from_utf8_lossy(&rb.stderr));
    let rb_doc: Value = serde_json::from_slice(&rb.stdout).expect("rb");
    assert_eq!(rb_doc["hex"], "c3", "{rb_doc}");
    assert_eq!(rb_doc["patched"], true, "{rb_doc}");
    assert!(rb_doc["revision_id"].as_str().is_some_and(|s| s.len() == 64), "{rb_doc}");

    let sr = run_cli(&["search-image", "--elf", elf_s, "--patch", patch_s, "--bytes", "4889f8c3", "--format", "json"]);
    assert!(sr.status.success(), "{}", String::from_utf8_lossy(&sr.stderr));
    let sr_doc: Value = serde_json::from_slice(&sr.stdout).expect("sr");
    assert_eq!(sr_doc["total_matches"], 1, "{sr_doc}");
    assert_eq!(sr_doc["patched"], true, "{sr_doc}");
    assert!(sr_doc["revision_id"].as_str().is_some_and(|s| s.len() == 64), "{sr_doc}");
    assert!(sr_doc["literals"].as_array().is_some_and(|m| !m.is_empty()), "{sr_doc}");

    // MCP disasm with alias `addr`, read_image alias `addr`, conflict refusal, and named patch persistence!
    let elf_sha1 = hex(&arch_common::image_sha1(&fs::read(&elf_path).expect("read elf")));
    let ov_path = ws.join("overlay.json");
    fs::write(&ov_path, serde_json::to_vec(&Overlay::new(&elf_sha1).expect("ov")).expect("json")).expect("write ov");
    let mut mcp = McpClient::start(&["--elf", elf_s, "--overlay", ov_path.to_str().expect("utf8"), "--writable-patches"]);
    let d_mcp = mcp.tool_json("disasm", json!({"addr": "0x401003", "before": 0, "after": 1, "format": "json"}));
    assert_eq!(d_mcp["instructions"][0]["text"], "nop", "{d_mcp}");
    let conflict = mcp.tool_raw("disasm", json!({"address": "0x401000", "addr": "0x401003"}));
    assert_eq!(conflict["error"]["code"], -32602, "{conflict}");
    assert!(conflict["error"]["message"].as_str().is_some_and(|m| m.contains("conflicting")), "{conflict}");
    let r_mcp = mcp.tool_json("read_image", json!({"mode": "bytes", "addr": "0x401003", "length": 1}));
    assert_eq!(r_mcp["hex"], "90", "{r_mcp}");
    let created = mcp.tool_json(
        "patch",
        json!({
            "action": "create",
            "name": "exported_p",
            "edits": [{"addr": "0x401003", "original_hex": "90", "replacement_hex": "c3"}]
        }),
    );
    let rev_id = created["revision_id"].as_str().expect("rev_id").to_owned();
    assert_eq!(created["persisted"], true, "{created}");
    mcp.tool(
        "patch",
        json!({
            "action": "create",
            "name": "exported_p",
            "edits": [{"addr": "0x401003", "original_hex": "90", "replacement_hex": "c3"}]
        }),
        true,
    );
    let insp = mcp.tool_json("patch", json!({"action": "inspect", "revision_id": rev_id}));
    assert_eq!(insp["gdb_reattach_eligible"], true, "{insp}");
    assert_eq!(insp["affected_symbols_total"], 0, "{insp}");
    assert_eq!(insp["affected_symbols_omitted"], 0, "{insp}");
    mcp.finish();

    // 2. GBA ARM (ctx 0) and Thumb (ctx 1) disassembly via existing unarm crate.
    let gba_path = dir.join("g.gba");
    let mut gba = vec![0u8; 0x200];
    // ARM `mov r0, #1` at 0x080000c0 (e3a00001) and Thumb `bx lr` at 0x08000100 (4770).
    gba[0xc0..0xc4].copy_from_slice(&0xe3a0_0001u32.to_le_bytes());
    gba[0x100..0x102].copy_from_slice(&0x4770u16.to_le_bytes());
    fs::write(&gba_path, &gba).expect("write gba");
    let gba_s = gba_path.to_str().expect("utf8");
    let arm_out = run_cli(&["disasm", "--real", gba_s, "--address", "0x080000c0/ctx0", "--before", "0", "--after", "0", "--format", "json"]);
    assert!(arm_out.status.success(), "{}", String::from_utf8_lossy(&arm_out.stderr));
    let arm_doc: Value = serde_json::from_slice(&arm_out.stdout).expect("arm");
    assert_eq!(arm_doc["instructions"][0]["bytes_hex"], "0100a0e3", "{arm_doc}");
    assert!(arm_doc["instructions"][0]["text"].as_str().is_some_and(|t| t.contains("mov")), "{arm_doc}");

    let th_out = run_cli(&["disasm", "--real", gba_s, "--address", "0x08000100/ctx1", "--before", "0", "--after", "0", "--format", "json"]);
    assert!(th_out.status.success(), "{}", String::from_utf8_lossy(&th_out.stderr));
    let th_doc: Value = serde_json::from_slice(&th_out.stdout).expect("thumb");
    assert_eq!(th_doc["instructions"][0]["bytes_hex"], "7047", "{th_doc}");
    assert!(th_doc["instructions"][0]["text"].as_str().is_some_and(|t| t.contains("bx")), "{th_doc}");

    // 3. N64 BE word + delay-slot marker.
    let n64_path = dir.join("n.z64");
    // jr $ra (0x03e00008); nop (0x00000000)
    fs::write(&n64_path, minimal_z64_rom(&[0x03e0_0008, 0x0000_0000])).expect("write z64");
    let n64_s = n64_path.to_str().expect("utf8");
    let n64_out = run_cli(&["disasm", "--n64", n64_s, "--address", "0x80000400", "--before", "0", "--after", "1", "--format", "json"]);
    assert!(n64_out.status.success(), "{}", String::from_utf8_lossy(&n64_out.stderr));
    let n64_doc: Value = serde_json::from_slice(&n64_out.stdout).expect("n64");
    assert_eq!(n64_doc["instructions"][0]["bytes_hex"], "03e00008", "{n64_doc}");
    assert_eq!(n64_doc["instructions"][1]["delay_slot"], true, "{n64_doc}");

    // Reserving target bytes ensures a large --before window with tight --max-bytes still emits the target,
    // and MIPS delay-slot classification reads `addr - 4` even when the branch instruction is omitted.
    let tight_out = run_cli(&["disasm", "--n64", n64_s, "--address", "0x80000404", "--before", "4", "--after", "0", "--max-bytes", "4", "--format", "json"]);
    assert!(tight_out.status.success(), "{}", String::from_utf8_lossy(&tight_out.stderr));
    let tight_doc: Value = serde_json::from_slice(&tight_out.stdout).expect("tight");
    assert!(
        tight_doc["instructions"].as_array().is_some_and(|ins| ins.iter().any(|i| i["target"] == true && i["delay_slot"] == true)),
        "target instruction must not be starved and must keep delay_slot marker: {tight_doc}"
    );
}

#[test]
fn around_pc_folded_fallback_and_standalone_limit_blocks() {
    let dir = TempDir::new("ir-r70", "window");
    let elf_path = dir.join("branch.elf");
    // 0x401000: mov rax, rdi (folded away if immediately overwritten)
    // 0x401003: test rdi, rdi
    // 0x401006: je +5 (0x40100d)
    // 0x401008: mov eax, 1; ret (Wait: eb 05) -> 0x401008: b8 01 00 00 00 c3 (6B -> target 0x40100e)
    // 0x40100e: xor eax, eax; ret
    let code = [
        0x48, 0x89, 0xf8,
        0x48, 0x85, 0xff,
        0x74, 0x06,
        0xb8, 0x01, 0x00, 0x00, 0x00, 0xc3,
        0x31, 0xc0, 0xc3,
    ];
    fs::write(&elf_path, minimal_x86_elf(&code)).expect("write elf");
    let elf_s = elf_path.to_str().expect("utf8");

    // Standalone --limit-blocks 1 works without --around-pc or --blocks!
    let lim = run_cli(&["inspect", "--elf", elf_s, "--entry", "0x401000", "--format", "pseudo", "--limit-blocks", "1"]);
    assert!(lim.status.success(), "{}", String::from_utf8_lossy(&lim.stderr));
    let lim_txt = String::from_utf8_lossy(&lim.stdout);
    assert!(lim_txt.contains("Window: head; shown 1/"), "{lim_txt}");

    // --blocks with --limit-blocks reports omitted requested block count!
    let blk = run_cli(&["inspect", "--elf", elf_s, "--entry", "0x401000", "--format", "pseudo", "--blocks", "bb0,bb1", "--limit-blocks", "1"]);
    assert!(blk.status.success(), "{}", String::from_utf8_lossy(&blk.stderr));
    let blk_txt = String::from_utf8_lossy(&blk.stdout);
    assert!(blk_txt.contains("1 omitted by limit_blocks"), "{blk_txt}");

    // Entry PC folded in L1 snaps to bb0 with explicit note; bogus PC outside function fails!
    let folded = run_cli(&["inspect", "--elf", elf_s, "--entry", "0x401000", "--format", "pseudo", "--around-pc", "0x401000"]);
    assert!(folded.status.success(), "{}", String::from_utf8_lossy(&folded.stderr));
    let outside = run_cli(&["inspect", "--elf", elf_s, "--entry", "0x401000", "--format", "pseudo", "--around-pc", "0x409999"]);
    assert!(!outside.status.success(), "outside PC must fail");
    let _ = Path::new(elf_s);
}

#[test]
fn overlay_v2_marks_globals_stripped_body_and_bare_gba_dirty() {
    let mut rom = vec![0u8; 0x300];
    // Put a 4-byte ARM instruction at 0x0800_0100 (and 2-byte Thumb bytes).
    rom[0x100..0x104].copy_from_slice(&0xe1a0_0000u32.to_le_bytes()); // ARM nop
    rom[0x200] = 0x42; // data byte
    let base = admit(
        ImageSource::Gba { rom: &rom, symbols: None },
        PlacementRequest::default(),
        AdmissionPolicy::AllowRawCartridge,
    )
    .expect("gba base");
    let ps = PatchSet::sorted(vec![
        // Patch inside stripped body at +0x12 (covered by func_bounds), and at 0x0800_0102 (covered by ARM 4B length on bare key),
        // and at 0x0800_0200 (global data byte).
        PatchEdit::new(0x0800_0102, vec![0xa0, 0xe1], vec![0x00, 0xbf], None).expect("e1"),
        PatchEdit::new(0x0800_0112, vec![0x00], vec![0x01], None).expect("e2"),
        PatchEdit::new(0x0800_0200, vec![0x42], vec![0x43], None).expect("e3"),
    ])
    .expect("ps");
    let rev = base.with_patch_set(ps).expect("rev");

    let mut ov = Overlay::new(base.digest()).expect("overlay");
    ov.revision = 1;
    ov.image_base = Some(0x0800_0000);
    ov.functions.insert(
        "0x08000100".into(),
        FunctionNote {
            name: Some(Stamped { value: "bare_gba_fn".into(), provenance: OverlayProvenance::Agent }),
            comment: Some(Stamped { value: "note".into(), provenance: OverlayProvenance::Agent }),
            ..FunctionNote::default()
        },
    );
    ov.globals.insert(
        "0x08000200".into(),
        GlobalNote {
            name: Some(Stamped { value: "g_flag".into(), provenance: OverlayProvenance::Agent }),
            comment: Some(Stamped { value: "data".into(), provenance: OverlayProvenance::Agent }),
            ..GlobalNote::default()
        },
    );
    let rebound = rebind_overlay_for_revision(&ov, &base, &rev, Some((0x0800_0100, 0x0800_0120)), &BTreeSet::new());
    assert!(rebound.patched_functions.contains("0x08000100"), "{rebound:?}");
    assert!(rebound.patched_globals.contains("0x08000200"), "{rebound:?}");
    let _ = ContextId(0);
}

#[test]
fn patched_compare_rejects_mode_on_x86_and_handles_standalone_eval_and_inputs() {
    let dir = TempDir::new("ir-r70", "cmp");
    let elf_path = dir.join("x.elf");
    fs::write(&elf_path, minimal_x86_elf(&[0x90, 0xc3])).expect("write elf");
    let mut mcp = McpClient::start(&["--elf", elf_path.to_str().expect("utf8")]);
    let created = mcp.tool_json(
        "patch",
        json!({"action": "create", "edits": [{"addr": "0x401000", "original_hex": "90", "replacement_hex": "cc"}]}),
    );
    let rev_id = created["revision_id"].as_str().expect("rev_id");
    // Mode arm/thumb must be rejected on patched x86 compare!
    let err = mcp.tool(
        "compare",
        json!({
            "revision_id": rev_id,
            "left": {"entry": "0x401000", "mode": "arm"},
            "right": {"entry": "0x401000"}
        }),
        true,
    );
    assert!(err["output"].as_str().is_some_and(|s| s.contains("GBA")), "{err}");
    mcp.finish();

    // Non-numeric `--input` key is rejected cleanly by CLI `eval`, and standalone IR evaluates via `ir_sdk::eval`.
    let ir_path = dir.join("add1.ir");
    let ir_text = "fn @add1(%x: bv64) -> bv64 {\nentry:\n  %y: bv64 = add %x, 1:bv64\n  ret %y\n}\n";
    fs::write(&ir_path, ir_text).expect("write ir");
    let bad_input = run_cli(&[
        "eval", "--elf", elf_path.to_str().expect("utf8"), "--entry", "0x401000",
        "--ir", ir_path.to_str().expect("utf8"), "--input", "abc=1",
    ]);
    assert!(!bad_input.status.success(), "expected non-decimal --input rejection");
    assert!(
        String::from_utf8_lossy(&bad_input.stderr).contains("decimal input ID"),
        "{}",
        String::from_utf8_lossy(&bad_input.stderr)
    );
    let (func, _) = ir_sdk::eval::inline_ir(ir_text).expect("inline ir");
    let res = ir_sdk::eval::eval_ir(&func, vec![ir_core::bits::Bits::from_u64(ir_core::ast::Width::B64, 41)])
        .expect("standalone eval");
    assert_eq!(res.stop, ir_sdk::eval::EvalStop::Returned);
    assert_eq!(res.return_values, vec![ir_core::bits::Bits::from_u64(ir_core::ast::Width::B64, 42)]);
}
