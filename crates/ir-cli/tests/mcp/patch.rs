//! Round 69 Phase 69.3 — comprehensive MCP `patch_*` lifecycle, negative gates,
//! CLI <-> MCP parity, `revision_id` diagnostics, and `proof_compare` `check_callee_saved`.
use std::fs;
use std::process::Command;

use object::{Object, ObjectSymbol};
use serde_json::{Value, json};

use super::helpers::{Client, TempDir, output, path_text};

fn build_elf(path: &std::path::Path) -> (Vec<u8>, u64, String, u64) {
    let src = path.with_extension("c");
    fs::write(
        &src,
        "__attribute__((noinline)) int answer(void) { return 41; }\n\
         int main(void) { return answer() - 41; }\n",
    )
    .expect("write src");
    let st = Command::new("/usr/bin/cc")
        .args(["-no-pie", "-O0", "-g0"])
        .arg(&src)
        .arg("-o")
        .arg(path)
        .status()
        .expect("cc");
    assert!(st.success(), "cc failed");
    let bytes = fs::read(path).expect("read elf");
    let parsed = object::File::parse(&*bytes).expect("parse elf");
    let sym = parsed
        .symbols()
        .find(|s| s.name() == Ok("answer"))
        .expect("answer symbol");
    let va = sym.address();
    let sz = sym.size().max(16) as usize;
    let exe = ir_image::elf::Executable::load(&bytes, None).expect("load elf");
    let off = exe
        .mappings()
        .iter()
        .find_map(|m| {
            let s = m.guest.pc;
            let e = s + m.len;
            (va >= s && va + sz as u64 <= e).then(|| (m.file_offset + (va - s)) as usize)
        })
        .expect("answer file offset");
    let rel = bytes[off..off + sz]
        .windows(5)
        .position(|w| w == [0xb8, 0x29, 0x00, 0x00, 0x00])
        .expect("mov $0x29, %eax in answer");
    let orig_hex = "b829000000".to_owned();
    (bytes, va + rel as u64, orig_hex, va)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn patch_apply_inline_list_drop_inspect_and_revision_id_diagnostics() {
    let dir = TempDir::new();
    let elf = dir.join("patch.elf");
    let idx = dir.join("patch.index");
    let (elf_bytes, patch_va, orig_hex, fn_va) = build_elf(&elf);
    let idx_out = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["inspect", "--elf", path_text(&elf), "--index-all", "--index-out", path_text(&idx)])
        .output()
        .expect("build index");
    assert!(idx_out.status.success(), "{}", String::from_utf8_lossy(&idx_out.stderr));

    let mut mcp = Client::start(&["--elf", path_text(&elf), "--index", path_text(&idx)]);
    let parse_out = |v: &Value| -> Value { serde_json::from_str(output(v)).expect("json output") };

    // 1. Initial patch_list is empty.
    let empty_list = parse_out(&mcp.tool("patch_list", json!({}), false));
    assert_eq!(empty_list["revisions"], json!([]));
    assert_eq!(empty_list["persist_enabled"], false);
    assert_eq!(empty_list["max_revisions"], 16);

    // 2. patch_apply_inline onto omitted/base revision.
    let r1 = parse_out(&mcp.tool(
        "patch_apply_inline",
        json!({
            "edits": [{
                "addr": format!("{patch_va:#x}"),
                "original_hex": orig_hex,
                "replacement_hex": "b82a000000",
                "label": "ret42"
            }]
        }),
        false,
    ));
    let r1_id = r1["revision_id"].as_str().expect("r1 id").to_owned();
    assert_eq!(r1["parent_revision_id"], "base");
    assert_eq!(r1["persisted"], false);
    assert!(r1["affected_symbols"].as_array().is_some_and(|a| a.iter().any(|s| s == "answer")), "{r1}");

    // 3. Compose a second disjoint edit onto r1 using patch_apply_inline (nop/ret pad if available; reuse another byte of imm).
    // Verify overlap rejection on the same address first.
    let overlap_err = mcp.tool(
        "patch_apply_inline",
        json!({
            "base_revision_id": r1_id,
            "edits": [{
                "addr": format!("{patch_va:#x}"),
                "original_hex": "b82a000000",
                "replacement_hex": "b82b000000"
            }]
        }),
        true,
    );
    assert!(output(&overlap_err).to_ascii_lowercase().contains("overlap"), "{}", output(&overlap_err));

    // Verify mismatch against base bytes fails cleanly.
    let mismatch_err = mcp.tool(
        "patch_apply_inline",
        json!({
            "edits": [{
                "addr": format!("{patch_va:#x}"),
                "original_hex": "b8ff000000",
                "replacement_hex": "b82b000000"
            }]
        }),
        true,
    );
    assert!(
        output(&mismatch_err).to_ascii_lowercase().contains("mismatch")
            || output(&mismatch_err).to_ascii_lowercase().contains("original"),
        "{}",
        output(&mismatch_err)
    );

    // Compose valid second edit at a disjoint byte inside `answer`'s function prologue (`push %rbp` = 0x55 or `nop` -> pick byte after `mov $0x29,%eax`).
    let answer_tail_va = patch_va + 5;
    let exe = ir_image::elf::Executable::load(&elf_bytes, None).expect("load elf");
    let tail_off = exe
        .mappings()
        .iter()
        .find_map(|m| {
            let s = m.guest.pc;
            let e = s + m.len;
            (answer_tail_va >= s && answer_tail_va < e).then(|| (m.file_offset + (answer_tail_va - s)) as usize)
        })
        .expect("tail offset");
    let tail_orig = format!("{:02x}", elf_bytes[tail_off]);
    let tail_repl = format!("{:02x}", elf_bytes[tail_off] ^ 0xff);
    let r2 = parse_out(&mcp.tool(
        "patch_apply_inline",
        json!({
            "base_revision_id": r1_id,
            "edits": [{
                "addr": format!("{answer_tail_va:#x}"),
                "original_hex": tail_orig,
                "replacement_hex": tail_repl,
                "label": "tail_flip"
            }]
        }),
        false,
    ));
    let r2_id = r2["revision_id"].as_str().expect("r2 id").to_owned();
    assert_eq!(r2["parent_revision_id"], r1_id);
    assert_eq!(r2["edit_count"], 2);
    assert_ne!(r2_id, r1_id);

    // 4. patch_list shows both active revisions.
    let list2 = parse_out(&mcp.tool("patch_list", json!({}), false));
    assert_eq!(list2["revisions"].as_array().expect("revisions").len(), 2);

    // 5. patch_inspect with compare_revision_id shows only the incremental diff.
    let insp = parse_out(&mcp.tool(
        "patch_inspect",
        json!({"revision_id": r2_id, "compare_revision_id": r1_id}),
        false,
    ));
    assert_eq!(insp["diff"].as_array().expect("diff").len(), 1, "{insp}");

    // 6. Named persistence refused when --writable-patches is absent.
    let persist_err = mcp.tool(
        "patch_create",
        json!({
            "name": "should_fail",
            "edits": [{"addr": format!("{patch_va:#x}"), "original_hex": orig_hex, "replacement_hex": "b82a000000"}]
        }),
        true,
    );
    assert!(output(&persist_err).contains("writable-patches"), "{}", output(&persist_err));

    // 7. Unknown-field diagnostics on decompile_pseudo/export_ir list `revision_id`,
    //    empty/non-string revision_id matches peel_revision_id text, and slice/specialize reject it clearly.
    let unk_dec = mcp.request(
        "tools/call",
        json!({"name": "decompile_pseudo", "arguments": {"target": "answer", "bogus": true}}),
    );
    assert!(
        unk_dec["error"]["message"].as_str().is_some_and(|m| m.contains("revision_id")),
        "{unk_dec}"
    );
    let unk_exp = mcp.request(
        "tools/call",
        json!({"name": "export_ir", "arguments": {"target": "answer", "bogus": true}}),
    );
    assert!(
        unk_exp["error"]["message"].as_str().is_some_and(|m| m.contains("revision_id")),
        "{unk_exp}"
    );
    let bad_rev_null = mcp.request(
        "tools/call",
        json!({"name": "decompile_pseudo", "arguments": {"target": "answer", "revision_id": null}}),
    );
    assert!(
        bad_rev_null["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("revision_id must be a nonempty string")),
        "{bad_rev_null}"
    );
    let bad_rev_empty = mcp.request(
        "tools/call",
        json!({"name": "export_ir", "arguments": {"target": "answer", "revision_id": ""}}),
    );
    assert!(
        bad_rev_empty["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("revision_id must be a nonempty string")),
        "{bad_rev_empty}"
    );
    let slice_rev = mcp.request(
        "tools/call",
        json!({"name": "slice_function", "arguments": {"target": "answer", "direction": "backward", "seed": "return:0", "revision_id": r1_id}}),
    );
    assert!(
        slice_rev["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("revision_id is not supported by slice_function")),
        "{slice_rev}"
    );
    let spec_rev = mcp.request(
        "tools/call",
        json!({"name": "specialize_function", "arguments": {"target": "answer", "revision_id": r1_id}}),
    );
    assert!(
        spec_rev["error"]["message"]
            .as_str()
            .is_some_and(|m| m.contains("revision_id is not supported by specialize_function")),
        "{spec_rev}"
    );

    // 8. patch_drop removes r2; subsequent decompile_pseudo, eval_function, patch_inspect reject it.
    let drop_res = parse_out(&mcp.tool("patch_drop", json!({"revision_id": r2_id}), false));
    assert_eq!(drop_res["dropped"], true);
    let drop_again = parse_out(&mcp.tool("patch_drop", json!({"revision_id": r2_id}), false));
    assert_eq!(drop_again["dropped"], false);
    assert!(mcp.tool("patch_inspect", json!({"revision_id": r2_id}), true)["output"].as_str().is_some_and(|s| s.contains("unknown in-memory revision_id")));
    assert!(mcp.tool("decompile_pseudo", json!({"target": "answer", "revision_id": r2_id}), true)["output"].as_str().is_some_and(|s| s.contains("unknown in-memory revision_id")));
    assert!(mcp.tool("eval_function", json!({"entry": "answer", "revision_id": r2_id}), true)["output"].as_str().is_some_and(|s| s.contains("unknown in-memory revision_id")));

    // 9. CLI <-> MCP parity on canonical revision_id, effective_sha1, affected_symbols, decompile_pseudo, and eval_function.
    let patch_file = dir.join("cli_ret42.json");
    assert!(
        Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .args(["patch", "init", "--file", path_text(&patch_file), "--elf", path_text(&elf), "--name", "ret42"])
            .status()
            .expect("patch init")
            .success()
    );
    assert!(
        Command::new(env!("CARGO_BIN_EXE_custom-ir"))
            .args([
                "patch", "add", "--file", path_text(&patch_file), "--elf", path_text(&elf),
                "--addr", &format!("{patch_va:#x}"), "--original", &orig_hex, "--replacement", "b82a000000", "--label", "ret42"
            ])
            .status()
            .expect("patch add")
            .success()
    );
    let cli_verify_raw = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["patch", "verify", "--file", path_text(&patch_file), "--elf", path_text(&elf), "--format", "json"])
        .output()
        .expect("patch verify");
    assert!(cli_verify_raw.status.success(), "{}", String::from_utf8_lossy(&cli_verify_raw.stderr));
    let cli_verify: Value = serde_json::from_slice(&cli_verify_raw.stdout).expect("verify json");
    assert_eq!(cli_verify["patch"]["revision_id"], r1["revision_id"]);
    assert_eq!(cli_verify["patch"]["effective_sha1"], r1["effective_sha1"]);
    assert_eq!(cli_verify["affected_symbols"], r1["affected_symbols"]);

    let mcp_eval_raw = mcp.tool(
        "eval_function",
        json!({"entry": "answer", "revision_id": r1_id}),
        false,
    );
    assert!(mcp_eval_raw["metadata"].is_null(), "patched eval must suppress base metadata: {mcp_eval_raw}");
    let mcp_eval = parse_out(&mcp_eval_raw);
    let cli_eval_raw = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["eval", "--elf", path_text(&elf), "--index", path_text(&idx), "--patch", path_text(&patch_file), "--symbol", "answer", "--format", "json"])
        .output()
        .expect("cli eval");
    assert!(cli_eval_raw.status.success(), "{}", String::from_utf8_lossy(&cli_eval_raw.stderr));
    let mut cli_eval: Value = serde_json::from_slice(&cli_eval_raw.stdout).expect("cli eval json");
    let cli_patch = cli_eval.as_object_mut().expect("cli eval obj").remove("patch").expect("cli eval patch metadata");
    assert_eq!(cli_patch["revision_id"], mcp_eval_raw["patch"]["revision_id"]);
    assert_eq!(cli_patch["effective_sha1"], mcp_eval_raw["patch"]["effective_sha1"]);
    assert_eq!(cli_patch["edit_count"], mcp_eval_raw["patch"]["edit_count"]);
    assert_eq!(mcp_eval["final_regs"]["rax"], "0x2a", "{mcp_eval}");
    assert_eq!(cli_eval, mcp_eval, "full normalized CLI and MCP patched eval JSON must match");

    let mcp_dec = mcp.tool(
        "decompile_pseudo",
        json!({"target": format!("{fn_va:#x}"), "revision_id": r1_id}),
        false,
    );
    assert!(mcp_dec["metadata"].is_null(), "patched decompile must suppress base metadata: {mcp_dec}");
    assert_eq!(mcp_dec["patch"]["revision_id"], r1_id);
    assert!(output(&mcp_dec).contains("0x2a"), "{}", output(&mcp_dec));
    let cli_dec_raw = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["inspect", "--elf", path_text(&elf), "--patch", path_text(&patch_file), "--entry", &format!("{fn_va:#x}"), "--format", "pseudo"])
        .output()
        .expect("cli pseudo");
    assert!(cli_dec_raw.status.success(), "{}", String::from_utf8_lossy(&cli_dec_raw.stderr));
    let cli_dec = String::from_utf8_lossy(&cli_dec_raw.stdout);
    let (cli_header, cli_body) = cli_dec.split_once('\n').expect("cli header + body");
    assert!(
        cli_header.starts_with(&format!("# image_revision: {}", mcp_dec["patch"]["short_id"].as_str().expect("short_id")))
            && cli_header.contains(&format!("effective={}", mcp_dec["patch"]["effective_sha1"].as_str().expect("eff"))),
        "unexpected CLI patch header: {cli_header}"
    );
    assert_eq!(output(&mcp_dec).trim(), cli_body.trim(), "CLI and MCP patched pseudo body must match");

    // 10. proof_compare check_callee_saved rejected without revision_id, accepted with revision_id and detects rax change.
    let ccs_base_err = mcp.tool(
        "proof_compare",
        json!({
            "left": {"symbol": "answer"},
            "right": {"symbol": "answer"},
            "options": {"check_callee_saved": true}
        }),
        true,
    );
    assert!(output(&ccs_base_err).contains("check_callee_saved requires revision_id"), "{}", output(&ccs_base_err));

    let cmp_raw = mcp.tool(
        "proof_compare",
        json!({
            "left": {"symbol": "answer"},
            "right": {"symbol": "answer"},
            "revision_id": r1_id,
            "options": {"check_callee_saved": true, "registers": ["rbx"]}
        }),
        false,
    );
    assert!(cmp_raw["metadata"].is_null(), "patched proof_compare must suppress metadata: {cmp_raw}");
    let cmp_doc = parse_out(&cmp_raw);
    assert_eq!(cmp_doc["verdict"], "Divergent", "{cmp_doc}");
    let obs_regs = cmp_doc["contract"]["registers"].as_array().expect("regs");
    assert!(obs_regs.iter().any(|r| r == 0), "rax (0) must remain observed with check_callee_saved+registers=[rbx]: {cmp_doc}");
    assert!(obs_regs.iter().any(|r| r == 3), "rbx (3) must be observed: {cmp_doc}");
    assert!(obs_regs.iter().any(|r| r == 12), "r12 (12) must be observed: {cmp_doc}");

    // 11. MAX_REVISIONS (16) capacity rejection and recovery after patch_drop.
    let mut created_ids = Vec::new();
    for i in 0..15u8 {
        let rev = parse_out(&mcp.tool(
            "patch_create",
            json!({
                "edits": [{
                    "addr": format!("{patch_va:#x}"),
                    "original_hex": orig_hex,
                    "replacement_hex": format!("b8{:02x}000000", 0x30 + i)
                }]
            }),
            false,
        ));
        created_ids.push(rev["revision_id"].as_str().expect("rev id").to_owned());
    }
    let full_list = parse_out(&mcp.tool("patch_list", json!({}), false));
    assert_eq!(full_list["revisions"].as_array().expect("revisions").len(), 16);
    let over_cap = mcp.tool(
        "patch_create",
        json!({
            "edits": [{
                "addr": format!("{patch_va:#x}"),
                "original_hex": orig_hex,
                "replacement_hex": "b850000000"
            }]
        }),
        true,
    );
    assert!(
        output(&over_cap).contains("in-memory revision limit reached (16); call patch_drop first"),
        "{}",
        output(&over_cap)
    );
    let freed = parse_out(&mcp.tool("patch_drop", json!({"revision_id": created_ids[0]}), false));
    assert_eq!(freed["dropped"], true);
    let recovered = parse_out(&mcp.tool(
        "patch_create",
        json!({
            "edits": [{
                "addr": format!("{patch_va:#x}"),
                "original_hex": orig_hex,
                "replacement_hex": "b850000000"
            }]
        }),
        false,
    ));
    assert!(recovered["revision_id"].as_str().is_some_and(|s| s.len() == 64), "{recovered}");
    let after_list = parse_out(&mcp.tool("patch_list", json!({}), false));
    assert_eq!(after_list["revisions"].as_array().expect("revisions").len(), 16);

    mcp.finish();
    assert_eq!(fs::read(&elf).expect("re-read elf"), elf_bytes, "input ELF must stay byte-identical");
}
