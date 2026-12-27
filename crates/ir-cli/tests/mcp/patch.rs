//! Slim MCP `patch` lifecycle (`action: create|list|inspect|impact|drop`),
//! negative gates, CLI <-> MCP parity, `revision_id` across tools, and `compare` `check_callee_saved`.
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
    let sym = parsed.symbols().find(|s| s.name() == Ok("answer")).expect("answer symbol");
    let va = sym.address();
    let sz = sym.size().max(16) as usize;
    let exe = ir_image::elf::Executable::load(&bytes, None).expect("load elf");
    let off = exe.mappings().iter().find_map(|m| {
        let s = m.guest.pc;
        let e = s + m.len;
        (va >= s && va + sz as u64 <= e).then(|| (m.file_offset + (va - s)) as usize)
    }).expect("answer file offset");
    let rel = bytes[off..off + sz].windows(5).position(|w| w == [0xb8, 0x29, 0x00, 0x00, 0x00]).expect("mov $0x29, %eax");
    (bytes, va + rel as u64, "b829000000".to_owned(), va)
}

#[cfg(all(target_os = "linux", target_arch = "x86_64"))]
#[test]
fn patch_lifecycle_impact_and_revision_id_across_slim_tools() {
    let dir = TempDir::new();
    let elf = dir.join("patch.elf");
    let idx = dir.join("patch.index");
    let (elf_bytes, patch_va, orig_hex, fn_va) = build_elf(&elf);
    let idx_out = Command::new(env!("CARGO_BIN_EXE_custom-ir"))
        .args(["inspect", "--elf", path_text(&elf), "--index-all", "--index-out", path_text(&idx)])
        .output()
        .expect("build index");
    assert!(idx_out.status.success(), "{}", String::from_utf8_lossy(&idx_out.stderr));

    // patch(impact) without --index reports a clean dynamic error.
    let mut no_idx = Client::start(&["--elf", path_text(&elf)]);
    let err = no_idx.tool("patch", json!({"action": "impact", "revision_id": "base"}), true);
    assert!(output(&err).contains("no active index"), "{err}");
    no_idx.finish();

    let mut mcp = Client::start(&["--elf", path_text(&elf), "--index", path_text(&idx)]);
    let parse_out = |v: &Value| -> Value { serde_json::from_str(output(v)).expect("json output") };

    let empty = parse_out(&mcp.tool("patch", json!({"action": "list"}), false));
    assert_eq!(empty["revisions"], json!([]));
    assert_eq!(empty["persist_enabled"], false);
    assert_eq!(empty["max_revisions"], 16);

    let r1 = parse_out(&mcp.tool("patch", json!({
        "action": "create",
        "edits": [{"addr": format!("{patch_va:#x}"), "original_hex": orig_hex, "replacement_hex": "b82a000000", "label": "ret42"}]
    }), false));
    let r1_id = r1["revision_id"].as_str().expect("r1 id").to_owned();
    assert_eq!(r1["parent_revision_id"], "base");
    assert_eq!(r1["persisted"], false);

    // Overlap & mismatch rejected.
    let overlap = mcp.tool("patch", json!({
        "action": "create",
        "base_revision_id": r1_id,
        "edits": [{"addr": format!("{patch_va:#x}"), "original_hex": "b82a000000", "replacement_hex": "b82b000000"}]
    }), true);
    assert!(output(&overlap).to_ascii_lowercase().contains("overlap"), "{overlap}");

    let mismatch = mcp.tool("patch", json!({
        "action": "create",
        "edits": [{"addr": format!("{patch_va:#x}"), "original_hex": "b8ff000000", "replacement_hex": "b82b000000"}]
    }), true);
    assert!(
        output(&mismatch).to_ascii_lowercase().contains("mismatch")
            || output(&mismatch).to_ascii_lowercase().contains("original"),
        "{mismatch}"
    );

    // Compose disjoint edit onto r1 via base_revision_id.
    let answer_tail_va = patch_va + 5;
    let exe = ir_image::elf::Executable::load(&elf_bytes, None).expect("load elf");
    let tail_off = exe.mappings().iter().find_map(|m| {
        let s = m.guest.pc;
        let e = s + m.len;
        (answer_tail_va >= s && answer_tail_va < e).then(|| (m.file_offset + (answer_tail_va - s)) as usize)
    }).expect("tail offset");
    let tail_orig = format!("{:02x}", elf_bytes[tail_off]);
    let tail_repl = format!("{:02x}", elf_bytes[tail_off] ^ 0xff);
    let r2 = parse_out(&mcp.tool("patch", json!({
        "action": "create",
        "base_revision_id": r1_id,
        "edits": [{"addr": format!("{answer_tail_va:#x}"), "original_hex": tail_orig, "replacement_hex": tail_repl, "label": "tail_flip"}]
    }), false));
    let r2_id = r2["revision_id"].as_str().expect("r2 id").to_owned();
    assert_eq!(r2["parent_revision_id"], r1_id);
    assert_eq!(r2["edit_count"], 2);

    let insp = parse_out(&mcp.tool("patch", json!({"action": "inspect", "revision_id": r2_id, "compare_revision_id": r1_id}), false));
    assert_eq!(insp["diff"].as_array().expect("diff").len(), 1, "{insp}");

    let imp = parse_out(&mcp.tool("patch", json!({"action": "impact", "revision_id": r1_id}), false));
    assert!(imp.is_object(), "{imp}");

    // Named persistence disabled without --writable-patches.
    let persist_err = mcp.tool("patch", json!({
        "action": "create", "name": "should_fail",
        "edits": [{"addr": format!("{patch_va:#x}"), "original_hex": orig_hex, "replacement_hex": "b82a000000"}]
    }), true);
    assert!(output(&persist_err).contains("writable-patches"), "{persist_err}");

    // revision_id propagation across inspect (pseudo/cfg), eval, slice, and compare (check_callee_saved).
    let mcp_eval = mcp.tool("eval", json!({"entry": "answer", "revision_id": r1_id}), false);
    assert!(mcp_eval["metadata"].is_null(), "{mcp_eval}");
    assert_eq!(parse_out(&mcp_eval)["final_regs"]["rax"], "0x2a");

    let mcp_dec = mcp.tool("inspect", json!({"target": format!("{fn_va:#x}"), "revision_id": r1_id}), false);
    assert!(mcp_dec["metadata"].is_null(), "{mcp_dec}");
    assert!(output(&mcp_dec).contains("0x2a"), "{mcp_dec}");

    let mcp_cfg = mcp.tool("inspect", json!({"target": "answer", "format": "cfg", "revision_id": r1_id}), false);
    assert!(mcp_cfg["metadata"].is_null(), "{mcp_cfg}");
    assert!(parse_out(&mcp_cfg)["block_count"].as_u64().is_some_and(|n| n >= 1));

    let mcp_slice = mcp.tool("slice", json!({"target": "answer", "direction": "backward", "seed": "return", "revision_id": r1_id}), false);
    assert_eq!(mcp_slice["patch"]["revision_id"], r1_id);

    let cmp_raw = mcp.tool("compare", json!({
        "left": {"symbol": "answer"}, "right": {"symbol": "answer"},
        "revision_id": r1_id, "options": {"check_callee_saved": true, "registers": ["rbx"]}
    }), false);
    assert!(cmp_raw["metadata"].is_null(), "{cmp_raw}");
    assert_eq!(parse_out(&cmp_raw)["verdict"], "Divergent");

    // Drop and 16-revision cap.
    assert_eq!(parse_out(&mcp.tool("patch", json!({"action": "drop", "revision_id": r2_id}), false))["dropped"], true);
    assert!(output(&mcp.tool("patch", json!({"action": "inspect", "revision_id": r2_id}), true)).contains("unknown in-memory revision_id"));

    let mut created_ids = Vec::new();
    for i in 0..15u8 {
        let rev = parse_out(&mcp.tool("patch", json!({
            "action": "create",
            "edits": [{"addr": format!("{patch_va:#x}"), "original_hex": orig_hex, "replacement_hex": format!("b8{:02x}000000", 0x30 + i)}]
        }), false));
        created_ids.push(rev["revision_id"].as_str().expect("rev id").to_owned());
    }
    assert_eq!(parse_out(&mcp.tool("patch", json!({"action": "list"}), false))["revisions"].as_array().expect("revs").len(), 16);
    let over_cap = mcp.tool("patch", json!({
        "action": "create",
        "edits": [{"addr": format!("{patch_va:#x}"), "original_hex": orig_hex, "replacement_hex": "b850000000"}]
    }), true);
    assert!(output(&over_cap).contains("in-memory revision limit reached (16)"), "{over_cap}");
    assert_eq!(parse_out(&mcp.tool("patch", json!({"action": "drop", "revision_id": created_ids[0]}), false))["dropped"], true);
    let recovered = parse_out(&mcp.tool("patch", json!({
        "action": "create",
        "edits": [{"addr": format!("{patch_va:#x}"), "original_hex": orig_hex, "replacement_hex": "b850000000"}]
    }), false));
    assert!(recovered["revision_id"].as_str().is_some_and(|s| s.len() == 64));

    mcp.finish();
    assert_eq!(fs::read(&elf).expect("re-read elf"), elf_bytes, "input ELF must stay byte-identical");
}
