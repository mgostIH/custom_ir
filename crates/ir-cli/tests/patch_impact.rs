//! Changes to bytes (including non-code bytes) against a real, unchanged
//! base archive. Neither the fixture nor the patched binary is executed.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use std::{collections::{BTreeMap, BTreeSet}, fs, path::{Path, PathBuf}, process::Command};
use ir_analysis::Pc;
use ir_index::{Access, GlobalSpan, Index, PublishedSummary, SiteOrigin, WorkspaceSession};
use object::{Object, ObjectSymbol};
use serde_json::{Value, json};

#[allow(dead_code)]
#[path = "support/eval_elf.rs"]
mod eval_elf;
#[allow(dead_code)]
#[path = "mcp/helpers.rs"]
mod helpers;
#[path = "support/mcp_client.rs"]
mod mcp_client;
use helpers::{TempDir, assert_tool_bytes, cli_output, path_text};
use mcp_client::McpClient;

// reader has only a reference to the base. actual_reader loads the edited
// byte itself. shared is a caller of a sibling, NOT an ancestor of reader.
// STACK=0 uses tail calls and terminal spin loops, so no return-slot
// traffic obscures known globals. STACK=1 exercises ordinary CALL/RET.
const ELF: &str = r#"
.macro begin name
.globl \name
.type \name,@function
\name:
.endm
.macro end name
.size \name,.-\name
.endm
.macro finish
.if STACK
    ret
.else
    jmp .
.endif
.endm
.macro hop name
.if STACK
    call \name
    ret
.else
    jmp \name
.endif
.endm
.text
begin _start
    hop middle
end _start
begin middle
    test %edi,%edi
    jz 1f
    hop reader
1:  hop sibling
end middle
begin reader
    movzbl table(%rip),%eax
replacement_site:
    mov $27,%ecx
return_site:
    finish
end reader
orphan:
    .fill 12,1,0x90
begin actual_reader
    movzbl table+17(%rip),%eax
    finish
end actual_reader
begin sibling
    mov $7,%eax
    finish
end sibling
begin shared
    hop sibling
end shared
begin target
    hop leaf
end target
begin leaf
    mov $14,%eax
    finish
end leaf
begin independent
    mov $33,%eax
    finish
end independent
begin mutable_reader
    movzbl writable(%rip),%eax
    finish
end mutable_reader
.section .rodata
.globl table
.type table,@object
table:
    .fill 32,1,7
.size table,.-table
.data
.globl writable
.type writable,@object
writable:
    .byte 13
.size writable,.-writable
.section .note.GNU-stack,"",@progbits
"#;

struct Fixture {
    dir: TempDir,
    image: PathBuf,
    index: PathBuf,
    patch: PathBuf,
    addrs: BTreeMap<String, u64>,
}

fn archive(image: &Path, path: &Path, reuse: Option<&Path>, record: bool) -> Index {
    let mut args = vec!["inspect", "--elf", path_text(image), "--index-all", "--index-out", path_text(path)];
    if let Some(old) = reuse { args.extend(["--reuse-index", path_text(old)]); }
    else if record { args.push("--index-reusable"); }
    cli_output(&args);
    Index::read(&*fs::read(path).expect("read index")).expect("decode index")
}

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write;
    bytes.iter().fold(String::new(), |mut s, b| { write!(s, "{b:02x}").expect("write to string"); s })
}

impl Fixture {
    fn new(reusable: bool) -> Self { Self::build(reusable, false) }

    fn build(reusable: bool, stack: bool) -> Self { Self::assemble(reusable, stack, "") }

    fn assemble(reusable: bool, stack: bool, extra: &str) -> Self {
        let dir = TempDir::new();
        let asm = dir.join("impact.s");
        let image = dir.join("base.elf");
        let index = dir.join("base.idx");
        let patch = dir.join("patch.json");
        fs::write(&asm, format!(".set STACK, {}{ELF}{extra}", u8::from(stack))).expect("write assembly");
        let build = Command::new("cc").args(["-nostdlib", "-no-pie", "-Wl,-e,_start", "-o"]).arg(&image).arg(asm).output().expect("cc");
        assert!(build.status.success(), "{}", String::from_utf8_lossy(&build.stderr));
        let bytes = fs::read(&image).expect("read ELF");
        let file = object::File::parse(&*bytes).expect("parse ELF");
        let addrs = file.symbols().map(|s| (s.name().expect("symbol name").to_owned(), s.address())).collect();
        let base = archive(&image, &index, None, reusable);
        assert_eq!(base.reuse.is_some(), reusable);
        cli_output(&["patch", "init", "--file", path_text(&patch), "--elf", path_text(&image)]);
        Self { dir, image, index, patch, addrs }
    }

    fn change(&self, addr: u64, old: &[u8], new: &[u8]) -> Value {
        let addr = format!("{addr:#x}");
        let (old, new) = (hex(old), hex(new));
        cli_output(&["patch", "add", "--file", path_text(&self.patch), "--elf", path_text(&self.image),
            "--addr", &addr, "--original", &old, "--replacement", &new]);
        json!({"addr": addr, "original_hex": old, "replacement_hex": new})
    }

    fn call(&self, to: &str) -> Value {
        let site = self.addrs["replacement_site"];
        let disp = i32::try_from(self.addrs[to] as i64 - (site + 5) as i64).expect("rel32");
        let mut bytes = vec![0xe8];
        bytes.extend(disp.to_le_bytes());
        self.change(site, &[0xb9, 27, 0, 0, 0], &bytes)
    }

    fn args(&self) -> Vec<&str> {
        vec!["patch", "impact", "--elf", path_text(&self.image), "--file", path_text(&self.patch), "--index", path_text(&self.index)]
    }

    fn json(&self, cache: Option<&Path>) -> String {
        let mut args = self.args();
        args.extend(["--format", "json"]);
        if let Some(cache) = cache { args.extend(["--cache", path_text(cache)]); }
        cli_output(&args)
    }

    fn impact(&self) -> Value { serde_json::from_str(&self.json(None)).expect("impact JSON") }

    fn reanalyze(&self) -> Index {
        let patched = self.dir.join("patched.elf");
        cli_output(&["patch", "export", "--elf", path_text(&self.image), "--file", path_text(&self.patch), "--out", path_text(&patched)]);
        let cold = self.dir.join("cold.idx");
        let warm = self.dir.join("warm.idx");
        let result = archive(&patched, &cold, None, true);
        archive(&patched, &warm, Some(&self.index), true);
        assert!(fs::read(cold).expect("cold archive") == fs::read(warm).expect("replayed archive"), "warm replay diverged from cold archive");
        result
    }
}

fn names(rows: &Value) -> BTreeSet<&str> {
    rows.as_array().expect("functions").iter().map(|f| f["name"].as_str().expect("function name")).collect()
}

fn components(groups: &Value) -> BTreeSet<&str> {
    groups.as_array().expect("SCCs").iter().flat_map(names).collect()
}

fn assert_wide(report: &Value, reason: &str) {
    assert_eq!(report["completeness"], "conservatively_widened", "{report}");
    assert!(report["conservative_widening"].as_array().expect("widening").iter().any(|r| r["reason"] == reason), "missing {reason}: {report}");
}

#[test]
fn interior_rodata_join_preserves_an_independent_component_with_and_without_reuse_and_cache() {
    for reusable in [false, true] {
        let f = Fixture::new(reusable);
        let addr = f.addrs["table"] + 17;
        let edit = f.change(addr, &[7], &[9]);
        let cache = f.dir.join("query.cache");
        WorkspaceSession::write_query_cache(&f.index, &cache).expect("cache");
        let json = f.json(None);
        assert_eq!(json, f.json(Some(&cache)));
        let report: Value = serde_json::from_str(&json).expect("impact JSON");
        assert_eq!(report["completeness"], "exact_under_index", "{report}");
        assert_eq!(report["directly_patched_functions"], json!([]));
        assert_eq!(names(&report["data_reader_functions"]), BTreeSet::from(["reader", "actual_reader"]));
        let reader = report["data_reader_functions"].as_array().expect("readers").iter().find(|r| r["name"] == "reader").expect("base reader");
        assert!(reader["witnesses"].as_array().expect("witnesses").iter().any(|w| w["edit_addr"] == addr && w["address"] == f.addrs["table"]
            && w["object"]["name"] == "table" && w["source_pc"][1] == f.addrs["reader"]), "{reader}");
        assert_eq!(names(&report["transitive_callers"]), BTreeSet::from(["_start", "middle"]));
        assert_eq!(names(&report["evidence_dependents"]), BTreeSet::from(["_start", "middle"]));
        assert_eq!(components(&report["reuse_cone_sccs"]), BTreeSet::from(["_start", "middle", "reader", "actual_reader", "sibling"]));
        assert_eq!(components(&report["unaffected_components"]), BTreeSet::from(["independent", "shared", "target", "leaf", "mutable_reader"]));
        let text = cli_output(&f.args());
        assert!(text.contains("in table (") && text.contains("compare --base-vs-patch") && text.contains("unaffected_components"), "{text}");
        assert_eq!(text.contains("--reuse-index"), reusable);
        assert!(text.contains("custom-ir inspect --elf PATCHED_IMAGE --index-all"), "{text}");
        assert!(text.contains("compare --base-vs-patch --patch FILE --elf IMAGE --entry ADDR"), "{text}");
        let mut mcp = McpClient::start(&["--elf", path_text(&f.image), "--index", path_text(&f.index), "--cache", path_text(&cache)]);
        let revision = mcp.tool_json("patch_apply_inline", json!({"edits": [edit]}));
        let result = mcp.tool("patch_impact", json!({"revision_id": revision["revision_id"]}), false);
        assert_tool_bytes(&result, &json);
        mcp.finish();
    }
}

#[test]
fn one_interior_byte_retargets_an_immutable_dispatch_word_and_invalidates_the_old_cone() {
    let f = Fixture::assemble(true, false, r#"
.text
begin install
    lea dispatch(%rip),%rax
    mov %rax,(%rdi)
    finish
end install
begin load_method
    mov dispatch+8(%rip),%rax
    finish
end load_method
.p2align 8
begin old_method
    mov $1,%eax
    finish
end old_method
.p2align 8
begin new_method
    mov $2,%eax
    finish
end new_method
.section .rodata
.balign 8
.type dispatch,@object
dispatch:
    .quad leaf,old_method
.size dispatch,.-dispatch
"#);
    let table = f.addrs["dispatch"];
    let owns_slot = |index: &Index, name: &str| index.functions.iter().find(|r| r.name == name)
        .expect("method").joined().method_slots.contains(&(table, 1));
    let base = Index::read(&*fs::read(&f.index).expect("base index")).expect("decode index");
    assert!(owns_slot(&base, "old_method") && !owns_slot(&base, "new_method"));
    let addr = table + 8 + 1;
    let mut word = f.addrs["old_method"].to_le_bytes();
    let replacement = f.addrs["new_method"].to_le_bytes()[1];
    let edit = f.change(addr, &[word[1]], &[replacement]);
    word[1] = replacement;
    assert_eq!(u64::from_le_bytes(word), f.addrs["new_method"]);
    let report = f.impact();
    assert_wide(&report, "patched_dispatch_word");
    let gap = report["conservative_widening"].as_array().expect("gaps").iter()
        .find(|g| g["reason"] == "patched_dispatch_word").expect("dispatch gap");
    assert_eq!(gap["edit_addrs"], json!([addr]));
    assert_eq!(gap["all_components"], true);
    assert!(names(&report["data_reader_functions"]).contains("load_method"));
    assert!(names(&report["evidence_dependents"]).contains("old_method"));
    assert!(components(&report["reuse_cone_sccs"]).contains("new_method"));
    assert_eq!(report["unaffected_components"], json!([]));
    let mut mcp = McpClient::start(&["--elf", path_text(&f.image), "--index", path_text(&f.index)]);
    let revision = mcp.tool_json("patch_apply_inline", json!({"edits": [edit]}));
    assert_tool_bytes(&mcp.tool("patch_impact", json!({"revision_id": revision["revision_id"]}), false), &f.json(None));
    mcp.finish();
    let cold = f.reanalyze();
    assert!(!owns_slot(&cold, "old_method") && owns_slot(&cold, "new_method"));
}

#[test]
fn unnamed_multislot_dispatch_retargets_the_second_word_without_slot_claims() {
    // The local .L label is stripped by the assembler. A narrow load of
    // the low 32 bits of these non-PIE addresses has no native-word producer
    // certificate. The second dispatcher uses a full-width strided load.
    let f = Fixture::assemble(true, false, r#"
.text
begin select_address
    test %edi,%edi
    je 1f
    mov $.Lslots+8,%eax
    jmp 2f
1:  mov $.Lslots,%eax
2:  mov (%rax),%eax
    call *%rax
    finish
end select_address
begin indexed_call
    and $1,%edi
    call *.Lslots(,%rdi,8)
    finish
end indexed_call
.p2align 8
begin old_target
    mov $1,%eax
    finish
end old_target
.p2align 8
begin replacement_target
    mov $2,%eax
    finish
end replacement_target
.section .rodata
.balign 16
.Lslots:
    .quad leaf,old_target
"#);
    let base = Index::read(&*fs::read(&f.index).expect("base index")).expect("decode index");
    fn site<'a>(index: &'a Index, name: &str) -> &'a ir_index::IndirectRecord {
        let row = index.functions.iter().find(|r| r.name == name).expect("dispatcher");
        let sites = &row.joined().indirect_sites;
        sites.iter().flatten().find(|s| s.origin == SiteOrigin::Table)
            .unwrap_or_else(|| panic!("missing table for {name}: {sites:?}"))
    }
    let table = site(&base, "indexed_call").location.expect("location");
    assert_eq!(site(&base, "select_address").location, Some(table));
    assert!(site(&base, "select_address").evidence.load_source.is_none());
    assert!(!base.objects.iter().any(|o| o.base <= table && table - o.base < o.size));
    assert!(base.literal_join_index().table_words.range(table..table + 16).next().is_none());
    let mut word = f.addrs["old_target"].to_le_bytes();
    let replacement = f.addrs["replacement_target"].to_le_bytes()[1];
    f.change(table + 9, &[word[1]], &[replacement]);
    word[1] = replacement;
    assert_eq!(u64::from_le_bytes(word), f.addrs["replacement_target"]);
    let report = f.impact();
    assert_wide(&report, "patched_dispatch_word");
    assert_eq!(report["unaffected_components"], json!([]));
    let readers = report["data_reader_functions"].as_array().expect("readers");
    for (name, kind) in [("select_address", "dispatch_extent_unknown"), ("indexed_call", "strided_read")] {
        let row = readers.iter().find(|r| r["name"] == name).unwrap_or_else(|| panic!("missing {name}: {report}"));
        assert!(row["witnesses"].as_array().expect("hits").iter().any(|w| w["ref_kind"] == kind), "{row}");
    }
    let cold = f.reanalyze();
    for name in ["select_address", "indexed_call"] {
        let targets = &site(&cold, name).targets;
        assert!(targets.iter().any(|t| t.1 == f.addrs["replacement_target"]));
        assert!(!targets.iter().any(|t| t.1 == f.addrs["old_target"]));
    }
}

#[test]
fn code_edit_reanalyzes_ancestors_and_their_callees_but_not_sibling_callers() {
    let f = Fixture::new(true);
    f.change(f.addrs["replacement_site"] + 1, &[27], &[28]);
    let report = f.impact();
    assert_eq!(report["completeness"], "exact_under_index", "{report}");
    assert_eq!(names(&report["directly_patched_functions"]), BTreeSet::from(["reader"]));
    assert_eq!(names(&report["transitive_callers"]), BTreeSet::from(["middle", "_start"]));
    assert_eq!(components(&report["reuse_cone_sccs"]), BTreeSet::from(["reader", "middle", "_start", "sibling"]));
    assert!(components(&report["unaffected_components"]).contains("shared"));
    assert_eq!(report["added_calls"], json!([]));
    let cold = f.reanalyze();
    let reader = cold.functions.iter().find(|r| r.name == "reader").expect("patched reader");
    assert!(reader.joined().calls.is_empty());
}

#[test]
fn added_direct_call_pulls_in_callee_schemes_and_merges_recursive_scc_like_cold_analysis() {
    for to in ["target", "middle"] {
        let f = Fixture::new(true);
        let edit = f.call(to);
        let report = f.impact();
        assert_eq!(report["completeness"], "exact_under_index", "{report}");
        assert_eq!(names(&report["directly_patched_functions"]), BTreeSet::from(["reader"]));
        assert_eq!(report["added_calls"][0]["target"][1], f.addrs[to], "{report}");
        let mut mcp = McpClient::start(&["--elf", path_text(&f.image), "--index", path_text(&f.index)]);
        let revision = mcp.tool_json("patch_apply_inline", json!({"edits": [edit]}));
        assert_tool_bytes(&mcp.tool("patch_impact", json!({"revision_id": revision["revision_id"]}), false), &f.json(None));
        mcp.finish();
        let cold = f.reanalyze();
        let reader = cold.functions.iter().find(|r| r.name == "reader").expect("patched reader");
        assert!(reader.joined().calls.iter().any(|e| e.target.1 == f.addrs[to]));
        let mut expected = BTreeSet::from(["reader", "middle", "_start", "sibling"]);
        if to == "target" { expected.extend(["target", "leaf"]); }
        assert_eq!(components(&report["reuse_cone_sccs"]), expected);
        let actual: BTreeSet<BTreeSet<u64>> = report["reuse_cone_sccs"].as_array().expect("cone").iter().map(|g| {
            g.as_array().expect("members").iter().map(|m| m["entry"][1].as_u64().expect("entry PC")).collect()
        }).collect();
        let cold_groups: BTreeSet<_> = cold.reuse.expect("reuse table").components.iter().filter(|scc| scc.entries().any(|pc|
            expected.iter().any(|name| f.addrs[*name] == pc.1))).map(|scc| scc.entries().map(|pc| pc.1).collect::<BTreeSet<_>>()).collect();
        assert_eq!(actual, cold_groups);
        assert!(components(&report["unaffected_components"]).contains("independent"));
    }
}

#[test]
fn real_call_ret_keeps_witnesses_separate_from_frame_uncertainty() {
    let f = Fixture::build(true, true);
    f.change(f.addrs["table"] + 17, &[7], &[9]);
    let report = f.impact();
    assert_eq!(names(&report["data_reader_functions"]), BTreeSet::from(["reader", "actual_reader"]));
    assert_eq!(names(&report["transitive_callers"]), BTreeSet::from(["middle", "_start"]));
    assert_wide(&report, "globals_opaque");
    assert_wide(&report, "unknown_read");
    assert_eq!(report["unaffected_components"], json!([]));
    let index = Index::read(&*fs::read(&f.index).expect("read base")).expect("decode base");
    let row = |name| index.functions.iter().find(|r| r.name == name).expect("indexed function");
    let leaf = row("independent");
    assert!(leaf.local().unlisted.frame[0] > 0);
    assert!(leaf.joined().direct_globals.reads.contains(&GlobalSpan::UnknownGlobal));
    let caller = row("middle");
    assert!(caller.local().unlisted.frame[1] > 0);
    let global = &caller.joined().transitive_globals;
    assert!(global.reads.contains(&GlobalSpan::UnknownGlobal) && global.writes.contains(&GlobalSpan::UnknownGlobal));
}

#[test]
fn new_unbounded_transfers_unsupported_windows_unindexed_and_writable_edits_widen() {
    for reason in ["patched_unresolved_indirect", "patched_unmodeled", "patched_decode_failure", "unindexed_call_target", "unindexed_code_edit", "non_immutable_edit"] {
        let f = Fixture::build(false, true);
        let site = f.addrs["replacement_site"];
        match reason {
            "patched_unresolved_indirect" => f.change(site, &[0xb9, 27, 0, 0, 0], &[0xff, 0xd0, 0x90, 0x90, 0x90]),
            "patched_unmodeled" => f.change(site, &[0xb9, 27, 0, 0, 0], &[0x0f, 0x38, 0xc9, 0xc0, 0x90]),
            "patched_decode_failure" => f.change(f.addrs["return_site"], &[0xc3], &[0x0f]),
            "unindexed_call_target" => f.call("orphan"),
            "unindexed_code_edit" => f.change(f.addrs["orphan"] + 4, &[0x90], &[0xcc]),
            "non_immutable_edit" => f.change(f.addrs["writable"], &[13], &[42]),
            _ => unreachable!(),
        };
        let report = f.impact();
        assert_wide(&report, reason);
        assert_eq!(report["unaffected_components"], json!([]), "{report}");
        if reason == "non_immutable_edit" { assert!(names(&report["data_reader_functions"]).contains("mutable_reader")); }
    }
}

#[test]
fn first_patched_blocker_survives_a_later_unmodeled_instruction() {
    let f = Fixture::build(false, true);
    // call *%rax; sha1msg1 %xmm0,%xmm0
    f.change(f.addrs["replacement_site"], &[0xb9, 27, 0, 0, 0, 0xc3], &[0xff, 0xd0, 0x0f, 0x38, 0xc9, 0xc0]);
    let report = f.impact();
    assert_wide(&report, "patched_unresolved_indirect");
    assert!(!report["conservative_widening"].as_array().expect("gaps").iter().any(|g| g["reason"] == "patched_unmodeled"));
}

#[test]
fn incomplete_index_evidence_is_never_an_unaffected_row() {
    let mut index = Index::default();
    for (i, reason) in ["globals_opaque", "unknown_read", "access.cell", "data_refs_truncated", "call_args_truncated", "unmodeled", "failure", "unknown_call", "unresolved_indirect", "strided_budget_hit", "unrelated"].iter().enumerate() {
        let mut row = PublishedSummary::fixture();
        row.edit_identity().entry = Pc(0, i as u64 + 1);
        row.edit_identity().name = reason.to_string();
        match *reason {
            "globals_opaque" => {
                row.edit_joined().transitive_globals.reads.push(GlobalSpan::UnknownGlobal);
                row.edit_joined().transitive_globals.writes.push(GlobalSpan::UnknownGlobal);
            }
            "unknown_read" => row.edit_machine().effects.unknown_read = true,
            "access.cell" => row.edit_local().accesses.push(Access { base: 0x7000, width: 8, cell: true, address_bits: 64, ..Default::default() }),
            "data_refs_truncated" => row.edit_local().data_refs_truncated = true,
            "call_args_truncated" => row.edit_local().call_args_truncated = true,
            "unmodeled" => row.edit_local().unmodeled = true,
            "failure" => row.fixture_failure("no lift".into()),
            "unknown_call" => row.edit_machine().effects.unknown_call = true,
            "unresolved_indirect" => row.edit_machine().effects.unresolved_indirect = true,
            "strided_budget_hit" => row.edit_local().accesses.push(Access { base: 0x1000, stride: 8, width: 8, address_bits: 64, ..Default::default() }),
            "unrelated" => {}
            _ => unreachable!(),
        }
        index.functions.push(row);
    }
    let report = serde_json::to_value(index.patch_impact(&[(0x1000, 0x3000, false)], &[]).expect("data edit")).expect("impact JSON");
    for row in &index.functions[..index.functions.len() - 1] {
        assert_wide(&report, &row.name);
        assert!(report["conservative_widening"].as_array().expect("reasons").iter().any(|r| r["reason"] == row.name && names(&r["functions"]).contains(row.name.as_str())));
    }
    assert_eq!(components(&report["unaffected_components"]), BTreeSet::from(["unrelated"]));
    let empty = serde_json::to_value(index.patch_impact(&[], &[]).expect("no edits")).expect("impact JSON");
    assert_eq!(empty["reuse_cone_sccs"], json!([]));
    assert_eq!(empty["completeness"], "exact_under_index");
}

#[test]
fn patch_impact_schema_capabilities_empty_revision_and_rejections() {
    let f = Fixture::new(true);
    let mut args = f.args();
    args.truncate(args.len() - 2);
    let reject = |args: &[&str], msg: &str| {
        let output = eval_elf::invoke(args);
        assert!(!output.status.success(), "{args:?}");
        let error = String::from_utf8_lossy(&output.stderr);
        assert!(error.contains(msg), "{args:?}: {error}");
    };
    reject(&args, "requires --index");
    for (extra, msg) in [(&["--index", "second"][..], "repeated --index"), (&["--format", "csv"], "expected text or json"),
        (&["--cache"], "requires a value"), (&["--name", "other"], "requires --workspace"), (&["--out", "output"], "does not accept --out")] {
        let mut args = f.args();
        args.extend_from_slice(extra);
        reject(&args, msg);
    }
    assert!(cli_output(&["patch", "impact", "--help"]).contains("patch impact SET IMAGE --index FILE"));
    let mismatch = f.dir.join("mismatch.idx");
    helpers::symbol_index(&mismatch, 'a', &["unrelated"]);
    args.extend(["--index", path_text(&mismatch)]);
    reject(&args, "Index identity mismatch");
    let bad_cache = f.dir.join("other.cache");
    WorkspaceSession::write_query_cache(&mismatch, &bad_cache).expect("cache of wrong index");
    let mut args = f.args();
    args.extend(["--cache", path_text(&bad_cache)]);
    reject(&args, "SHA-256");
    let mut mcp = McpClient::start(&["--elf", path_text(&f.image), "--index", path_text(&f.index), "--allow-live-runtime"]);
    let result = mcp.request("tools/list", json!({}))["result"].take();
    let tool = result["tools"].as_array().expect("tools").iter().find(|t| t["name"] == "patch_impact").expect("patch_impact");
    assert_eq!(tool["inputSchema"], json!({"type":"object", "properties":{"revision_id":{"type":"string"}}, "required":["revision_id"], "additionalProperties":false}));
    eprintln!("tools/list ELF + index + live = {} B; patch_impact increment = {} B", result.to_string().len(), tool.to_string().len() + 1);
    assert_tool_bytes(&mcp.tool("patch_impact", json!({"revision_id":"base"}), false), &f.json(None));
    for invalid in [json!({}), json!({"revision_id":5}), json!({"revision_id":"base","index":"arbitrary"})] {
        assert_eq!(mcp.tool_raw("patch_impact", invalid)["error"]["code"], -32602);
    }
    assert!(helpers::output(&mcp.tool("patch_impact", json!({"revision_id":"aaaaaaaa"}), true)).contains("revision"));
    mcp.finish();
    for binding in [["--elf", path_text(&f.image)], ["--index", path_text(&f.index)]] {
        let mut mcp = McpClient::start(&binding);
        let tools = mcp.request("tools/list", json!({}));
        assert!(tools["result"]["tools"].as_array().expect("tools").iter().all(|t| t["name"] != "patch_impact"));
        let error = mcp.tool("patch_impact", json!({"revision_id":"base"}), true);
        assert!(helpers::output(&error).contains("startup"));
        mcp.finish();
    }
}
