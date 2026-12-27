//! Changes to bytes (including non-code bytes) against a real, unchanged
//! base archive. Neither the fixture nor the patched binary is executed.
#![cfg(all(target_os = "linux", target_arch = "x86_64"))]

use ir_analysis::Pc;
use ir_index::{
    Access, EntryCoverage, GlobalSpan, Index, PublishedSummary, SiteKind, SiteOrigin,
    WorkspaceSession,
};
use ir_sdk::{Elf64, Program, patch};
use serde_json::{Value, json};
use std::{
    collections::{BTreeMap, BTreeSet},
    fs,
    path::{Path, PathBuf},
    process::Command,
};

#[path = "index_support/mod.rs"]
mod support;
use support::Build;
use support::eval_elf;
#[path = "index_support/fixtures.rs"]
mod helpers;
#[allow(dead_code)]
#[path = "../../ir-image/tests/support/pe_fixture.rs"]
mod pe_fixture;
use helpers::{TempDir, path_text};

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
    let build = Build::elf(image, path);
    if let Some(old) = reuse {
        build.replay(old)
    } else if record {
        build.record()
    } else {
        build
    }
    .run()
}

fn init(base: &ir_image::AdmittedImage, path: &Path) {
    patch::write_patch_file_exclusive(path, &patch::PatchSetFile::new_empty(None, base))
        .expect("create patch");
}
fn apply(
    base: &ir_image::AdmittedImage,
    path: &Path,
    addr: u64,
    old: &[u8],
    new: &[u8],
) -> ir_image::ImageRevision {
    patch::add_edit(
        path,
        base,
        patch::PatchEdit::new(addr, old.to_vec(), new.to_vec(), None).expect("valid edit"),
    )
    .expect("apply patch")
}
fn json(base: &ir_image::AdmittedImage, rev: &ir_image::ImageRevision, index: &Index) -> String {
    let mut bytes = Vec::new();
    patch::ImpactReport::new(base, rev, index)
        .expect("impact report")
        .write_json(&mut bytes)
        .expect("impact json");
    String::from_utf8(bytes).expect("utf8")
}

impl Fixture {
    fn new(reusable: bool) -> Self {
        Self::build(reusable, false)
    }

    fn build(reusable: bool, stack: bool) -> Self {
        Self::assemble(reusable, stack, "")
    }

    fn assemble(reusable: bool, stack: bool, extra: &str) -> Self {
        Self::from_source(
            reusable,
            &format!(".set STACK, {}{ELF}{extra}", u8::from(stack)),
        )
    }

    fn from_source(reusable: bool, source: &str) -> Self {
        let dir = TempDir::new();
        let asm = dir.join("impact.s");
        let image = dir.join("base.elf");
        let index = dir.join("base.idx");
        let patch = dir.join("patch.json");
        fs::write(&asm, source).expect("write assembly");
        let build = Command::new("cc")
            .args(["-nostdlib", "-no-pie", "-Wl,-e,_start", "-o"])
            .arg(&image)
            .arg(asm)
            .output()
            .expect("cc");
        assert!(
            build.status.success(),
            "{}",
            String::from_utf8_lossy(&build.stderr)
        );
        let bytes = fs::read(&image).expect("read ELF");
        let addrs = ir_image::elf::link_symbols(&bytes)
            .expect("labels")
            .into_iter()
            .map(|s| (s.name.into(), s.address))
            .collect();
        let base = archive(&image, &index, None, reusable);
        assert_eq!(base.reuse.is_some(), reusable);
        init(
            Program::<Elf64>::open_elf(&image).expect("elf").image(),
            &patch,
        );
        Self {
            dir,
            image,
            index,
            patch,
            addrs,
        }
    }

    fn change(&self, addr: u64, old: &[u8], new: &[u8]) {
        apply(
            Program::<Elf64>::open_elf(&self.image)
                .expect("elf")
                .image(),
            &self.patch,
            addr,
            old,
            new,
        );
    }

    fn base(&self) -> Index {
        Index::read(&*fs::read(&self.index).expect("base index")).expect("decode index")
    }

    fn call(&self, to: &str) {
        self.call_at("replacement_site", to)
    }

    fn call_at(&self, label: &str, to: &str) {
        let site = self.addrs[label];
        let disp = i32::try_from(self.addrs[to] as i64 - (site + 5) as i64).expect("rel32");
        let mut bytes = vec![0xe8];
        bytes.extend(disp.to_le_bytes());
        self.change(site, &[0xb9, 27, 0, 0, 0], &bytes)
    }

    fn json(&self, cache: Option<&Path>) -> String {
        let p = Program::<Elf64>::open_elf(&self.image).expect("elf");
        let rev = patch::patches::read_patch_file(&self.patch)
            .expect("patch")
            .bind_and_apply(p.image())
            .expect("revision");
        let mut session =
            ir_sdk::index::open_index_optional_cache(&self.index, cache).expect("index");
        json(
            p.image(),
            &rev,
            session.report_snapshot().expect("snapshot"),
        )
    }

    fn impact(&self) -> Value {
        serde_json::from_str(&self.json(None)).expect("impact JSON")
    }

    fn reanalyze(&self) -> Index {
        let patched = self.dir.join("patched.elf");
        let p = Program::<Elf64>::open_elf(&self.image).expect("elf");
        let rev = patch::patches::read_patch_file(&self.patch)
            .expect("patch")
            .bind_and_apply(p.image())
            .expect("bind");
        let bytes =
            patch::export_patched_bytes(p.image(), &fs::read(&self.image).expect("base"), &rev)
                .expect("export");
        patch::patches::write_new_file_safe(&patched, &bytes).expect("exclusive");
        let cold = self.dir.join("cold.idx");
        let warm = self.dir.join("warm.idx");
        let result = archive(&patched, &cold, None, true);
        archive(&patched, &warm, Some(&self.index), true);
        assert!(
            fs::read(cold).expect("cold archive") == fs::read(warm).expect("replayed archive"),
            "warm replay diverged from cold archive"
        );
        result
    }
}

fn names(rows: &Value) -> BTreeSet<&str> {
    rows.as_array()
        .expect("functions")
        .iter()
        .map(|f| f["name"].as_str().expect("function name"))
        .collect()
}

fn components(groups: &Value) -> BTreeSet<&str> {
    groups
        .as_array()
        .expect("SCCs")
        .iter()
        .flat_map(names)
        .collect()
}

fn assert_wide(report: &Value, reason: &str) {
    assert_eq!(report["completeness"], "conservatively_widened", "{report}");
    assert!(
        report["conservative_widening"]
            .as_array()
            .expect("widening")
            .iter()
            .any(|r| r["reason"] == reason),
        "missing {reason}: {report}"
    );
}

fn assert_shared_demand(report: &Value, siblings: &[&str]) {
    let reason = "shared_callee_specialization_demand";
    assert_wide(report, reason);
    let gap = report["conservative_widening"]
        .as_array()
        .expect("gaps")
        .iter()
        .find(|w| w["reason"] == reason)
        .expect("shared demand");
    assert_eq!(gap["all_components"], false);
    assert_eq!(
        names(&gap["functions"]),
        siblings.iter().copied().collect(),
        "{report}"
    );
}

fn row<'a>(index: &'a Index, name: &str) -> &'a PublishedSummary {
    index
        .functions
        .iter()
        .find(|r| r.name == name)
        .unwrap_or_else(|| panic!("missing {name}"))
}

fn assert_global(report: &Value, reason: &str) {
    assert_wide(report, reason);
    assert!(
        report["conservative_widening"]
            .as_array()
            .expect("gaps")
            .iter()
            .any(|w| w["reason"] == reason && w["all_components"] == true),
        "{report}"
    );
    assert_eq!(report["unaffected_components"], json!([]));
}

#[test]
fn an_unsized_root_can_decode_inside_a_sized_body() {
    let source = ELF.replace("    hop middle\nend _start", "    jmp shared_label");
    let f = Fixture::from_source(
        true,
        &format!(
            ".set STACK, 0{source}
.text
begin sized
    nop
shared_label:
    movzbl table(%rip),%eax
    finish
end sized
"
        ),
    );
    let site = f.addrs["shared_label"];
    let owners = |index: &Index, addr| {
        let (refs, _) = index
            .literal_join_index()
            .material_references(addr, addr + 1, 100);
        refs.into_iter()
            .filter(|r| r.source == Some(Pc(0, site)))
            .map(|r| r.owner_name)
            .collect::<BTreeSet<_>>()
    };
    let both = BTreeSet::from(["_start".to_owned(), "sized".to_owned()]);
    let table = f.addrs["table"];
    assert_eq!(owners(&f.base(), table), both);
    let disp = i32::try_from(table as i64 - (site + 7) as i64).expect("rel32");
    f.change(site + 3, &disp.to_le_bytes(), &(disp + 1).to_le_bytes());
    let report = f.impact();
    assert_global(&report, "uncertified_code_owner");
    let gap = report["conservative_widening"]
        .as_array()
        .expect("gaps")
        .iter()
        .find(|w| w["reason"] == "uncertified_code_owner")
        .expect("unbounded root");
    assert!(names(&gap["functions"]).contains("_start"));
    assert!(names(&report["directly_patched_functions"]).contains("sized"));
    assert_eq!(owners(&f.reanalyze(), table + 1), both);
}

#[test]
fn an_extended_short_symbol_can_hide_a_new_exported_tail_callee() {
    let f = Fixture::assemble(
        true,
        false,
        r#"
.text
begin enclosing
    finish
begin short_branch
    mov $7,%edi
short_tail:
    finish
end short_branch
    .fill 10,1,0x90
end enclosing
"#,
    );
    let tail = f.addrs["short_tail"];
    let helper = Pc(0, tail + 4);
    let base = f.base();
    let short = row(&base, "short_branch");
    assert!(short.joined().calls.is_empty());
    assert!(!base.functions.iter().any(|r| r.entry == helper));
    // jmp helper; nop; nop; helper: test edi,edi; jz 1f; jmp .; 1: jmp .
    let mut old = [0x90; 12];
    old[..2].copy_from_slice(&[0xeb, 0xfe]);
    f.change(
        tail,
        &old,
        &[
            0xeb, 2, 0x90, 0x90, 0x85, 0xff, 0x74, 2, 0xeb, 0xfe, 0xeb, 0xfe,
        ],
    );

    let bytes = fs::read(&f.image).expect("ELF");
    let image = ir_image::admit(
        ir_image::ImageSource::Elf(&bytes),
        Default::default(),
        Default::default(),
    )
    .expect("admit");
    let rev = ir_workbench::workspace::patches::read_patch_file(&f.patch)
        .expect("patch")
        .bind_and_apply(&image)
        .expect("revision");
    let ir_image::ImageBytes::Elf(elf) = rev.admitted_image().bytes() else {
        panic!("expected ELF")
    };
    assert_eq!(
        elf.extent(short.entry.into()),
        Some(tail + 2 - short.entry.1)
    );
    assert_eq!(
        elf.decode_extent(short.entry.into()),
        Some(tail + 12 - short.entry.1)
    );

    let report = f.impact();
    assert_eq!(
        names(&report["directly_patched_functions"]),
        BTreeSet::from(["enclosing", "short_branch"])
    );
    assert_global(&report, "patched_decode_scope_mismatch");
    let gap = report["conservative_widening"]
        .as_array()
        .expect("gaps")
        .iter()
        .find(|w| w["reason"] == "patched_decode_scope_mismatch")
        .expect("short scope");
    assert_eq!(names(&gap["functions"]), BTreeSet::from(["short_branch"]));
    let cold = f.reanalyze();
    assert_eq!(row(&cold, "short_branch").joined().calls[0].target, helper);
    let callee = cold
        .functions
        .iter()
        .find(|r| r.entry == helper)
        .expect("new helper")
        .joined();
    assert_eq!(callee.entry_coverage, Some(EntryCoverage::Internal));
    assert!(
        callee
            .caller_ranges
            .as_ref()
            .expect("direct caller")
            .callers_closed
    );
}

#[test]
fn patched_pdata_cannot_certify_instructions_past_the_exported_fragment() {
    let dir = TempDir::new();
    let image = dir.join("fragment.exe");
    let index = dir.join("fragment.idx");
    let bytes = pe_fixture::fixture(false);
    let site = pe_fixture::PRIMARY_RVA;
    let offset = pe_fixture::file_offset(&bytes, site);
    let original = bytes[offset..offset + 5].to_vec();
    let addr = pe_fixture::IMAGE_BASE + u64::from(site);
    fs::write(&image, bytes).expect("PE");
    Build::pe(path_text(&image), path_text(&index)).run();
    // Branch into padding, cross the two-byte fragment with the first
    // instruction, or cross it after PUSH RAX already flagged a store.
    let p = Program::<ir_sdk::Pe64>::open_pe(&image).expect("PE");
    for (n, replacement) in [
        [0xeb, 1, 0x90, 0xeb, 0xfe],
        [0xe9, 0xfb, 0xff, 0xff, 0xff],
        [0x50, 0xeb, 0, 0xeb, 0xfe],
    ]
    .into_iter()
    .enumerate()
    {
        let file = dir.join(&format!("edit-{n}"));
        init(p.image(), &file);
        let rev = apply(p.image(), &file, addr, &original, &replacement);
        let text = json(
            p.image(),
            &rev,
            &Index::read(fs::read(&index).expect("archive").as_slice()).expect("decode"),
        );
        let report: Value = serde_json::from_str(&text).expect("impact report");
        assert_global(&report, "patched_decode_scope_mismatch");
    }
}

const SELECTOR: &str = r#"
.text
begin choose
    movzbl selector(%rip),%eax
    test %eax,%eax
    jz 1f
choice_site:
    mov $27,%ecx
    jmp target
1:  finish
end choose
.section .rodata
selector:
    .byte 0
"#;

#[test]
fn data_edit_recovers_a_tail_call_pruned_by_an_immutable_selector() {
    let f = Fixture::assemble(true, false, SELECTOR);
    let reaches = |index: &Index| {
        row(index, "choose")
            .joined()
            .calls
            .iter()
            .any(|e| e.target.1 == f.addrs["target"])
    };
    assert!(
        !reaches(&f.base()),
        "control must be folded in the original index"
    );
    f.change(f.addrs["selector"], &[0], &[1]);
    let report = f.impact();
    assert!(
        names(&report["data_reader_functions"]).contains("choose"),
        "{report}"
    );
    assert!(
        report["added_calls"]
            .as_array()
            .expect("calls")
            .iter()
            .any(|c| c["caller"][1] == f.addrs["choose"] && c["target"][1] == f.addrs["target"]),
        "{report}"
    );
    let cone = components(&report["reuse_cone_sccs"]);
    assert!(cone.contains("target") && cone.contains("leaf"));
    assert!(!components(&report["unaffected_components"]).contains("target"));
    assert!(reaches(&f.reanalyze()));
}

#[test]
fn project_excluded_selector_cannot_hide_a_new_direct_call() {
    let f = Fixture::assemble(false, false, SELECTOR);
    let original = f.base();
    let project = f.dir.join("restricted");
    fs::create_dir(&project).expect("project");
    let addr = f.addrs["selector"];
    fs::write(project.join("manifest.json"), json!({
        "version":1,"isa":"x86","abi":"sysv","sha1":original.header.semantic_contract.sha1,"load_base":0,
        "memory":[{"kind":"mutable","start":addr,"end":addr+1}]
    }).to_string()).expect("manifest");
    Build::elf(path_text(&f.image), path_text(&f.index))
        .project(path_text(&project))
        .run();
    let restricted = f.base();
    assert_ne!(
        original.header.semantic_contract.admission.readonly_sha256,
        restricted
            .header
            .semantic_contract
            .admission
            .readonly_sha256
    );
    assert!(
        row(&restricted, "choose")
            .joined()
            .calls
            .iter()
            .any(|e| e.target.1 == f.addrs["target"])
    );
    f.call_at("choice_site", "independent");
    let report = f.impact();
    assert_global(&report, "readonly_admission_mismatch");
    assert!(
        report["added_calls"]
            .as_array()
            .expect("calls")
            .iter()
            .any(
                |c| c["caller"][1] == f.addrs["choose"] && c["target"][1] == f.addrs["independent"]
            ),
        "{report}"
    );
}

#[test]
fn changing_a_register_argument_retargets_an_unchanged_veneer() {
    let f = Fixture::assemble(
        true,
        false,
        r#"
.text
begin supply
    mov $leaf,%eax
    jmp veneer
end supply
begin veneer
    jmp *%rax
end veneer
"#,
    );
    let projection = |index: &Index| {
        let caller = row(index, "supply").joined();
        assert!(caller.calls.iter().any(|e| e.target.1 == f.addrs["veneer"]));
        caller
            .indirect_sites
            .iter()
            .flatten()
            .filter(|s| s.kind == SiteKind::TrampolineCall)
            .flat_map(|s| s.targets.iter().map(|p| p.1))
            .collect::<BTreeSet<_>>()
    };
    assert_eq!(projection(&f.base()), BTreeSet::from([f.addrs["leaf"]]));
    let imm = |name: &str| {
        u32::try_from(f.addrs[name])
            .expect("low address")
            .to_le_bytes()
    };
    f.change(f.addrs["supply"] + 1, &imm("leaf"), &imm("independent"));
    let report = f.impact();
    assert_global(&report, "unbounded_call_projection");
    assert!(components(&report["reuse_cone_sccs"]).contains("independent"));
    assert_eq!(
        projection(&f.reanalyze()),
        BTreeSet::from([f.addrs["independent"]])
    );
}

const INSTALLER: &str = r#"
.text
begin install
    lea original_table(%rip),%rax
    mov %rax,(%rdi)
    finish
end install
.section .rodata
.balign 8
original_table:
    .quad leaf,target,0
other_table:
    .quad independent,sibling,0
"#;

#[test]
fn changing_the_unretained_prefix_stop_adds_a_method() {
    let f = Fixture::assemble(true, false, INSTALLER);
    let table = f.addrs["original_table"];
    let base = f.base();
    assert!(
        row(&base, "target")
            .joined()
            .method_slots
            .contains(&(table, 1))
    );
    assert!(
        !base
            .literal_join_index()
            .table_words
            .contains_key(&(table + 16))
    );
    f.change(table + 16, &[0; 8], &f.addrs["independent"].to_le_bytes());
    let report = f.impact();
    assert_global(&report, "patched_dispatch_word");
    assert!(components(&report["reuse_cone_sccs"]).contains("independent"));
    assert!(
        row(&f.reanalyze(), "independent")
            .joined()
            .method_slots
            .contains(&(table, 2))
    );
}

#[test]
fn retargeting_an_installer_invalidates_old_and_new_memberships() {
    let f = Fixture::assemble(true, false, INSTALLER);
    let base = f.base();
    let table = f.addrs["original_table"];
    assert!(
        row(&base, "install")
            .joined()
            .receiver_stamps
            .iter()
            .any(|s| s.table == table)
    );
    assert!(
        row(&base, "target")
            .joined()
            .method_slots
            .contains(&(table, 1))
    );
    assert!(row(&base, "independent").joined().method_slots.is_empty());
    let at = f.addrs["install"];
    let disp = |name: &str| {
        i32::try_from(f.addrs[name] as i64 - (at + 7) as i64)
            .expect("rel32")
            .to_le_bytes()
    };
    f.change(at + 3, &disp("original_table"), &disp("other_table"));
    let report = f.impact();
    assert_global(&report, "patched_dispatch_installer");
    for method in ["leaf", "target"] {
        assert!(
            report["evidence_dependents"]
                .as_array()
                .expect("dependents")
                .iter()
                .any(|d| d["name"] == method
                    && d["via"]
                        .as_array()
                        .expect("writers")
                        .iter()
                        .any(|p| p[1] == at)),
            "{report}"
        );
    }
    let cold = f.reanalyze();
    assert!(row(&cold, "target").joined().method_slots.is_empty());
    assert!(
        row(&cold, "independent")
            .joined()
            .method_slots
            .contains(&(f.addrs["other_table"], 0))
    );
}

#[test]
fn interior_rodata_join_preserves_an_independent_component_with_and_without_reuse_and_cache() {
    for reusable in [false, true] {
        let f = Fixture::new(reusable);
        let addr = f.addrs["table"] + 17;
        f.change(addr, &[7], &[9]);
        let cache = f.dir.join("query.cache");
        WorkspaceSession::write_query_cache(&f.index, &cache).expect("cache");
        let json = f.json(None);
        assert_eq!(json, f.json(Some(&cache)));
        let report: Value = serde_json::from_str(&json).expect("impact JSON");
        assert_shared_demand(&report, &["shared"]);
        assert_eq!(report["directly_patched_functions"], json!([]));
        assert_eq!(
            names(&report["data_reader_functions"]),
            BTreeSet::from(["reader", "actual_reader"])
        );
        let reader = report["data_reader_functions"]
            .as_array()
            .expect("readers")
            .iter()
            .find(|r| r["name"] == "reader")
            .expect("base reader");
        assert!(
            reader["witnesses"]
                .as_array()
                .expect("witnesses")
                .iter()
                .any(|w| w["edit_addr"] == addr
                    && w["address"] == f.addrs["table"]
                    && w["object"]["name"] == "table"
                    && w["source_pc"][1] == f.addrs["reader"]),
            "{reader}"
        );
        assert_eq!(
            names(&report["transitive_callers"]),
            BTreeSet::from(["_start", "middle"])
        );
        assert_eq!(
            names(&report["evidence_dependents"]),
            BTreeSet::from(["_start", "middle"])
        );
        assert_eq!(
            components(&report["reuse_cone_sccs"]),
            BTreeSet::from([
                "_start",
                "middle",
                "reader",
                "actual_reader",
                "sibling",
                "shared"
            ])
        );
        assert_eq!(
            components(&report["unaffected_components"]),
            BTreeSet::from(["independent", "target", "leaf", "mutable_reader"])
        );
        assert_eq!(f.base().reuse.is_some(), reusable);
        assert_eq!(report["base_sha1"], f.base().header.semantic_contract.sha1);
        assert_eq!(report["edit_count"], 1);
    }
}

fn private_callee(initial: &str, bypass: u8) -> Fixture {
    Fixture::assemble(
        true,
        false,
        &format!(
            r#"
.text
begin gate_reader
    cmpb $0,bypass(%rip)
    jne 1f
    mfence
1:  finish
end gate_reader
begin unrelated_argument
    mov $0,%edi
    jmp middle
end unrelated_argument
begin supply
    mov $7,%edi
    jmp .Lprivate
end supply
.balign 16,0x90
.Lprivate:
    test %edi,%edi
    jz 1f
    finish
1:  finish
.section .rodata
.balign 8
    .fill 7,1,0xa5
unread:
    .quad {initial}
    .fill 8,1,0xa5
bypass:
    .byte {bypass}
"#
        ),
    )
}

#[test]
fn bypassing_or_enabling_an_unrelated_fence_changes_catalog_eligibility() {
    for old in [0u8, 1] {
        let f = private_callee("0", old);
        let base = f.base();
        let helper = row(&base, "supply").joined().calls[0].target;
        let check = |index: &Index, bypass: bool| {
            let gate = row(index, "gate_reader");
            let effects = &gate.machine().effects;
            assert_eq!(effects.arch_host_observer || effects.host_observer, !bypass);
            assert!(gate.joined().calls.is_empty());
            let callee = index
                .functions
                .iter()
                .find(|r| r.entry == helper)
                .expect("private helper")
                .joined();
            assert_eq!(
                callee.entry_coverage,
                bypass.then_some(EntryCoverage::Internal)
            );
            assert_eq!(
                callee
                    .caller_ranges
                    .as_ref()
                    .expect("direct caller")
                    .callers_closed,
                bypass
            );
            if !bypass {
                assert!(
                    index
                        .functions
                        .iter()
                        .all(|r| r.joined().entry_coverage.is_none()
                            && r.joined().entry_witness.is_none())
                );
            }
        };
        check(&base, old != 0);
        f.change(f.addrs["bypass"], &[old], &[1 - old]);
        let report = f.impact();
        assert_eq!(
            names(&report["data_reader_functions"]),
            BTreeSet::from(["gate_reader"])
        );
        assert_eq!(report["directly_patched_functions"], json!([]));
        assert_eq!(report["added_calls"], json!([]));
        let gaps = report["conservative_widening"].as_array().expect("gaps");
        assert!(!gaps.iter().any(|g| g["reason"] == "patched_entry_pointer"));
        assert_global(&report, "entry_catalog_eligibility_unverified");
        let gap = gaps
            .iter()
            .find(|g| g["reason"] == "entry_catalog_eligibility_unverified")
            .expect("catalog");
        assert!(
            gap["functions"]
                .as_array()
                .expect("candidates")
                .iter()
                .any(|r| r["entry"] == json!(helper))
        );
        check(&f.reanalyze(), old == 0);
    }
}

#[test]
fn a_non_word_immediate_can_change_the_same_catalog_via_caller_literals() {
    let f = private_callee("0", 1);
    let base = f.base();
    let helper = row(&base, "supply").joined().calls[0].target;
    let coverage = |index: &Index| {
        index
            .functions
            .iter()
            .find(|r| r.entry == helper)
            .expect("helper")
            .joined()
            .entry_coverage
    };
    assert_eq!(coverage(&base), Some(EntryCoverage::Internal));
    // The following branch opcode prevents an 8-byte raw pointer match.
    // The callee address is still a non-control literal in this body.
    f.change(
        f.addrs["unrelated_argument"] + 1,
        &[0; 4],
        &helper.1.to_le_bytes()[..4],
    );
    let report = f.impact();
    assert_global(&report, "entry_catalog_eligibility_unverified");
    assert!(
        !report["conservative_widening"]
            .as_array()
            .expect("gaps")
            .iter()
            .any(|g| g["reason"] == "patched_entry_pointer")
    );
    assert_eq!(coverage(&f.reanalyze()), Some(EntryCoverage::AddressTaken));
}

#[test]
fn unread_unaligned_word_opens_and_reseals_a_private_tail_callee() {
    for remove in [false, true] {
        let f = private_callee(if remove { ".Lprivate" } else { "0" }, 1);
        let base = f.base();
        let helper = row(&base, "supply").joined().calls[0].target;
        let coverage = |index: &Index, exposed| {
            let callee = index
                .functions
                .iter()
                .find(|r| r.entry == helper)
                .expect("private helper")
                .joined();
            assert_eq!(
                callee.entry_coverage,
                Some(if exposed {
                    EntryCoverage::AddressTaken
                } else {
                    EntryCoverage::Internal
                })
            );
            assert_eq!(
                callee
                    .caller_ranges
                    .as_ref()
                    .expect("direct caller")
                    .callers_closed,
                !exposed
            );
        };
        coverage(&base, remove);
        let addr = f.addrs["unread"];
        assert_eq!(addr % 8, 7);
        let bytes = helper.1.to_le_bytes();
        assert_eq!(bytes[3..], [0; 5]);
        // Patch just three bytes, straddling a natural-word boundary.
        let (old, new) = if remove {
            (&bytes[..3], &[0; 3][..])
        } else {
            (&[0; 3][..], &bytes[..3])
        };
        f.change(addr, old, new);
        let report = f.impact();
        assert_eq!(report["data_reader_functions"], json!([]));
        assert_eq!(report["directly_patched_functions"], json!([]));
        assert_eq!(report["added_calls"], json!([]));
        assert_global(&report, "patched_entry_pointer");
        let hit = report["conservative_widening"]
            .as_array()
            .expect("gaps")
            .iter()
            .find(|g| g["reason"] == "patched_entry_pointer")
            .expect("raw word");
        assert_eq!(hit["edit_addrs"], json!([addr]));
        assert_eq!(hit["functions"][0]["entry"], json!(helper));
        coverage(&f.reanalyze(), !remove);
    }
}

#[test]
fn one_interior_byte_retargets_an_immutable_dispatch_word_and_invalidates_the_old_cone() {
    let f = Fixture::assemble(
        true,
        false,
        r#"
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
"#,
    );
    let table = f.addrs["dispatch"];
    let owns_slot = |index: &Index, name: &str| {
        index
            .functions
            .iter()
            .find(|r| r.name == name)
            .expect("method")
            .joined()
            .method_slots
            .contains(&(table, 1))
    };
    let base = f.base();
    assert!(owns_slot(&base, "old_method") && !owns_slot(&base, "new_method"));
    let addr = table + 8 + 1;
    let mut word = f.addrs["old_method"].to_le_bytes();
    let replacement = f.addrs["new_method"].to_le_bytes()[1];
    f.change(addr, &[word[1]], &[replacement]);
    word[1] = replacement;
    assert_eq!(u64::from_le_bytes(word), f.addrs["new_method"]);
    let report = f.impact();
    assert_wide(&report, "patched_dispatch_word");
    let gap = report["conservative_widening"]
        .as_array()
        .expect("gaps")
        .iter()
        .find(|g| g["reason"] == "patched_dispatch_word")
        .expect("dispatch gap");
    assert_eq!(gap["edit_addrs"], json!([addr]));
    assert_eq!(gap["all_components"], true);
    assert!(names(&report["data_reader_functions"]).contains("load_method"));
    assert!(names(&report["evidence_dependents"]).contains("old_method"));
    assert!(components(&report["reuse_cone_sccs"]).contains("new_method"));
    assert_eq!(report["unaffected_components"], json!([]));
    let cold = f.reanalyze();
    assert!(!owns_slot(&cold, "old_method") && owns_slot(&cold, "new_method"));
}

#[test]
fn unnamed_multislot_dispatch_retargets_the_second_word_without_slot_claims() {
    // The local .L label is stripped by the assembler. A narrow load of
    // the low 32 bits of these non-PIE addresses has no native-word producer
    // certificate. The second dispatcher uses a full-width strided load.
    let f = Fixture::assemble(
        true,
        false,
        r#"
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
"#,
    );
    let base = f.base();
    fn site<'a>(index: &'a Index, name: &str) -> &'a ir_index::IndirectRecord {
        let row = index
            .functions
            .iter()
            .find(|r| r.name == name)
            .expect("dispatcher");
        let sites = &row.joined().indirect_sites;
        sites
            .iter()
            .flatten()
            .find(|s| s.origin == SiteOrigin::Table)
            .unwrap_or_else(|| panic!("missing table for {name}: {sites:?}"))
    }
    let table = site(&base, "indexed_call").location.expect("location");
    assert_eq!(site(&base, "select_address").location, Some(table));
    assert!(site(&base, "select_address").evidence.load_source.is_none());
    assert!(
        !base
            .objects
            .iter()
            .any(|o| o.base <= table && table - o.base < o.size)
    );
    assert!(
        base.literal_join_index()
            .table_words
            .range(table..table + 16)
            .next()
            .is_none()
    );
    let mut word = f.addrs["old_target"].to_le_bytes();
    let replacement = f.addrs["replacement_target"].to_le_bytes()[1];
    f.change(table + 9, &[word[1]], &[replacement]);
    word[1] = replacement;
    assert_eq!(u64::from_le_bytes(word), f.addrs["replacement_target"]);
    let report = f.impact();
    assert_wide(&report, "patched_dispatch_word");
    assert_eq!(report["unaffected_components"], json!([]));
    let readers = report["data_reader_functions"].as_array().expect("readers");
    for (name, kind) in [
        ("select_address", "dispatch_extent_unknown"),
        ("indexed_call", "strided_read"),
    ] {
        let row = readers
            .iter()
            .find(|r| r["name"] == name)
            .unwrap_or_else(|| panic!("missing {name}: {report}"));
        assert!(
            row["witnesses"]
                .as_array()
                .expect("hits")
                .iter()
                .any(|w| w["ref_kind"] == kind),
            "{row}"
        );
    }
    let cold = f.reanalyze();
    for name in ["select_address", "indexed_call"] {
        let targets = &site(&cold, name).targets;
        assert!(targets.iter().any(|t| t.1 == f.addrs["replacement_target"]));
        assert!(!targets.iter().any(|t| t.1 == f.addrs["old_target"]));
    }
}

const MASK_SIBLINGS: &str = r#"
.irp mask,3,7,15,31
begin mask_\mask
    and $\mask,%edi
    jmp gate
end mask_\mask
.endr
"#;

const MASK_GATE: &str = r#"
begin gate
    test $32,%edi
    jnz .Lslow
    jmp .
.Lslow:
    mfence
    jmp .
end gate
"#;

fn mask_31_effects(index: &Index) -> (bool, bool) {
    let e = &row(index, "mask_31").machine().effects;
    (e.range_specialized, e.barrier)
}

#[test]
fn changing_one_range_request_respecializes_an_unmodified_sibling() {
    for reusable in [false, true] {
        let f = Fixture::assemble(
            reusable,
            false,
            &format!(
                r#"
.text
begin mask_1
    and $1,%edi
after_mask_1:
    jmp gate
end mask_1
{MASK_SIBLINGS}
{MASK_GATE}
"#
            ),
        );
        // Five distinct ranges compete for four slots. Coalescing 0..1
        // with 0..3 frees the last slot for 0..31, excluding the fence.
        assert_eq!(mask_31_effects(&f.base()), (false, true));
        f.change(f.addrs["after_mask_1"] - 1, &[1], &[3]);
        let report = f.impact();
        assert_eq!(
            names(&report["directly_patched_functions"]),
            BTreeSet::from(["mask_1"])
        );
        assert_eq!(report["added_calls"], json!([]));
        assert_eq!(report["transitive_callers"], json!([]));
        assert_eq!(report["evidence_dependents"], json!([]));
        assert_shared_demand(&report, &["mask_3", "mask_7", "mask_15", "mask_31"]);
        assert_eq!(
            components(&report["reuse_cone_sccs"]),
            BTreeSet::from(["gate", "mask_1", "mask_3", "mask_7", "mask_15", "mask_31"])
        );
        let outside = components(&report["unaffected_components"]);
        assert!(
            !outside.contains("mask_31")
                && outside.contains("independent")
                && outside.contains("mutable_reader")
        );
        if reusable {
            assert_eq!(mask_31_effects(&f.reanalyze()), (true, false));
        }
    }
}

#[test]
fn pruning_a_stack_adjustment_promotes_a_nested_tail_and_displaces_a_sibling_range() {
    let f = Fixture::assemble(
        true,
        false,
        &format!(
            r#"
.text
begin mask_1
    movzbl selector(%rip),%eax
    test %eax,%eax
    jz 1f
    sub $8,%rsp
1:  and $1,%edi
    jmp gate
{MASK_GATE}
end mask_1
{MASK_SIBLINGS}
.section .rodata
selector:
    .byte 1
"#
        ),
    );
    let calls_gate = |index: &Index| {
        row(index, "mask_1")
            .call_facts()
            .direct
            .iter()
            .any(|&(_, target, _)| target.1 == f.addrs["gate"])
    };
    let base = f.base();
    assert!(!calls_gate(&base));
    assert_eq!(mask_31_effects(&base), (true, false));

    f.change(f.addrs["selector"], &[1], &[0]);
    let report = f.impact();
    assert_eq!(report["directly_patched_functions"], json!([]));
    assert_eq!(
        names(&report["data_reader_functions"]),
        BTreeSet::from(["mask_1"])
    );
    assert_global(&report, "locally_admitted_root");
    assert!(components(&report["reuse_cone_sccs"]).contains("mask_31"));
    let cold = f.reanalyze();
    assert!(calls_gate(&cold));
    assert_eq!(mask_31_effects(&cold), (false, true));
}

#[test]
fn a_direct_call_can_index_a_local_window_without_a_function_symbol() {
    let f = Fixture::assemble(
        false,
        false,
        r#"
.text
begin direct_caller
    call return_site
    finish
end direct_caller
"#,
    );
    assert!(
        f.base()
            .functions
            .iter()
            .any(|r| r.entry.1 == f.addrs["return_site"])
    );
    f.change(f.addrs["replacement_site"] + 1, &[27], &[28]);
    let report = f.impact();
    assert_global(&report, "locally_admitted_root");
    let gap = report["conservative_widening"]
        .as_array()
        .expect("gaps")
        .iter()
        .find(|w| w["reason"] == "locally_admitted_root")
        .expect("root admission");
    assert!(names(&gap["functions"]).contains("reader"), "{report}");
}

#[test]
fn isolated_data_and_leaf_edits_need_no_demand_widening() {
    let f = Fixture::assemble(
        false,
        false,
        r#"
.text
begin isolated_reader
    movzbl isolated_byte(%rip),%eax
    finish
end isolated_reader
.section .rodata
isolated_byte:
    .byte 42
"#,
    );
    f.change(f.addrs["isolated_byte"], &[42], &[43]);
    let data = f.impact();
    assert_eq!(data["completeness"], "exact_under_index", "{data}");
    assert_eq!(
        components(&data["reuse_cone_sccs"]),
        BTreeSet::from(["isolated_reader"])
    );
    f.change(f.addrs["leaf"] + 1, &[14], &[15]);
    let both = f.impact();
    assert_eq!(both["completeness"], "exact_under_index", "{both}");
    assert_eq!(
        components(&both["reuse_cone_sccs"]),
        BTreeSet::from(["isolated_reader", "leaf", "target"])
    );
    assert!(components(&both["unaffected_components"]).contains("shared"));
}

#[test]
fn code_edit_reanalyzes_ancestors_and_widens_to_sibling_callers_only_in_the_cone() {
    let f = Fixture::new(true);
    f.change(f.addrs["replacement_site"] + 1, &[27], &[28]);
    let report = f.impact();
    assert_shared_demand(&report, &["shared"]);
    assert_eq!(
        names(&report["directly_patched_functions"]),
        BTreeSet::from(["reader"])
    );
    assert_eq!(
        names(&report["transitive_callers"]),
        BTreeSet::from(["middle", "_start"])
    );
    assert_eq!(
        components(&report["reuse_cone_sccs"]),
        BTreeSet::from(["reader", "middle", "_start", "sibling", "shared"])
    );
    assert_eq!(
        components(&report["unaffected_components"]),
        BTreeSet::from([
            "actual_reader",
            "independent",
            "mutable_reader",
            "target",
            "leaf"
        ])
    );
    assert_eq!(report["added_calls"], json!([]));
    let cold = f.reanalyze();
    let reader = cold
        .functions
        .iter()
        .find(|r| r.name == "reader")
        .expect("patched reader");
    assert!(reader.joined().calls.is_empty());
}

#[test]
fn added_direct_call_pulls_in_callee_schemes_and_merges_recursive_scc_like_cold_analysis() {
    for to in ["target", "middle", "leaf"] {
        let f = Fixture::new(true);
        f.call(to);
        let report = f.impact();
        assert_shared_demand(
            &report,
            if to == "leaf" {
                &["shared", "target"]
            } else {
                &["shared"]
            },
        );
        assert_eq!(
            names(&report["transitive_callers"]),
            BTreeSet::from(["middle", "_start"])
        );
        assert_eq!(
            names(&report["directly_patched_functions"]),
            BTreeSet::from(["reader"])
        );
        assert_eq!(
            report["added_calls"][0]["target"][1], f.addrs[to],
            "{report}"
        );
        let cold = f.reanalyze();
        let reader = cold
            .functions
            .iter()
            .find(|r| r.name == "reader")
            .expect("patched reader");
        assert!(
            reader
                .joined()
                .calls
                .iter()
                .any(|e| e.target.1 == f.addrs[to])
        );
        let mut expected = BTreeSet::from(["reader", "middle", "_start", "sibling", "shared"]);
        if to != "middle" {
            expected.extend(["target", "leaf"]);
        }
        assert_eq!(components(&report["reuse_cone_sccs"]), expected);
        let actual: BTreeSet<BTreeSet<u64>> = report["reuse_cone_sccs"]
            .as_array()
            .expect("cone")
            .iter()
            .map(|g| {
                g.as_array()
                    .expect("members")
                    .iter()
                    .map(|m| m["entry"][1].as_u64().expect("entry PC"))
                    .collect()
            })
            .collect();
        let cold_groups: BTreeSet<_> = cold
            .reuse
            .expect("reuse table")
            .components
            .iter()
            .filter(|scc| {
                scc.entries()
                    .any(|pc| expected.iter().any(|name| f.addrs[*name] == pc.1))
            })
            .map(|scc| scc.entries().map(|pc| pc.1).collect::<BTreeSet<_>>())
            .collect();
        assert_eq!(actual, cold_groups);
        assert!(components(&report["unaffected_components"]).contains("independent"));
    }
}

#[test]
fn real_call_ret_keeps_witnesses_separate_from_frame_uncertainty() {
    let f = Fixture::build(true, true);
    f.change(f.addrs["table"] + 17, &[7], &[9]);
    let report = f.impact();
    assert_eq!(
        names(&report["data_reader_functions"]),
        BTreeSet::from(["reader", "actual_reader"])
    );
    assert_eq!(
        names(&report["transitive_callers"]),
        BTreeSet::from(["middle", "_start"])
    );
    assert_wide(&report, "globals_opaque");
    assert_wide(&report, "unknown_read");
    assert_eq!(report["unaffected_components"], json!([]));
    let index = Index::read(&*fs::read(&f.index).expect("read base")).expect("decode base");
    let row = |name| {
        index
            .functions
            .iter()
            .find(|r| r.name == name)
            .expect("indexed function")
    };
    let leaf = row("independent");
    assert!(leaf.local().unlisted.frame[0] > 0);
    assert!(
        leaf.joined()
            .direct_globals
            .reads
            .contains(&GlobalSpan::UnknownGlobal)
    );
    let caller = row("middle");
    assert!(caller.local().unlisted.frame[1] > 0);
    let global = &caller.joined().transitive_globals;
    assert!(
        global.reads.contains(&GlobalSpan::UnknownGlobal)
            && global.writes.contains(&GlobalSpan::UnknownGlobal)
    );
}

#[test]
fn new_unbounded_transfers_unsupported_windows_unindexed_and_writable_edits_widen() {
    for reason in [
        "patched_unresolved_indirect",
        "patched_unmodeled",
        "patched_decode_failure",
        "unindexed_call_target",
        "unindexed_code_edit",
        "non_immutable_edit",
    ] {
        let f = Fixture::build(false, true);
        let site = f.addrs["replacement_site"];
        match reason {
            "patched_unresolved_indirect" => {
                f.change(site, &[0xb9, 27, 0, 0, 0], &[0xff, 0xd0, 0x90, 0x90, 0x90])
            }
            "patched_unmodeled" => {
                f.change(site, &[0xb9, 27, 0, 0, 0], &[0x0f, 0x38, 0xc9, 0xc0, 0x90])
            }
            "patched_decode_failure" => f.change(f.addrs["return_site"], &[0xc3], &[0x0f]),
            "unindexed_call_target" => f.call("orphan"),
            "unindexed_code_edit" => f.change(f.addrs["orphan"] + 4, &[0x90], &[0xcc]),
            "non_immutable_edit" => f.change(f.addrs["writable"], &[13], &[42]),
            _ => unreachable!(),
        };
        let report = f.impact();
        assert_wide(&report, reason);
        assert_eq!(report["unaffected_components"], json!([]), "{report}");
        if reason == "non_immutable_edit" {
            assert!(names(&report["data_reader_functions"]).contains("mutable_reader"));
        }
    }
}

#[test]
fn first_patched_blocker_survives_a_later_unmodeled_instruction() {
    let f = Fixture::build(false, true);
    // call *%rax; sha1msg1 %xmm0,%xmm0
    f.change(
        f.addrs["replacement_site"],
        &[0xb9, 27, 0, 0, 0, 0xc3],
        &[0xff, 0xd0, 0x0f, 0x38, 0xc9, 0xc0],
    );
    let report = f.impact();
    assert_wide(&report, "patched_unresolved_indirect");
    assert!(
        !report["conservative_widening"]
            .as_array()
            .expect("gaps")
            .iter()
            .any(|g| g["reason"] == "patched_unmodeled")
    );
}

#[test]
fn incomplete_index_evidence_is_never_an_unaffected_row() {
    let mut index = Index::default();
    for (i, reason) in [
        "globals_opaque",
        "unknown_read",
        "access.cell",
        "data_refs_truncated",
        "call_args_truncated",
        "unmodeled",
        "failure",
        "unknown_call",
        "unresolved_indirect",
        "strided_budget_hit",
        "unrelated",
    ]
    .iter()
    .enumerate()
    {
        let mut row = PublishedSummary::fixture();
        row.edit_identity().entry = Pc(0, i as u64 + 1);
        row.edit_identity().name = reason.to_string();
        match *reason {
            "globals_opaque" => {
                row.edit_joined()
                    .transitive_globals
                    .reads
                    .push(GlobalSpan::UnknownGlobal);
                row.edit_joined()
                    .transitive_globals
                    .writes
                    .push(GlobalSpan::UnknownGlobal);
            }
            "unknown_read" => row.edit_machine().effects.unknown_read = true,
            "access.cell" => row.edit_local().accesses.push(Access {
                base: 0x7000,
                width: 8,
                cell: true,
                address_bits: 64,
                ..Default::default()
            }),
            "data_refs_truncated" => row.edit_local().data_refs_truncated = true,
            "call_args_truncated" => row.edit_local().call_args_truncated = true,
            "unmodeled" => row.edit_local().unmodeled = true,
            "failure" => row.fixture_failure("no lift".into()),
            "unknown_call" => row.edit_machine().effects.unknown_call = true,
            "unresolved_indirect" => row.edit_machine().effects.unresolved_indirect = true,
            "strided_budget_hit" => row.edit_local().accesses.push(Access {
                base: 0x1000,
                stride: 8,
                width: 8,
                address_bits: 64,
                ..Default::default()
            }),
            "unrelated" => {}
            _ => unreachable!(),
        }
        index.functions.push(row);
    }
    let edits = [(0x1000, 0x3000, false)];
    let base_only = serde_json::to_value(index.patch_impact(&edits, &[]).expect("base evidence"))
        .expect("impact JSON");
    assert_global(&base_only, "revision_probe_unavailable");
    // All fixture bodies are leaves. With that independent control-flow
    // fact the uncertainty in a read need only cover the relevant root.
    let probe = ir_index::ImpactProbe {
        admission: Ok(()),
        loader_root: None,
        initial_bytes: Default::default(),
        discover: &mut |_| Ok(Vec::new()),
    };
    let report = serde_json::to_value(
        index
            .patch_impact_with_probe(&edits, &[], &[], Some(probe))
            .expect("data edit"),
    )
    .expect("impact JSON");
    for row in &index.functions[..index.functions.len() - 1] {
        assert_wide(&report, &row.name);
        assert!(
            report["conservative_widening"]
                .as_array()
                .expect("reasons")
                .iter()
                .any(|r| r["reason"] == row.name
                    && names(&r["functions"]).contains(row.name.as_str()))
        );
    }
    assert_eq!(
        components(&report["unaffected_components"]),
        BTreeSet::from(["unrelated"])
    );
    let empty =
        serde_json::to_value(index.patch_impact(&[], &[]).expect("no edits")).expect("impact JSON");
    assert_eq!(empty["reuse_cone_sccs"], json!([]));
    assert_eq!(empty["completeness"], "exact_under_index");
}

#[test]
fn recommendations_keep_the_actual_pie_and_pe_load_bases() {
    for (flag, bytes, base, rva, old, new) in [
        (
            "--elf",
            eval_elf::eager_relro(24, 0, false),
            0x4000_0000u64,
            0x40115b,
            "2a",
            "2b",
        ),
        (
            "--pe",
            pe_fixture::fixture(false),
            0x1_8000_0000,
            u64::from(pe_fixture::ENTRY_RVA) + 3,
            "28",
            "30",
        ),
    ] {
        let dir = TempDir::new();
        let image = dir.join("placed.bin");
        let index = dir.join("placed.idx");
        let patch = dir.join("placed.json");
        fs::write(&image, bytes).expect("image");
        let (snapshot, base_image) = if flag == "--elf" {
            (
                Build::elf(&image, &index).base(base).run(),
                ir_image::admit(
                    ir_image::ImageSource::Elf(&fs::read(&image).expect("bytes")),
                    ir_image::PlacementRequest::at(base),
                    Default::default(),
                ),
            )
        } else {
            (
                Build::pe(&image, &index).base(base).run(),
                ir_image::admit(
                    ir_image::ImageSource::Pe(&fs::read(&image).expect("bytes")),
                    ir_image::PlacementRequest::at(base),
                    Default::default(),
                ),
            )
        };
        let base_image = base_image.expect("placed image");
        init(&base_image, &patch);
        let rev = apply(
            &base_image,
            &patch,
            base + rva,
            &[support::num(old) as u8],
            &[support::num(new) as u8],
        );
        let report: Value =
            serde_json::from_str(&json(&base_image, &rev, &snapshot)).expect("impact");
        assert_eq!(rev.admitted_image().load_base(), base);
        assert_eq!(report["edit_count"], 1);
        assert_eq!(
            snapshot.header.semantic_contract.placement.load_base(),
            base
        );
    }
}

#[test]
fn n64_addresses_round_trip_through_impact() {
    let dir = TempDir::new();
    let rom = dir.join("boot.z64");
    let index = dir.join("boot.idx");
    let patch = dir.join("edit.json");
    fs::write(&rom, helpers::boot_payload(&[0x2402_0001, 0x03e0_0008, 0])).expect("ROM");
    let (rom, index, patch) = (path_text(&rom), path_text(&index), path_text(&patch));
    let entry = "0xffffffff80004200";
    let addr = "0xffffffff80004201";
    let snapshot = Build::n64(rom, index).entry(support::num(entry)).run();
    let p = Program::<ir_sdk::N64>::open_n64(rom).expect("rom");
    init(p.image(), Path::new(patch));
    let rev = apply(p.image(), Path::new(patch), support::num(addr), &[2], &[3]);
    let cli = json(p.image(), &rev, &snapshot);
    let report: Value = serde_json::from_str(&cli).expect("impact");
    assert_eq!(report["reuse_cone_sccs"][0][0]["entry"][1], entry);
    assert!(
        report["conservative_widening"]
            .as_array()
            .expect("gaps")
            .iter()
            .any(|w| w["reason"] == "non_immutable_edit" && w["edit_addrs"] == json!([addr]))
    );
}

// Long names exceed even the 4 MiB output ceiling without needing a
// giant fixture or a slow 50k-function analysis.
fn large_fixture(cycle: bool) -> Fixture {
    let f = Fixture::new(false);
    let mut index = f.base();
    let suffix = "x".repeat(2048);
    index.functions = (0..2100)
        .map(|i| {
            let mut r = PublishedSummary::fixture();
            let identity = r.edit_identity();
            identity.entry = Pc(0, 0x401000 + i);
            identity.name = format!("fn{i}_{suffix}");
            identity.blocks = 1;
            if cycle {
                let source = identity.entry;
                let target = Pc(0, 0x401000 + (i + 1) % 2100);
                r.edit_call_facts().direct.push((0, target, Some(source)));
                r.edit_joined().calls.push(ir_index::CallEdge {
                    source,
                    target,
                    kind: ir_index::EdgeKind::Direct,
                    location: None,
                    reads: None,
                    args: vec![],
                });
            }
            r
        })
        .collect();
    index
        .write(fs::File::create(&f.index).expect("archive"))
        .expect("write fixture");
    f
}

#[test]
fn oversized_impact_report_preserves_all_components() {
    let f = large_fixture(false);
    let cli = f.json(None);
    assert!(cli.len() > 4 << 20);
    let full: Value = serde_json::from_str(&cli).expect("lossless impact JSON");
    let expected = full["unaffected_components"]
        .as_array()
        .expect("components");
    assert_eq!(expected.len(), 2100);
}

#[test]
fn oversized_scc_and_widening_rows_are_retained() {
    let f = large_fixture(true);
    let base = f.impact();
    let groups = base["unaffected_components"].as_array().expect("groups");
    assert_eq!(groups.len(), 1);
    f.change(f.addrs["replacement_site"] + 1, &[27], &[28]);
    let revised = f.impact();
    let gaps = revised["conservative_widening"]
        .as_array()
        .expect("widening");
    let gap = gaps
        .iter()
        .position(|g| g["reason"] == "uncertified_code_owner")
        .expect("unknown owners");
    for row in [&groups[0], &gaps[gap]] {
        assert!(row.to_string().len() > 4 << 20);
    }
}

#[test]
fn a_five_mib_member_preserves_utf8() {
    let f = Fixture::new(false);
    let mut index = f.base();
    let bytes = 5 << 20;
    let name = format!("{}é", "界".repeat(bytes / 3));
    assert_eq!(name.len(), bytes);
    index.functions[0].edit_identity().name = name;
    index
        .write(fs::File::create(&f.index).expect("archive"))
        .expect("write fixture");
    let full = f.impact();
    let section = "unaffected_components";
    let expected = &full[section][0][0];
    assert_eq!(expected["name"].as_str().expect("name").len(), bytes);
    assert!(expected["name"].as_str().expect("name").ends_with("界é"));
}

#[test]
fn patch_impact_empty_revision_and_rejections() {
    let f = Fixture::new(true);
    let mismatch = f.dir.join("mismatch.idx");
    helpers::symbol_index(&mismatch, 'a', &["unrelated"]);
    let p = Program::<Elf64>::open_elf(&f.image).expect("elf");
    let rev = patch::patches::read_patch_file(&f.patch)
        .expect("patch")
        .bind_and_apply(p.image())
        .expect("bind");
    let unrelated = Index::read(fs::read(&mismatch).expect("file").as_slice()).expect("archive");
    assert!(patch::ImpactReport::new(p.image(), &rev, &unrelated).is_err());
    let bad_cache = f.dir.join("other.cache");
    WorkspaceSession::write_query_cache(&mismatch, &bad_cache).expect("cache of wrong index");
    assert!(
        matches!(WorkspaceSession::open_with_cache(&f.index,&bad_cache),Err(e) if e.contains("SHA-256"))
    );
    assert_eq!(f.impact()["added_calls"], json!([]));
}
