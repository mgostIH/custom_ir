//! Example 01: Inspect an ELF64 program, build and query an index, and commit
//! an atomic presentation-only overlay annotation transaction.
//!
//! Run with:
//! ```sh
//! cargo run --offline -p ir-sdk --example 01_inspect_and_annotate
//! ```

#![forbid(unsafe_code)]

use std::path::Path;

use ir_sdk::{
    ByteLen, CaseSensitivity, PseudoStyle,
    index::{IndexBuildOptions, build_index, callees_of, find_symbols, list_functions},
    prelude::*,
    workspace::{ConflictPolicy, OverlayProvenance},
};

/// Synthetic x86-64 SysV ELF64 fixture committed inside the repository.
const HOST_ELF: &[u8] = include_bytes!("../../../ir-cli/tests/fixtures/link/host.elf");

/// Summary values verified by the automated integration test.
#[derive(Debug)]
pub struct ScenarioSummary {
    pub bytes_len: usize,
    pub text_hits: usize,
    pub disasm_insts: usize,
    pub ir_blocks: usize,
    pub cfg_edges: usize,
    pub pseudo_nonempty: bool,
    pub index_functions: usize,
    pub host_fill_callees: usize,
    pub overlay_revision: u64,
    pub stale_rejected: bool,
}

/// Run the full inspect -> index -> atomic-annotate scenario inside `work_dir`.
pub fn run_scenario(work_dir: &Path) -> Result<ScenarioSummary> {
    let program = Program::<Elf64>::from_elf_bytes(HOST_ELF.to_vec())?;
    let base_digest = program.digest().to_owned();
    let host_fill = program.function_by_name("host_fill")?;

    // 1. Read bytes, search a string literal, and disassemble around `host_fill`.
    let bytes = program.read_bytes_at(host_fill.pc(), ByteLen::new(16))?;
    let search = program
        .search_text("libfill.so")
        .encoding(EncodingChoice::Utf8)
        .case(CaseSensitivity::Sensitive)
        .scope(ScopeChoice::Readonly)
        .run()?;
    let disasm = host_fill
        .disasm()
        .before(0)
        .after(8)
        .max_bytes(256)
        .include_l0()
        .run()?;

    // 2. Lift under an explicit discipline and inspect IR, CFG, and pseudo-C.
    let lifted = host_fill.lift(LiftDiscipline::Numeric)?;
    let ir = lifted.ir_listing()?;
    let cfg = lifted.cfg_summary()?;
    let pseudo = lifted.pseudo_listing(PseudoStyle::BestEffort)?;

    // 3. Build an ordinary whole-program index and run typed lookups.
    let index = build_index(&program, &IndexBuildOptions::default())?;
    let functions = list_functions(&index);
    let hits = find_symbols(&index, "host_fill");
    let fill_entry = hits
        .first()
        .ok_or_else(|| SdkError::analysis("host_fill missing from built index"))?
        .entry;
    let callees = callees_of(&index, fill_entry);

    // 4. Open a writable-overlay workspace and run preview + atomic commit.
    let overlay_path = work_dir.join("overlay.json");
    let opts = WorkspaceOptions::writable_overlay(overlay_path);

    let (overlay_revision, stale_rejected) = program.with_workspace(opts, |ws| {
        let rev = ws.annotation_revision()?;
        let op = ws.function_annotation(
            host_fill,
            "annotated_host_fill",
            Some("presentation note only".to_owned()),
            OverlayProvenance::Analyst,
        )?;
        let ops = [op];
        let preview = ws.preview_annotations(Some(rev), ConflictPolicy::Fail, &ops)?;
        if !preview.any_change() {
            return Err(SdkError::workspace("expected preview to report overlay change"));
        }
        let committed = ws.annotate(Some(rev), ConflictPolicy::Fail, &ops)?;
        if committed.revision.get() != 1 {
            return Err(SdkError::workspace("expected overlay revision 1 after commit"));
        }
        let stale = ws
            .annotate(Some(rev), ConflictPolicy::Fail, &ops)
            .is_err();
        let has_annotation = ws
            .overlay()
            .is_some_and(|ov| ov.functions.values().any(|f| f.name.as_ref().is_some_and(|s| s.value == "annotated_host_fill")));
        if !has_annotation {
            return Err(SdkError::workspace("committed annotation missing from live overlay"));
        }
        Ok((committed.revision.get(), stale))
    })?;

    // Overlay edits never mutate base image identity or index premises.
    if program.digest() != base_digest || index.header.semantic_contract.sha1 != base_digest {
        return Err(SdkError::workspace("overlay annotation mutated base digest"));
    }

    Ok(ScenarioSummary {
        bytes_len: bytes.length,
        text_hits: search.total_matches,
        disasm_insts: disasm.instructions.len(),
        ir_blocks: ir.block_count,
        cfg_edges: cfg.edge_count,
        pseudo_nonempty: !pseudo.text.trim().is_empty(),
        index_functions: functions.len(),
        host_fill_callees: callees.len(),
        overlay_revision,
        stale_rejected,
    })
}

fn main() -> Result<()> {
    let nanos = std::time::SystemTime::now()
        .duration_since(std::time::UNIX_EPOCH)
        .map_or(0, |d| d.as_nanos());
    let dir = std::env::temp_dir().join(format!("ir-sdk-ex01-{}-{}", std::process::id(), nanos));
    std::fs::create_dir_all(&dir).map_err(|e| SdkError::io(dir.display().to_string(), e))?;
    let res = run_scenario(&dir);
    let _ = std::fs::remove_dir_all(&dir);
    let summary = res?;
    if summary.bytes_len != 16
        || summary.text_hits < 1
        || summary.disasm_insts < 1
        || summary.ir_blocks < 1
        || !summary.pseudo_nonempty
        || summary.index_functions < 1
        || summary.host_fill_callees < 1
        || summary.overlay_revision != 1
        || !summary.stale_rejected
    {
        return Err(SdkError::analysis(format!(
            "01_inspect_and_annotate predicate failed: {summary:?}"
        )));
    }
    println!("01_inspect_and_annotate OK: {summary:?}");
    Ok(())
}
