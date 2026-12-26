//! Example 01: Inspect an ELF64 program, build and query an index, and commit
//! an atomic presentation-only overlay annotation transaction.
//!
//! Run with:
//! ```sh
//! cargo run --offline -p ir-sdk --example 01_inspect_and_annotate
//! ```

#![forbid(unsafe_code)]

use std::path::Path;

use ir_analysis::discover::Limits;
use ir_index::overlay::{OverlayProvenance, Stamped};
use ir_sdk::{
    index::{build_index, callees_of, find_symbols, list_functions, IndexBuildOptions},
    inspect::{
        disassemble_func, lift_function, read_bytes_at, search_text, EncodingChoice, ScopeChoice,
    },
    prelude::*,
};
use ir_workbench::workspace::{Capabilities, Capability, tx};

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
    let bytes = read_bytes_at(&program, host_fill.pc(), 16)?;
    let search = search_text(
        &program,
        "libfill.so",
        EncodingChoice::Utf8,
        false,
        ScopeChoice::Readonly,
    )?;
    let disasm = disassemble_func(host_fill, 0, 8, 256, true)?;

    // 2. Lift under an explicit discipline and inspect IR, CFG, and pseudo-C.
    let lifted = lift_function(host_fill, LiftDiscipline::Numeric, Limits::default())?;
    let ir = lifted.ir_listing()?;
    let cfg = lifted.cfg_summary()?;
    let pseudo = lifted.pseudo_listing(false)?;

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
    let opts = WorkspaceOptions {
        capabilities: Capabilities::default().with(Capability::WritableOverlay),
        overlay: Some(overlay_path),
        ..WorkspaceOptions::default()
    };
    let ops = [tx::EditOp::SetFunction {
        key: format!("{:#x}", host_fill.pc()),
        name: Some(Stamped::new(
            "annotated_host_fill".to_owned(),
            OverlayProvenance::Analyst,
        )),
        comment: Some(Stamped::new(
            "presentation note only".to_owned(),
            OverlayProvenance::Analyst,
        )),
        return_hint: None,
        param_names: Default::default(),
        param_types: Default::default(),
        locals: Vec::new(),
    }];

    let (overlay_revision, stale_rejected) = program.with_workspace(opts, |ws| {
        let preview = ws.preview_annotations(Some(tx::Revision(0)), tx::ConflictPolicy::Fail, &ops)?;
        if !preview.any_change() {
            return Err(SdkError::workspace("expected preview to report overlay change"));
        }
        let committed = ws.annotate(Some(tx::Revision(0)), tx::ConflictPolicy::Fail, &ops)?;
        if committed.revision.get() != 1 {
            return Err(SdkError::workspace("expected overlay revision 1 after commit"));
        }
        let stale = ws
            .annotate(Some(tx::Revision(0)), tx::ConflictPolicy::Fail, &ops)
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
    println!("01_inspect_and_annotate OK: {summary:?}");
    Ok(())
}
