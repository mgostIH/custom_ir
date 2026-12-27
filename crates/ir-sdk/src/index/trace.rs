//! Bound v2 runtime witnesses. Import, audit and diff do not mutate a static index.
use crate::{
    error::{Result, SdkError},
    program::Program,
    target::Target,
};
use ir_index::Index;
use ir_workbench::trace;
use std::path::Path;

pub use ir_index::trace::diff::{Address, Call, DiffHeader, Edge, Range, Receiver, WriterSite};
pub use ir_workbench::trace::{
    AuditCounts, AuditRow, AuditStatus, BoundTrace, Consistency, Coordinates, DiffFormat, EdgeKind,
    ImportedTrace, Inventory, OpenSite, PROVENANCE, SiteAudit, Trace, TraceAudit,
    TraceAuditRequest, TraceDiff, TraceDiffRequest, TraceFileImport, TraceImportRequest, Verdict,
    Witness, WitnessStatus,
};

pub fn trace_import(request: TraceImportRequest<'_>) -> Result<ImportedTrace> {
    trace::trace_import(request).map_err(SdkError::invalid_argument)
}

pub fn import_jsonl<T: Target>(program: &Program<T>, jsonl: &str) -> Result<ImportedTrace> {
    trace_import(TraceImportRequest {
        image: program.image(),
        jsonl,
    })
}

pub fn import_file(request: TraceFileImport<'_>) -> Result<ImportedTrace> {
    trace::import_file(request).map_err(SdkError::analysis)
}

pub fn load_trace(index: &Index, path: &Path, static_base: Option<u64>) -> Result<Trace> {
    trace::load_trace(index, path, static_base).map_err(SdkError::analysis)
}

pub fn trace_audit(request: TraceAuditRequest<'_>) -> Result<TraceAudit<'_>> {
    trace::trace_audit(request).map_err(SdkError::analysis)
}

/// Render the canonical v2 report; discrepancies are data, not parse errors.
pub fn write_audit(
    report: &TraceAudit<'_>,
    format: crate::ReportFormat,
    out: &mut impl std::io::Write,
) -> Result<()> {
    match format {
        crate::ReportFormat::Json => {
            serde_json::to_writer(&mut *out, report)
                .map_err(|e| SdkError::analysis(e.to_string()))?;
            writeln!(out).map_err(|e| SdkError::io("trace audit", e))?;
        }
        crate::ReportFormat::Text => report.write_text(out)?,
    }
    Ok(())
}

pub fn explain<'a>(
    index: &'a Index,
    trace: &'a Trace,
    owner: ir_analysis::Pc,
    site: &'a ir_index::IndirectRecord,
) -> Result<SiteAudit<'a>> {
    trace::explain(index, trace, owner, site).map_err(SdkError::analysis)
}

pub fn trace_diff(request: TraceDiffRequest<'_>) -> Result<TraceDiff<'_>> {
    trace::trace_diff(request).map_err(SdkError::analysis)
}
