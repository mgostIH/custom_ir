//! IR-only output consumes the selected view, not whole-module type inference.
use ir_analysis::view::PreparedModule;
use ir_core::{ast::{BlockId, Function, Term}, provenance::{Address, Provenance, Site}};
use ir_report::dossier::Supplements;
use std::{io::Write, path::Path};

pub(crate) fn functions(out: &mut impl Write, prepared: &PreparedModule<'_>, discovery: &ir_analysis::discover::Discovery,
    supplements: &Supplements<'_>) -> Result<(), String> {
    supplements.write_declared_contracts(out, "// Contract: ").map_err(|e| e.to_string())?;
    supplements.write_proved_receipt_contracts(out, "// Contract: ").map_err(|e| e.to_string())?;
    for d in &discovery.diagnostics {
        writeln!(out, "// {:?} at {:#x}/ctx{} (owner {:#x})", d.kind, d.source.pc, d.source.context.0, d.function.pc).map_err(|e| e.to_string())?;
    }
    for (address, body) in prepared.functions.iter() {
        write!(out, "// entry {:#x}/ctx{}", address.pc, address.context.0).map_err(|e|e.to_string())?;
        if let Some(name) = supplements.names.and_then(|m| m.get(address)) { write!(out, " {name:?}").map_err(|e| e.to_string())?; }
        if let Some(evidence) = supplements.declared_evidence(discovery, *address) {
            write!(out, " declared-contract: {evidence}").map_err(|e| e.to_string())?;
        }
        if let Some(digest) = supplements.proved_receipt_evidence(discovery, *address) {
            write!(out, " proved-receipt: SHA-1 {digest}").map_err(|e| e.to_string())?;
        }
        writeln!(out,"\n{body}").map_err(|e| e.to_string())?;
    }
    Ok(())
}

/// An IR request remains useful when the accompanying type report is
/// unavailable. Never emit a complete-looking dossier in its place.
pub(crate) fn without_analysis(out: &mut impl Write, prepared: &PreparedModule<'_>, discovery: &ir_analysis::discover::Discovery,
    supplements: &Supplements<'_>, format: crate::format::Format, reason: &str) -> Result<(), String> {
    if format == crate::format::Format::Dossier {
        let mut row = |v| ir_report::dossier::write_row(out,&v).map_err(|e|e.to_string());
        row(serde_json::json!({"kind":"analysis_unavailable","reason":reason,
            "declared_callee_bodies":supplements.declared_contracts, "proved_receipt_bodies":supplements.proved_receipt_contracts}))?;
        for (at,f) in prepared.functions.iter() {
            row(serde_json::json!({"kind":"raw_ir","entry":format!("{:#x}",at.pc),"context":at.context.0,"ir":f.to_string(),
                "declared_contract_evidence":supplements.declared_evidence(discovery, *at),
                "proved_receipt_sha1":supplements.proved_receipt_evidence(discovery, *at)}))?;
        }
        Ok(())
    } else {
        writeln!(out,"// analysis unavailable: {reason}").map_err(|e|e.to_string())?;
        functions(out,prepared,discovery,supplements)
    }
}

pub(crate) fn replay_sites(out: &mut impl Write, body: &Function, provenance: &Provenance) -> std::io::Result<()> {
    for (i, block) in body.blocks.iter().enumerate() {
        for (index, inst) in block.insts.iter().enumerate() {
            let kind = if matches!(inst.op, ir_core::ast::Op::ReadMem(_) | ir_core::ast::Op::WriteMem(_)) { "mem" }
                else if matches!(inst.op, ir_core::ast::Op::Trap(_)) { "trap" }
                else { continue };
            if let Some(at) = provenance.get(&Site::Inst(BlockId(i as u32), index)).and_then(|b| b.first()) {
                writeln!(out, "// {kind}-site bb{i}:{index} {:#x}", at.address.pc)?;
            }
        }
        let Some(bundle) = provenance.get(&Site::Term(BlockId(i as u32))) else { continue };
        if matches!(block.term, Term::Call { .. }) && let Some(at) = bundle.last() {
            writeln!(out, "// call-site bb{i} {:#x}", at.address.pc)?;
        } else if matches!(block.term, Term::TrapExit(_)) && let Some(at) = bundle.first() {
            writeln!(out, "// trap-site bb{i} {:#x}", at.address.pc)?;
        }
    }
    Ok(())
}

pub(crate) fn export(path: &Path, root: Address, prepared: &PreparedModule<'_>) -> Result<(), String> {
    let body = prepared.functions.get(&root).ok_or_else(|| format!("root {root:?} has no lifted body"))?;
    let mut out = std::io::BufWriter::new(std::fs::File::create(path).map_err(|e| format!("{}: {e}", path.display()))?);
    if let Some(source) = prepared.provenance.get(&root) {
        replay_sites(&mut out, body, source).map_err(|e| format!("{}: {e}", path.display()))?;
    }
    write!(out, "{body}").and_then(|()| out.flush()).map_err(|e| format!("{}: {e}", path.display()))
}
