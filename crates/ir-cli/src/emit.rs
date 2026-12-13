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

// Only diagnostic sites use empty source bytes on replay. A call always
// requires separate validation against a decoded machine instruction.
pub(crate) fn diagnostic_kind(op: &ir_core::ast::Op) -> Option<&'static str> {
    use ir_core::ast::Op;
    match op {
        Op::ReadMem(_) | Op::WriteMem(_) => Some("mem"),
        Op::ReadInput(..) => Some("input"),
        Op::Fp(_) => Some("fp"),
        Op::DeviceRead(..) | Op::DeviceWrite(..) => Some("device"),
        Op::Barrier(_) => Some("barrier"),
        Op::Trap(_) => Some("trap"),
        Op::ReadReg(..) | Op::WriteReg(..) => Some("reg"),
        Op::Havoc(_) => Some("havoc"),
        Op::Unary(ir_core::ast::Unary::Not) => Some("use"),
        Op::Const(_) | Op::Unary(_) | Op::Binary(_) | Op::Adc | Op::Sbb | Op::Select | Op::Extract { .. }
        | Op::Concat | Op::ZExt(_) | Op::SExt(_) | Op::Trunc(_) | Op::LaneMap { .. } | Op::ByteSelect => None,
    }
}

pub(crate) fn diagnostic_term(term: &Term) -> Option<&'static str> {
    match term {
        Term::TrapExit(_) => Some("trap"),
        Term::IndirectJump { .. } => Some("indirect"),
        Term::BranchIf { .. } => Some("branch"),
        Term::Return(values) if !values.is_empty() => Some("return"),
        // Empty returns may be synthetic tail continuations.
        Term::Return(_) | Term::Jump(_) | Term::Call { .. } => None,
    }
}

pub(crate) fn replay_sites(out: &mut impl Write, body: &Function, provenance: &Provenance) -> std::io::Result<()> {
    for (i, block) in body.blocks.iter().enumerate() {
        for (index, inst) in block.insts.iter().enumerate() {
            let Some(kind) = diagnostic_kind(&inst.op) else { continue };
            if let Some(at) = provenance.get(&Site::Inst(BlockId(i as u32), index)).and_then(|b| b.first()) {
                writeln!(out, "// {kind}-site bb{i}:{index} {:#x}/ctx{}", at.address.pc, at.address.context.0)?;
            }
        }
        let Some(bundle) = provenance.get(&Site::Term(BlockId(i as u32))) else { continue };
        // A paired call must be decoded from its first instruction.
        if matches!(block.term, Term::Call { .. }) && let Some(at) = bundle.first() {
            writeln!(out, "// call-site bb{i} {:#x}/ctx{}", at.address.pc, at.address.context.0)?;
        } else if let Some(kind) = diagnostic_term(&block.term) && let Some(at) = bundle.first() {
            writeln!(out, "// {kind}-site bb{i} {:#x}/ctx{}", at.address.pc, at.address.context.0)?;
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
