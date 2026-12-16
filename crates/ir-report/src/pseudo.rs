//! Structured, read-only presentation of the supplied L1 view.
mod calls;
mod cfg;
mod facts;
mod mechanics;
mod predicate;
mod render;

use crate::{brief::indexed, dossier::{Input, ReadonlyContract}};
use ir_core::{ast::{Bits, BlockId, Term, ValueId}, provenance::Address};
use ir_passes::ReadOnlyImage;
use std::{collections::BTreeMap, io::{self, Write}};

/// Annotations for the exact body supplied to the renderer.
#[derive(Debug, Default)]
pub struct FunctionProofs {
    pub constants: BTreeMap<ValueId, Bits>,
    pub branches: Vec<String>,
    pub receipt_premises: String,
}

#[derive(Clone, Copy, Debug)]
pub struct PseudoOptions<'a> {
    /// Keep statements, flag writes, branch conditions, and trap blocks verbatim.
    pub strict: bool,
    /// Spell binary expressions in infix notation even when retaining L1 effects.
    pub infix: bool,
    pub verbose: bool,
    pub max_inline_callees: usize,
    pub proofs: Option<&'a BTreeMap<Address, FunctionProofs>>,
}

impl Default for PseudoOptions<'_> {
    fn default() -> Self {
        Self {
            strict: false,
            infix: false,
            verbose: false,
            max_inline_callees: 8,
            proofs: None,
        }
    }
}

/// Runtime witnesses and exact static RTTI address-point labels.
#[derive(Clone, Copy)]
pub struct TracePresentation<'a> {
    pub trace: &'a ir_index::trace::Trace,
    pub classes: &'a std::collections::BTreeMap<u64, String>,
}

/// Presentation-only labels. No method supplies a semantic fact or a proof.
pub trait PresentationOverlay {
    fn function_name(&self, _entry: Address) -> Option<&str> {
        None
    }
    fn param_name(&self, _entry: Address, _reg_name: &str) -> Option<&str> {
        None
    }
    /// Optional structure hint for the entry value of an ABI parameter.
    fn param_type(&self, _entry: Address, _reg_name: &str) -> Option<&str> {
        None
    }
    fn function_comment(&self, _entry: Address) -> Option<&str> {
        None
    }
    fn global_name(&self, _addr: u64) -> Option<&str> {
        None
    }
    fn struct_field(&self, _struct_hint: &str, _offset: i64) -> Option<(&str, Option<&str>)> {
        None
    }
    fn site_note(&self, _entry: Address, _pc: Address) -> Option<&str> {
        None
    }
    fn site_note_utf16le(&self, _entry: Address, _pc: Address) -> Option<&str> {
        None
    }
    fn image_preview(&self, _addr: u64) -> Option<String> {
        None
    }
}

impl PresentationOverlay for ir_index::overlay::Overlay {
    fn function_name(&self, entry: Address) -> Option<&str> {
        self.function(entry.into())?.name.as_deref()
    }

    fn param_name(&self, entry: Address, register: &str) -> Option<&str> {
        self.function(entry.into())?.param_names.get(register).map(String::as_str)
    }

    fn param_type(&self, entry: Address, register: &str) -> Option<&str> {
        self.function(entry.into())?.param_types.get(register).map(String::as_str)
    }

    fn function_comment(&self, entry: Address) -> Option<&str> {
        self.function(entry.into())?.comment.as_deref()
    }

    fn global_name(&self, addr: u64) -> Option<&str> {
        self.global(addr)?.name.as_deref()
    }

    fn struct_field(&self, hint: &str, offset: i64) -> Option<(&str, Option<&str>)> {
        let hint = hint.trim_end_matches('*').trim();
        let hint = hint.strip_prefix("struct ").unwrap_or(hint);
        let fields = &self.structs.get(hint)?.fields;
        let field = fields.get(fields.partition_point(|field| field.offset < offset))?;
        (field.offset == offset).then_some((field.name.as_str(), field.type_hint.as_deref()))
    }

    fn site_note(&self, entry: Address, pc: Address) -> Option<&str> {
        let note = self.site(entry.into(), pc.into())?;
        note.decoded_string.as_deref().or(note.evaluated_bytes_hex.as_deref()).or(note.comment.as_deref())
    }

    fn site_note_utf16le(&self, entry: Address, pc: Address) -> Option<&str> {
        self.site(entry.into(), pc.into())?.decoded_utf16le.as_deref()
    }
}

fn image_contract(out: &mut impl Write, input: &Input<'_>, opts: &PseudoOptions) -> io::Result<()> {
    use ir_index::{ElfPlacement, ImagePlacement, MxcsrAssumption, RelroModel};
    let contract = input.image.readonly_contract;
    if opts.strict || contract == ReadonlyContract::Supplied || opts.verbose && contract == ReadonlyContract::LoadBound {
        return writeln!(out, "// Image contract: {}", render::note_text(input.image.origin));
    }
    let prefix = if opts.verbose { "// Image contract: " } else { "// " };
    let load_bound = match input.image.placement {
        ImagePlacement::Elf64 { mode, load_base, relro, .. } => {
            write!(out, "{prefix}Linux x86-64 ELF64 executable, ")?;
            match mode {
                ElfPlacement::Fixed => write!(out, "fixed addresses")?,
                ElfPlacement::PositionIndependent => write!(out, "position-independent, loaded at base {load_base:#x}")?,
            }
            match relro {
                RelroModel::ProtectedFullPages => "read-only relocated PT_LOAD/RELRO and bound imports immutable; unresolved relocations mutable",
                RelroModel::NotAssumed => "read-only relocated PT_LOAD and bound imports immutable; unresolved relocations mutable",
            }
        }
        ImagePlacement::Pe32Plus { load_base, .. } => {
            write!(out, "{prefix}Windows x86-64 PE32+ at base {load_base:#x}")?;
            "read-only relocated image and load-bound IAT; delay IAT and loader slots mutable"
        }
        ImagePlacement::Unmapped | ImagePlacement::Cartridge { .. } | ImagePlacement::MappedBoot { .. } =>
            return writeln!(out, "// Image contract: {}", render::note_text(input.image.origin)),
    };
    if let ReadonlyContract::Eval { relro, initial_data } = contract {
        write!(out, "; eval immutable mappings only; no synthetic import bytes")?;
        if relro { write!(out, "; includes verified RELRO bytes")?; }
        if initial_data { write!(out, "; initial data assumed at entry only")?; }
    } else {
        write!(out, "; {load_bound}")?;
    }
    let mxcsr = if input.supplements.assume_default_mxcsr == MxcsrAssumption::DefaultControlsAtOpSites {
        "; --assume-default-mxcsr: exceptions masked, DAZ/FTZ off, reserved bits clear (rounding/sticky flags dynamic)"
    } else { "" };
    writeln!(out, "; assumes 48-bit canonical dynamic data spans and near control targets{mxcsr}")
}

/// Render the selected functions (all supplied functions unless report roots were set).
pub fn render_pseudo(
    out: &mut impl Write,
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<()> {
    indexed::validate(input)?;
    indexed::validate_pseudo_placement(input)?;
    writeln!(out, "// {} / {}; view={:?}; frame={:?}; memory={:?}", input.isa, input.abi_name,
        input.view, input.frame, input.memory)?;
    let detailed = opts.strict || opts.verbose;
    image_contract(out, input, opts)?;
    if !opts.strict {
        let returns = if input.abi.open_call_flags.is_empty() { "Proved returns" } else { "ABI-dead flags, proved returns" };
        write!(out, "// {returns} and terminating trap register snapshots may be elided.")?;
        if facts::abi_elisions(input) {
            let state = if facts::open_call_flag_elisions(input) { "dead arithmetic flags, synthetic PC," } else { "synthetic PC" };
            write!(out, " Open, external, and partially unmodeled callees are assumed ABI-conforming: they do not inspect {state} or private callee-saved spills. Assumes aligned mapped private stack and return slots, callee-owned home space, no hidden stack arguments or aliases; a call may implicitly push its return address before entry.")?;
        }
        let flags = if facts::x86_flag_input_elisions(input) {
            " Dead x86 undefined-flag inputs (read_input[0, bv16]) may be elided under the x86 lifter convention."
        } else { "" };
        writeln!(out, "{flags} Call argument assignments set registers before transfer; outputs are continuation-live may-writes. --pseudo-strict keeps all L1 effects verbatim; --verbose for contracts and callees.")?;
        if facts::abi_elisions(input) && input.supplements.index.is_some_and(|index| index.matches_canonical_register_contract(input)) {
            writeln!(out, "// Indexed register preservation and definite overwrites, when used, rest on the matched canonical snapshot and normal-memory ABI frame contract.")?;
        }
    }
    if input.supplements.assume_aligned_loads { writeln!(out, "// Contract: assumes naturally aligned loads")?; }
    let mut notes = Comments { out, start: true };
    if detailed {
        input.supplements.write_declared_contracts(&mut notes, "Contract: ")?;
        input.supplements.write_proved_receipt_contracts(&mut notes, "Contract: ")?;
        input.write_mxcsr_guards(&mut notes)?;
    } else if !input.supplements.declared_contracts.is_empty() || !input.supplements.proved_receipt_contracts.is_empty() {
        writeln!(notes, "Live body assumptions: {} declared contract(s), {} proved-receipt contract(s); --verbose for details",
            input.supplements.declared_contracts.len(), input.supplements.proved_receipt_contracts.len())?;
    }
    indexed::write_contracts(&mut notes, input, opts.verbose)?;
    if let Some(summary) = input.supplements.summary { summary.write_text(&mut notes, input.analysis)?; }
    let image = ReadOnlyImage::new(input.image.readonly).map_err(io::Error::other)?;
    let effects = if input.functions.values().any(|f| {
        f.blocks
            .iter()
            .any(|b| matches!(b.term, ir_core::ast::Term::Call { .. })
                || !opts.strict && matches!(b.term, ir_core::ast::Term::IndirectJump { .. }))
    }) {
        let summarized = if let Some((detached, _)) = input.supplements.residual_entry {
            ir_analysis::effects::summarize_detached(input.functions, input.analysis, input.abi, input.memory, detached)
        } else {
            ir_analysis::effects::summarize_with_memory(input.functions, input.analysis, input.abi, input.memory)
        };
        summarized.unwrap_or_default()
    } else {
        Default::default()
    };
    let flag_reads = if opts.strict { Default::default() } else { facts::CallFlagReads::new(input, &effects) };
    let caller_registers = if opts.strict { Default::default() } else { flag_reads.register_returns(input, &effects) };
    let selected = |entry| input.supplements.report_roots.is_none_or(|roots| roots.contains(&entry));
    for diagnostic in input.discovery.diagnostics.iter().filter(|d| selected(d.function)
        && (detailed || !matches!(d.kind, ir_analysis::discover::DiagnosticKind::MachineReturn | ir_analysis::discover::DiagnosticKind::MxcsrControlGuard))) {
        write!(out, "// {:?} at {} (function {}", diagnostic.kind,
            ir_analysis::Pc::from(diagnostic.source), ir_analysis::Pc::from(diagnostic.function))?;
        if let Some(target) = diagnostic.target { write!(out, ", target {}", ir_analysis::Pc::from(target))?; }
        writeln!(out, ")")?;
    }
    let register_names = std::cell::OnceCell::new();
    for (&entry, body) in input.functions {
        if selected(entry) {
            if input.discovery.is_declared(entry) {
                let evidence = input.supplements.declared_evidence(input.discovery, entry).unwrap_or("project declaration");
                writeln!(out, "// declared-contract at {entry:?}: {}", render::note_text(evidence))?;
            }
            if input.discovery.is_proved_receipt(entry) {
                let digest = input.supplements.proved_receipt_evidence(input.discovery, entry).unwrap_or("validated receipt");
                writeln!(out, "// proved-receipt at {entry:?}: {}", render::note_text(digest))?;
            }
            if let Some(index) = input.supplements.index {
                let targets: std::collections::BTreeSet<_> = input.discovery.edges().iter()
                    .filter(|edge| edge.function == entry
                        && edge.evidence == ir_analysis::discover::EdgeEvidence::Direct
                        && !input.functions.contains_key(&edge.target)
                        && index.summary(edge.target).is_some_and(|row| row.failure.is_none()))
                    .map(|edge| edge.target).collect();
                let limit = if opts.verbose { targets.len() } else if opts.strict { opts.max_inline_callees } else { 0 };
                if !targets.is_empty() {
                    write!(out, "// indexed callees (snapshot evidence only): {}", targets.len())?;
                    for (n, &target) in targets.iter().take(limit).enumerate() {
                        write!(out, "{}{} @{:#x}", if n == 0 { ": " } else { ", " },
                            calls::name(input, overlay, target), target.pc)?;
                    }
                    if targets.len() > limit && detailed { write!(out, " … ({} more)", targets.len() - limit)?; }
                    writeln!(out)?;
                }
                let linked = |target| index.summary(target).is_some_and(|row| row.failure.is_none() && row.linked_library);
                let mut notes = Comments { out, start: true };
                let displayed_linked = targets.iter().take(limit).copied().any(linked);
                if linked(entry)
                    || (!displayed_linked && targets.iter().skip(limit).copied().any(linked))
                    || body.blocks.iter().enumerate().any(|(n, block)| {
                        matches!(block.term, Term::Call { .. })
                            && ir_analysis::extract::destination(&block.term).or_else(|| {
                                input.analysis.calls.get(&(entry, BlockId(n as u32))).and_then(|call| call.target)
                            }).is_some_and(|target| (!displayed_linked || input.functions.contains_key(&target)) && linked(target))
                    })
                {
                    if !detailed {
                        writeln!(notes, "linked-library premise: snapshot facts depend on the linked libraries the process loads; --verbose for contracts")?;
                    } else {
                        indexed::write_linked_premise(&mut notes, index)?;
                    }
                }
                for target in targets.into_iter().take(limit) { indexed::write_target(&mut notes, input, target)?; }
            }
            let unmodeled = !opts.strict && body.blocks.iter().any(|block| {
                matches!(block.term, ir_core::ast::Term::TrapExit(ir_core::ast::TrapReason::Unimplemented))
                    || block.insts.iter().any(|inst| matches!(inst.op, ir_core::ast::Op::Trap(ir_core::ast::TrapReason::Unimplemented)))
            });
            let function_options = if unmodeled {
                writeln!(out, "// Local unmodeled instruction: retaining L1 effects verbatim.")?;
                PseudoOptions { strict: true, infix: false, proofs: None, ..*opts }
            } else {
                *opts
            };
            render::function(
                out,
                input,
                entry,
                body,
                &function_options,
                overlay,
                &image,
                &effects,
                &register_names,
                facts::FlagObservations {
                    callers: flag_reads.flags_at_return(entry),
                    registers: caller_registers.get(&entry),
                    reads: &flag_reads,
                },
            )?;
        }
    }
    Ok(())
}

struct Comments<'a, W> { out: &'a mut W, start: bool }

impl<W: Write> Write for Comments<'_, W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        let text = std::str::from_utf8(bytes).map_err(|error| io::Error::new(io::ErrorKind::InvalidData, error))?;
        for line in text.split_inclusive('\n') {
            if self.start { self.out.write_all(b"// ")?; }
            let content = line.strip_suffix('\n');
            self.out.write_all(render::note_text(content.unwrap_or(line)).as_bytes())?;
            self.start = content.is_some();
            if self.start { self.out.write_all(b"\n")?; }
        }
        Ok(bytes.len())
    }
    fn flush(&mut self) -> io::Result<()> { self.out.flush() }
}

pub fn render_pseudo_to_string(
    input: &Input<'_>,
    opts: &PseudoOptions,
    overlay: Option<&dyn PresentationOverlay>,
) -> io::Result<String> {
    let mut bytes = Vec::new();
    render_pseudo(&mut bytes, input, opts, overlay)?;
    String::from_utf8(bytes).map_err(io::Error::other)
}

#[cfg(test)]
#[test]
fn rendered_line_comments_escape_control_characters() -> io::Result<()> {
    let mut bytes = Vec::new();
    let mut comments = Comments { out: &mut bytes, start: true };
    write!(comments, "diagnostic: ")?;
    writeln!(comments, "café\u{1b}[2J\u{7}\u{85}\r\nnext\tline")?;
    assert_eq!(bytes, "// diagnostic: café\\u{1b}[2J\\u{7}\\u{85}\\r\n// next\\tline\n".as_bytes());
    Ok(())
}
