use super::{PresentationOverlay, render::Listing};
use crate::dossier::Input;
use ir_analysis::extract::destination;
use ir_core::{
    ast::{BlockId, Op, RegId, Term, TrapReason},
    provenance::{Address, Site},
};
use ir_index::{Completeness, FunctionSummary, SiteKind, SiteOrigin, display::Offset, symbol};
use std::{
    borrow::Cow,
    io::{self, Write},
};

pub(super) fn name<'a>(
    input: &'a Input<'_>,
    overlay: Option<&'a dyn PresentationOverlay>,
    entry: Address,
) -> Cow<'a, str> {
    if let Some(name) = overlay.and_then(|o| o.function_name(entry)).or_else(|| {
        input
            .supplements
            .project
            .and_then(|p| p.function_name(entry))
    }) {
        return super::render::identifier(name);
    }
    let symbol = input
        .supplements
        .names
        .and_then(|names| names.get(&entry).map(String::as_str))
        .or_else(|| {
            input
                .supplements
                .index
                .and_then(|index| index.function_name(entry))
        })
        .or_else(|| input.functions.get(&entry).map(|body| body.name.as_str()));
    match symbol {
        Some(name) => symbol::qualified(name).map_or_else(
            || super::render::identifier(name.split_once('!').map_or(name, |(_, symbol)| symbol)),
            |parts| Cow::Owned(super::render::identifier(&parts.join("::")).into_owned()),
        ),
        None => Cow::Owned(format!("sub_{:x}", entry.pc)),
    }
}

impl Listing<'_, '_, '_> {
    pub fn call(&self, out: &mut impl Write, n: usize, term: &Term) -> io::Result<()> {
        let Term::Call {
            context, target, ..
        } = term
        else {
            unreachable!()
        };
        let block = BlockId(n as u32);
        let site = Site::Term(block);
        self.call_stack(out, n)?;
        let source = self
            .provenance
            .and_then(|p| p.get(&site))
            .and_then(|b| b.first())
            .map(|s| s.address);
        let index = self.input.supplements.index;
        let row = (!self.input.discovery.is_declared(self.entry)
            && !self.input.discovery.is_proved_receipt(self.entry))
        .then(|| index?.summary(self.entry))
        .flatten();
        let records = || {
            row.and_then(|r| r.indirect_sites.as_deref())
                .unwrap_or_default()
                .iter()
                .filter(|r| {
                    matches!(r.kind, SiteKind::ComputedCall | SiteKind::TrampolineCall)
                        && source.is_some_and(|s| r.source == Some(s.into()))
                })
        };
        let legacy = || {
            source
                .filter(|_| row.is_some())
                .into_iter()
                .flat_map(|source| {
                    index
                        .into_iter()
                        .flat_map(move |idx| idx.indirect_at(self.entry, source))
                })
        };
        let direct = destination(term);
        let call = self.input.analysis.calls.get(&(self.entry, block));
        let callee = direct.or_else(|| call.and_then(|c| c.target));
        let indexed = callee
            .and_then(|c| index?.summary(c))
            .filter(|r| r.failure.is_none());
        let signature = call.map(|c| &c.signature);
        let live = callee.and_then(|c| self.effects.get(&c));
        let dispatch = if direct.is_none() {
            self.dispatch(target, site, records().find_map(|r| r.evidence.slot))
        } else {
            None
        };
        if let Some(direct) = direct {
            write!(out, "{}", name(self.input, self.overlay, direct))?;
        } else if let Some(dispatch) = &dispatch {
            if dispatch.inline {
                self.dispatch_name(out, dispatch, site)?;
                write!(out, " /* ")?;
                self.dispatch_details(out, dispatch)?;
                write!(out, " */")?;
            } else {
                self.operand(out, target, false)?;
            }
        } else {
            write!(out, "indirect(")?;
            self.operand(out, context, false)?;
            write!(out, ", ")?;
            self.operand(out, target, false)?;
            write!(out, ")")?;
        }
        write!(out, "(")?;
        let ranges = self
            .input
            .analysis
            .ranges
            .get(&self.entry)
            .filter(|r| r.reachable(block));
        let live_arg = |reg: RegId| {
            live.is_some_and(|e| e.register_inputs.contains(&reg))
                || signature.is_some_and(|s| s.inputs.contains_key(&reg))
                || indexed.is_some_and(|r| r.inputs.contains(&reg.0))
        };
        let resident = callee.and_then(|c| self.input.functions.get(&c));
        let indexed_unmodeled = indexed.is_some_and(|row| row.unmodeled || row.unmodeled_here);
        let resident_unmodeled = resident.is_some_and(|body| {
            indexed_unmodeled
                || callee.is_some_and(|c| self.input.analysis.unmodeled.contains(&c))
                || body.blocks.iter().any(|block| {
                    matches!(block.term, Term::TrapExit(TrapReason::Unimplemented))
                        || block.insts.iter().any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented)))
                })
        });
        let arguments_known = !resident_unmodeled && (live.is_some_and(|e| e.register_transfer_safe())
            || direct.is_some()
                && (signature.is_some() && resident.is_some()
                    || indexed.is_some() && !indexed_unmodeled));
        let mut regs = self
            .input
            .abi
            .all_arg_registers()
            .filter(|&r| live_arg(r))
            .peekable();
        if !arguments_known {
            write!(out, "?{}", if regs.peek().is_some() { "; " } else { "" })?;
        }
        for (i, reg) in regs.enumerate() {
            if i != 0 {
                write!(out, ", ")?;
            }
            write!(out, "{}", self.reg(reg))?;
            if let Some((lo, hi)) = ranges
                .and_then(|r| r.register(block, reg))
                .and_then(|v| v.unsigned())
                && lo == hi
                && self.has_address_label(lo)
            {
                write!(out, " = ")?;
                self.address(out, lo)?;
            }
        }
        write!(out, ");")?;
        if self.opts.strict {
            write!(out, " /* L1: {term} */")?;
        }
        if let Some(dispatch) = &dispatch {
            if !dispatch.inline {
                write!(out, " /* captured dispatch: ")?;
                self.dispatch_name(out, dispatch, site)?;
                write!(out, "; ")?;
                self.dispatch_details(out, dispatch)?;
                write!(out, " */")?;
            }
            write!(out, " /* captured context=")?;
            self.operand(out, context, false)?;
            write!(out, ", target=")?;
            self.operand(out, target, false)?;
            write!(out, " */")?;
        }
        if let Some(callee) = callee {
            write!(
                out,
                " /* {}callee: {:#x} (ctx {})",
                if direct.is_some() { "" } else { "proved " },
                callee.pc,
                callee.context.0
            )?;
            if direct.is_none() {
                write!(out, " {}", name(self.input, self.overlay, callee))?;
            }
            write!(out, " */")?;
        }
        if !self.opts.strict && !self.opts.verbose && direct.is_some() && resident.is_none()
            && let Some(row) = indexed
        {
            write!(out, " /* snapshot arguments: index ABI/memory")?;
            for (applies, premise) in [
                (row.declared || row.declared_here, "declared-contract"),
                (row.proved_receipt || row.proved_receipt_here, "proved-receipt"),
                (row.linked_library, "linked-library"),
            ] {
                if applies { write!(out, "; {premise}")?; }
            }
            write!(out, " */")?;
        }
        let mut evidence = false;
        for record in records() {
            evidence = true;
            let confidence = match record.completeness {
                Completeness::Exhaustive => "exhaustive",
                Completeness::Corroborated => "corroborated",
                Completeness::Open => "open indirect",
            };
            let scope = match record.origin {
                SiteOrigin::Field
                    if record.reason.as_deref() == Some("shape_scoped_callback_field") =>
                {
                    " receiver-scoped"
                }
                SiteOrigin::Field => " field",
                SiteOrigin::Table | SiteOrigin::TableRun => " table",
                SiteOrigin::Constant | SiteOrigin::Param | SiteOrigin::Unclassified => "",
            };
            write!(
                out,
                " /* {confidence}: {}{scope} targets",
                record.targets.len()
            )?;
            if !self.opts.verbose && !self.opts.strict {
                if let Some(slot) = record.evidence.slot {
                    write!(out, " ({slot})")?;
                }
                if !record.evidence.conditions.is_empty() {
                    write!(out, "; {}", record.evidence.conditions)?;
                }
                if !record.targets.is_empty() { write!(out, ", --verbose for list")?; }
                write!(out, " */")?;
                continue;
            }
            if let Some(slot) = record.evidence.slot {
                write!(out, " {slot}")?;
            }
            if let Some(location) = record.location {
                write!(out, " from ")?;
                write!(out, "{location:#x}")?;
            }
            self.targets(out, record.targets.iter().copied().map(Address::from))?;
            if !record.evidence.conditions.is_empty() {
                write!(out, " {}", record.evidence.conditions)?;
            }
            if let Some(reason) = &record.reason {
                write!(out, "; {}", super::render::note_text(reason))?;
            }
            if let Some(table) = &record.evidence.parameter_table {
                write!(
                    out,
                    "; table({}{}; stride={})",
                    self.reg(RegId(table.register)),
                    Offset(table.offset.into()),
                    Offset(table.stride.into())
                )?;
            }
            write!(out, " */")?;
        }
        if !evidence {
            for edge in legacy() {
                if let Some(confidence) = edge.kind.indirect_confidence() {
                    evidence = true;
                    write!(out, " /* {confidence}: {}", edge.kind)?;
                    if let Some(location) = edge.location {
                        write!(out, " from {location:#x}")?;
                    }
                    if self.opts.verbose || self.opts.strict {
                        self.targets(out, [edge.target.into()].into_iter())?;
                    } else {
                        write!(out, ", --verbose for target")?;
                    }
                    write!(out, " */")?;
                }
            }
        }
        if !evidence && direct.is_none() {
            write!(out, " /* open indirect */")?;
        }
        if let Some(ranges) = ranges {
            for reg in self.input.abi.all_arg_registers().filter(|&r| live_arg(r)) {
                if let Some((lo, hi)) = ranges.register(block, reg).and_then(|v| v.unsigned())
                    && lo != hi
                    && ranges
                        .register(block, reg)
                        .is_some_and(|v| v != ir_analysis::value::AbsVal::top(v.width()))
                {
                    write!(out, " /* proved: {} in [{lo}, {hi}] */", self.reg(reg))?;
                }
            }
        }
        if live.is_none_or(|e| {
            e.unknown_call
                || e.unresolved_indirect
                || e.unknown_memory_read
                || e.unknown_memory_write
        }) {
            write!(out, " /* unknown effects */")?;
        }
        if indexed.is_some_and(index_unknown) {
            write!(out, " /* snapshot: unknown effects */")?;
        }
        Ok(())
    }

    fn targets(
        &self,
        out: &mut impl Write,
        targets: impl ExactSizeIterator<Item = Address>,
    ) -> io::Result<()> {
        let n = targets.len();
        let limit = if self.opts.verbose {
            n
        } else {
            self.opts.max_inline_callees
        };
        for (i, target) in targets.take(limit).enumerate() {
            write!(
                out,
                "{}{} ({:#x}:c{})",
                if i == 0 { ": " } else { ", " },
                name(self.input, self.overlay, target),
                target.pc,
                target.context.0
            )?;
        }
        if n > limit {
            write!(out, " … ({} more)", n - limit)?;
        }
        Ok(())
    }
}

fn index_unknown(row: &FunctionSummary) -> bool {
    row.unmodeled
        || row.effects.unknown_call
        || row.effects.unresolved_indirect
        || row.effects.unknown_read
        || row.effects.unknown_write
}
