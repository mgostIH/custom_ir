use ir_analysis::{Analysis, globals::{Accesses, Globals}, project::{FieldAnnotation, FieldDirection, ObjectKind, Project, TargetKind, TargetOrigin}};
use crate::dossier::{address, hex, write_row};
use ir_core::{ast::Width, provenance::Address};
use serde_json::json;
use std::{collections::{BTreeMap, BTreeSet}, io::{self, Write}};

pub(crate) fn origin(origin: TargetOrigin) -> &'static str {
    match origin { TargetOrigin::Human => "human", TargetOrigin::Observed => "reported_observation" }
}

pub(crate) fn transfer(kind: TargetKind) -> &'static str {
    match kind { TargetKind::Branch => "branch", TargetKind::Call => "call_candidate", TargetKind::Entry => "independent_entry" }
}

fn object_kind(kind: ObjectKind) -> &'static str {
    match kind { ObjectKind::Global => "global", ObjectKind::Cell => "cell" }
}

fn direction(kind: FieldDirection) -> &'static str {
    match kind { FieldDirection::Read => "read", FieldDirection::Write => "write", FieldDirection::ReadWrite => "read_write" }
}

type Conflict = (u16, bool);

fn record<P>(result: &mut BTreeMap<usize, BTreeSet<Conflict>>, id: usize, ann: &FieldAnnotation, width: Width, accesses: &Accesses<P>) {
    let bits = width.bits();
    for (write, present) in [(false, !accesses.reads.is_empty()), (true, !accesses.writes.is_empty())] {
        if present && ann.conflicts(bits, write) { result.entry(id).or_default().insert((bits, write)); }
    }
}

fn conflicts(fields: &[FieldAnnotation], globals: Option<&Globals>, analysis: &Analysis) -> BTreeMap<usize, BTreeSet<Conflict>> {
    let mut result = BTreeMap::<usize, BTreeSet<Conflict>>::new();
    if fields.is_empty() { return result; }
    let mut absolute = BTreeMap::<u64, Vec<usize>>::new();
    let mut indexed = BTreeMap::new();
    for (id, field) in fields.iter().enumerate() {
        if field.width.is_none() && field.direction.is_none() { continue; }
        if field.kind == ObjectKind::Global && let Some(addr) = field.base.checked_add_signed(field.offset) {
            absolute.entry(addr).or_default().push(id);
        }
        indexed.insert((field.kind, field.base, field.offset), id);
    }
    for literal in analysis.immutable_literals.values() {
        let bits = literal.access.width.bits();
        if let Some(matches) = absolute.get(&literal.address) {
            for &id in matches {
                if fields[id].conflicts(bits, false) { result.entry(id).or_default().insert((bits, false)); }
            }
        }
    }
    let Some(globals) = globals else {
        return result;
    };
    for cluster in &globals.clusters {
        for (&(addr, width), access) in &cluster.direct {
            if let Some(matches) = absolute.get(&addr) {
                for &id in matches { record(&mut result, id, &fields[id], width, access); }
            }
        }
        for (key, accesses) in &cluster.strided {
            for (&(offset, width), access) in accesses {
                if let Some(&id) = indexed.get(&(ObjectKind::Global, key.base, offset)) {
                    record(&mut result, id, &fields[id], width, access);
                }
            }
        }
    }
    for (key, cell) in &globals.pointer_cells {
        for (&(offset, width), access) in &cell.fields {
            if let Some(&id) = indexed.get(&(ObjectKind::Cell, key.address, offset)) {
                record(&mut result, id, &fields[id], width, access);
            }
        }
        for accesses in cell.strided.values() {
            for (&(offset, width), access) in accesses {
                if let Some(&id) = indexed.get(&(ObjectKind::Cell, key.address, offset)) {
                    record(&mut result, id, &fields[id], width, access);
                }
            }
        }
    }
    result
}

/// With `related`, the entries, target hints and function names are those at
/// an address in that set: the ones the analyzed module holds or refers to.
/// The rest of the project is counted, not listed.
pub(crate) fn write_brief(
    out: &mut impl Write, project: &Project, globals: Option<&Globals>, analysis: &Analysis, related: Option<&BTreeSet<Address>>,
) -> io::Result<()> {
    let manifest = &project.manifest;
    writeln!(out, "\nProject {} / {} SHA-1 {}; declared contracts={:?}; rule packs={:?}",
        manifest.isa, manifest.abi, manifest.sha1, manifest.contracts, manifest.rule_packs)?;
    writeln!(out, "  {} code ranges, {} memory ranges", manifest.code.len(), manifest.memory.len())?;
    if project.receipt_package.is_some() {
        writeln!(out, "  v5 receipt package referenced (not used by inspection)")?;
    }
    let shown = |address: &Address| related.is_none_or(|related| related.contains(address));
    let mut elsewhere = [0usize; 3];
    for (&entry, name) in &project.entries {
        if !shown(&entry) { elsewhere[0] += 1; continue; }
        writeln!(out, "  human entry {:#x}/{} {name:?}", entry.pc, entry.context.0)?;
    }
    for hint in &project.targets {
        if !shown(&hint.source) && !shown(&hint.target) { elsewhere[1] += 1; continue; }
        write!(out, "  {} target hint {} {:#x}/{} -> {:#x}/{} (not exhaustive)",
            origin(hint.origin), transfer(hint.kind), hint.source.pc, hint.source.context.0,
            hint.target.pc, hint.target.context.0)?;
        if let Some(evidence) = &hint.evidence { write!(out, " {evidence:?}")?; }
        writeln!(out)?;
    }
    let anns = &project.annotations;
    for function in &anns.functions {
        let entry = function.address;
        if !shown(&entry.into()) { elsewhere[2] += 1; continue; }
        writeln!(out, "  human fn {:#x}/{} {:?}", entry.1, entry.0, function.name)?;
    }
    if elsewhere != [0; 3] {
        writeln!(out, "  elsewhere in the project, not shown: {} human entries, {} target hints, {} human fn names (--verbose lists them)",
            elsewhere[0], elsewhere[1], elsewhere[2])?;
    }
    for object in &anns.objects {
        writeln!(out, "  human {} {:#x} {:?}", object_kind(object.kind), object.base, object.name)?;
    }
    for structure in &anns.structs {
        writeln!(out, "  human struct for {} {:#x} {:?}", object_kind(structure.kind), structure.base, structure.name)?;
    }
    let conflicts = conflicts(&anns.fields, globals, analysis);
    for (id, field) in anns.fields.iter().enumerate() {
        write!(out, "  human field for {} {:#x}{:+} {:?}", object_kind(field.kind), field.base, field.offset, field.name)?;
        if let Some(width) = field.width { write!(out, " width={width}b")?; }
        if let Some(access) = field.direction { write!(out, " direction={}", direction(access))?; }
        for &(bits, write) in conflicts.get(&id).into_iter().flatten() {
            write!(out, "; conflict with {bits}b {} in analyzed IR", if write { "write" } else { "read" })?;
        }
        writeln!(out)?;
    }
    Ok(())
}

pub(crate) fn write_dossier(out: &mut impl Write, project: &Project, globals: &Globals, analysis: &Analysis) -> io::Result<()> {
    write_row(out, &json!({"kind": "project", "scope": "declared_overlay", "manifest": project.manifest}))?;
    for (&entry, name) in &project.entries {
        write_row(out, &json!({"kind": "project_entry", "origin": "human", "address": address(entry), "name": name}))?;
    }
    for hint in &project.targets {
        write_row(out, &json!({
            "kind": "project_target", "origin": origin(hint.origin), "transfer": transfer(hint.kind),
            "source": address(hint.source), "target": address(hint.target), "evidence": hint.evidence,
            "exhaustive": false,
        }))?;
    }
    let anns = &project.annotations;
    for ann in &anns.functions {
        write_row(out, &json!({
            "kind": "project_annotation", "type": "fn", "origin": "human", "address": address(ann.address.into()), "name": ann.name,
        }))?;
    }
    for ann in &anns.objects {
        write_row(out, &json!({"kind": "project_annotation", "type": object_kind(ann.kind), "origin": "human", "base": hex(ann.base), "name": ann.name}))?;
    }
    for ann in &anns.structs {
        write_row(out, &json!({
            "kind": "project_annotation", "type": "struct", "origin": "human", "object": object_kind(ann.kind), "base": hex(ann.base), "name": ann.name,
        }))?;
    }
    let conflicts = conflicts(&anns.fields, Some(globals), analysis);
    for (id, ann) in anns.fields.iter().enumerate() {
        let evidence = conflicts.get(&id).into_iter().flatten().map(|&(bits, write)| {
            json!({"origin": "analyzed_ir", "width_bits": bits, "direction": if write { "write" } else { "read" }})
        }).collect::<Vec<_>>();
        write_row(out, &json!({
            "kind": "project_annotation", "type": "field", "origin": "human", "object": object_kind(ann.kind),
            "base": hex(ann.base), "offset_bytes": ann.offset, "name": ann.name, "width_bits": ann.width,
            "direction": ann.direction, "conflicts": evidence,
        }))?;
    }
    if let Some(package) = &project.manifest.receipt_package {
        write_row(out, &json!({"kind": "project_receipt_package", "verified": false, "reference": package}))?;
    }
    Ok(())
}
