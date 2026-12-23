//! Name search, one-function summaries and failure listings over a loaded snapshot.
use super::{FnName, Names, Offset, Reads, RegisterList, edge_kind_label, edge_label, is_call};
use crate::{Access, PublishedSummary, Index, OriginKind, PlaceRoot, RegisterFact, RegularAccess, ReturnPlace, display::{Arithmetic, Count}};
use ir_analysis::{Pc, project::ObjectKind};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt,
    io::{self, Write},
};

pub(super) fn list_functions<'a>(names: &Names<'_>, entries: impl Iterator<Item = (&'a str, Pc)>, json: bool,
    mut out: impl Write,
) -> io::Result<()> {
    let mut entries: Vec<_> = entries.collect();
    entries.sort_unstable_by_key(|&(_, Pc(context, address))| (address, context));
    if json {
        #[derive(serde::Serialize)]
        struct Row<'a> {
            entry: Pc,
            #[serde(serialize_with = "entry_id")]
            id: Pc,
            name: &'a str,
            indexed_name: &'a str,
        }
        fn entry_id<S: serde::Serializer>(entry: &Pc, serializer: S) -> Result<S::Ok, S::Error> {
            serializer.collect_str(entry)
        }
        use serde::{Serializer, ser::SerializeSeq};
        let mut serializer = serde_json::Serializer::new(&mut out);
        let mut rows = serializer.serialize_seq(Some(entries.len())).map_err(io::Error::other)?;
        for (indexed_name, entry) in entries {
            let name = names.sidecar.and_then(|o| o.function(entry)).and_then(|n| n.name_str())
                .or_else(|| names.function(entry)).unwrap_or(indexed_name);
            rows.serialize_element(&Row { entry, id: entry, name, indexed_name }).map_err(io::Error::other)?;
        }
        rows.end().map_err(io::Error::other)?;
        return writeln!(out);
    }
    writeln!(out, "Indexed functions ({}):", entries.len())?;
    for (name, entry) in entries {
        writeln!(out, "  {}", super::FunctionLabel(names, Some(name), entry))?;
    }
    Ok(())
}

/// Effect and completeness flags recorded for one function.
pub(super) fn flags(f: &PublishedSummary) -> impl Iterator<Item = &'static str> {
    f.flags().into_iter().filter_map(|(name, set)| set.then_some(name))
}

/// Compact, deterministic status tags for one function row.
fn tags(f: &PublishedSummary) -> String {
    use crate::summary::FunctionOutcome;
    let mut tags = vec![match f.outcome() {
        FunctionOutcome::Analyzed => "analyzed".to_owned(),
        FunctionOutcome::SkippedByBudget => "skipped_by_budget".to_owned(),
        FunctionOutcome::Unsupported => "unsupported".to_owned(),
        FunctionOutcome::Failed => "failed".to_owned(),
    }];
    if f.local().machine_returns != 0 {
        tags.push(format!("returns {}", f.local().machine_returns));
    }
    let calls = f.joined().calls.iter().filter(|e| is_call(e)).count();
    if calls != 0 {
        tags.push(format!("calls {calls}"));
    }
    tags.extend(flags(f).map(str::to_owned));
    tags.join(", ")
}

fn write_access(out: &mut impl Write, names: &Names<'_>, access: &Access) -> io::Result<()> {
    write_geometry(out, names, access)?;
    if let Some(pc) = access.source { write!(out, " @{pc}")?; }
    if access.guarded { write!(out, " [guarded]")?; }
    writeln!(out)
}

/// Direction, coordinate and address form of one access, without its witness.
fn write_geometry(out: &mut impl Write, names: &Names<'_>, access: &Access) -> io::Result<()> {
    let direction = if access.write { "W" } else { "R" };
    let direct = !access.cell && access.stride == 0 && crate::native(&access.arithmetic);
    if direct {
        let address = access.base.wrapping_add_signed(access.offset) & (u64::MAX >> (64 - access.address_bits));
        write!(out, "    {direction} global {}", names.object_at(address))?;
    } else {
        let kind = if access.cell { "pointer-cell" } else { "global" };
        write!(out, "    {direction} {kind} {}", names.object_at(access.base))?;
    }
    if let Some(width) = access.cell_width {
        write!(out, ":bv{width}")?;
    }
    let field = access.field_offset.unwrap_or(access.offset);
    if !direct { write!(out, " {}", Offset(i128::from(field)))?; }
    if field != access.offset {
        // The field coordinate and the displacement the address actually adds differ.
        write!(out, " (address displacement {})", Offset(i128::from(access.offset)))?;
    }
    write!(out, " bv{}", access.width)?;
    if access.stride != 0 {
        write!(out, " stride {}", access.stride)?;
        if let Some((lo, hi)) = access.bounds {
            write!(out, " index {lo}..={hi}")?;
        }
    }
    if !crate::native(&access.arithmetic) {
        write!(out, " {}", Arithmetic(access.arithmetic))?;
    }
    if access.cell_width.is_some_and(|width| width != access.address_bits) {
        write!(out, " (address arithmetic bv{})", access.address_bits)?;
    }
    match access.places {
        0 => {}
        1 => write!(out, " [placed by the effect analysis]")?,
        n => write!(out, " [placed by the effect analysis: one of {n} places, may touch]")?,
    }
    Ok(())
}

/// V26 retains successful value-flow witnesses as prose. Only their leading
/// transfer, table and slot coordinates are addresses; leave the proof and
/// unrelated diagnostics (including numeric constants) verbatim.
fn parse_value_flow_witness(line: &str) -> Option<(u64, u64, u64, u64, &str)> {
    let (source, rest) = line.strip_prefix("value-flow ")?.split_once(" -> ")?;
    let (target, rest) = rest.split_once(": table=")?;
    let (table, rest) = rest.split_once(" slot=")?;
    let (slot, proof) = rest.split_once(" call=")?;
    let hex = |s: &str| s.starts_with("0x").then(|| crate::overlay::parse_address(s)).flatten();
    Some((hex(source)?, hex(target)?, hex(table)?, hex(slot)?, proof))
}

pub(super) fn write_diagnostic(out: &mut impl Write, names: &Names<'_>, f: &PublishedSummary, line: &str) -> io::Result<()> {
    if !names.contract.linked_exports.is_empty()
        && let Some((source, target, table, slot, proof)) = parse_value_flow_witness(line)
        && let Some(edge) = f.joined().calls.iter().find(|e| e.kind == crate::EdgeKind::IndirectLinked
            && e.source.1 == source && e.target.1 == target && e.location == Some(slot)) {
        writeln!(out, "value-flow {source:#x} -> {}: table={} slot={} call={proof}",
            names.pc(edge.target, true), names.address(table, true), names.address(slot, true))
    } else { writeln!(out, "{line}") }
}

#[test]
fn malformed_witness_and_unplaced_host_cells_stay_verbatim() {
    let mut index = Index::default();
    index.header.semantic_contract.linked_exports.push(crate::whole::LinkedLibrary {
        name: "shared.dll".into(), sha1: "a".repeat(40), exports_sha256: "b".repeat(64), declared: false, bound: 1,
        placement: ir_analysis::effects::Placement { start: 0x2000, end: 0x7000, window: 0x7e0000000000 },
    });
    let names = index.query_names(None, None);
    let f = PublishedSummary::fixture();
    for line in ["value-flow 0x7e0000001060x7e0000001060",
        "value-flow 0x10 -> 0x7e0000001060: table=0x7e0000004000 slot=0x7e0000004000 call=None"] {
        let mut out = Vec::new();
        write_diagnostic(&mut out, &names, &f, line).expect("render diagnostic");
        assert_eq!(String::from_utf8(out).expect("diagnostic text"), format!("{line}\n"));
    }
    let mut site = crate::IndirectRecord { source: Some(Pc(0, 0x1010)), block: Some(0), location: Some(0x7e0000004000),
        kind: crate::SiteKind::ComputedCall, origin: crate::SiteOrigin::Field, completeness: crate::Completeness::Open,
        reason: None, targets: vec![], evidence: Default::default() };
    site.evidence.conditions.linked_library = true; // inherited premise, not a placed cell
    index.functions.push({
        let mut fixture = f;
        fixture.edit_identity().entry = Pc(0, 0x1000);
        fixture.edit_identity().name = "host".into();
        fixture.edit_joined().indirect_sites = Some(vec![site]);
        fixture
    });
    let mut out = Vec::new();
    index.query("--indirect-sites", Some("host"), &mut out).expect("query indirect sites");
    let text = String::from_utf8(out).expect("site text");
    assert!(text.contains("from 0x7e0000004000") && !text.contains("shared.dll"), "{text}");
}

/// Local causes of unknown memory effects and places without coordinates.
fn write_causes(out: &mut impl Write, f: &PublishedSummary) -> io::Result<()> {
    if let Some(mode) = f.local().effects_mode {
        let open: Vec<_> = [(mode.unresolved_indirect, "unresolved-indirect"), (mode.unknown_read, "unknown-read"),
            (mode.unknown_write, "unknown-write")].into_iter().filter(|&(open, _)| open).map(|(_, name)| name).collect();
        writeln!(out, "  at a call that establishes link bit {}: {} (the flags above hold for any other caller)", u8::from(mode.bit),
            if open.is_empty() { "no unresolved transfer or unknown memory".to_owned() } else { open.join(", ") })?;
    }
    for (direction, unknown, causes, (sites, truncated)) in [
        ("reads", f.machine().effects.unknown_read, f.local().unknown_causes.read, (&f.local().unknown_sites.read, f.local().unknown_sites.read_truncated)),
        ("writes", f.machine().effects.unknown_write, f.local().unknown_causes.write, (&f.local().unknown_sites.write, f.local().unknown_sites.write_truncated)),
    ] {
        let named: Vec<_> = causes.iter().map(|cause| cause.as_str()).collect();
        match (unknown, named.is_empty()) {
            (true, false) => writeln!(out, "  unknown {direction}: local causes {}", named.join(", "))?,
            (true, true) if f.failure().is_some() => writeln!(out, "  unknown {direction}: the analysis failed")?,
            (true, true) => writeln!(out, "  unknown {direction}: no local cause; they come from a callee (see --transitive-effects)")?,
            // An export cut blocks callers although this row's own effect is described.
            (false, false) => writeln!(out, "  {direction} described here; callers see a cut export ({})", named.join(", "))?,
            (false, true) => {}
        }
        if !sites.is_empty() {
            write!(out, "    sites:")?;
            for site in sites {
                write!(out, " {} block {}{}", site.cause.as_str(), site.block, site.op.map_or_else(|| " call/transfer".to_owned(), |op| format!(" op {op}")))?;
                if let Some(pc) = site.source { write!(out, " @{pc}")?; }
                write!(out, ";")?;
            }
            writeln!(out, "{}", if truncated { " … more" } else { "" })?;
        }
    }
    let u = &f.local().unlisted;
    if !u.is_empty() {
        writeln!(out, "  local places with no listed coordinate: relative to entry registers R{} W{}; \
            in its frame R{} W{}; through a chain of cells or with no row coordinate R{} W{}",
            u.entry[0], u.entry[1], u.frame[0], u.frame[1], u.other[0], u.other[1])?;
    }
    Ok(())
}

/// One register's bounds: a constant, or whichever of the unsigned range,
/// the signed range and the known bits says more than the width alone.
fn write_fact(out: &mut impl Write, names: &Names<'_>, fact: &RegisterFact) -> io::Result<()> {
    write!(out, "{}:bv{}", names.register(fact.register), fact.bits)?;
    write_bound(out, fact)
}

fn write_bound(out: &mut impl Write, fact: &RegisterFact) -> io::Result<()> {
    let (lo, hi) = fact.unsigned;
    if lo == hi {
        return write!(out, " = {lo:#x}");
    }
    let full = u64::MAX >> (64 - fact.bits.clamp(1, 64));
    if (lo, hi) != (0, full) {
        write!(out, " unsigned [{lo:#x}, {hi:#x}]")?;
    }
    let (signed_lo, signed_hi) = fact.signed;
    let sign = 1i128 << (fact.bits.clamp(1, 64) - 1);
    if (i128::from(signed_lo), i128::from(signed_hi)) != (-sign, sign - 1) && (signed_lo < 0 || (lo, hi) == (0, full)) {
        write!(out, " signed [{signed_lo}, {signed_hi}]")?;
    }
    // Zero bits above the unsigned bound repeat it.
    let below = u64::MAX.checked_shr(hi.leading_zeros()).unwrap_or(0);
    if fact.known_one != 0 || fact.known_zero & below != 0 {
        write!(out, " known-zero {:#x} known-one {:#x}", fact.known_zero, fact.known_one)?;
    }
    Ok(())
}

/// One place a returned address may be.
fn write_place(out: &mut impl Write, names: &Names<'_>, place: &ReturnPlace) -> io::Result<()> {
    let address = |addr| names.object_at(addr);
    let summed = |word: u16| fmt::from_fn(move |out| {
        if word == 0 { Ok(()) } else { write!(out, " added in the low {word} bits and sign-extended") }
    });
    let offset = Offset(i128::from(place.offset));
    match (place.root, &place.through) {
        (PlaceRoot::Constant, _) if place.base == 0 && place.stride == 0 => {
            write!(out, "null")?;
            if place.offset != 0 { write!(out, " {offset}")?; }
        }
        (PlaceRoot::Constant, _) if place.stride == 0 && place.offset == 0 => write!(out, "{}", address(place.base))?,
        (PlaceRoot::Constant, _) if place.stride == 0 => write!(out, "{} {offset}", address(place.base))?,
        (PlaceRoot::Constant, _) => write!(out, "element of {} {offset}", address(place.base))?,
        (PlaceRoot::EntryRegister, _) => write!(out, "entry {} {offset}", names.register(place.register))?,
        (PlaceRoot::LoadedWord, _) => write!(out, "the bv{} word loaded from {} {offset}", place.loaded_bits, address(place.base))?,
        (PlaceRoot::LoadedThrough, Some(_)) => {
            // The cells first first: each later one inside the one before.
            let cells = place.cells();
            for _ in cells.clone().filter(|cell| !cell.repeated) { write!(out, "the word loaded through [")?; }
            let first = cells.clone().next().expect("through is present");
            match first.root {
                PlaceRoot::Constant => write!(out, "{}", address(first.base))?,
                PlaceRoot::EntryRegister => write!(out, "entry {}", names.register(first.register))?,
                PlaceRoot::LoadedWord => write!(out, "the bv{} word loaded from {}", first.loaded_bits, address(first.base))?,
                PlaceRoot::LoadedThrough => write!(out, "an undescribed cell")?,
            }
            for cell in cells {
                if cell.repeated { write!(out, " -> (")?; } else { write!(out, " ")?; }
                write!(out, "{}{}", Offset(i128::from(cell.offset)), summed(cell.word))?;
                if cell.step != 0 { write!(out, " step {} (some cell)", cell.step)?; }
                write!(out, "{}:bv{}", if cell.repeated { ")+" } else { "]" }, cell.bits)?;
            }
            write!(out, " {offset}")?;
        }
        (PlaceRoot::LoadedThrough, None) => write!(out, "the word loaded through an undescribed cell {offset}")?,
    }
    write!(out, "{}", summed(place.word))?;
    match (place.stride, place.bounds) {
        (0, _) => {}
        (stride, None) => write!(out, " stride {stride} (any element)")?,
        (stride, Some((low, high))) => write!(out, " stride {stride} (element {low} to {high})")?,
    }
    Ok(())
}

pub(super) fn write_regular_access(out: &mut impl Write, names: &Names<'_>, access: &RegularAccess) -> io::Result<()> {
    write!(out, "{} bv{} at ", if access.write { "W" } else { "R" }, access.bits)?;
    write_place(out, names, &access.place)
}

pub(super) fn write_regular_accesses(
    out: &mut impl Write, names: &Names<'_>, f: &PublishedSummary, limit: usize,
) -> io::Result<()> {
    if !f.local().regular_accesses.is_empty() {
        writeln!(out, "  regular-path may-accesses in the modeled summary (including callees; + means one or more loads):")?;
        for access in f.local().regular_accesses.iter().take(limit) {
            write!(out, "    ")?;
            write_regular_access(out, names, access)?;
            writeln!(out)?;
        }
        if f.local().regular_accesses.len() > limit {
            writeln!(out, "    {} more regions omitted", f.local().regular_accesses.len() - limit)?;
        }
    }
    Ok(())
}

/// The bottom-up return values and the top-down caller argument evidence,
/// each under its own scope.
fn write_diagnostic_compact_parts(out: &mut impl Write, names: &Names<'_>, f: &PublishedSummary, line: &str) -> io::Result<Option<String>> {
    let Some((source, target, table, slot, raw_proof)) = parse_value_flow_witness(line) else {
        write_diagnostic(out, names, f, line)?;
        return Ok(None);
    };
    let mut rendered_prefix = Vec::new();
    if !names.contract.linked_exports.is_empty()
        && let Some(edge) = f.joined().calls.iter().find(|e| e.kind == crate::EdgeKind::IndirectLinked
            && e.source.1 == source && e.target.1 == target && e.location == Some(slot))
    {
        write!(&mut rendered_prefix, "value-flow {source:#x} -> {}: table={} slot={} ",
            names.pc(edge.target, true), names.address(table, true), names.address(slot, true))?;
    } else {
        write!(&mut rendered_prefix, "value-flow {source:#x} -> {target:#x}: table={table:#x} slot={slot:#x} ")?;
    }
    let prefix = String::from_utf8(rendered_prefix).map_err(io::Error::other)?;
    let mut proof = String::with_capacity(raw_proof.len());
    let mut rest = raw_proof;
    while let Some(pos) = rest.find("pc: ") {
        proof.push_str(&rest[..pos]);
        let after = &rest[pos + 4..];
        let digits_len = after.bytes().take_while(|b| b.is_ascii_digit()).count();
        let boundary = after.as_bytes().get(digits_len).is_none_or(|b| matches!(b, b',' | b'}' | b')' | b' ' | b';'));
        if digits_len != 0 && boundary && let Ok(val) = after[..digits_len].parse::<u64>() {
            use std::fmt::Write as _;
            let _ = write!(proof, "pc={val:#x}");
            rest = &after[digits_len..];
        } else {
            proof.push_str("pc: ");
            rest = after;
        }
    }
    proof.push_str(rest);
    let full_len = prefix.len() + "call=".len() + proof.len();
    if full_len > 160 {
        let tail = if let Some(post) = proof.find(" postcondition=") {
            proof[post..].trim_start().to_owned()
        } else if let Some(semi) = proof.rfind("; ") {
            proof[semi + 2..].trim_start().to_owned()
        } else {
            let label = if proof == "None" || proof.starts_with("None ") { "call=none" } else { "call=<omitted>" };
            writeln!(out, "{prefix}{label} ... (--verbose for raw detail)")?;
            return Ok(None);
        };
        let label = if proof == "None" || proof.starts_with("None ") { "call=none" } else { "call=<omitted>" };
        write!(out, "{prefix}{label}")?;
        return Ok(Some(tail));
    }
    writeln!(out, "{prefix}call={proof}")?;
    Ok(None)
}

fn write_values(out: &mut impl Write, names: &Names<'_>, f: &PublishedSummary, verbose: bool) -> io::Result<()> {
    if let Some(c) = &f.joined().caller_ranges {
        writeln!(out,"  CallerRanges: sites={} callers_closed={} ({})", c.sites,c.callers_closed,
            if c.callers_closed { "closed image" } else { "observed_callers_only" })?;
    }
    if let Some(r) = &f.transfers().return_range {
        writeln!(out,"  ReturnRange: {} scalar result lanes, link_mode={:?}",r.registers.len(),r.link_mode)?;
    }
    if f.local().unmodeled {
        let place = if f.local().unmodeled_here { "this body holds" } else { "a body this one calls, directly or below, holds" };
        writeln!(out, "  {place} an instruction the lifter does not model (present in the analyzed code; not a proof that it executes): \
            its effects and what follows it are not in this row, which lists no preserved register and no return value, \
            and no register is proved kept across a call to this function")?;
    }
    if f.joined().declared_here {
        writeln!(out, "  declared-contract: this function is analyzed as the body its project declares in place of the \
            instructions at its entry; the row describes that body, an assumption nothing checks against the image")?;
    } else if f.machine().declared {
        writeln!(out, "  declared-contract: a function this one calls, directly or below, is analyzed as a body its project \
            declares; what this row says across such a call (kept registers, stack position, return values and origins, out-writes, \
            memory effects) holds only if those declarations do")?;
    }
    if f.joined().declared_callers {
        writeln!(out, "  known-caller evidence below (caller-dead outputs, caller arguments) was observed in rows that rest \
            on a declared body")?;
    }
    if f.joined().proved_receipt_here {
        writeln!(out, "  proved-receipt: analysis of this function uses a receipt proved against its lifted code")?;
    } else if f.local().proved_receipt {
        writeln!(out, "  proved-receipt: analysis uses a receipt proved against the lifted code of a callee, directly or below")?;
    }
    if f.joined().proved_receipt_callers {
        writeln!(out, "  known-caller evidence below (caller-dead outputs, caller arguments) was observed in proved-receipt rows")?;
    }
    if !f.transfers().returns.is_empty() {
        // A mode-fixed return is closed only for calls that establish its bit.
        let scope = f.transfers().returns_mode.map_or_else(|| "for any caller".to_owned(), |bit| {
            format!("only for calls whose link write establishes mode bit {}", u8::from(bit))
        });
        writeln!(out, "  return values (proved at every modeled return, {scope}):")?;
        for fact in &f.transfers().returns {
            write!(out, "    ")?;
            write_fact(out, names, fact)?;
            writeln!(out)?;
        }
    }
    if !f.transfers().return_origins.is_empty() {
        writeln!(out, "  return origins (proved at every modeled return, for any caller; where the returned address \
            points, relative to this function's entry state):")?;
        for origin in &f.transfers().return_origins {
            let one = origin.places.len() == 1;
            write!(out, "    {} points at{}", names.register(origin.register), if one { " " } else { " one of:" })?;
            for place in &origin.places {
                if !one { write!(out, "\n      ")?; }
                write_place(out, names, place)?;
            }
            writeln!(out)?;
        }
    }
    if !f.transfers().return_remainders.is_empty() {
        writeln!(out, "  return remainder claims:")?;
        for remainder in &f.transfers().return_remainders {
            write!(out, "    exit({}) <u entry({})", names.register(remainder.register), names.register(remainder.divisor))?;
            if let Some(scoped) = &remainder.scoped {
                writeln!(out, " ({scoped})")?;
            } else {
                writeln!(out, " when the entry divisor is nonzero (legacy; width and basis unavailable)")?;
            }
        }
    }
    if !f.transfers().remainder_uses.is_empty() {
        writeln!(out, "  scoped remainder claims discharged at calls:")?;
        for site in &f.transfers().remainder_uses {
            let claim = &site.claim;
            write!(out, "    block {} -> {}: exit({}) <u entry({}) ({})",
                site.block, site.callee, names.register(claim.register), names.register(claim.divisor), claim.scoped)?;
            if let Some(id) = site.divisor_value { write!(out, "; pre-call divisor SSA %{id}")?; }
            writeln!(out)?;
        }
    }
    if !f.out_writes().is_empty() {
        let scope = f.local().effects_mode.map_or_else(|| "for any caller".to_owned(), |mode| {
            format!("only for calls whose link write establishes mode bit {}", u8::from(mode.bit))
        });
        let contract = if f.machine().effects.guarded { "; under the private-stack value contract" } else { "" };
        writeln!(out, "  out-writes (proved at every modeled return, {scope}{contract}; each where its address is a multiple \
                       of its size in plain RAM, one address per byte keeping what is written):")?;
        for field in f.out_writes() {
            let base = if field.return_min_bytes.is_some() { "return" } else { "entry" };
            write!(out, "    [{base} {} {}]:bv{} {}", names.register(field.register), Offset(i128::from(field.offset)),
                field.bits, if field.big_endian { "be" } else { "le" })?;
            if field.return_min_bytes.is_some() { write!(out, " (non-null result only)")?; }
            if let Some(value) = &field.value { write_bound(out, value)?; }
            if let Some(table) = field.dispatch_table {
                write!(out, " = linked-library table {}", names.address(table, true))?;
            }
            if !field.places.is_empty() {
                write!(out, " points at{} ", if field.places.len() == 1 { "" } else { " one of" })?;
                for (i, place) in field.places.iter().enumerate() {
                    if i != 0 { write!(out, "; ")?; }
                    write_place(out, names, place)?;
                }
            }
            writeln!(out)?;
        }
    }
    if !f.local().linked_initializers.is_empty() {
        writeln!(out, "  linked-library object initializers (callee out-writes at call sites):")?;
        for field in &f.local().linked_initializers {
            writeln!(out, "    bb{} [argument {} {}] = table {} ({})", field.block, names.register(field.register),
                Offset(i128::from(field.offset)), names.address(field.table, true),
                if field.placed { "placed" } else { "receiver unplaced" })?;
        }
    }
    if f.joined().caller_arguments.is_empty() {
        return Ok(());
    }
    let unknown = if f.joined().unknown_callers { "; unknown callers possible" } else { "" };
    let missing = if f.joined().caller_arguments_incomplete { "; some known callers were not analyzed or transfer through computed targets" } else { "" };
    writeln!(out, "  known-caller arguments (among known direct callers only{unknown}{missing}; \
        register contents at the call, not all are real arguments):")?;
    let labels = names.object_labels();
    let rank = |register| {
        let register = ir_core::ast::RegId(register);
        match names.abi {
            Some(abi) if abi.is_arg_register(register) => 0,
            Some(abi) if abi.callee_saved.contains(&register) => 2,
            _ => 1,
        }
    };
    let arguments = (0..=2).flat_map(|group| f.joined().caller_arguments.iter().filter(move |arg| rank(arg.register) == group));
    let mut no_bound_groups: BTreeMap<(u32, u32), Vec<String>> = BTreeMap::new();
    for argument in arguments {
        if !verbose
            && argument.value.is_none()
            && argument.constants.is_empty()
            && argument.origins.is_empty()
            && !argument.constants_truncated
            && !argument.origins_truncated
        {
            no_bound_groups
                .entry((argument.sites, argument.nonconstant_sites))
                .or_default()
                .push(names.register(argument.register).to_string());
            continue;
        }
        write!(out, "    {} at {}:", names.register(argument.register), Count(argument.sites as usize, "site"))?;
        // A complete constant list already is the joined value.
        let listed = argument.nonconstant_sites == 0 && !argument.constants_truncated;
        let bound = match &argument.value {
            Some(fact) if !listed => {
                write!(out, " joined ")?;
                write_fact(out, names, fact)?;
                true
            }
            Some(_) => false,
            None => {
                write!(out, " no joined bound")?;
                true
            }
        };
        if !argument.constants.is_empty() {
            let values: Vec<_> = argument.constants.iter().map(|value| format!("{value:#x}")).collect();
            write!(out, "{} constants {{{}{}}}", if bound { ";" } else { "" }, values.join(", "),
                if argument.constants_truncated { ", …" } else { "" })?;
        }
        if argument.nonconstant_sites != 0 {
            write!(out, " ({} of them not one constant)", argument.nonconstant_sites)?;
        }
        writeln!(out)?;
        for origin in &argument.origins {
            // A displacement added inside a sign-extended word is not one added to the full register.
            let offset = fmt::from_fn(|out| {
                write!(out, "{}", Offset(i128::from(origin.offset)))?;
                if origin.word != 0 { write!(out, " added in the low {} bits and sign-extended", origin.word)?; }
                Ok(())
            });
            write!(out, "      ")?;
            match origin.kind {
                OriginKind::LoadedWord => write!(out, "the word loaded from {} {offset}", labels.address(origin.base))?,
                OriginKind::GlobalElement => write!(out, "element of {} {offset} stride {}", labels.address(origin.base), origin.stride)?,
                OriginKind::CellElement => write!(out, "element of the pointee loaded from {} {offset} stride {}",
                    labels.address(origin.base), origin.stride)?,
                OriginKind::CallerParameter => write!(out, "the caller's entry {} {offset}", names.register(origin.register))?,
                OriginKind::CallerFrame => write!(out, "a constant distance from the caller's entry stack pointer")?,
            }
            if let Some((lo, hi)) = origin.bounds {
                write!(out, " index {lo}..={hi}")?;
            }
            writeln!(out, " ({} site{})", origin.sites, if origin.sites == 1 { "" } else { "s" })?;
        }
        if argument.origins_truncated {
            writeln!(out, "      … further origins omitted")?;
        }
    }
    for ((sites, nonconstant), regs) in no_bound_groups {
        if regs.len() == 1 {
            write!(out, "    {} at {}: no joined bound", regs[0], Count(sites as usize, "site"))?;
            if nonconstant != 0 { write!(out, " ({nonconstant} of them not one constant)")?; }
            writeln!(out)?;
        } else {
            write!(out, "    {} registers ({}): no joined bound ({} each", regs.len(), regs.join(", "), Count(sites as usize, "site"))?;
            if nonconstant != 0 { write!(out, ", {nonconstant} nonconstant")?; }
            writeln!(out, ")")?;
        }
    }
    Ok(())
}

impl Index {
    /// Case-insensitive substring search over raw and qualified function names
    /// and object labels. Only the raw name is used in the stable identifier.
    pub(super) fn find(&self, names: &Names<'_>, pattern: &str, json: bool, out: &mut impl Write) -> io::Result<()> {
        let needle = pattern.to_lowercase();
        let rtti_truncated = self.header.semantic_contract.assumptions.rtti_catalog_truncated;
        let hit = |name: &str| name.to_lowercase().contains(&needle);
        let functions = names.callee_view();
        let mut entries = BTreeMap::new();
        let search = |name: &str| {
            let alias = super::symbol::qualified(name).map(|name| name.join("::"));
            (hit(name) || alias.as_deref().is_some_and(hit), alias)
        };
        for f in &self.functions {
            let (matches, alias) = search(&f.name);
            if matches || names.function(f.entry).is_some_and(hit)
                || names.sidecar.and_then(|o| o.function(f.entry)).and_then(|n| n.name_str()).is_some_and(hit)
            {
                entries.insert(f.entry, (Some(f.name.as_str()), alias));
            }
        }
        for pc in names.function_entries().filter(|&pc| names.function(pc).is_some_and(hit)) {
            entries.entry(pc).or_default();
        }
        for (key, note) in names.sidecar.into_iter().flat_map(|o| &o.functions) {
            if note.name_str().is_some_and(hit)
                && let Some(pc) = crate::overlay::parse_pc(key)
            {
                entries.entry(pc).or_default();
            }
        }
        for (name, pc) in self.aliases() {
            if entries.contains_key(&pc) { continue; }
            let (matches, alias) = search(name);
            if matches { entries.insert(pc, (Some(name), alias)); }
        }
        let mut objects = BTreeSet::new();
        for object in &self.objects {
            let (matches, alias) = search(&object.name);
            if matches {
                let origin = object.provenance.map_or("image", crate::ObjectProvenance::label);
                objects.insert((object.base, object.size, object.name.as_str(), origin, object.provenance, alias));
            }
        }
        for annotations in names.overlay.into_iter().chain([names.stored]) {
            for (base, kind, name, what) in annotations.objects.iter().map(|o| (o.base, o.kind, &o.name, "object"))
                .chain(annotations.structs.iter().map(|o| (o.base, o.kind, &o.name, "struct")))
            {
                if hit(name) {
                    let label = match (kind, what) {
                        (ObjectKind::Global, "object") => "human global",
                        (ObjectKind::Cell, "object") => "human pointer-cell",
                        (ObjectKind::Global, _) => "human struct",
                        (ObjectKind::Cell, _) => "human cell struct",
                    };
                    objects.insert((base, 0, name.as_str(), label, None, None));
                }
            }
        }
        let overlay_objects = names.sidecar.into_iter().flat_map(|o| &o.globals).filter_map(|(key, note)| {
            let name = note.name.as_ref().filter(|n| hit(&n.value))?;
            Some((crate::overlay::parse_address(key)?, name.value.as_str(), name.provenance))
        });
        if json {
            let functions: Vec<_> = entries.iter().map(|(&pc, (name, alias))| {
                let f = functions.get(pc);
                let display = super::FunctionLabel(names, f.map(|f| f.name.as_str()).or(*name), pc);
                let mut row = serde_json::json!({
                    "id": pc.to_string(), "display": display.to_string(), "entry": pc,
                    "name": name.or_else(|| names.function(pc)),
                    "demangled": alias, "indexed": f.is_some(),
                });
                if let Some(note) = names.sidecar.and_then(|o| o.function(pc)) {
                    row["overlay"] = serde_json::json!(note);
                }
                row
            }).collect();
            let objects: Vec<_> = objects.iter().map(|(base, size, name, origin, provenance, alias)| {
                serde_json::json!({"base": base, "size": size, "id": name, "name": name, "origin": origin,
                    "display": alias.as_deref().unwrap_or(name), "demangled": alias, "provenance": provenance})
            }).chain(overlay_objects.map(|(base, name, provenance)| serde_json::json!({
                "base": base, "id": name, "name": name, "display": name,
                "origin": format!("overlay:{provenance}"), "provenance": provenance,
            }))).collect();
            serde_json::to_writer(&mut *out, &serde_json::json!({
                "pattern": pattern, "functions": functions, "objects": objects, "rtti_truncated": rtti_truncated,
            })).map_err(io::Error::other)?;
            return writeln!(out);
        }
        writeln!(out, "Matches for {pattern:?} (case-insensitive): {} functions, {} objects",
            entries.len(), objects.len() + overlay_objects.clone().count())?;
        if rtti_truncated { writeln!(out, "  {}", crate::whole::rtti::TRUNCATED_NOTE)?; }
        for (pc, (name, alias)) in entries {
            let f = functions.get(pc);
            let indexed = f.map(|f| f.name.as_str());
            write!(out, "  function {}", super::FunctionLabel(names, indexed.or(name), pc))?;
            if let Some(name) = name.filter(|name| indexed.is_some() && Some(*name) != indexed) {
                let local = self.function_aliases.binary_search_by(|(alias, entry)| (alias.as_str(), *entry).cmp(&(name, pc))).is_ok();
                write!(out, " ({} {name})", if local { "alias" } else { "export" })?;
            }
            if let Some(alias) = alias { write!(out, " ({alias})")?; }
            match f {
                Some(f) => writeln!(out, " [{}]", tags(f))?,
                None => writeln!(out, " [no indexed body]")?,
            }
        }
        for (base, size, name, origin, _, alias) in objects {
            write!(out, "  object {base:#x}")?;
            if size != 0 { write!(out, "+{size:#x}")?; }
            write!(out, " {name}")?;
            if let Some(alias) = alias { write!(out, " ({alias})")?; }
            writeln!(out, " [{origin}]")?;
        }
        for (base, name, provenance) in overlay_objects {
            writeln!(out, "  object {base:#x} {name} [overlay:{provenance}]")?;
        }
        Ok(())
    }

    /// The stored row of one function as one JSON object, with the schema
    /// version of the snapshot it was read from (zero: built in memory).
    pub(super) fn function_json(&self, names: &Names<'_>, target: &str, out: &mut impl Write) -> io::Result<()> {
        let functions = names.callee_view();
        let entry = self.select_function(names, target, functions).map_err(io::Error::other)?;
        if let Some(overlay) = names.sidecar {
            let f = functions.get(entry).ok_or_else(|| io::Error::other(format!("{entry}: no indexed body")))?;
            let notes: Vec<_> = overlay.sites_for(entry).collect();
            let row = serde_json::json!({ "version": self.version, "function": f, "overlay": overlay.function(entry),
                "overlay_sites": notes });
            serde_json::to_writer_pretty(&mut *out, &row).map_err(io::Error::other)?;
            return writeln!(out);
        }
        self.render_function_json(entry, functions.get(entry), out)
    }

    pub(super) fn render_function_json(&self, entry: Pc, f: Option<&PublishedSummary>, out: &mut impl Write) -> io::Result<()> {
        let f = f.ok_or_else(|| io::Error::other(format!("{entry}: no indexed body")))?;
        let row = serde_json::json!({ "version": self.version, "function": f });
        serde_json::to_writer_pretty(&mut *out, &row).map_err(io::Error::other)?;
        writeln!(out)
    }

    /// Everything the snapshot records for one function, without relifting.
    pub(super) fn describe_function(&self, names: &Names<'_>, target: &str, verbose: bool, out: &mut impl Write) -> io::Result<()> {
        let functions = names.callee_view();
        let entry = self.select_function(names, target, functions).map_err(io::Error::other)?;
        let Some(f) = functions.get(entry) else {
            let called = self.functions.iter().any(|g| g.joined().calls.iter().any(|edge| edge.target == entry && is_call(edge)));
            return Self::render_missing_function(names, entry, called, names.linked_entry(entry), out);
        };
        self.render_function(names, f, |pc| functions.get(pc).map(|f| f.name.as_str()), verbose, out)
    }

    pub(super) fn render_missing_function(
        names: &Names<'_>, entry: Pc, called: bool, linked: bool, out: &mut impl Write,
    ) -> io::Result<()> {
        let what = if called { ": referenced as a call target," } else { ":" };
        writeln!(out, "Function {}{what} no indexed body", names.target(None, entry, linked))
    }

    pub(super) fn render_function<'a>(
        &self, names: &Names<'_>, f: &PublishedSummary, name_at: impl Fn(Pc) -> Option<&'a str>, verbose: bool, out: &mut impl Write,
    ) -> io::Result<()> {
        writeln!(out, "Function {} [{}]", FnName(names, Some(f), f.entry), tags(f))?;
        if let Some(overlay) = names.sidecar {
            if let Some(note) = overlay.function(f.entry) {
                if let Some(comment) = &note.comment { writeln!(out, "  [overlay:{}] {:?}", comment.provenance, comment.value)?; }
                for (register, name) in &note.param_names {
                    writeln!(out, "  parameter {register}: {} [overlay:{}]", name.value, name.provenance)?;
                }
            }
            for (pc, _) in overlay.sites_for(f.entry) {
                writeln!(out, "  site {pc}{}", names.site_label(f.entry, Some(pc)))?;
            }
        }
        if f.local().mxcsr_guard_sites != 0 {
            writeln!(out, "  MXCSR-control guards: {} sites (--assume-default-mxcsr under the default-control precondition)", f.local().mxcsr_guard_sites)?;
        }
        let call_count = f.joined().calls.iter().filter(|e| is_call(e)).count();
        if verbose {
            writeln!(out, "  blocks {}, ops {}; machine returns {}", f.blocks, f.ops, f.local().machine_returns)?;
        } else {
            writeln!(out, "  blocks {}, ops {}; calls {call_count}, transfers {}; machine returns {}",
                f.blocks, f.ops, f.joined().calls.len(), f.local().machine_returns)?;
        }
        if !f.local().machine_return_sites.is_empty() {
            writeln!(out, "  machine-return sites: {}", f.local().machine_return_sites.iter().map(Pc::to_string).collect::<Vec<_>>().join(" "))?;
        }
        if let Some(failure) = f.failure() {
            writeln!(out, "  failure: {failure}")?;
        }
        let mut render_ports = |label: &str, regs: &[u16], types: &BTreeMap<u16, crate::PortType>, keep: &dyn Fn(u16) -> bool| -> io::Result<()> {
            if !verbose {
                write!(out, "  {label}: ")?;
                let mut seen = BTreeSet::new();
                let mut sep = "";
                for reg in regs.iter().copied().filter(|&reg| keep(reg)) {
                    seen.insert(reg);
                    if let Some(ty) = types.get(&reg) {
                        write!(out, "{sep}{}: {ty}", names.register(reg))?;
                    } else {
                        write!(out, "{sep}{}", names.register(reg))?;
                    }
                    sep = ", ";
                }
                for (&reg, ty) in types.iter().filter(|&(&reg, _)| keep(reg) && !seen.contains(&reg)) {
                    write!(out, "{sep}{}: {ty}", names.register(reg))?;
                    sep = ", ";
                }
                if sep.is_empty() { write!(out, "none")?; }
                return writeln!(out);
            }
            let list = fmt::from_fn(|out| {
                let mut separator = "";
                for reg in regs.iter().copied().filter(|&reg| keep(reg)) {
                    write!(out, "{separator}{}", names.register(reg))?;
                    separator = ", ";
                }
                Ok(())
            });
            write!(out, "  {label} [{list}] {{")?;
            let mut separator = "";
            for (&reg, ty) in types.iter().filter(|&(&reg, _)| keep(reg)) {
                write!(out, "{separator}{}: {ty}", names.register(reg))?;
                separator = "; ";
            }
            writeln!(out, "}}")
        };
        let input = |reg| names.abi.is_none_or(|abi| abi.is_arg_register(ir_core::ast::RegId(reg)));
        let output = |reg| names.abi.is_none_or(|abi| abi.is_result_register(ir_core::ast::RegId(reg)));
        render_ports("inputs", &f.local().inputs, &f.local().input_types, &input)?;
        render_ports("outputs", &f.local().outputs, &f.local().output_types, &output)?;
        if f.local().inputs.iter().any(|&reg| !input(reg)) {
            render_ports("other register live-ins", &f.local().inputs, &f.local().input_types, &|reg| !input(reg))?;
        }
        if f.local().outputs.iter().any(|&reg| !output(reg)) {
            render_ports("other register writes", &f.local().outputs, &f.local().output_types, &|reg| !output(reg))?;
        }
        writeln!(out, "  preserved {}; must-write {}", RegisterList(names, &f.transfers().preserved), RegisterList(names, &f.transfers().must_write_regs))?;
        let scope = if f.joined().unknown_callers { "known callers only; unknown callers possible" } else { "recorded callers" };
        writeln!(out, "  caller-dead outputs ({scope}): {}", RegisterList(names, &f.joined().caller_dead))?;
        write_values(out, names, f, verbose)?;
        if f.joined().declared_here {
            let label = format!("{}{}: ", crate::whole::DECLARED_BODY_PREFIX, f.entry);
            if let Some(evidence) = self.header.contracts.iter().find_map(|contract| contract.strip_prefix(label.as_str())) {
                writeln!(out, "  declared by the project, as evidence: {evidence}")?;
            }
        }
        let effects: Vec<_> = flags(f).collect();
        writeln!(out, "  effects: {}", if effects.is_empty() { "none flagged".into() } else { effects.join(", ") })?;
        write_causes(out, f)?;
        write_regular_accesses(out, names, f, usize::MAX)?;
        if f.machine().effects.guarded {
            writeln!(out, "    guarded-effects: the memory effects use a callee summary for a proved call-site interval \
                           or a callee out-write reloaded from a private frame slot \
                           under the private-stack value contract; registers and return values do not")?;
        }
        if f.machine().effects.range_specialized {
            writeln!(out, "    range-specialized-effects: {}", crate::RANGE_SPECIALIZED_SCOPE)?;
        }
        for s in &f.joined().receiver_stamps {
            writeln!(out, "  observed object layout: r{} ({}) {:+} code-pointer-table={} store={} (conditional)",
                s.register, f.local().input_types[&s.register], s.offset, names.address(s.table, false), s.store)?;
        }
        if !f.local().shapes.is_empty() {
            writeln!(out, "  shapes ({}):", f.local().shapes.len())?;
            for (idx, shape) in f.local().shapes.iter().enumerate() {
                writeln!(out, "    {}", shape.display_hex(crate::ShapeRef(idx as u32)))?;
            }
        }
        let marked = f.local().accesses.iter().filter(|access| access.guarded).count();
        if marked != 0 {
            writeln!(out, "  local accesses ({}; {marked} marked [guarded] rest on a callee out-write reloaded from a private \
                frame slot and hold under the private-stack value contract):", f.local().accesses.len())?;
        } else {
            writeln!(out, "  local accesses ({}):", f.local().accesses.len())?;
        }
        if verbose {
            for access in &f.local().accesses {
                write_access(out, names, access)?;
            }
        } else {
            let mut grouped: BTreeMap<(String, bool), Vec<Option<Pc>>> = BTreeMap::new();
            for access in &f.local().accesses {
                let mut geom = Vec::new();
                write_geometry(&mut geom, names, access)?;
                let geom = String::from_utf8(geom).map_err(io::Error::other)?;
                grouped.entry((geom, access.guarded)).or_default().push(access.source);
            }
            for ((geom, guarded), pcs) in grouped {
                write!(out, "{geom}")?;
                if guarded { write!(out, " [guarded]")?; }
                if pcs.len() == 1 {
                    if let Some(pc) = pcs[0] { write!(out, " @{pc}")?; }
                } else {
                    write!(out, " ×{}", pcs.len())?;
                    let mut samples = Vec::new();
                    for pc in pcs.iter().flatten() {
                        if !samples.contains(pc) {
                            samples.push(*pc);
                            if samples.len() == 2 { break; }
                        }
                    }
                    if !samples.is_empty() {
                        let text: Vec<_> = samples.iter().map(Pc::to_string).collect();
                        write!(out, " (e.g. {})", text.join(", "))?;
                    }
                }
                writeln!(out)?;
            }
        }
        writeln!(out, "  delegated accesses (via_call; callee sites, not local operations) ({}){}:",
            f.local().delegated_accesses.len(), if f.delegation_truncated() { " [truncated subset]" } else { "" })?;
        for d in &f.local().delegated_accesses {
            let a = &d.access;
            let via = fmt::from_fn(|out| write!(out, " via {} leaf {}",
                super::FunctionLabel(names, name_at(d.callee), d.callee),
                super::FunctionLabel(names, name_at(d.leaf), d.leaf)));
            if a.cell && a.stride == 0 && crate::native(&a.arithmetic) {
                write!(out, "    {} pointer-cell {:#x}:bv{} field {} bv{}{via}",
                    if a.write { "W" } else { "R" }, a.base, a.cell_width.unwrap_or(a.address_bits),
                    Offset(i128::from(a.offset)), a.width)?;
                if a.cell_width.is_some_and(|width| width != a.address_bits) {
                    write!(out, " (address arithmetic bv{})", a.address_bits)?;
                }
            } else {
                write_geometry(out, names, a)?;
                write!(out, "{via}")?;
            }
            if let Some(pc) = d.leaf_source {
                write!(out, " @{pc}")?;
            }
            if let Some(pc) = a.source {
                write!(out, " (call @{pc})")?;
            }
            writeln!(out)?;
        }
        let mut calls: Vec<_> = f.joined().calls.iter().collect();
        calls.sort_unstable();
        if verbose {
            writeln!(out, "  transfers ({}):", calls.len())?;
            for edge in calls {
                write!(out, "    {} -> {} at {}", edge_label(edge),
                    names.target(name_at(edge.target), edge.target, edge.kind == crate::EdgeKind::IndirectLinked), edge.source)?;
                super::write_conditional_edge_abi(f, edge, out)?;
                if is_call(edge) {
                    write!(out, " continuation-reads={}", Reads(names, &edge.reads))?;
                }
                if super::is_indirect(edge) {
                    let mut slots = f.joined().indirect_sites.iter().flatten()
                        .filter(|site| site.source == Some(edge.source) && site.targets.contains(&edge.target))
                        .filter_map(|site| site.evidence.slot);
                    if let Some(slot) = slots.next() && slots.all(|other| other == slot) {
                        write!(out, " {slot}")?;
                    }
                }
                if !f.machine().declared && super::edge_declared(f, edge) {
                    write!(out, "{}", super::DECLARED_MARK)?;
                }
                if !f.local().proved_receipt && super::edge_proved_receipt(f, edge) {
                    write!(out, "{}", super::PROVED_RECEIPT_MARK)?;
                }
                writeln!(out)?;
            }
        } else {
            #[derive(Eq, Ord, PartialEq, PartialOrd)]
            enum ReadsClass { NonCall, Unknown, Empty, Present }
            #[derive(Eq, Ord, PartialEq, PartialOrd)]
            enum SlotKey { None, Single(String), Ambiguous(Pc) }
            type GroupKey = (crate::EdgeKind, Pc, String, String, String, SlotKey, bool, bool, ReadsClass);
            type TransferGroupValue = (Vec<Pc>, Option<(usize, usize)>);
            let mut groups: BTreeMap<GroupKey, TransferGroupValue> = BTreeMap::new();
            for edge in &calls {
                let target_text = names.target(name_at(edge.target), edge.target, edge.kind == crate::EdgeKind::IndirectLinked).to_string();
                let mut qual_buf = Vec::new();
                super::write_conditional_edge_abi(f, edge, &mut qual_buf)?;
                let qualifier = String::from_utf8(qual_buf).map_err(io::Error::other)?;
                let full_conditions: BTreeSet<String> = super::edge_sites(f, edge)
                    .map(|site| format!("{:?}", site.evidence.conditions))
                    .collect();
                let full_conditions = full_conditions.into_iter().collect::<Vec<_>>().join("|");
                let slot_key = if super::is_indirect(edge) {
                    let mut slots = f.joined().indirect_sites.iter().flatten()
                        .filter(|site| site.source == Some(edge.source) && site.targets.contains(&edge.target))
                        .filter_map(|site| site.evidence.slot);
                    if let Some(slot) = slots.next() {
                        if slots.all(|other| other == slot) {
                            SlotKey::Single(slot.to_string())
                        } else {
                            // Conflicting slot evidence stays ungrouped with this source edge.
                            SlotKey::Ambiguous(edge.source)
                        }
                    } else {
                        SlotKey::None
                    }
                } else {
                    SlotKey::None
                };
                let declared = !f.machine().declared && super::edge_declared(f, edge);
                let receipt = !f.local().proved_receipt && super::edge_proved_receipt(f, edge);
                let (reads_class, read_len) = if !is_call(edge) {
                    (ReadsClass::NonCall, None)
                } else {
                    match edge.reads.as_deref() {
                        None => (ReadsClass::Unknown, None),
                        Some([]) => (ReadsClass::Empty, None),
                        Some(list) => (ReadsClass::Present, Some(list.len())),
                    }
                };
                let key = (edge.kind, edge.target, target_text, qualifier, full_conditions, slot_key, declared, receipt, reads_class);
                let entry = groups.entry(key).or_insert_with(|| (Vec::new(), None));
                entry.0.push(edge.source);
                if let Some(len) = read_len {
                    entry.1 = Some(entry.1.map_or((len, len), |(lo, hi)| (lo.min(len), hi.max(len))));
                }
            }
            writeln!(out, "  transfers ({} groups / {} edges; {} calls; --verbose for all sites):",
                groups.len(), calls.len(), call_count)?;
            let mut ordered: Vec<_> = groups.into_iter().collect();
            ordered.sort_by(|a, b| b.1.0.len().cmp(&a.1.0.len()).then_with(|| a.0.cmp(&b.0)));
            // Fold only single-site rows that share the EXACT same transfer kind, site,
            // qualifier, full conditions, slot/vptr, provenance flags, and read class/range.
            type SiteKey = (crate::EdgeKind, Pc, String, String, SlotKey, bool, bool, ReadsClass, Option<(usize, usize)>);
            let mut single_groups: BTreeMap<SiteKey, Vec<String>> = BTreeMap::new();
            for ((kind, _target_pc, target, qualifier, full_conditions, slot_key, declared, receipt, reads_class), (pcs, read_range)) in ordered {
                if pcs.len() == 1 && !matches!(slot_key, SlotKey::Ambiguous(_)) {
                    single_groups
                        .entry((kind, pcs[0], qualifier, full_conditions, slot_key, declared, receipt, reads_class, read_range))
                        .or_default()
                        .push(target);
                } else {
                    write!(out, "    {} -> {target}", edge_kind_label(kind))?;
                    let mut samples = Vec::new();
                    for pc in &pcs {
                        if !samples.contains(pc) {
                            samples.push(*pc);
                            if samples.len() == 2 { break; }
                        }
                    }
                    let text: Vec<_> = samples.iter().map(Pc::to_string).collect();
                    write!(out, " ×{} (e.g. {})", pcs.len(), text.join(", "))?;
                    write!(out, "{qualifier}")?;
                    match reads_class {
                        ReadsClass::NonCall => {}
                        ReadsClass::Unknown => write!(out, " continuation-reads=unknown")?,
                        ReadsClass::Empty => write!(out, " continuation-reads=[]")?,
                        ReadsClass::Present => {
                            let (lo, hi) = read_range.expect("present range");
                            if lo == hi {
                                let unit = if lo == 1 { "reg" } else { "regs" };
                                write!(out, " continuation-reads=[{lo} {unit}]")?;
                            } else {
                                write!(out, " continuation-reads=[{lo}..={hi} regs]")?;
                            }
                        }
                    }
                    if let SlotKey::Single(slot) = slot_key {
                        write!(out, " {slot}")?;
                    }
                    if declared { write!(out, "{}", super::DECLARED_MARK)?; }
                    if receipt { write!(out, "{}", super::PROVED_RECEIPT_MARK)?; }
                    writeln!(out)?;
                }
            }
            for ((kind, pc, qualifier, _full_conditions, slot_key, declared, receipt, reads_class, read_range), targets) in single_groups {
                if targets.len() == 1 {
                    write!(out, "    {} -> {} at {pc}", edge_kind_label(kind), targets[0])?;
                } else {
                    write!(out, "    {} -> [{}] at {pc}", edge_kind_label(kind), targets.join(", "))?;
                }
                write!(out, "{qualifier}")?;
                match reads_class {
                    ReadsClass::NonCall => {}
                    ReadsClass::Unknown => write!(out, " continuation-reads=unknown")?,
                    ReadsClass::Empty => write!(out, " continuation-reads=[]")?,
                    ReadsClass::Present => {
                        let (lo, hi) = read_range.expect("present range");
                        if lo == hi {
                            let unit = if lo == 1 { "reg" } else { "regs" };
                            write!(out, " continuation-reads=[{lo} {unit}]")?;
                        } else {
                            write!(out, " continuation-reads=[{lo}..={hi} regs]")?;
                        }
                    }
                }
                if let SlotKey::Single(slot) = slot_key {
                    write!(out, " {slot}")?;
                }
                if declared { write!(out, "{}", super::DECLARED_MARK)?; }
                if receipt { write!(out, "{}", super::PROVED_RECEIPT_MARK)?; }
                writeln!(out)?;
            }
        }
        for site in f.joined().indirect_sites.iter().flatten().filter(|s| !s.evidence.full_writer_inventory()) {
            write!(out, "    {:?} evidence", site.kind)?;
            if let Some(block) = site.block { write!(out, " bb{block}")?; }
            if let Some(pc) = site.source { write!(out, " @{pc}")?; }
            site.evidence.write_limits(out)?;
            writeln!(out)?;
        }
        writeln!(out, "  diagnostics ({}):", f.diagnostics().len() + f.joined().flow_losses.len())?;
        if verbose {
            for diagnostic in f.diagnostics() {
                write!(out, "    ")?;
                write_diagnostic(out, names, f, diagnostic)?;
            }
        } else {
            let mut rendered_diags = Vec::with_capacity(f.diagnostics().len());
            let mut tail_counts = BTreeMap::<String, usize>::new();
            for diagnostic in f.diagnostics() {
                let mut buf = Vec::new();
                let tail = write_diagnostic_compact_parts(&mut buf, names, f, diagnostic)?;
                if let Some(ref t) = tail {
                    *tail_counts.entry(t.clone()).or_default() += 1;
                }
                rendered_diags.push((buf, tail));
            }
            let mut legends = Vec::new();
            let mut legend_ids = BTreeMap::<String, usize>::new();
            let suffix = " (--verbose for raw detail)";
            for (tail, count) in tail_counts {
                let id = legends.len();
                let ref_len = format!(" [P{id}]").len();
                let without = count * (1 + tail.len() + suffix.len());
                let with = count * ref_len + format!("    [P{id}] {tail}{suffix}\n").len();
                if count >= 2 && with < without {
                    legend_ids.insert(tail.clone(), id);
                    legends.push(tail);
                }
            }
            for (buf, tail) in rendered_diags {
                write!(out, "    ")?;
                out.write_all(&buf)?;
                if let Some(t) = tail {
                    if let Some(&id) = legend_ids.get(&t) {
                        writeln!(out, " [P{id}]")?;
                    } else {
                        writeln!(out, " {t} (--verbose for raw detail)")?;
                    }
                }
            }
            for (id, tail) in legends.iter().enumerate() {
                writeln!(out, "    [P{id}] {tail} (--verbose for raw detail)")?;
            }
        }
        for loss in &f.joined().flow_losses {
            let kind = serde_json::to_value(loss.kind)?;
            let blocker = serde_json::to_value(loss.blocker)?;
            write!(out, "    value-flow-open kind={} blocker={}", kind.as_str().expect("site kind"), blocker.as_str().expect("blocker"))?;
            if let Some(source) = loss.source { write!(out, " source={source}")?; }
            if let Some(block) = loss.block { write!(out, " block={block}")?; }
            if let Some(tag) = &loss.budget { write!(out, " budget={tag}")?; }
            write!(out, " owner=")?;
            super::open_breakdown::by_loss::write_frontier(out, loss, Some(names.contract))?;
            writeln!(out)?;
        }
        Ok(())
    }

    /// Non-analyzed functions grouped by typed outcome and reason, largest group first.
    /// Samples per bucket are bounded by `limit` (pass `usize::MAX` for `--all-witnesses`).
    pub(super) fn failures(
        &self,
        names: &Names<'_>,
        json: bool,
        limit: usize,
        out: &mut impl Write,
    ) -> io::Result<()> {
        use crate::summary::FunctionOutcome;
        let mut counts = BTreeMap::<FunctionOutcome, usize>::new();
        let mut groups = BTreeMap::<(FunctionOutcome, &str), Vec<&PublishedSummary>>::new();
        for f in &self.functions {
            let outcome = f.outcome();
            *counts.entry(outcome).or_default() += 1;
            if let Some(failure) = f.failure() {
                groups.entry((outcome, failure)).or_default().push(f);
            }
        }
        let non_analyzed: usize = groups.values().map(Vec::len).sum();
        let mut groups: Vec<_> = groups.into_iter().collect();
        groups.sort_by(|((oa, ra), x), ((ob, rb), y)| {
            oa.cmp(ob).then_with(|| y.len().cmp(&x.len())).then_with(|| ra.cmp(rb))
        });
        for (_, functions) in &mut groups {
            functions.sort_unstable_by_key(|f| f.entry);
        }
        if json {
            let buckets: Vec<_> = groups
                .iter()
                .map(|((outcome, reason), functions)| {
                    let shown: Vec<_> = functions
                        .iter()
                        .take(limit)
                        .map(|f| format!("{}", FnName(names, Some(f), f.entry)))
                        .collect();
                    let truncated = functions.len().saturating_sub(shown.len());
                    serde_json::json!({
                        "outcome": outcome.as_str(),
                        "reason": reason,
                        "count": functions.len(),
                        "samples": shown,
                        "truncated": truncated,
                    })
                })
                .collect();
            let doc = serde_json::json!({
                "total_functions": self.functions.len(),
                "non_analyzed": non_analyzed,
                "outcomes": {
                    "analyzed": counts.get(&FunctionOutcome::Analyzed).copied().unwrap_or(0),
                    "skipped_by_budget": counts.get(&FunctionOutcome::SkippedByBudget).copied().unwrap_or(0),
                    "unsupported": counts.get(&FunctionOutcome::Unsupported).copied().unwrap_or(0),
                    "failed": counts.get(&FunctionOutcome::Failed).copied().unwrap_or(0),
                },
                "buckets": buckets,
            });
            serde_json::to_writer(&mut *out, &doc).map_err(io::Error::other)?;
            return writeln!(out);
        }
        let skipped = counts.get(&FunctionOutcome::SkippedByBudget).copied().unwrap_or(0);
        let unsupported = counts.get(&FunctionOutcome::Unsupported).copied().unwrap_or(0);
        let failed = counts.get(&FunctionOutcome::Failed).copied().unwrap_or(0);
        writeln!(
            out,
            "Failed functions: {failed} failed, {unsupported} unsupported, {skipped} skipped_by_budget ({non_analyzed} of {} in {} reasons)",
            self.functions.len(),
            groups.len()
        )?;
        for ((outcome, reason), functions) in groups {
            writeln!(out, "  {} x [{}] {reason}", functions.len(), outcome.as_str())?;
            for f in functions.iter().take(limit) {
                writeln!(out, "    {}", FnName(names, Some(f), f.entry))?;
            }
            if functions.len() > limit {
                writeln!(
                    out,
                    "    ... and {} more (use --witness-limit N or --all-witnesses)",
                    functions.len() - limit
                )?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod compact_tests {
    use crate::{CallEdge, EdgeKind, Header, Index, Pc, PublishedSummary, SemanticContract};

    #[test]
    fn compact_function_folds_exact_same_site_and_hoists_repeated_premises() {
        let mut f = PublishedSummary::fixture();
        f.edit_identity().entry = Pc(0, 0x1000);
        f.edit_joined().calls = vec![
            CallEdge { target: Pc(0, 0x2000), kind: EdgeKind::Direct, source: Pc(0, 0x1010), reads: None, location: None, args: Vec::new() },
            CallEdge { target: Pc(0, 0x2010), kind: EdgeKind::Direct, source: Pc(0, 0x1010), reads: None, location: None, args: Vec::new() },
            CallEdge { target: Pc(0, 0x2020), kind: EdgeKind::Direct, source: Pc(0, 0x1010), reads: Some(Vec::new()), location: None, args: Vec::new() },
        ];
        let premise = "postcondition=false; assumes executed path, live non-null object, aligned RAM disjoint from stack and no intervening field change across aliases or calls";
        f.fit_notes(false).extend([
            format!("value-flow 0x1010 -> 0x2000: table=0x9000 slot=0x9010 call={{pc: 4112, ok: true}} {premise}"),
            format!("value-flow 0x1010 -> 0x2010: table=0x9000 slot=0x9010 call={{pc: 4112, ok: true}} {premise}"),
        ]);
        let index = Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default()),
                ..Header::default()
            },
            functions: vec![f],
            ..Index::default()
        };
        let mut out = Vec::new();
        index.query("--function", Some("0x1000"), &mut out).expect("compact query");
        let text = String::from_utf8(out).expect("utf8");
        assert!(text.contains("[0x2000/ctx0, 0x2010/ctx0] at 0x1010/ctx0 continuation-reads=unknown"), "{text}");
        assert!(text.contains("0x2020/ctx0 at 0x1010/ctx0 continuation-reads=[]"), "{text}");
        assert!(text.contains("call=<omitted> [P0]"), "{text}");
        assert!(text.contains(&format!("    [P0] {premise} (--verbose for raw detail)")), "{text}");
    }
}
