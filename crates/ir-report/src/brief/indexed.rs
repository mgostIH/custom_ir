use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, BufRead, Write},
};

use ir_core::{ast::{RegId, Width}, provenance::Address};

use super::{Addr, list, regs};
use crate::dossier::Input;
use ir_index::{Access, FunctionSummary, Header, Index, ObjectName, VIA_CALL_TRUNCATED};
use ir_analysis::{Pc, project::ObjectKind};

/// The report-only portion of a snapshot, matched to a live image and target identity.
pub struct CalleeIndex {
    header: Header,
    functions: Vec<FunctionSummary>,
    objects: ObjectLabels,
}

impl CalleeIndex {
    /// Accept a plain or gzip snapshot only if its SHA-1, ISA and ABI match the live source.
    pub fn read(input: impl BufRead, sha1: &str, isa: &str, abi: &str) -> Result<Self, String> {
        let Index { header, mut functions, objects, .. } = Index::read(input)?;
        check_identity(&header, sha1, isa, abi)?;
        functions.sort_unstable_by_key(|function| function.entry);
        Ok(Self { header, functions, objects: ObjectLabels::new(objects) })
    }
}

/// Keep every name at an overlapping coordinate, without scanning unrelated objects for each hit.
struct ObjectLabels {
    objects: Vec<ObjectName>,
    last: Vec<u64>,
}

impl ObjectLabels {
    fn new(mut objects: Vec<ObjectName>) -> Self {
        objects.sort_unstable_by(|a, b| {
            a.base.cmp(&b.base).then_with(|| a.name.cmp(&b.name)).then_with(|| b.size.cmp(&a.size))
        });
        // The largest extent already covers every coordinate of a smaller extent
        // with exactly the same base and name.
        objects.dedup_by(|a, b| a.base == b.base && a.name == b.name);
        let mut last = vec![0; objects.len()];
        Self::index(&objects, &mut last);
        Self { objects, last }
    }

    fn last_byte(object: &ObjectName) -> u64 {
        // Index::read has validated the end. A zero-byte symbol labels only its base.
        object.base + object.size.saturating_sub(1)
    }

    // Implicit balanced tree in address order: each midpoint stores the last
    // byte of any symbol in its subtree.
    fn index(objects: &[ObjectName], last: &mut [u64]) -> u64 {
        if objects.is_empty() { return 0; }
        let mid = objects.len() / 2;
        let (left, tail) = last.split_at_mut(mid);
        let (last, right) = tail.split_first_mut().expect("nonempty subtree");
        *last = Self::last_byte(&objects[mid])
            .max(Self::index(&objects[..mid], left))
            .max(Self::index(&objects[mid + 1..], right));
        *last
    }

    fn visit(&self, address: u64, mut found: impl FnMut(&ObjectName) -> io::Result<()>) -> io::Result<()> {
        fn matching(objects: &[ObjectName], last: &[u64], address: u64, found: &mut impl FnMut(&ObjectName) -> io::Result<()>) -> io::Result<()> {
            let mid = objects.len() / 2;
            if objects.is_empty() || address > last[mid] || address < objects[0].base { return Ok(()); }
            matching(&objects[..mid], &last[..mid], address, found)?;
            let object = &objects[mid];
            if address >= object.base {
                if address <= ObjectLabels::last_byte(object) { found(object)?; }
                matching(&objects[mid + 1..], &last[mid + 1..], address, found)?;
            }
            Ok(())
        }
        matching(&self.objects, &self.last, address, &mut found)
    }
}

fn check_identity(header: &Header, sha1: &str, isa: &str, abi: &str) -> Result<(), String> {
    if !header.sha1.eq_ignore_ascii_case(sha1) {
        return Err(format!("index image SHA-1 mismatch: snapshot {}, live {sha1}", header.sha1));
    }
    for (kind, indexed, live) in [("ISA", header.isa.as_str(), isa), ("ABI", header.abi.as_str(), abi)] {
        if indexed != live {
            return Err(format!("index {kind} mismatch: snapshot {indexed:?}, live {live:?}"));
        }
    }
    Ok(())
}

pub(super) fn validate(input: &Input<'_>) -> io::Result<()> {
    let Some(index) = input.supplements.index else { return Ok(()) };
    let digest = input.image.digest.ok_or_else(|| io::Error::other("missing live image SHA-1"))?;
    check_identity(&index.header, digest, input.isa, input.abi_name).map_err(io::Error::other)
}

pub(super) fn write_contracts(out: &mut impl Write, input: &Input<'_>) -> io::Result<()> {
    let Some(index) = input.supplements.index else { return Ok(()); };
    writeln!(out, "Indexed callee evidence: matched image SHA-1, ISA and ABI; snapshot view={:?} (separate from live L1); report only, no bodies imported or completeness changed", index.header.view)?;
    for contract in &index.header.contracts {
        writeln!(out, "  Index assumption: {contract:?}")?;
    }
    Ok(())
}

pub(super) fn write_target(out: &mut impl Write, input: &Input<'_>, target: Address) -> io::Result<()> {
    let Some(index) = input.supplements.index else { return Ok(()); };
    let summary = index.functions.binary_search_by_key(&target.into(), |f| f.entry)
        .ok().map(|n| &index.functions[n]);
    // The target row already carries live image/project labels. Never guess a
    // snapshot name from another context (or treat a project overlay as one).
    write!(out, "    indexed callee {}", Addr(target))?;
    if let Some(name) = summary.map(|f| f.name.as_str()).filter(|name| !name.trim().is_empty()) {
        write!(out, " {name:?}")?;
    }
    let Some(summary) = summary else {
        return writeln!(out, ": not recorded; effects, register facts and caller-dead outputs unknown");
    };
    if let Some(failure) = &summary.failure {
        return writeln!(out, ": summary failed ({failure:?}); effects, register facts and caller-dead outputs unknown");
    }
    writeln!(out, " (snapshot evidence only):")?;
    let e = &summary.effects;
    let flags = [
        (summary.local_unresolved, "local-unresolved"), (e.unresolved_indirect, "unresolved-indirect"),
        (e.unknown_call, "unknown-call"), (e.unknown_read, "unknown-read"), (e.unknown_write, "unknown-write"),
        (e.device_read, "device-read"), (e.device_write, "device-write"), (e.barrier, "barrier"),
        (e.trap, "trap"), (e.read_input, "read-input"),
    ];
    write!(out, "      recorded effect flags: [")?;
    list(out, flags.into_iter().filter_map(|(set, name)| set.then_some(name)), ", ", |out, name| write!(out, "{name}"))?;
    writeln!(out, "] (absence is not a purity claim)")?;
    write!(out, "      proved under index ABI/memory on normal returns: preserved=[")?;
    regs(out, input, summary.preserved.iter().copied().map(RegId))?;
    write!(out, "]; must-write before read=[")?;
    regs(out, input, summary.must_write_regs.iter().copied().map(RegId))?;
    writeln!(out, "]")?;
    let scope = if summary.unknown_callers { "open world; unknown callers possible; known callers only" }
        else { "recorded callers only" };
    write!(out, "      caller-dead outputs ({scope}): ")?;
    if summary.caller_dead.is_empty() {
        writeln!(out, "none proved (may be unknown)")?;
    } else {
        write!(out, "[")?;
        regs(out, input, summary.caller_dead.iter().copied().map(RegId))?;
        writeln!(out, "]")?;
    }
    write_accesses(out, input, &index.objects, &summary.accesses)?;
    write_delegated(out, input, &index.objects, summary)
}

/// Pointer-cell fields accessed in callees on behalf of this function: never
/// merged into its local accesses, and shown only when recorded or truncated.
fn write_delegated(out: &mut impl Write, input: &Input<'_>, objects: &ObjectLabels, summary: &FunctionSummary) -> io::Result<()> {
    let notes = || summary.diagnostics.iter().filter(|d| d.starts_with(VIA_CALL_TRUNCATED));
    if summary.delegated_accesses.is_empty() && !summary.via_call_truncated() {
        return Ok(());
    }
    let mut totals = [0; 2];
    let mut fields = BTreeMap::<_, ([usize; 2], BTreeSet<Pc>)>::new();
    for delegated in &summary.delegated_accesses {
        let a = &delegated.access;
        let direction = usize::from(a.write);
        totals[direction] += 1;
        let (counts, callees) = fields.entry((a.base, a.cell_width.unwrap_or(a.address_bits), a.offset, a.width))
            .or_default();
        counts[direction] += 1;
        callees.insert(delegated.callee);
    }
    writeln!(out, "      delegated indexed accesses (via_call): callee sites, not local operations; through pointer cells R={} W={}",
        totals[0], totals[1])?;
    for ((cell, cell_width, offset, width), ([read, write], callees)) in fields {
        let sign = if offset < 0 { '-' } else { '+' };
        write!(out, "        pointer-cell {cell:#x}:bv{cell_width} field {sign}{:#x} access=bv{width}", offset.unsigned_abs())?;
        write_labels(out, input, objects, cell, ObjectKind::Cell, Width::new(cell_width))?;
        writeln!(out, " R={read} W={write} (witnesses {}; immediate callees {})", read + write, callees.len())?;
    }
    for note in notes() {
        writeln!(out, "        {note}")?;
    }
    if summary.delegation_truncated && notes().next().is_none() {
        writeln!(out, "        {VIA_CALL_TRUNCATED}")?;
    }
    Ok(())
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Location<'a> {
    Global(u64, u16),
    Formula { base: u64, offset: i64, stride: i64, width: u16, address_bits: u16, arithmetic: &'a str, bounds: Option<(u64, u64)> },
    PointerCell(u64, u16),
}

fn write_accesses(out: &mut impl Write, input: &Input<'_>, objects: &ObjectLabels, accesses: &[Access]) -> io::Result<()> {
    let mut counts = BTreeMap::<_, [usize; 2]>::new();
    let mut globals = [0; 2];
    let mut pointers = [0; 2];
    for a in accesses {
        let direction = usize::from(a.write);
        let location = if a.cell {
            pointers[direction] += 1;
            Location::PointerCell(a.base, a.cell_width.unwrap_or(a.address_bits))
        } else {
            globals[direction] += 1;
            if a.stride == 0 && a.arithmetic == "native" {
                let address = a.base.wrapping_add_signed(a.offset) & (u64::MAX >> (64 - a.address_bits));
                Location::Global(address, a.width)
            } else {
                Location::Formula { base: a.base, offset: a.offset, stride: a.stride, width: a.width,
                    address_bits: a.address_bits, arithmetic: &a.arithmetic, bounds: a.bounds }
            }
        };
        counts.entry(location).or_default()[direction] += 1;
    }
    writeln!(out, "      local indexed accesses: globals R={} W={}; through pointer cells R={} W={}",
        globals[0], globals[1], pointers[0], pointers[1])?;
    for (location, [read, write]) in counts {
        match location {
            Location::Global(address, width) => {
                write!(out, "        global {address:#x}:bv{width}")?;
                write_labels(out, input, objects, address, ObjectKind::Global, Width::new(width))?;
            }
            Location::Formula { base, offset, stride, width, address_bits, arithmetic, bounds } => {
                write!(out, "        global formula {arithmetic}({base:#x}{offset:+}{stride:+}*index):bv{address_bits} access=bv{width}")?;
                if let Some((lo, hi)) = bounds { write!(out, " index={lo}..={hi}")?; }
                write!(out, " (formula base)")?;
                write_labels(out, input, objects, base, ObjectKind::Global, None)?;
            }
            Location::PointerCell(address, width) => {
                write!(out, "        pointer-cell {address:#x}:bv{width} (referent accesses)")?;
                write_labels(out, input, objects, address, ObjectKind::Cell, Width::new(width))?;
            }
        }
        writeln!(out, " R={read} W={write}")?;
    }
    Ok(())
}

fn write_labels(
    out: &mut impl Write, input: &Input<'_>, objects: &ObjectLabels, address: u64,
    kind: ObjectKind, hardware_width: Option<Width>,
) -> io::Result<()> {
    let project = input.supplements.project.map(|project| &project.annotations);
    let project_labels = |out: &mut _, base| -> io::Result<()> {
        if let Some(project) = project {
            let object = project.object_name(base, kind);
            let structure = project.struct_name(base, kind).filter(|name| Some(*name) != object);
            for name in object.into_iter().chain(structure) {
                write_label(out, name, address - base, "project")?;
            }
        }
        Ok(())
    };
    project_labels(out, address)?;
    let mut last_base = address;
    objects.visit(address, |object| {
        write_label(out, &object.name, address - object.base, "ELF")?;
        if last_base != object.base && object.base != address {
            project_labels(out, object.base)?;
        }
        last_base = object.base;
        Ok(())
    })?;
    if let Some(label) = input.supplements.hardware.zip(hardware_width).and_then(|(lookup, width)| lookup(address, width)) {
        write!(out, " {label:?}")?;
    }
    Ok(())
}

fn write_label(out: &mut impl Write, name: &str, offset: u64, source: &str) -> io::Result<()> {
    write!(out, " {name:?}")?;
    if offset != 0 { write!(out, "+{offset:#x}")?; }
    write!(out, " [{source}]")
}
