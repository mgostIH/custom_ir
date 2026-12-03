use std::{
    collections::BTreeMap,
    io::{self, BufRead, Write},
};

use ir_core::{ast::{RegId, Width}, provenance::Address};

use super::{Addr, list, regs};
use crate::{dossier::Input, index::{Access, FunctionSummary, Header, Index}};

/// The report-only portion of a snapshot, matched to a live image and target identity.
pub struct CalleeIndex {
    header: Header,
    functions: Vec<FunctionSummary>,
}

impl CalleeIndex {
    /// Accept a plain or gzip snapshot only if its SHA-1, ISA and ABI match the live source.
    pub fn read(input: impl BufRead, sha1: &str, isa: &str, abi: &str) -> Result<Self, String> {
        let Index { header, mut functions, .. } = Index::read(input)?;
        check_identity(&header, sha1, isa, abi)?;
        functions.sort_unstable_by_key(|function| function.entry);
        Ok(Self { header, functions })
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
    write_accesses(out, input, &summary.accesses)
}

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Location<'a> {
    Global(u64, u16),
    Formula { base: u64, offset: i64, stride: i64, width: u16, address_bits: u16, arithmetic: &'a str, bounds: Option<(u64, u64)> },
    PointerCell(u64, u16),
}

fn write_accesses(out: &mut impl Write, input: &Input<'_>, accesses: &[Access]) -> io::Result<()> {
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
                if let Some(label) = input.supplements.hardware.and_then(|lookup| lookup(address, Width::new(width)?)) {
                    write!(out, " {label:?}")?;
                }
            }
            Location::Formula { base, offset, stride, width, address_bits, arithmetic, bounds } => {
                write!(out, "        global formula {arithmetic}({base:#x}{offset:+}{stride:+}*index):bv{address_bits} access=bv{width}")?;
                if let Some((lo, hi)) = bounds { write!(out, " index={lo}..={hi}")?; }
            }
            Location::PointerCell(address, width) => write!(out, "        pointer-cell {address:#x}:bv{width} (referent accesses)")?,
        }
        writeln!(out, " R={read} W={write}")?;
    }
    Ok(())
}
