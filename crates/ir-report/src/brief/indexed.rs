use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, BufRead, Write},
};

use ir_core::{ast::{RegId, Term, Width}, provenance::{Address, Site}};

use super::{Addr, list, regs};
use crate::dossier::Input;
use ir_index::{Access, CallEdge, FunctionSummary, Header, Index, ObjectName, VIA_CALL_TRUNCATED, display::{ObjectLabels, Offset, object_address}};
use ir_analysis::{Pc, project::ObjectKind, stride::AddressArithmetic};

type SiteTarget = (Pc, Pc, ir_index::SiteKind, Option<u32>, Pc);

/// The report-only portion of a snapshot, matched to a live image and target identity.
pub struct CalleeIndex {
    header: Header,
    functions: Vec<FunctionSummary>,
    objects: ObjectLabels<Vec<ObjectName>>,
    continuation_reads: BTreeMap<Pc, BTreeSet<u16>>,
    static_edges: BTreeSet<SiteTarget>,
    linked_edges: BTreeSet<SiteTarget>,
}

impl CalleeIndex {
    /// Accept a plain or gzip snapshot only if its SHA-1, ISA and ABI match the live source.
    pub fn read(input: impl BufRead, sha1: &str, isa: &str, abi: &str) -> Result<Self, String> {
        Self::from_owned(Index::read(input)?, sha1, isa, abi)
    }

    /// Bind display summaries to the exact snapshot already open in a session.
    pub fn from_snapshot(index: &Index, sha1: &str, isa: &str, abi: &str) -> Result<Self, String> {
        check_identity(&index.header, sha1, isa, abi)?;
        Ok(Self::retain(index.header.clone(), index.functions.clone(), index.objects.clone(), &index.linked_dispatch))
    }

    fn from_owned(index: Index, sha1: &str, isa: &str, abi: &str) -> Result<Self, String> {
        let Index { header, functions, objects, .. } = index;
        check_identity(&header, sha1, isa, abi)?;
        Ok(Self::retain(header, functions, objects, &index.linked_dispatch))
    }

    fn retain(header: Header, mut functions: Vec<FunctionSummary>, objects: Vec<ObjectName>, tables: &[ir_index::DispatchTable]) -> Self {
        functions.sort_unstable_by_key(|function| function.entry);
        let mut continuation_reads = BTreeMap::<_, BTreeSet<_>>::new();
        for edge in functions.iter().flat_map(|function| &function.calls) {
            if let Some(reads) = edge.reads.as_ref().filter(|reads| !reads.is_empty()) {
                continuation_reads.entry(edge.target).or_default().extend(reads);
            }
        }
        let mut static_edges = BTreeSet::new();
        let mut linked_edges = BTreeSet::new();
        for function in &mut functions {
            // Check before filtering local jump evidence out of the call index.
            function.calls.sort_unstable_by(|a, b| a.source.cmp(&b.source).then_with(|| a.cmp(b)));
            let mut by_source = BTreeMap::new();
            for site in function.indirect_sites.iter().flatten() {
                if let Some(source) = site.source {
                    by_source.entry(source).or_insert_with(Vec::new).push(site);
                }
            }
            for (source, sites) in by_source {
                for &site in &sites {
                    if site.evidence.conditions.linked_library {
                        let start = function.calls.partition_point(|edge| edge.source < source);
                        let calls = &function.calls[start..];
                        let end = calls.partition_point(|edge| edge.source == source);
                        linked_edges.extend(ir_index::display::linked_targets(site, &calls[..end], tables)
                            .map(|target| (function.entry, source, site.kind, site.block, target)));
                    }
                    if site.evidence.derivation.is_some() { continue; }
                    for &target in &site.targets {
                        let start = function.calls.partition_point(|e| (e.source, e.target) < (source, target));
                        let edges = function.calls[start..].iter().take_while(|e| (e.source, e.target) == (source, target));
                        if site.statically_supports(target, edges, sites.iter().copied()) {
                            static_edges.insert((function.entry, source, site.kind, site.block, target));
                        }
                    }
                }
            }
            function.calls.retain(|edge| {
                use ir_index::EdgeKind::*;
                edge.kind.indirect_confidence().is_some() || matches!(edge.kind,
                    Direct | DirectExternal | StaticCall | HumanCall | TraceCall | TraceProjectCall
                    | HumanEntry | TraceEntry | TraceProjectEntry)
            });
        }
        Self { header, functions, objects: ObjectLabels::new(objects), continuation_reads, static_edges, linked_edges }
    }

    pub(crate) fn linked_target(&self, owner: Address, site: &ir_index::IndirectRecord, target: Pc) -> bool {
        site.source.is_some_and(|source| self.linked_edges.contains(&(owner.into(), source, site.kind, site.block, target)))
    }

    pub(crate) fn static_target(&self, owner: Address, site: &ir_index::IndirectRecord, target: Pc) -> bool {
        if site.evidence.derivation.is_some() {
            site.statically_supports(target, std::iter::empty(), std::iter::empty())
        } else {
            site.source.is_some_and(|source| self.static_edges.contains(&(owner.into(), source, site.kind, site.block, target)))
        }
    }

    pub fn contract(&self) -> &ir_index::SemanticContract { &self.header.semantic_contract }

    /// Architectural observations include faults and terminal traps under
    /// some policies. View equality is not required for positive evidence.
    pub(crate) fn matches_observer_contract(&self, input: &Input<'_>) -> bool {
        let s = &input.supplements;
        ir_index::AdmissionCapabilities(self.contract())
            .observer_contract(input.memory, s.memory_bus, input.frame, s.assume_aligned_loads, s.assume_default_mxcsr)
            .is_ok()
    }

    /// Proofs used to change compact register dataflow require the same
    /// decoding, frame and fault contracts, not only an image/ABI match.
    pub(crate) fn matches_canonical_register_contract(&self, input: &Input<'_>) -> bool {
        let s = &input.supplements;
        ir_index::AdmissionCapabilities(self.contract()).register_transfer(ir_index::RegisterContext {
            view: input.view, placement: input.image.placement, admission: s.register_admission,
            summary: s.summary.is_some(), aligned: s.assume_aligned_loads, mxcsr: s.assume_default_mxcsr,
            memory: input.memory, bus: s.memory_bus, frame: input.frame, declared: s.register_declarations,
            declaration_count: s.project.map(|project| project.contracts.len()), receipts: s.proved_receipts,
        }).is_ok()
    }

    pub(crate) fn continuation_reads(&self, target: Address) -> impl Iterator<Item = u16> + '_ {
        self.continuation_reads.get(&target.into()).into_iter().flatten().copied()
    }

    pub(crate) fn summary(&self, target: Address) -> Option<&FunctionSummary> {
        self.functions.binary_search_by_key(&target.into(), |f| f.entry).ok().map(|n| &self.functions[n])
    }

    pub(crate) fn indirect_at(&self, owner: Address, source: Address) -> impl Iterator<Item = &CallEdge> {
        let calls = self.summary(owner).filter(|row| row.indirect_sites.is_none());
        Self::candidates_at(calls, source).filter(|edge| edge.kind.indirect_confidence().is_some())
    }

    pub(crate) fn call_candidates_at(&self, owner: Address, source: Address) -> impl Iterator<Item = &CallEdge> {
        Self::candidates_at(self.summary(owner), source)
    }

    fn candidates_at(row: Option<&FunctionSummary>, source: Address) -> impl Iterator<Item = &CallEdge> {
        let calls = row.map_or(&[][..], |f| f.calls.as_slice());
        let source = Pc::from(source);
        let start = calls.partition_point(|edge| edge.source < source);
        calls[start..].iter().take_while(move |edge| edge.source == source)
    }

    pub(crate) fn function_name(&self, target: Address) -> Option<&str> {
        self.summary(target).map(|f| f.name.as_str()).filter(|name| !name.trim().is_empty())
    }
}

pub(super) fn has_label(input: &Input<'_>, address: u64) -> bool {
    input.supplements.index.is_some_and(|index| index.objects.visit(address, |_| Err(())).is_err())
}

pub(super) fn address<'a>(input: &Input<'a>, address: u64) -> impl std::fmt::Display + 'a {
    object_address(input.supplements.index.map(|index| &index.objects), address)
}

fn check_identity(header: &Header, sha1: &str, isa: &str, abi: &str) -> Result<(), String> {
    let header = &header.semantic_contract;
    ir_index::AdmissionCapabilities(header).identity(sha1, isa, abi).map_err(|why| match why {
        ir_index::IdentityMismatch::Digest => format!("index image SHA-1 mismatch: snapshot {}, live {sha1}", header.sha1),
        ir_index::IdentityMismatch::Isa => format!("index ISA mismatch: snapshot {:?}, live {isa:?}", header.isa),
        ir_index::IdentityMismatch::Abi => format!("index ABI mismatch: snapshot {:?}, live {abi:?}", header.abi),
    })
}

pub(crate) fn validate(input: &Input<'_>) -> io::Result<()> {
    let Some(index) = input.supplements.index else { return Ok(()) };
    let digest = input.image.digest.ok_or_else(|| io::Error::other("missing live image SHA-1"))?;
    check_identity(&index.header, digest, input.isa, input.abi_name).map_err(io::Error::other)
}

pub(crate) fn write_linked_premise(out: &mut impl Write, index: &CalleeIndex) -> io::Result<()> {
    writeln!(out, "      linked-library premise: these facts depend on the linked libraries the process loads")?;
    writeln!(out, "      Index assumption: {:?}", ir_index::whole::LINKED_LIBRARY_CONTRACT)?;
    for library in &index.contract().linked_exports {
        writeln!(out, "      Index assumption: {:?}",
            format_args!("{}{}", ir_index::whole::LINKED_LIBRARY_PREFIX, library.line()).to_string())?;
    }
    Ok(())
}

pub(crate) fn validate_pseudo_placement(input: &Input<'_>) -> io::Result<()> {
    let Some(index) = input.supplements.index else { return Ok(()); };
    if ir_index::AdmissionCapabilities(index.contract()).placement(input.image.placement).is_err() {
        return Err(io::Error::other("index load placement does not match the live image"));
    }
    Ok(())
}

pub(crate) fn write_contracts(out: &mut impl Write, input: &Input<'_>, verbose: bool) -> io::Result<()> {
    let Some(index) = input.supplements.index else { return Ok(()); };
    if !verbose {
        let declared = if index.contract().has_declarations() {
            "; rows marked declared-contract rest on function bodies the project declares"
        } else { "" };
        let proved = if !index.contract().proved.is_empty() {
            "; rows marked proved-receipt rest on exact proof receipts"
        } else { "" };
        return writeln!(out, "Indexed evidence: matched image, ISA and ABI; snapshot view={:?} (report only{declared}{proved}; --verbose for assumptions)", index.contract().view.as_str());
    }
    writeln!(out, "Indexed callee evidence: matched image SHA-1, ISA and ABI; snapshot view={:?} (separate from live L1); report only, no bodies imported or completeness changed", index.contract().view.as_str())?;
    for contract in &index.header.contracts {
        writeln!(out, "  Index assumption: {contract:?}")?;
    }
    Ok(())
}

/// Site blocks belong to the snapshot, not to the live listing (whose view may
/// fold or duplicate a terminator). Keep even unlocated sites as function notes.
pub(super) fn write_sites(out: &mut impl Write, input: &Input<'_>, owner: Address) -> io::Result<()> {
    let summary = input.supplements.index.and_then(|index| index.summary(owner));
    if summary.is_some_and(|summary| summary.effects.range_specialized) {
        writeln!(out, "  Indexed range-specialized-effects (snapshot evidence only): {}", ir_index::RANGE_SPECIALIZED_SCOPE)?;
    }
    // Machine sites cannot describe a live replacement body.
    if input.discovery.is_declared(owner) || input.discovery.is_proved_receipt(owner) { return Ok(()); }
    let Some(sites) = summary.and_then(|summary| summary.indirect_sites.as_deref())
        .filter(|sites| !sites.is_empty()) else { return Ok(()); };
    let mut live = BTreeMap::<(Address, bool), BTreeSet<_>>::new();
    if let Some(provenance) = input.provenance.get(&owner) {
        let computed: BTreeSet<_> = input.discovery.provenance.get(&owner).into_iter().flat_map(|canonical| {
            input.discovery.indirect_jumps(owner).iter()
                .flat_map(|jump| jump.block.into_iter().chain(jump.residual))
                .filter_map(|block| canonical.get(&Site::Term(block)).map(|bundle| bundle.as_ptr()))
        }).collect();
        for (site, bundle) in provenance {
            if let Site::Term(block) = site && let Some(first) = bundle.first()
                && let Some(body) = input.functions.get(&owner).and_then(|f| f.blocks.get(block.0 as usize)) {
                let call = match body.term {
                    Term::Call { .. } => true,
                    Term::IndirectJump { .. } if computed.contains(&bundle.as_ptr()) => false,
                    // A fixed fallthrough is not an indirect jump just because its
                    // destination was not linked into this function.
                    Term::IndirectJump { context: ir_core::ast::Operand::Imm(_), target: ir_core::ast::Operand::Imm(_) } => continue,
                    Term::IndirectJump { .. } => false,
                    Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_) | Term::TrapExit(_) => continue,
                };
                live.entry((first.address, call)).or_default().insert(*block);
            }
        }
    }
    writeln!(out, "  Indexed indirect sites (matched by machine PC to live terminators):")?;
    for site in sites {
        write!(out, "    ")?;
        let call = matches!(site.kind, ir_index::SiteKind::ComputedCall | ir_index::SiteKind::TrampolineCall);
        match site.source.and_then(|source| live.get(&(source.into(), call))) {
            Some(blocks) => for block in blocks { write!(out, "bb{} ", block.0)?; },
            None => write!(out, "no_live_block ")?,
        }
        if let Some(source) = site.source { write!(out, "{} ", Addr(source.into()))?; }
        else { write!(out, "no_pc ")?; }
        write!(out, "{:?} {:?} {:?} targets={}", site.kind, site.origin, site.completeness, site.targets.len())?;
        if let Some(base) = site.location { write!(out, " from {}", address(input, base))?; }
        if !site.evidence.conditions.is_empty() { write!(out, " {}", site.evidence.conditions)?; }
        if let Some(table) = &site.evidence.parameter_table {
            write!(out, " parameter-table ")?;
            regs(out, input, [RegId(table.register)])?;
            write!(out, " offset={:+} stride={:+}B", table.offset, table.stride)?;
            if let Some((word, outer_offset)) = table.sign_extended_sum {
                write!(out, " signed-bv{word} sum, outer-offset={outer_offset:+}")?;
            }
        }
        if let Some(reason) = &site.reason { write!(out, " reason={reason}")?; }
        for &target in site.targets.iter().take(4) { write!(out, " {}", Addr(target.into()))?; }
        if site.targets.len() > 4 { write!(out, " …")?; }
        writeln!(out)?;
        for writer in site.evidence.writers.iter().take(4) {
            if let Some(slot) = site.evidence.slot {
                let Some(table) = slot.table(writer.base) else {
                    writeln!(out, "      invalid table placement for slot {:#x}", writer.base)?;
                    continue;
                };
                write!(out, "      slot candidate {} from table {} stored by ", Addr(writer.target.into()), address(input, table))?;
            } else {
                write!(out, "      store candidate {} by ", Addr(writer.target.into()))?;
            }
            write!(out, "{} snapshot bb{}.{}", Addr(writer.function.into()), writer.block, writer.instruction)?;
            if let Some(source) = writer.source { write!(out, " @{}", Addr(source.into()))?; }
            if site.evidence.slot.is_some() {
                write!(out, "; read at slot {}", address(input, writer.base))?;
            } else if site.writer_uses_shape_offset() {
                write!(out, " writing shape field {:+#x}", writer.base as i64)?;
            } else {
                write!(out, " writing {}", address(input, writer.base))?;
                if writer.stride != 0 { write!(out, " stride={}B", writer.stride)?; }
                if let Some(reg) = writer.parameter { write!(out, " from caller-supplied register {reg}")?; }
            }
            if !writer.conditions.is_empty() { write!(out, " {}", writer.conditions)?; }
            writeln!(out)?;
        }
        if site.evidence.writers.len() > 4 || !site.evidence.full_writer_inventory() {
            write!(out, "      writer witnesses shown: {} of {} retained",
                site.evidence.writers.len().min(4), site.evidence.writers.len())?;
            site.evidence.write_limits(out)?;
            writeln!(out)?;
        }
    }
    Ok(())
}

/// Keep local call evidence with a root listing without restoring its whole
/// discovery table. Only unavailable, retained direct targets use this view.
pub(super) fn write_root_callees(out: &mut impl Write, input: &Input<'_>, owner: Address) -> io::Result<()> {
    if input.supplements.index.is_none() { return Ok(()); }
    let targets: std::collections::BTreeSet<_> = input.discovery.edges().iter().filter(|edge| {
        edge.function == owner && edge.evidence == ir_analysis::discover::EdgeEvidence::Direct
            && !input.functions.contains_key(&edge.target)
            && input.supplements.summary.is_none_or(|log| {
                !log.applied.iter().any(|(function, call)| *function == owner && call.callee == edge.target)
                    || log.retained.iter().any(|(function, call)| *function == owner && call.callee == Some(edge.target))
            })
    }).map(|edge| edge.target).collect();
    const LIMIT: usize = 3;
    for &target in targets.iter().take(LIMIT) { write_target(out, input, target)?; }
    if targets.len() > LIMIT {
        writeln!(out, "    {} more indexed callee lookups (omit --root-only for discovery)", targets.len() - LIMIT)?;
    }
    Ok(())
}

pub(crate) fn write_target(out: &mut impl Write, input: &Input<'_>, target: Address) -> io::Result<()> {
    let Some(index) = input.supplements.index else { return Ok(()); };
    let summary = index.summary(target);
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
    if summary.linked_library {
        write_linked_premise(out, index)?;
    }
    let e = &summary.effects;
    let flags = [
        (summary.local_unresolved, "local-unresolved"), (e.unresolved_indirect, "unresolved-indirect"),
        (e.unknown_call, "unknown-call"), (e.unknown_read, "unknown-read"), (e.unknown_write, "unknown-write"),
        (e.device_read, "device-read"), (e.device_write, "device-write"), (e.barrier, "barrier"),
        (e.trap, "trap"), (e.read_input, "read-input"), (summary.declared, "declared-contract"),
        (e.range_specialized, "range-specialized-effects"),
        (summary.proved_receipt, "proved-receipt"),
        (summary.linked_library, "linked-library"),
    ];
    write!(out, "      recorded effect flags: [")?;
    list(out, flags.into_iter().filter_map(|(set, name)| set.then_some(name)), ", ", |out, name| write!(out, "{name}"))?;
    writeln!(out, "] (absence is not a purity claim)")?;
    if e.range_specialized {
        writeln!(out, "      {}", ir_index::RANGE_SPECIALIZED_SCOPE)?;
    }
    // Every fact of a marked row may rest on a body the project declares.
    let premise = if summary.declared_here {
        "the body the project declares for it (declared-contract; checked against nothing)"
    } else if summary.declared {
        "index ABI/memory and the function bodies the project declares below it (declared-contract)"
    } else {
        "index ABI/memory"
    };
    let receipt = if summary.proved_receipt_here { " and its exact proved-receipt body" }
        else if summary.proved_receipt { " and exact proved-receipt bodies below it" } else { "" };
    write!(out, "      proved under {premise}{receipt} on normal returns: preserved=[")?;
    regs(out, input, summary.preserved.iter().copied().map(RegId))?;
    write!(out, "]; must-write before read=[")?;
    regs(out, input, summary.must_write_regs.iter().copied().map(RegId))?;
    writeln!(out, "]")?;
    let scope = match (summary.unknown_callers, summary.declared_callers) {
        (true, false) => "open world; unknown callers possible; known callers only",
        (true, true) => "open world; unknown callers possible; known callers only, some resting on a declared body",
        (false, false) => "recorded callers only",
        (false, true) => "recorded callers only, some resting on a declared body",
    };
    let receipt_scope = if summary.proved_receipt_callers { ", some resting on a proof receipt" } else { "" };
    write!(out, "      caller-dead outputs ({scope}{receipt_scope}): ")?;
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
fn write_delegated(out: &mut impl Write, input: &Input<'_>, objects: &ObjectLabels<Vec<ObjectName>>, summary: &FunctionSummary) -> io::Result<()> {
    let notes = || summary.diagnostics.iter().filter(|d| d.starts_with(VIA_CALL_TRUNCATED));
    if summary.delegated_accesses.is_empty() && !summary.delegation_truncated {
        return Ok(());
    }
    let mut totals = [0; 2];
    let mut fields = BTreeMap::<_, ([usize; 2], BTreeSet<Pc>)>::new();
    for delegated in &summary.delegated_accesses {
        let a = &delegated.access;
        let direction = usize::from(a.write);
        totals[direction] += 1;
        let (counts, callees) = fields.entry((a.base, a.cell_width.unwrap_or(a.address_bits), a.address_bits, a.offset, a.width))
            .or_default();
        counts[direction] += 1;
        callees.insert(delegated.callee);
    }
    let declared = if summary.declared { " [declared-contract]" } else { "" };
    let proved = if summary.proved_receipt { " [proved-receipt]" } else { "" };
    writeln!(out, "      delegated indexed accesses (via_call){declared}{proved}: callee sites, not local operations; through pointer cells R={} W={}",
        totals[0], totals[1])?;
    for ((cell, cell_width, address_bits, offset, width), ([read, write], callees)) in fields {
        write!(out, "        pointer-cell {cell:#x}:bv{cell_width} field {} access=bv{width}", Offset(i128::from(offset)))?;
        if cell_width != address_bits { write!(out, " (address arithmetic bv{address_bits})")?; }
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
enum Location {
    Global(u64, u16),
    Formula { base: u64, offset: i64, stride: i64, width: u16, address_bits: u16, arithmetic: AddressArithmetic, bounds: Option<(u64, u64)> },
    PointerCell(u64, u16, u16),
}

fn write_accesses(out: &mut impl Write, input: &Input<'_>, objects: &ObjectLabels<Vec<ObjectName>>, accesses: &[Access]) -> io::Result<()> {
    let mut counts = BTreeMap::<_, [usize; 2]>::new();
    let mut globals = [0; 2];
    let mut pointers = [0; 2];
    for a in accesses {
        let direction = usize::from(a.write);
        let location = if a.cell {
            pointers[direction] += 1;
            Location::PointerCell(a.base, a.cell_width.unwrap_or(a.address_bits), a.address_bits)
        } else {
            globals[direction] += 1;
            if a.stride == 0 && a.arithmetic == AddressArithmetic::Native {
                let address = a.base.wrapping_add_signed(a.offset) & (u64::MAX >> (64 - a.address_bits));
                Location::Global(address, a.width)
            } else {
                Location::Formula { base: a.base, offset: a.offset, stride: a.stride, width: a.width,
                    address_bits: a.address_bits, arithmetic: a.arithmetic, bounds: a.bounds }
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
                write!(out, "        global formula {}({base:#x}{}{stride:+}*index):bv{address_bits} access=bv{width}",
                    ir_index::display::DecimalArithmetic(arithmetic), Offset(i128::from(offset)))?;
                if let Some((lo, hi)) = bounds { write!(out, " index={lo}..={hi}")?; }
                write!(out, " (formula base)")?;
                write_labels(out, input, objects, base, ObjectKind::Global, None)?;
            }
            Location::PointerCell(address, width, address_bits) => {
                write!(out, "        pointer-cell {address:#x}:bv{width} (referent accesses")?;
                if width != address_bits { write!(out, "; address arithmetic bv{address_bits}")?; }
                write!(out, ")")?;
                write_labels(out, input, objects, address, ObjectKind::Cell, Width::new(width))?;
            }
        }
        writeln!(out, " R={read} W={write}")?;
    }
    Ok(())
}

fn write_labels(
    out: &mut impl Write, input: &Input<'_>, objects: &ObjectLabels<Vec<ObjectName>>, address: u64,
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
    objects.visit(address, |object| -> io::Result<()> {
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
