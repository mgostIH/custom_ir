//! Compact human-readable analysis and annotated mnemonic L1 for the supplied view.
mod clean;
mod discovery;
pub(crate) mod indexed;
mod ir;
mod objects;
#[cfg(test)]
mod tests;

pub use indexed::CalleeIndex;

use crate::dossier::{Focus, Input, RegNameFn, SliceDirection};
use ir_analysis::view::IrView;
use ir_analysis::{effects::{self, Effects, MemoryRegion, RegionBase}, frame::FrameContract, globals, layout::Layout, slice::{MemoryPolicy, Seed, Slice, SliceGraph}, stride::AddressArithmetic, value::{AbsVal, Relation}};
use arch_common::{ArgBankLayout, PointerDisplacement, ReturnAddress};
use ir_index::display::Offset;
use ir_core::{
    ast::{BlockId, RegId, Width},
    memory::MemoryContract,
    provenance::{Address, Provenance, Site},
};
use std::{borrow::Cow, collections::BTreeSet, fmt, io::{self, Write}};

/// Write the evidence and annotated L1, optionally restricted to the requested slices.
pub fn write(out: &mut impl Write, input: &Input<'_>) -> io::Result<()> {
    write_with_verbosity(out, input, true)
}

/// Write brief output with either a compact header or the full assumptions.
pub fn write_with_verbosity(out: &mut impl Write, input: &Input<'_>, verbose: bool) -> io::Result<()> {
    indexed::validate(input)?;
    let focus = compute_focus(input, None);
    let (effects, effects_err) = match effects::summarize_with_memory(input.functions, input.analysis, input.abi, input.memory) {
        Ok(map) => (Some(map), None),
        Err(err @ effects::SummaryError::BudgetExceeded) => (None, Some(String::from(err))),
        Err(err @ effects::SummaryError::Invalid(_)) => return Err(io::Error::other(err)),
    };
    let layout = Layout::build(input.analysis).map_err(io::Error::other)?;
    let globals = effects.as_ref().map(|map| globals::aggregate(input.analysis, input.functions, map));
    header(out, input, verbose)?;
    if let Some(notice) = input.supplements.type_notice { writeln!(out, "  Notice: {notice}")?; }
    input.write_mxcsr_guards(out)?;
    if let Some(err) = &effects_err {
        writeln!(out, "  effects unavailable: {err}")?;
    }
    // A compact brief names the declared bodies this module analyzes or calls.
    let used: BTreeSet<Address> = input.functions.keys().copied()
        .chain(effects.iter().flat_map(|map| map.values().flat_map(|e| e.transitive_callees.iter().copied()))).collect();
    let omitted = input.supplements.write_declared_contracts_among(out, "  Contract: ", (!verbose).then_some(&used))?;
    if omitted != 0 {
        let reason = if effects.is_some() {
            "neither analyzed nor called here"
        } else {
            "not analyzed here (callers unavailable: effect summary work budget exceeded)"
        };
        writeln!(out, "  Contract: {omitted} more declared bodies of the project, {reason} (all with --verbose)")?;
    }
    indexed::write_contracts(out, input, verbose, true)?;
    discovery::write(out, input)?;
    if let Some(globals) = &globals
        && input.supplements.report_roots.is_none()
    {
        objects::write(out, input, &layout, globals)?;
    } else if globals.is_none()
        && let Some(err) = &effects_err
    {
        writeln!(out, "Globals unavailable: {err}")?;
    }
    if let Some(project) = input.supplements.project {
        // What the analyzed functions are, branch from or transfer to.
        let related: BTreeSet<Address> = input.functions.keys().copied()
            .chain(input.discovery.edges().iter().flat_map(|edge| [edge.source, edge.target])).collect();
        crate::render::write_brief(out, project, globals.as_ref(), input.analysis, (!verbose).then_some(&related))?;
    }
    let mode = slice_only(out, input, &focus)?;
    for (&function, body) in input.functions {
        if input.supplements.report_roots.is_some_and(|roots| !roots.contains(&function)) { continue; }
        let marks = SliceMarks::for_function(&focus, function);
        if mode == SliceOnly::Excerpts && marks.is_none() { continue; }
        writeln!(out)?;
        ir::header(out, input, function, body)?;
        let fn_effects = effects.as_ref().map(|map| &map[&function]);
        if let Some(e) = fn_effects {
            input.write_declared_dependencies(out, function, e)?;
        }
        function_summary(out, input, &layout, function, fn_effects, effects_err.as_deref())?;
        if input.supplements.report_roots.is_some() {
            let unsupported = input.discovery.graph.diagnostics.iter().filter(|d| d.function == function
                && d.kind == ir_analysis::discover::DiagnosticKind::UnsupportedInstruction).count();
            if unsupported != 0 { writeln!(out, "  Unsupported instruction sites: {unsupported}")?; }
            indexed::write_root_callees(out, input, function)?;
        }
        if let Some(reason) = omitted_blocks(input, mode) {
            ir::summary(out, input, function, body, &layout, reason)?;
            continue;
        }
        ir::body(out, input, function, body, &layout, ir::Listing {
            marks: marks.as_ref(), restricted: mode == SliceOnly::Excerpts, clean_effects: effects.as_ref(),
        })?;
    }
    write_focus_results(out, input, &focus)
}

/// Write just one annotated function from the supplied L1 (not a fresh lift).
pub fn write_ir(out: &mut impl Write, input: &Input<'_>, function: Address) -> io::Result<()> {
    let layout = Layout::build(input.analysis).map_err(io::Error::other)?;
    let body = ir_function(input, function)?;
    let focus = compute_focus(input, Some(function));
    let mode = slice_only(out, input, &focus)?;
    let marks = SliceMarks::for_function(&focus, function);
    if mode == SliceOnly::Excerpts && marks.is_none() {
        return Ok(());
    }
    ir::header(out, input, function, body)?;
    write_declared_body(out, input, function)?;
    if let Some(reason) = omitted_blocks(input, mode) {
        return ir::summary(out, input, function, body, &layout, reason);
    }
    ir::body(out, input, function, body, &layout, ir::Listing {
        marks: marks.as_ref(), restricted: mode == SliceOnly::Excerpts, ..Default::default()
    })
}

/// Why block listings are left out, if they are: `--summary-only`, or a
/// slice-only request with no slice to excerpt. Function evidence stays.
fn omitted_blocks(input: &Input<'_>, mode: SliceOnly) -> Option<&'static str> {
    if input.supplements.summary_only {
        Some("--summary-only")
    } else if mode == SliceOnly::Unavailable {
        Some("no available slice")
    } else {
        None
    }
}

/// Write annotated L1 for all analyzed functions using a shared module layout.
pub fn write_all_ir(out: &mut impl Write, input: &Input<'_>) -> io::Result<()> {
    let layout = Layout::build(input.analysis).map_err(io::Error::other)?;
    for (index, (&function, body)) in input.functions.iter().enumerate() {
        if index != 0 { writeln!(out)?; }
        ir::header(out, input, function, body)?;
        write_declared_body(out, input, function)?;
        ir::body(out, input, function, body, &layout, ir::Listing::default())?;
    }
    Ok(())
}

pub(crate) fn write_ir_with_layout(
    out: &mut impl Write, input: &Input<'_>, function: Address, layout: &Layout<'_>,
) -> io::Result<()> {
    let body = ir_function(input, function)?;
    ir::header(out, input, function, body)?;
    write_declared_body(out, input, function)?;
    ir::body(out, input, function, body, layout, ir::Listing::default())
}

fn write_declared_body(out: &mut impl Write, input: &Input<'_>, function: Address) -> io::Result<()> {
    if let Some(evidence) = input.supplements.declared_evidence(input.discovery, function) {
        writeln!(out, "  declared-contract {}: {evidence}", ir_analysis::Pc::from(function))?;
    }
    Ok(())
}

fn ir_function<'a>(input: &Input<'a>, function: Address) -> io::Result<&'a ir_core::ast::Function> {
    input.functions.get(&function).ok_or_else(|| {
        io::Error::new(io::ErrorKind::NotFound, format!("function {} is not in the analyzed L1", Addr(function)))
    })
}

#[derive(Clone, Copy)]
struct Addr(Address);
impl fmt::Display for Addr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{:#x}/{}", self.0.pc, self.0.context.0)
    }
}

#[derive(Clone, Copy)]
struct At(Site);
impl fmt::Display for At {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0 {
            Site::Inst(block, index) => write!(f, "bb{}.{index}", block.0),
            Site::Term(block) => write!(f, "bb{}.term", block.0),
        }
    }
}

struct Reg<'a>(Option<&'a RegNameFn<'a>>, RegId);
impl fmt::Display for Reg<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.0.and_then(|name| name(self.1)) {
            Some(name) => f.write_str(name),
            None => write!(f, "r#{}", self.1.0),
        }
    }
}

fn regs(out: &mut impl Write, input: &Input<'_>, items: impl IntoIterator<Item = RegId>) -> io::Result<()> {
    list(out, items, ",", |out, reg| write!(out, "{}", Reg(input.supplements.reg_names, reg)))
}

fn list<W: Write, T>(out: &mut W, items: impl IntoIterator<Item = T>, sep: &str,
    mut item: impl FnMut(&mut W, T) -> io::Result<()>,
) -> io::Result<()> {
    let mut items = items.into_iter();
    if let Some(first) = items.next() {
        item(out, first)?;
        for next in items {
            out.write_all(sep.as_bytes())?;
            item(out, next)?;
        }
    }
    Ok(())
}

fn provenance(out: &mut impl Write, map: Option<&Provenance>, site: Site) -> io::Result<()> {
    if let Some(bundle) = map.and_then(|map| map.get(&site)).filter(|bundle| !bundle.is_empty()) {
        write!(out, " @")?;
        list(out, bundle.iter(), "+", |out, src| write!(out, "{}", Addr(src.address)))?;
    }
    Ok(())
}

fn location(out: &mut impl Write, input: &Input<'_>, function: Address, site: Site) -> io::Result<()> {
    write!(out, "{}:{}", Addr(function), At(site))?;
    provenance(out, input.provenance.get(&function), site)
}

fn frame_name(frame: FrameContract) -> &'static str {
    match frame {
        FrameContract::AbiPrivateLocals => "ABI-private-locals",
        FrameContract::StrictFlatMemory => "strict-flat-memory",
    }
}

fn header(out: &mut impl Write, input: &Input<'_>, verbose: bool) -> io::Result<()> {
    let abi = input.abi;
    let view = match input.view {
        IrView::Canonical => "canonical discovery L1",
        IrView::Unconditional => "unconditional L1",
        IrView::FactGuided => "fact-guided L1",
        IrView::Clean { private_stack: false, .. } => "clean L1",
        IrView::Clean { private_stack: true, .. } => "clean private-stack mem2reg L1",
    };
    let (memory, memory_scope) = match input.memory {
        MemoryContract::Normal => ("normal", "no fault register snapshots"),
        MemoryContract::PreciseFaults => ("precise-faults", "fault register snapshots"),
    };
    let frame_scope = match input.frame {
        FrameContract::AbiPrivateLocals => "conforming calls/unrelated stores cannot clobber proved private allocated bytes outside call home; no unmodeled call-accessible stack storage; conforming callees do not clobber prologue return-address/callee-saved spills through an unrelated lower-local pointer",
        FrameContract::StrictFlatMemory => "no private frame isolation; native-width affine recovery only",
    };
    writeln!(out, "Brief {:?} — {view}; {} analyzed / {} discovered functions", input.module,
        input.functions.len(), input.discovery.bodies.len())?;
    if !verbose {
        write!(out, "ABI {:?}; memory={memory}; frame={}; assume-aligned-loads={}",
            input.abi_name, frame_name(input.frame), input.supplements.assume_aligned_loads)?;
        if matches!(input.view, IrView::Clean { .. }) { write!(out, "; presentation only")?; }
        return writeln!(out, " (details: --verbose or --format dossier)");
    }
    writeln!(out, "Contracts: memory={memory} ({memory_scope}); assume-aligned-loads={}; frame={} ({frame_scope})",
        input.supplements.assume_aligned_loads, frame_name(input.frame))?;
    if let IrView::Clean { packs, private_stack } = input.view {
        write!(out, "Presentation only: rule-packs=")?;
        list(out, packs.names(), "+", |out, pack| write!(out, "{pack}"))?;
        write!(out, "; entry-SP alignment seeded={}", input.frame == FrameContract::AbiPrivateLocals)?;
        if private_stack { write!(out, "; {}", ir_analysis::view::PRIVATE_STACK_CONTRACT)?; }
        writeln!(out, "; lossless lift and canonical discovery unchanged")?;
    }
    write!(out, "ABI {:?}: SP={} align={}B home={}B return-adjust={}B pointer={}",
        input.abi_name, Reg(input.supplements.reg_names, abi.stack_pointer), abi.stack_alignment,
        abi.call_stack_home, abi.call_return_stack_adjust, abi.pointer_width)?;
    match abi.pointer_displacement {
        PointerDisplacement::Native => write!(out, " native")?,
        PointerDisplacement::SignExtended(word) => write!(out, " sext({word})")?,
    }
    write!(out, "; return=")?;
    match abi.return_address {
        ReturnAddress::None => write!(out, "unspecified")?,
        ReturnAddress::Stack { context, endian } => write!(out, "[entry SP]/{}/{endian:?}", context.0)?,
        ReturnAddress::Link { reg, contexts } => {
            write!(out, "{}@context(", Reg(input.supplements.reg_names, reg))?;
            list(out, contexts, ",", |out, context| write!(out, "{}", context.0))?;
            write!(out, ")")?;
        }
        ReturnAddress::Interwork { reg } => write!(out, "{} (mode selector)", Reg(input.supplements.reg_names, reg))?,
    }
    for (name, items) in [("args", abi.args), ("results", abi.results), ("callee-saved", abi.callee_saved)] {
        write!(out, "; {name}=[")?;
        regs(out, input, items.iter().copied())?;
        write!(out, "]")?;
    }
    if !abi.fp_args.is_empty() || !abi.fp_results.is_empty() {
        let layout = match abi.arg_banks {
            ArgBankLayout::Independent => "independent",
            ArgBankLayout::PositionalPaired => "positional-paired",
            ArgBankLayout::LeadingFpPrefix => "leading-fp-prefix",
        };
        write!(out, "; argument-bank-layout={layout}; FP/vector args=[")?;
        regs(out, input, abi.fp_args.iter().copied())?;
        write!(out, "]; FP/vector results=[")?;
        regs(out, input, abi.fp_results.iter().copied())?;
        write!(out, "]")?;
    }
    writeln!(out)?;
    write!(out, "Image {:?}", input.image.origin)?;
    if let Some(digest) = input.image.digest { write!(out, " digest={digest:?}")?; }
    let mappings = input.image.mappings;
    write!(out, "; {} image mappings", mappings.len())?;
    // A symbol query may admit a whole ELF's code extents. Show the ranges
    // containing analyzed entries, not thousands of unrelated literal pools.
    let mut relevant: Vec<_> = mappings.iter().filter(|map| {
        input.functions.first_at_or_after(map.guest).is_some_and(|entry| {
            entry.context == map.guest.context && entry.pc - map.guest.pc < map.len
        })
    }).collect();
    relevant.sort_unstable();
    for map in relevant.iter().take(4) {
        write!(out, "; file+{:#x} -> {} +{:#x}B", map.file_offset, Addr(map.guest), map.len)?;
    }
    let omitted = mappings.len() - relevant.len().min(4);
    if omitted != 0 { write!(out, "; {omitted} mappings not shown")?; }
    let mut readonly: Vec<_> = input.image.readonly.iter().collect();
    readonly.sort_unstable_by_key(|&&(start, bytes)| (start, bytes.len()));
    for &(start, bytes) in readonly {
        write!(out, "; caller-readonly [{start:#x},{:#x})", u128::from(start) + bytes.len() as u128)?;
    }
    writeln!(out)?;
    writeln!(out, "Limits: {} functions, {} blocks/function, {} indirect targets/exit",
        input.limits.max_functions, input.limits.max_blocks_per_function, input.limits.max_indirect_targets)?;
    writeln!(out, "Notation: pc/context; bbN.i is a zero-based IR site; @ lists exact source PCs in order. \
        Shapes/signatures are candidates, not source declarations; bounds are inclusive unless marked [start,end).")
}


fn function_summary(
    out: &mut impl Write,
    input: &Input<'_>,
    layout: &Layout<'_>,
    function: Address,
    effects: Option<&Effects>,
    effects_err: Option<&str>,
) -> io::Result<()> {
    if let Some(signature) = input.analysis.signatures.get(&function) {
        write!(out, "  ABI inputs (")?;
        list(out, signature.inputs.iter().filter(|&(reg, _)| input.abi.is_arg_register(*reg)), ", ", |out, (&reg, &node)| {
            write!(out, "{}:{}", Reg(input.supplements.reg_names, reg), objects::node(layout, node))
        })?;
        write!(out, ") -> ABI results (")?;
        list(out, signature.outputs.iter().filter(|&(reg, _)| input.abi.is_result_register(*reg)), ", ", |out, (&reg, &node)| {
            write!(out, "{}:{}", Reg(input.supplements.reg_names, reg), objects::node(layout, node))
        })?;
        write!(out, ")")?;
        if !signature.returns.is_empty() {
            write!(out, "; SSA result evidence (")?;
            list(out, &signature.returns, ", ", |out, &node| write!(out, "{}", objects::node(layout, node)))?;
            write!(out, ")")?;
        }
        writeln!(out)?;
        let mut other_inputs = signature.inputs.iter().filter(|&(reg, _)| !input.abi.is_arg_register(*reg)).peekable();
        let mut other_outputs = signature.outputs.iter().filter(|&(reg, _)| !input.abi.is_result_register(*reg)).peekable();
        if other_inputs.peek().is_some() || other_outputs.peek().is_some() {
            write!(out, "  Other register live-in (")?;
            list(out, other_inputs, ", ", |out, (&reg, &node)| {
                write!(out, "{}:{}", Reg(input.supplements.reg_names, reg), objects::node(layout, node))
            })?;
            write!(out, ") -> possible writes (")?;
            list(out, other_outputs, ", ", |out, (&reg, &node)| {
                write!(out, "{}:{}", Reg(input.supplements.reg_names, reg), objects::node(layout, node))
            })?;
            writeln!(out, ")")?;
        }
    }
    if let Some(e) = effects {
        write!(out, "  May effects (incl. modeled calls): read [")?;
        regs(out, input, e.register_inputs.iter().copied())?;
        write!(out, "] write [")?;
        regs(out, input, e.register_outputs.iter().copied())?;
        write!(out, "]; preserved at normal exits [")?;
        regs(out, input, e.preserved_registers.iter().copied())?;
        write!(out, "]")?;
        // A trap that ends the modeled execution is neither a register nor a
        // memory effect on a path that continues; one whose notification the
        // code runs on from is a handler nothing here analyzed. Device accesses
        // and barriers are opaque host steps, and so is an instruction the lifter
        // did not model: the machine goes on past it, and nothing after it is in
        // these effects.
        let unmodeled = input.analysis.unmodeled.contains(&function);
        let opaque = e.device_read || e.device_write || e.barrier || e.trap_resumes || unmodeled;
        let unknown = e.unknown_call || e.unresolved_indirect || opaque;
        for (text, present) in [("device-read", e.device_read), ("device-write", e.device_write),
            ("trap", e.trap), ("trap handler that returns", e.trap_resumes), ("barrier", e.barrier), ("input", e.read_input),
            ("unknown-call", e.unknown_call),
            ("unresolved-indirect", e.unresolved_indirect),
            ("unmodeled instruction here or below a call (the row lists modeled instructions only)", unmodeled),
            ("unknown regs", unknown),
            ("unknown memory reads", unknown || e.unknown_memory_read),
            ("unknown memory writes", unknown || e.unknown_memory_write)] {
            if present { write!(out, "; {text}")?; }
        }
        if !e.immutable_reads.is_empty() { write!(out, "; {} ordered immutable reads", e.immutable_reads.len())?; }
        writeln!(out)?;
        for (tag, regions) in [("R", &e.memory_reads), ("W", &e.memory_writes)] {
            if !regions.is_empty() {
                write!(out, "    {tag} ")?;
                list(out, regions, ", ", |out, region| memory_region(out, input, region))?;
                writeln!(out)?;
            }
        }
        if !e.out_writes.is_empty() {
            write!(out, "  Out-writes (proved at every modeled return")?;
            if let Some(bit) = e.out_write_mode() {
                write!(out, ", only for calls whose link write establishes mode bit {}", u8::from(bit))?;
            } else {
                write!(out, ", for any caller")?;
            }
            if e.guarded { write!(out, "; under the private-stack value contract")?; }
            writeln!(out, "; each where its address is a multiple of its size in plain RAM, one address per byte keeping what is written):")?;
            for field in &e.out_writes {
                write!(out, "    [entry {} {:+#x}]:{} {}", Reg(input.supplements.reg_names, field.register), field.offset,
                    field.access.width, if field.access.endian == ir_core::ast::Endian::Big { "be" } else { "le" })?;
                if let Some(value) = field.value { write!(out, " {}", Fact(value))?; }
                if !field.origins.is_empty() {
                    write!(out, " payload at ")?;
                    list(out, &field.origins, " or ", |out, region| memory_region(out, input, region))?;
                }
                writeln!(out)?;
            }
        }
        let indirect_callees = e.transitive_callees.difference(&e.direct_callees);
        if indirect_callees.clone().next().is_some() {
            write!(out, "    via modeled calls: ")?;
            list(out, indirect_callees, ", ", |out, &callee| write!(out, "{}", Addr(callee)))?;
            writeln!(out)?;
        }
    } else if let Some(err) = effects_err {
        writeln!(out, "  effects unavailable: {err}")?;
    }
    if let Some(counts) = input.supplements.saturation.and_then(|results| results.get(&function)) {
        writeln!(out, "  L1 ops (before terminators): {} canonical -> {} unconditional / {} guided",
            counts.canonical, counts.unconditional, counts.guided)?;
    }
    if let Some(frame) = input.analysis.frames.get(&function) {
        for web in &frame.scoped {
            let anchor = if web.realigned.is_some() { "realigned-SP" } else { "entry-SP" };
            write!(out, "  local#{} {anchor}{:+}:{}", web.web_id, web.offset, web.width)?;
            if let Some(&node) = input.analysis.scoped_nodes.get(&(function, web.web_id)) {
                write!(out, " {}", objects::node(layout, node))?;
            }
            if web.has_entry { write!(out, " (entry memory reaches read)")?; }
            for (tag, sites) in [("W", &web.writes), ("R", &web.reads)] {
                if sites.is_empty() { continue; }
                write!(out, " {tag}=")?;
                list(out, sites, ",", |out, &site| write!(out, "{}", At(site)))?;
            }
            write!(out, " live=")?;
            let mut blocks = web.live_blocks.iter().map(|b| b.0).peekable();
            let spans = std::iter::from_fn(|| {
                let first = blocks.next()?;
                let mut last = first;
                while let Some(n) = blocks.next_if(|&n| Some(n) == last.checked_add(1)) {
                    last = n;
                }
                Some((first, last))
            });
            list(out, spans, ",", |out, (first, last)| {
                write!(out, "bb{first}")?;
                if last != first { write!(out, "..=bb{last}")?; }
                Ok(())
            })?;
            writeln!(out)?;
        }
        for slot in frame.slots.values().filter(|slot| matches!(slot.lifetime, ir_analysis::frame::SlotLifetime::Escaping)) {
            writeln!(out, "  potentially aliased {:?} slot entry-SP{:+}:{} ({} R/{} W)",
                slot.kind, slot.offset, slot.width, slot.reads.len(), slot.writes.len())?;
        }
    }
    Ok(())
}

fn memory_region(out: &mut impl Write, input: &Input<'_>, region: &MemoryRegion) -> io::Result<()> {
    write!(out, "[")?;
    arithmetic_start(out, region.arithmetic)?;
    region_base(out, input, region.base)?;
    if region.offset != 0 { write!(out, "{}", Offset(i128::from(region.offset)))?; }
    if let Some(stride) = region.stride {
        write!(out, "{:+}*i", stride.step)?;
    }
    arithmetic_end(out, region.arithmetic, Some(region.address_width))?;
    write!(out, "]:{}", region.width)?;
    if let Some((lo, hi)) = region.stride.and_then(|stride| stride.index_bounds) {
        write!(out, " i={lo}..{hi}")?;
    }
    Ok(())
}

fn region_base(out: &mut impl Write, input: &Input<'_>, base: RegionBase) -> io::Result<()> {
    match base {
        RegionBase::Global(base) => write!(out, "{base:#x}"),
        RegionBase::Register(reg) => write!(out, "entry {}", Reg(input.supplements.reg_names, reg)),
        RegionBase::Parameter(index) => write!(out, "arg#{index}"),
        RegionBase::Stack => write!(out, "entry SP"),
        RegionBase::Fresh(site) => write!(out, "allocation at bb{}", site.block),
        RegionBase::Loaded(cell) => write!(out, "pointer loaded from {:#x}:{}", cell.address, cell.width),
        // The cell's own base may be a pointer read through cells before it.
        RegionBase::LoadedFrom(slot) => {
            let last = slot.last();
            if last.repeated {
                region_base(out, input, slot.cell().base)?;
                write!(out, " -> (")?;
                arithmetic_start(out, last.arithmetic)?;
                write!(out, "{}", Offset(i128::from(last.offset)))?;
                if last.step != 0 { write!(out, "+{}*k", last.step)?; }
                arithmetic_end(out, last.arithmetic, None)?;
                return write!(out, ")+:{}", last.width);
            }
            write!(out, "pointer loaded from [")?;
            arithmetic_start(out, last.arithmetic)?;
            region_base(out, input, slot.cell().base)?;
            if last.offset != 0 { write!(out, "{}", Offset(i128::from(last.offset)))?; }
            if last.step != 0 { write!(out, "+{}*k", last.step)?; }
            arithmetic_end(out, last.arithmetic, None)?;
            write!(out, "]:{}", last.width)
        }
    }
}

fn arithmetic_start(out: &mut impl Write, arithmetic: AddressArithmetic) -> io::Result<()> {
    if let AddressArithmetic::SignExtended { word, .. } = arithmetic { write!(out, "sext{word}(")?; }
    Ok(())
}

fn arithmetic_end(out: &mut impl Write, arithmetic: AddressArithmetic, width: Option<Width>) -> io::Result<()> {
    if let AddressArithmetic::SignExtended { outer_offset, .. } = arithmetic {
        write!(out, ")")?;
        if outer_offset != 0 { write!(out, "{}", Offset(i128::from(outer_offset)))?; }
    }
    if let Some(width) = width { write!(out, " mod {width}")?; }
    Ok(())
}

fn relation(relation: Relation) -> &'static str {
    match relation { Relation::Ult => "<u", Relation::Ule => "<=u", Relation::Slt => "<s",
        Relation::Sle => "<=s", Relation::Eq => "==", Relation::Ne => "!=" }
}

struct Fact(AbsVal);
impl fmt::Display for Fact {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let value = self.0;
        let top = AbsVal::top(value.width());
        if value == top { return f.write_str("top"); }
        let (Some((lo, hi)), Some((slo, shi)), Some((zero, one))) =
            (value.unsigned(), value.signed(), value.known_bits()) else { return f.write_str("top"); };
        if lo == hi { return write!(f, "={lo:#x}"); }
        let unsigned = value.unsigned() != top.unsigned();
        if unsigned { write!(f, "u{lo:#x}..{hi:#x}")?; }
        let shift = 64 - value.width().bits();
        let signed_value = |u: u64| ((u << shift) as i64) >> shift;
        let signed = value.signed() != top.signed() && (signed_value(lo), signed_value(hi)) != (slo, shi);
        if signed {
            if unsigned { f.write_str(" ")?; }
            write!(f, "s{slo}..{shi}")?;
        }
        // The interval already fixes its longest common high-bit prefix.
        let varying = u64::BITS - (lo ^ hi).leading_zeros();
        let remaining = u64::MAX >> (u64::BITS - varying);
        let (zero, one) = (zero & remaining, one & remaining);
        if zero | one != 0 {
            if signed || unsigned { f.write_str(" ")?; }
            write!(f, "bits(z={zero:#x},o={one:#x})")?;
        }
        Ok(())
    }
}

/// Write only the requested may-dependence slices, in the analyzed site namespace.
pub fn write_focus(out: &mut impl Write, input: &Input<'_>) -> io::Result<()> {
    write_focus_results(out, input, &compute_focus(input, None))
}

type FocusResult<'a> = (Focus<'a>, Result<Slice, String>);

fn focus_policy(policy: MemoryPolicy<'_>) -> &'static str {
    match policy {
        MemoryPolicy::Generic => "generic shared bus",
        MemoryPolicy::PlainRam { .. } => "plain byte RAM",
    }
}

fn focus_frame(policy: MemoryPolicy<'_>) -> Option<&ir_analysis::frame::Frame> {
    match policy {
        MemoryPolicy::Generic => None,
        MemoryPolicy::PlainRam { frame } => frame,
    }
}

fn compute_focus<'a>(input: &Input<'a>, function: Option<Address>) -> Vec<FocusResult<'a>> {
    let mut requests: Vec<_> = input.supplements.focus.iter().copied()
        .filter(|request| function.is_none_or(|function| function == request.function))
        .collect();
    requests.sort_by_key(|request| {
        (request.function, focus_policy(request.policy), request.seed, request.direction, request.label)
    });
    let mut cached = None;
    let mut results = Vec::with_capacity(requests.len());
    for request in requests {
        let key = (request.function, focus_policy(request.policy), focus_frame(request.policy).map(std::ptr::from_ref));
        if cached.as_ref().is_none_or(|(last, _)| *last != key) {
            let graph = input.functions.get(&request.function).ok_or_else(|| "focus function is not analyzed".to_owned())
                .and_then(|body| SliceGraph::with_policy(body, request.policy));
            cached = Some((key, graph));
        }
        let graph = &cached.as_ref().expect("focus graph entry installed").1;
        let slice = graph.as_ref().map_err(Clone::clone).and_then(|graph| match request.direction {
            SliceDirection::Backward => graph.backward(Seed::Site(request.seed)),
            SliceDirection::Forward => graph.forward(Seed::Site(request.seed)),
        });
        results.push((request, slice));
    }
    results
}

struct SliceMarks<'a> {
    blocks: Cow<'a, BTreeSet<BlockId>>,
    sites: Cow<'a, BTreeSet<Site>>,
}

impl<'a> SliceMarks<'a> {
    fn for_function(results: &'a [FocusResult<'_>], function: Address) -> Option<Self> {
        let start = results.partition_point(|(request, _)| request.function < function);
        let mut slices = results[start..].iter().take_while(|(request, _)| request.function == function)
            .filter_map(|(_, result)| result.as_ref().ok());
        let first = slices.next()?;
        let mut marks = Self { blocks: Cow::Borrowed(&first.blocks), sites: Cow::Borrowed(&first.sites) };
        for slice in slices {
            marks.blocks.to_mut().extend(slice.blocks.iter().copied());
            marks.sites.to_mut().extend(slice.sites.iter().copied());
        }
        Some(marks)
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum SliceOnly {
    /// Full listings.
    Off,
    /// Listings restricted to slice marks; unmarked functions are skipped.
    Excerpts,
    /// A slice-only request with no available slice: function evidence
    /// without blocks, never the unfiltered L1.
    Unavailable,
}

fn slice_only(out: &mut impl Write, input: &Input<'_>, focus: &[FocusResult<'_>]) -> io::Result<SliceOnly> {
    if !input.supplements.slice_only { return Ok(SliceOnly::Off); }
    if focus.iter().any(|(_, result)| result.is_ok()) {
        writeln!(out, "\nSlice-only L1 excerpts (may-dependence, not executable IR; operands or targets may refer to omitted lines):")?;
        Ok(SliceOnly::Excerpts)
    } else {
        writeln!(out, "\nSlice-only selection has no available slice; L1 blocks omitted.")?;
        Ok(SliceOnly::Unavailable)
    }
}

fn write_focus_results(out: &mut impl Write, input: &Input<'_>, results: &[FocusResult<'_>]) -> io::Result<()> {
    if results.is_empty() { return Ok(()); }
    writeln!(out, "\nFocused may-dependence (conditional on reaching/succeeding at the seed):")?;
    for (request, result) in results {
        let direction = match request.direction { SliceDirection::Backward => "backward", SliceDirection::Forward => "forward" };
        write!(out, "  {direction} {:?} [{}",
            request.label, focus_policy(request.policy))?;
        if let Some(frame) = focus_frame(request.policy) { write!(out, ", {}", frame_name(frame.contract()))?; }
        write!(out, "] ")?;
        location(out, input, request.function, request.seed)?;
        let slice = match result {
            Ok(slice) => slice,
            Err(error) => { writeln!(out, ": unknown ({error:?})")?; continue; }
        };
        if input.supplements.slice_only {
            // Sites and PCs already appear beside the excerpt. Report input kinds
            // and dependencies per seed instead of repeating every site ID.
            let ops = slice.sites.iter().filter(|s| matches!(s, Site::Inst(..))).count();
            writeln!(out, ": {} blocks, {ops} ops, {} terminators; entry params={}, phi={}, regs={}{}; entry memory={}, host={}; reads: memory={}, input={}, opaque={}",
                slice.blocks.len(), slice.sites.len() - ops, slice.params.len(), slice.block_params.len(),
                slice.input_regs.len(), if slice.other_input_regs { "+unknown" } else { "" },
                slice.entry_memory, slice.entry_host_state, slice.memory_reads.len(), slice.input_reads.len(), slice.opaque_sites.len())?;
            continue;
        }
        write!(out, ": {} sites", slice.sites.len())?;
        for (text, present) in [("entry memory", slice.entry_memory), ("entry host state", slice.entry_host_state),
            ("other input regs", slice.other_input_regs)] {
            if present { write!(out, "; {text}")?; }
        }
        if !slice.input_regs.is_empty() {
            write!(out, "; regs=")?;
            regs(out, input, slice.input_regs.iter().copied())?;
        }
        if !slice.params.is_empty() {
            write!(out, "; params=")?;
            list(out, &slice.params, ",", |out, value| write!(out, "%{}", value.0))?;
        }
        if !slice.block_params.is_empty() {
            write!(out, "; phi=")?;
            list(out, &slice.block_params, ",", |out, (block, value)| write!(out, "bb{}:%{}", block.0, value.0))?;
        }
        if !slice.blocks.is_empty() {
            write!(out, "; blocks=")?;
            list(out, &slice.blocks, ",", |out, block| write!(out, "bb{}", block.0))?;
        }
        writeln!(out)?;
        if !slice.sites.is_empty() {
            write!(out, "    ")?;
            list(out, &slice.sites, ", ", |out, &site| {
                write!(out, "{}", At(site))?;
                if slice.memory_reads.contains(&site) { write!(out, ":read")?; }
                if slice.input_reads.contains(&site) { write!(out, ":input")?; }
                if slice.opaque_sites.contains(&site) { write!(out, ":opaque")?; }
                provenance(out, input.provenance.get(&request.function), site)
            })?;
            writeln!(out)?;
        }
    }
    Ok(())
}
