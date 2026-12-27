use arch_common::Lifter;
use arch_common::abi::O32;
use arch_mips::Vr4300;
use ir_analysis::{
    Node,
    effects::{self, MemoryRegion, RegionBase},
    frame::{FrameContract, SlotLifetime},
    globals,
    layout::Layout,
    slice::{Seed, SliceGraph},
    view::IrView,
};
use ir_core::{
    ast::{BlockId, Function, Op, RegId},
    provenance::{Address, Site},
};
use ir_report::dossier::Input;
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Write},
};

fn reg(r: RegId) -> &'static str {
    Vr4300.register(r).map_or("?", |d| d.name)
}
fn regs(set: &BTreeSet<RegId>) -> String {
    set.iter().map(|&r| reg(r)).collect::<Vec<_>>().join(", ")
}
fn interface(layout: &Layout<'_>, ports: &BTreeMap<RegId, Node>) -> String {
    ports
        .iter()
        .map(|(&r, &n)| format!("{}: {}", reg(r), layout.render_node(n)))
        .collect::<Vec<_>>()
        .join(", ")
}
fn regions(
    out: &mut impl Write,
    label: &str,
    regions: &BTreeSet<MemoryRegion>,
    unknown: bool,
) -> io::Result<()> {
    use ir_analysis::stride::AddressArithmetic;

    writeln!(
        out,
        "  {label}: {} known regions{}",
        regions.len(),
        if unknown { " + unknown" } else { "" }
    )?;
    for r in regions.iter().take(6) {
        // A pointer read through cells shows each cell's own base first.
        fn region_base(base: RegionBase) -> String {
            match base {
                RegionBase::Global(a) => format!("{a:#x}"),
                RegionBase::Stack => "entry $sp".into(),
                RegionBase::Fresh(site) => format!("allocation at bb{}", site.block),
                RegionBase::Register(r) => format!("entry {}", reg(r)),
                RegionBase::Parameter(i) => format!("param[{i}]"),
                RegionBase::Loaded(cell) => format!("pointer loaded from {:#x}", cell.address),
                RegionBase::LoadedFrom(slot) => {
                    let (root, last) = (region_base(slot.cell().base), slot.last());
                    let step = if last.step == 0 {
                        String::new()
                    } else {
                        format!("+{}*k", last.step)
                    };
                    if last.repeated {
                        let displacement = format!(
                            "{}{step}",
                            ir_index::display::Offset(i128::from(last.offset))
                        );
                        return match last.arithmetic {
                            AddressArithmetic::Native => format!("{root} -> ({displacement})+"),
                            AddressArithmetic::SignExtended { word, outer_offset } => {
                                format!("{root} -> (sext[{word}]({displacement}){outer_offset:+})+")
                            }
                        };
                    }
                    match last.arithmetic {
                        AddressArithmetic::Native => {
                            format!("pointer loaded from [{root}{:+}{step}]", last.offset)
                        }
                        AddressArithmetic::SignExtended { word, outer_offset } => format!(
                            "pointer loaded from [sext[{word}]({root}{:+}{step}){outer_offset:+}]",
                            last.offset
                        ),
                    }
                }
            }
        }
        let root = region_base(r.base);
        write!(out, "    ")?;
        if let AddressArithmetic::SignExtended { word, .. } = r.arithmetic {
            write!(out, "sext[{word}](")?;
        }
        write!(out, "{root}{:+}", r.offset)?;
        if let Some(stride) = r.stride {
            write!(out, "{:+}*i", stride.step)?;
        }
        if let AddressArithmetic::SignExtended { outer_offset, .. } = r.arithmetic {
            write!(out, "){outer_offset:+}")?;
        }
        write!(out, " {} @{}", r.width, r.address_width)?;
        if let Some((lo, hi)) = r.stride.and_then(|stride| stride.index_bounds) {
            write!(out, " index [{lo}..{hi}]")?;
        }
        writeln!(out)?;
    }
    if regions.len() > 6 {
        writeln!(out, "    ... {} more regions", regions.len() - 6)?;
    }
    Ok(())
}

pub(super) fn show(out: &mut impl Write, input: &Input<'_>) -> io::Result<()> {
    let d = input.discovery;
    let a = input.analysis;
    input
        .supplements
        .write_declared_contracts(out, "  Contract: ")?;
    if let Some(notice) = input.supplements.type_notice {
        writeln!(out, "Note: {notice}")?;
    }
    match input.view {
        IrView::FactGuided => {
            writeln!(
                out,
                "Fact-guided L1: core rules and definition facts from unconstrained entry; discovery sites are canonical L1"
            )?;
        }
        IrView::Clean {
            private_stack,
            packs,
        } => {
            writeln!(
                out,
                "Clean L1: rule packs [{}] with definition facts; discovery sites are canonical L1",
                packs.names().collect::<Vec<_>>().join(", ")
            )?;
            writeln!(
                out,
                "  ABI entry SP alignment seeded: {}",
                input.frame == FrameContract::AbiPrivateLocals
            )?;
            if private_stack {
                writeln!(
                    out,
                    "  Private-stack mem2reg: {}",
                    ir_analysis::view::PRIVATE_STACK_CONTRACT
                )?;
            }
        }
        IrView::Canonical | IrView::Unconditional => {}
    }
    let layout = Layout::build(a).map_err(io::Error::other)?;
    let effects = effects::summarize(input.functions, a, &O32).map_err(io::Error::other)?;
    let globals = globals::aggregate(a, input.functions, &effects);
    writeln!(out, "Call graph: {} discovered functions", d.bodies.len())?;
    for (&entry, f) in input.functions {
        let e = &effects[&entry];
        writeln!(
            out,
            "{:#018x}: {} L1 blocks; callees [{}]",
            entry.pc,
            f.blocks.len(),
            e.direct_callees
                .iter()
                .map(|a| format!("{:#x}", a.pc))
                .collect::<Vec<_>>()
                .join(", ")
        )?;
        input.write_declared_dependencies(out, entry, e)?;
        if input.view == IrView::Canonical {
            writeln!(
                out,
                "  {}",
                ir_analysis::value::compare_saturation(f).map_err(io::Error::other)?
            )?;
            let packed = ir_analysis::value::optimize_with_rule_packs(
                f.clone(),
                ir_passes::saturate::RulePacks::for_mips(),
            )
            .map_err(io::Error::other)?;
            writeln!(
                out,
                "  ISA + compiler-idiom packs, definition facts only: {} ops",
                packed.blocks.iter().map(|b| b.insts.len()).sum::<usize>()
            )?;
        } else {
            let count = |body: &Function| {
                body.blocks
                    .iter()
                    .map(|block| block.insts.len())
                    .sum::<usize>()
            };
            writeln!(
                out,
                "  L1 ops: canonical {}, reported {}",
                count(d.bodies[&entry].function()),
                count(f)
            )?;
        }
        let instructions = f.blocks.iter().flat_map(|b| &b.insts);
        let fp = instructions
            .clone()
            .filter(|i| matches!(i.op, Op::Fp(_)))
            .count();
        let cop1 = instructions.filter(|i| {
            matches!(i.op, Op::ReadReg(r, _) | Op::WriteReg(r, _)
                if (arch_common::registers::mips::FPR0.0..=arch_common::registers::mips::FCSR.0).contains(&r.0))
        }).count();
        if fp != 0 || cop1 != 0 {
            writeln!(
                out,
                "  Local COP1: {fp} floating operations; {cop1} FPR/FCSR accesses"
            )?;
        }
        let sig = &a.signatures[&entry];
        writeln!(
            out,
            "  Signature evidence: [{}] -> [{}]",
            interface(&layout, &sig.inputs),
            interface(&layout, &sig.outputs)
        )?;
        writeln!(
            out,
            "  May read registers [{}]; may write [{}]",
            regs(&e.register_inputs),
            regs(&e.register_outputs)
        )?;
        if !e.preserved_registers.is_empty() {
            writeln!(
                out,
                "  Preserved entry registers (ABI): [{}]",
                regs(&e.preserved_registers)
            )?;
        }
        let flags = [
            (e.trap, "trap"),
            (e.read_input, "host input"),
            (e.barrier, "barrier"),
            (e.device_read, "device read"),
            (e.device_write, "device write"),
            (e.unresolved_indirect, "dynamic exit"),
            (e.unknown_call, "external/unknown call"),
        ];
        writeln!(
            out,
            "  Other effects: {}",
            flags
                .into_iter()
                .filter_map(|(used, s)| used.then_some(s))
                .collect::<Vec<_>>()
                .join(", ")
        )?;
        regions(out, "Reads", &e.memory_reads, e.unknown_memory_read)?;
        regions(out, "Writes", &e.memory_writes, e.unknown_memory_write)?;
        if !e.immutable_reads.is_empty() {
            writeln!(
                out,
                "  Immutable reads: {} originating L1 sites",
                e.immutable_reads.len()
            )?;
        }
        let frame = &a.frames[&entry];
        let coarse: Vec<_> = frame
            .slots
            .values()
            .filter(|s| s.lifetime == SlotLifetime::Escaping)
            .collect();
        writeln!(
            out,
            "  Stack: {} scoped webs, {} coarse slots",
            frame.scoped.len(),
            coarse.len()
        )?;
        for local in layout.locals(entry).iter().take(12) {
            let s = local.slot;
            writeln!(
                out,
                "    SP{:+} {} web#{}: {}; W{} R{} in {} blocks",
                s.offset,
                s.width,
                s.web_id,
                layout.render_node(local.node),
                s.writes.len(),
                s.reads.len(),
                s.live_blocks.len()
            )?;
        }
        if frame.scoped.len() > 12 {
            writeln!(out, "    ... {} more webs", frame.scoped.len() - 12)?;
        }
        for s in coarse.iter().take(8) {
            writeln!(
                out,
                "    SP{:+} {} coarse: W{} R{}",
                s.offset,
                s.width,
                s.writes.len(),
                s.reads.len()
            )?;
        }
        if coarse.len() > 8 {
            writeln!(out, "    ... {} more coarse slots", coarse.len() - 8)?;
        }
        for region in layout.regions().iter().filter(|r| r.key.function == entry) {
            writeln!(out, "  {}", layout.render_region(region))?;
        }
        let seed = f.blocks.iter().enumerate().find_map(|(n, b)| {
            b.insts
                .iter()
                .enumerate()
                .rev()
                .find(|(_, i)| matches!(i.op, Op::WriteReg(RegId(2), _)))
                .map(|(i, _)| (Site::Inst(BlockId(n as u32), i), "write $v0"))
        });
        if let Some((site, label)) = seed {
            let slice = SliceGraph::new(f)
                .and_then(|g| g.backward(Seed::Site(site)))
                .map_err(io::Error::other)?;
            let total: usize = f.blocks.iter().map(|b| 1 + b.insts.len()).sum();
            writeln!(
                out,
                "  Backward slice ({label} {site:?}, generic bus): {}/{total} IR sites; entry regs [{}]",
                slice.sites.len(),
                regs(&slice.input_regs)
            )?;
        }
    }
    writeln!(
        out,
        "Immutable literals ({} ordered read sites):",
        a.immutable_literals.len()
    )?;
    for (&(function, site), literal) in a.immutable_literals.iter().take(12) {
        write!(
            out,
            "  [{:#018x}] {} {:?} (align {}) = {} at {:#018x} {site:?}",
            literal.address,
            literal.access.width,
            literal.access.endian,
            literal.access.align,
            literal.value_hex(),
            function.pc,
        )?;
        if let Some(pc) = literal.pc {
            write!(out, " (PC {:#018x})", pc.pc)?;
        }
        writeln!(out)?;
    }
    if a.immutable_literals.len() > 12 {
        writeln!(
            out,
            "  ... {} more read sites",
            a.immutable_literals.len() - 12
        )?;
    }
    writeln!(
        out,
        "Consolidated layouts: {} top-level shapes",
        layout.shapes().len()
    )?;
    for shape in layout.shapes().iter().take(12) {
        writeln!(out, "{}", layout.render_shape(shape.id))?;
    }
    if layout.shapes().len() > 12 {
        writeln!(out, "... {} more shapes", layout.shapes().len() - 12)?;
    }
    writeln!(
        out,
        "Global observations: {} clusters, {} pointer cells",
        globals.clusters.len(),
        globals.pointer_cells.len()
    )?;
    for g in globals.clusters.iter().take(12) {
        for (&(addr, w), sites) in g.direct.iter().take(6) {
            writeln!(
                out,
                "  [{addr:#018x}] {w}: R{} W{}",
                sites.reads.len(),
                sites.writes.len()
            )?;
        }
        for s in g.strided.keys() {
            writeln!(out, "  table {:#018x} stride {:+}", s.base, s.stride)?;
        }
    }
    for c in globals.pointer_cells.keys().take(12) {
        writeln!(out, "  pointer cell [{:#018x}] {}", c.address, c.width)?;
    }
    writeln!(
        out,
        "Discovery diagnostics: {} (returns remain indirect)",
        d.graph.diagnostics.len()
    )?;
    for diag in d.graph.diagnostics.iter().take(24) {
        write!(
            out,
            "  {:#018x} in {:#018x}: {:?}",
            diag.source.pc, diag.function.pc, diag.kind
        )?;
        if let Some(Address { pc, .. }) = diag.target {
            write!(out, " -> {pc:#018x}")?;
        }
        writeln!(out)?;
    }
    if d.graph.diagnostics.len() > 24 {
        writeln!(
            out,
            "  ... {} more diagnostics",
            d.graph.diagnostics.len() - 24
        )?;
    }
    Ok(())
}
