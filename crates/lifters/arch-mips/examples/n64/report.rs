use arch_common::Lifter;
use arch_mips::{O32, Vr4300};
use ir_analysis::{
    Analysis, Node,
    discover::Discovery,
    effects::{self, MemoryRegion, RegionBase},
    frame::SlotLifetime,
    globals,
    layout::Layout,
    slice::{Seed, SliceGraph},
};
use ir_core::{
    ast::{BlockId, Op, RegId},
    provenance::{Address, Site},
};
use std::collections::{BTreeMap, BTreeSet};

fn reg(r: RegId) -> &'static str {
    Vr4300.register(r).map_or("?", |d| d.name)
}
fn regs(set: &BTreeSet<RegId>) -> String {
    set.iter().map(|&r| reg(r)).collect::<Vec<_>>().join(", ")
}
fn interface(layout: &Layout<'_>, ports: &BTreeMap<RegId, Node>) -> String {
    ports
        .iter()
        .map(|(&r, &n)| format!("${}: {}", reg(r), layout.render_node(n)))
        .collect::<Vec<_>>()
        .join(", ")
}
fn regions(label: &str, regions: &BTreeSet<MemoryRegion>, unknown: bool) {
    use ir_analysis::stride::AddressArithmetic;

    println!(
        "  {label}: {} known regions{}",
        regions.len(),
        if unknown { " + unknown" } else { "" }
    );
    for r in regions.iter().take(6) {
        let root = match r.base {
            RegionBase::Global(a) => format!("{a:#x}"),
            RegionBase::Stack => "entry $sp".into(),
            RegionBase::Register(r) => format!("entry ${}", reg(r)),
            RegionBase::Parameter(i) => format!("param[{i}]"),
        };
        print!("    ");
        if let AddressArithmetic::SignExtended { word, .. } = r.arithmetic {
            print!("sext[{word}](");
        }
        print!("{root}{:+}", r.offset);
        if let Some(stride) = r.stride {
            print!("{:+}*i", stride.step);
        }
        if let AddressArithmetic::SignExtended { outer_offset, .. } = r.arithmetic {
            print!("){outer_offset:+}");
        }
        print!(" {} @{}", r.width, r.address_width);
        if let Some((lo, hi)) = r.stride.and_then(|stride| stride.index_bounds) {
            print!(" index [{lo}..{hi}]");
        }
        println!();
    }
    if regions.len() > 6 {
        println!("    ... {} more regions", regions.len() - 6);
    }
}

pub(super) fn show(d: &Discovery, a: &Analysis) -> Result<(), String> {
    let layout = Layout::build(a)?;
    let effects = effects::summarize(&d.functions, a, &O32)?;
    let globals = globals::aggregate(a, &d.functions, &effects);
    println!("Call graph: {} discovered functions", d.functions.len());
    for (&entry, f) in &d.functions {
        let e = &effects[&entry];
        println!(
            "{:#018x}: {} L1 blocks; callees [{}]",
            entry.pc,
            f.blocks.len(),
            e.direct_callees
                .iter()
                .map(|a| format!("{:#x}", a.pc))
                .collect::<Vec<_>>()
                .join(", ")
        );
        println!("  {}", ir_analysis::value::compare_saturation(f)?);
        let instructions = f.blocks.iter().flat_map(|b| &b.insts);
        let fp = instructions.clone().filter(|i| matches!(i.op, Op::Fp(_))).count();
        let cop1 = instructions.filter(|i| {
            matches!(i.op, Op::ReadReg(r, _) | Op::WriteReg(r, _)
                if (arch_mips::FPR0.0..=arch_mips::FCSR.0).contains(&r.0))
        }).count();
        if fp != 0 || cop1 != 0 {
            println!("  Local COP1: {fp} floating operations; {cop1} FPR/FCSR accesses");
        }
        let sig = &a.signatures[&entry];
        println!(
            "  Signature evidence: [{}] -> [{}]",
            interface(&layout, &sig.inputs),
            interface(&layout, &sig.outputs)
        );
        println!(
            "  May read registers [{}]; may write [{}]",
            regs(&e.register_inputs),
            regs(&e.register_outputs)
        );
        if !e.preserved_registers.is_empty() {
            println!("  Preserved entry registers (ABI): [{}]", regs(&e.preserved_registers));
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
        println!(
            "  Other effects: {}",
            flags
                .into_iter()
                .filter_map(|(used, s)| used.then_some(s))
                .collect::<Vec<_>>()
                .join(", ")
        );
        regions("Reads", &e.memory_reads, e.unknown_memory_read);
        regions("Writes", &e.memory_writes, e.unknown_memory_write);
        if !e.immutable_reads.is_empty() {
            println!("  Immutable reads: {} originating L1 sites", e.immutable_reads.len());
        }
        let frame = &a.frames[&entry];
        let coarse: Vec<_> = frame
            .slots
            .values()
            .filter(|s| s.lifetime == SlotLifetime::Escaping)
            .collect();
        println!(
            "  Stack: {} scoped webs, {} coarse slots",
            frame.scoped.len(),
            coarse.len()
        );
        for local in layout.locals(entry).iter().take(12) {
            let s = local.slot;
            println!(
                "    SP{:+} {} web#{}: {}; W{} R{} in {} blocks",
                s.offset,
                s.width,
                s.web_id,
                layout.render_node(local.node),
                s.writes.len(),
                s.reads.len(),
                s.live_blocks.len()
            );
        }
        if frame.scoped.len() > 12 {
            println!("    ... {} more webs", frame.scoped.len() - 12);
        }
        for s in coarse.iter().take(8) {
            println!(
                "    SP{:+} {} coarse: W{} R{}",
                s.offset,
                s.width,
                s.writes.len(),
                s.reads.len()
            );
        }
        if coarse.len() > 8 {
            println!("    ... {} more coarse slots", coarse.len() - 8);
        }
        for region in layout.regions().iter().filter(|r| r.key.function == entry) {
            println!("  {}", layout.render_region(region));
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
            let slice = SliceGraph::new(f)?.backward(Seed::Site(site))?;
            let total: usize = f.blocks.iter().map(|b| 1 + b.insts.len()).sum();
            println!(
                "  Backward slice ({label} {site:?}, generic bus): {}/{total} IR sites; entry regs [{}]",
                slice.sites.len(),
                regs(&slice.input_regs)
            );
        }
    }
    println!("Immutable literals ({} ordered read sites):", a.immutable_literals.len());
    for (&(function, site), literal) in a.immutable_literals.iter().take(12) {
        print!(
            "  [{:#018x}] {} {:?} (align {}) = {} at {:#018x} {site:?}",
            literal.address, literal.access.width, literal.access.endian,
            literal.access.align, literal.value_hex(), function.pc,
        );
        if let Some(pc) = literal.pc {
            print!(" (PC {:#018x})", pc.pc);
        }
        println!();
    }
    if a.immutable_literals.len() > 12 {
        println!("  ... {} more read sites", a.immutable_literals.len() - 12);
    }
    println!(
        "Consolidated layouts: {} top-level shapes",
        layout.shapes().len()
    );
    for shape in layout.shapes().iter().take(12) {
        println!("{}", layout.render_shape(shape.id));
    }
    if layout.shapes().len() > 12 {
        println!("... {} more shapes", layout.shapes().len() - 12);
    }
    println!(
        "Global observations: {} clusters, {} pointer cells",
        globals.clusters.len(),
        globals.pointer_cells.len()
    );
    for g in globals.clusters.iter().take(12) {
        for (&(addr, w), sites) in g.direct.iter().take(6) {
            println!(
                "  [{addr:#018x}] {w}: R{} W{}",
                sites.reads.len(),
                sites.writes.len()
            );
        }
        for s in g.strided.keys() {
            println!("  table {:#018x} stride {:+}", s.base, s.stride);
        }
    }
    for c in globals.pointer_cells.keys().take(12) {
        println!("  pointer cell [{:#018x}] {}", c.address, c.width);
    }
    println!(
        "Discovery diagnostics: {} (returns remain indirect)",
        d.diagnostics.len()
    );
    for diag in d.diagnostics.iter().take(24) {
        print!(
            "  {:#018x} in {:#018x}: {:?}",
            diag.source.pc, diag.function.pc, diag.kind
        );
        if let Some(Address { pc, .. }) = diag.target {
            print!(" -> {pc:#018x}");
        }
        println!();
    }
    if d.diagnostics.len() > 24 {
        println!("  ... {} more diagnostics", d.diagnostics.len() - 24);
    }
    Ok(())
}
