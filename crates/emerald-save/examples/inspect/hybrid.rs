use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::BufReader,
    path::{Path, PathBuf},
};

use arch_common::image_sha1;
use arch_gba::{
    AAPCS, ARM, THUMB,
    bus::{Region, region},
    hardware::{Label, registers_at},
    trace::{Boundary, Bus, Step, Trace},
};
use emerald_save::trace_replay::{Stats, verify};
use ir_analysis::{
    AccessKind, Analysis, analyze_with_provenance,
    discover::{
        DiagnosticKind, Discovery, EdgeEvidence, Limits, ObservedTargetKind, ObservedTargets,
        discover_with_observed,
    },
    slice::{Seed, Slice, SliceGraph},
    value::optimize_with_fact_sources,
};
use ir_core::{
    ast::{BlockId, Function, Inst, Op, Term},
    provenance::{Address, Site},
};
use ir_sat::resolve::PathSatResolver;

use super::{
    real::{self, Program, ROM, ROM_END},
    report::{self, Module, ir_site, operand, pc, preview, rows},
};

const ROWS: usize = 16;
const WITNESSES: usize = 5;

struct Capture {
    path: PathBuf,
    trace: Trace,
    rom_steps: usize,
    replay: Stats,
}

fn hex_digest(digest: [u8; 20]) -> String {
    use std::fmt::Write;
    let mut repr = String::with_capacity(40);
    for byte in digest {
        let _ = write!(repr, "{byte:02x}");
    }
    repr
}

fn check_opcode(rom: &[u8], address: Address, opcode: u32) -> Result<bool, String> {
    if !(ROM..ROM_END).contains(&address.pc) {
        return Ok(false); // Replay only: no independently identified code bytes.
    }
    let bytes = match address.context {
        ARM => 4,
        THUMB if opcode <= u32::from(u16::MAX) => 2,
        THUMB => return Err("oversized Thumb opcode".into()),
        _ => return Err("not a GBA instruction context".into()),
    };
    let image = real::rom_bytes(rom, address.pc, bytes)?;
    if image != &opcode.to_le_bytes()[..bytes] {
        return Err(format!("recorded opcode {opcode:#x} disagrees with ROM bytes {image:02x?}"));
    }
    Ok(true)
}

fn check_rom_reads(step: &Step, readonly: &[(u64, &[u8])]) -> Result<(), String> {
    // Strict replay consumes observed cartridge reads. Where the static loader
    // has independently verified immutable bytes, also check those against ROM.
    for bus in step.bus.iter().filter(|bus| !bus.write) {
        let address = u64::from(bus.address);
        let Some(idx) = readonly.partition_point(|(start, _)| *start <= address).checked_sub(1) else {
            continue;
        };
        let (start, image) = readonly[idx];
        let offset = (address - start) as usize;
        let len = usize::from(bus.bytes);
        if let Some(expected) = image.get(offset..offset + len)
            && expected != &bus.value.to_le_bytes()[..len]
        {
            return Err(format!("recorded ROM read at {address:#x} disagrees with ROM bytes {expected:02x?}"));
        }
    }
    Ok(())
}

impl Capture {
    fn load(
        path: PathBuf,
        rom: &[u8],
        digest: [u8; 20],
        readonly: &[(u64, &[u8])],
    ) -> Result<Self, String> {
        let checked = || {
            let trace = Trace::parse(BufReader::new(File::open(&path).map_err(|e| e.to_string())?))?;
            if trace.rom_sha1 != digest {
                return Err(format!(
                    "trace ROM SHA-1 {} does not match local ROM {}",
                    hex_digest(trace.rom_sha1),
                    hex_digest(digest),
                ));
            }
            let mut rom_steps = 0;
            for (i, step) in trace.steps.iter().enumerate() {
                let error = |e| format!("step #{} {}: {e}", i + 1, pc(step.address));
                rom_steps += usize::from(check_opcode(rom, step.address, step.opcode).map_err(error)?);
                check_rom_reads(step, readonly).map_err(error)?;
            }
            let replay = verify(&trace)?;
            Ok((trace, rom_steps, replay))
        };
        let (trace, rom_steps, replay) = checked().map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Self { path, trace, rom_steps, replay })
    }
}

#[derive(Clone, Copy)]
struct Occurrence {
    capture: usize,
    step: usize,
}

impl Occurrence {
    fn label(self) -> String {
        format!("T{}#{}", self.capture + 1, self.step + 1)
    }
}

struct TransferWitness {
    hit: Occurrence,
    previous: Option<(Address, Address)>,
}

impl TransferWitness {
    fn label(&self, names: &BTreeMap<Address, String>) -> String {
        let hit = self.hit.label();
        match self.previous {
            Some((address, function)) => {
                format!("{hit} (from sampled {} in {})", pc(address), named(names, function))
            }
            None => hit,
        }
    }
}

type Transfers = BTreeMap<(Address, Address), Vec<TransferWitness>>;

fn thunk(program: &Program<'_>, step: &Step) -> bool {
    // A trace logs other BX instructions too, including returns that pop a
    // dynamically chosen register. Only named register-call thunks seed entries.
    let Some((_, register)) = program.names.get(&step.address)
        .and_then(|name| name.rsplit_once("_call_via_r")) else { return false; };
    let Ok(register) = register.parse::<u32>() else { return false; };
    step.address.context == THUMB
        && register <= 12
        && step.opcode == (0x4700 | register << 3)
        && program.entry_containing(step.address) == Some(step.address)
}

fn observations(captures: &[Capture], program: &Program<'_>) -> (ObservedTargets, Transfers) {
    let mut targets = ObservedTargets::default();
    let mut transfers = Transfers::new();
    let mut observation_only = BTreeMap::<_, Vec<Occurrence>>::new();
    for (capture, data) in captures.iter().enumerate() {
        for (index, step) in data.trace.steps.iter().enumerate() {
            let Some(target) = step.indirect else { continue; };
            let hit = Occurrence { capture, step: index };
            let reason = if !thunk(program, step) {
                Some("not a recognized register-call thunk")
            } else if target == step.address || program.entry_containing(target) != Some(target) {
                Some("no independent executable destination entry")
            } else {
                None
            };
            if let Some(reason) = reason {
                observation_only.entry((step.address, target, reason)).or_default().push(hit);
                continue;
            }
            targets.insert(step.address, target, ObservedTargetKind::ExternalEntry);
            let previous = index.checked_sub(1)
                .map(|before| &data.trace.steps[before])
                .filter(|before| before.state.address() == step.address)
                .and_then(|before| program.entry_containing(before.address)
                    .map(|entry| (before.address, entry)));
            transfers.entry((step.address, target)).or_default().push(TransferWitness {
                hit,
                previous,
            });
        }
    }
    let not_used = observation_only.values().map(Vec::len).sum::<usize>();
    println!("Thunk hints: {} distinct transfers; {not_used} observations not used as hints", transfers.len());
    rows(observation_only, ROWS, "  ", |((source, target, reason), hits)| {
        let destination = match program.entry_containing(target) {
            Some(entry) if entry == target => named(&program.names, target),
            Some(entry) => format!("{} inside {}", pc(target), named(&program.names, entry)),
            None => format!("{} (outside mapped executable ROM)", pc(target)),
        };
        println!(
            "  observation only: {} -> {destination}; {reason}; {}",
            named(&program.names, source), preview(hits, WITNESSES, |hit| hit.label()),
        );
    });
    (targets, transfers)
}

fn named(names: &BTreeMap<Address, String>, address: Address) -> String {
    match names.get(&address) {
        Some(name) => format!("{name}@{}", pc(address)),
        None => pc(address),
    }
}

fn report_edges(discovery: &Discovery, names: &BTreeMap<Address, String>, transfers: &Transfers) {
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    let mut admitted = BTreeSet::new();
    for edge in discovery.edges() {
        let label = match edge.evidence {
            EdgeEvidence::Direct => "direct call",
            EdgeEvidence::RomStatic { exhaustive: false } => "interval/ROM candidate",
            EdgeEvidence::RomStatic { exhaustive: true } => "interval/ROM complete overapproximation",
            EdgeEvidence::SatExhaustive => "SAT-complete projection",
            EdgeEvidence::ExternallyResolved { exhaustive: false } => "external resolver candidate",
            EdgeEvidence::ExternallyResolved { exhaustive: true } => "external resolver complete",
            EdgeEvidence::Dynamic(ObservedTargetKind::SameFunction) => "dynamic guarded target",
            EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry) => "dynamic independent entry (not a call)",
        };
        if matches!(edge.evidence, EdgeEvidence::Dynamic(_)) {
            admitted.insert((edge.source, edge.target));
        }
        groups.entry(label).or_default().push(edge);
    }
    println!("Machine-edge evidence (dynamic observations are not exhaustive):");
    for (label, edges) in groups {
        println!("  {label}: {}", edges.len());
        rows(edges, ROWS, "    ", |edge| {
            let witness = transfers.get(&(edge.source, edge.target))
                .filter(|_| matches!(edge.evidence, EdgeEvidence::Dynamic(_)))
                .map_or_else(String::new, |hits| format!("; {}", preview(hits, WITNESSES, |hit| hit.label(names))));
            println!(
                "    {} in {} -> {}; original window {} {}{witness}",
                named(names, edge.source), named(names, edge.function), named(names, edge.target),
                pc(edge.window), ir_site(edge.site),
            );
        });
    }
    let omitted: Vec<_> = transfers.iter().filter(|(edge, _)| !admitted.contains(edge)).collect();
    println!("  {} hinted transfers not admitted during discovery", omitted.len());
    rows(omitted, ROWS, "    ", |(&(source, target), hits)| {
        println!("    {} -> {}: {}", pc(source), pc(target), preview(hits, WITNESSES, |hit| hit.label(names)));
    });
    let mut residuals: Vec<_> = discovery.diagnostics.iter()
        .filter(|d| d.kind == DiagnosticKind::ResidualIndirect).collect();
    let dynamic_sources: BTreeSet<_> = admitted.into_iter().map(|(source, _)| source).collect();
    residuals.sort_by_key(|d| !dynamic_sources.contains(&d.source));
    println!("  {} residual indirect transfer diagnostics", residuals.len());
    rows(residuals, ROWS, "    ", |d| {
        let note = if dynamic_sources.contains(&d.source) { " despite sampled targets" } else { "" };
        println!("    {} in {}: still indirect{note}", named(names, d.source), named(names, d.function));
    });
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct LocatedSite {
    function: Address,
    site: Site,
}

impl LocatedSite {
    fn label(self, module: &Module<'_>) -> String {
        let source = module.provenance.get(&self.function).and_then(|p| p.get(&self.site))
            .filter(|bundle| !bundle.is_empty())
            .map_or_else(|| "no surviving source".into(), |bundle| {
                preview(bundle.iter().map(|s| s.address).collect::<BTreeSet<_>>(), WITNESSES, pc)
            });
        format!("{} {} (source {source})", named(module.names, self.function), ir_site(self.site))
    }
}

fn memory_kind(inst: &Inst) -> Option<(AccessKind, u16)> {
    let (kind, access) = if let Op::ReadMem(access) = inst.op {
        (AccessKind::Load, access)
    } else if let Op::WriteMem(access) = inst.op {
        (AccessKind::Store, access)
    } else {
        return None;
    };
    Some((kind, access.width.bits().div_ceil(8)))
}

fn instruction(body: &Function, site: Site) -> Option<&Inst> {
    match site {
        Site::Inst(block, i) => body.blocks.get(block.0 as usize)?.insts.get(i),
        Site::Term(_) => None,
    }
}

type MemorySites = BTreeMap<(Address, AccessKind, u16), BTreeMap<LocatedSite, bool>>;

fn memory_index(module: &Module<'_>) -> MemorySites {
    let mut index = MemorySites::new();
    for (&function, sources) in module.provenance {
        for (&site, bundle) in sources {
            let Some((kind, bytes)) = instruction(&module.functions[&function], site).and_then(memory_kind) else {
                continue;
            };
            for source in bundle.iter() {
                index.entry((source.address, kind, bytes)).or_default()
                    .insert(LocatedSite { function, site }, bundle.len() == 1);
            }
        }
    }
    index
}

fn bus_kind(bus: &Bus) -> AccessKind {
    if bus.write { AccessKind::Store } else { AccessKind::Load }
}

fn rw(kind: AccessKind) -> &'static str {
    match kind {
        AccessKind::Load => "R",
        AccessKind::Store => "W",
    }
}

fn hardware(address: u32) -> bool {
    matches!(region(address), Region::Io | Region::Palette | Region::Vram | Region::Oam | Region::GamePakSave)
}

fn correlate(index: &MemorySites, step: &Step, bus: &Bus) -> Result<LocatedSite, &'static str> {
    if region(bus.address) == Region::GamePakSave {
        return Err("physical save bus width can differ from CPU width");
    }
    let (kind, bytes) = (bus_kind(bus), bus.bytes);
    if step.bus.iter().filter(|other| other.bytes == bytes && bus_kind(other) == kind).nth(1).is_some() {
        return Err("multiple CPU transactions at this step with this width/direction");
    }
    let Some(sites) = index.get(&(step.address, kind, u16::from(bytes))) else {
        return Err("no surviving memory site with this PC, context, width and direction");
    };
    match sites.first_key_value() {
        Some((&site, true)) if sites.len() == 1 => Ok(site),
        _ => Err("ambiguous memory sites or composite source bundle"),
    }
}

fn show_constants(module: &Module<'_>, analysis: &Analysis) {
    let sites = analysis.constant_accesses.iter().filter_map(|(&(function, site), access)| {
        let address = u32::try_from(access.address).ok().filter(|&value| hardware(value))?;
        Some((LocatedSite { function, site }, address, access.field.access, access.field.width.bits().div_ceil(8)))
    });
    println!("\nHardware constants in final L1 (static effective addresses, not inferred from bus samples): {}", sites.clone().count());
    rows(sites, ROWS, "  ", |(site, addr, kind, bytes)| {
        println!("  {}{} {} [{addr:#010x}] at {}", rw(kind), bytes * 8, Label(addr, bytes), site.label(module));
    });
}

fn slice_sites(module: &Module<'_>, function: Address, sites: impl IntoIterator<Item = Site>) -> String {
    preview(sites, WITNESSES, |site| LocatedSite { function, site }.label(module))
}

fn branch_sites<'a>(body: &'a Function, slice: &'a Slice) -> impl Iterator<Item = Site> + 'a {
    slice.sites.iter().copied().filter(|&site| match site {
        Site::Term(BlockId(block)) => matches!(body.blocks[block as usize].term, Term::BranchIf { .. }),
        Site::Inst(..) => false,
    })
}

fn show_slice(module: &Module<'_>, location: LocatedSite, graph: &SliceGraph, bus: &Bus) -> Result<(), String> {
    let LocatedSite { function, site } = location;
    let body = &module.functions[&function];
    let inst = instruction(body, site).ok_or("expected matching memory instruction")?;
    let label = Label(bus.address, u16::from(bus.bytes));
    let (kind, _) = memory_kind(inst).ok_or("slice seed is not a CPU memory instruction")?;
    match kind {
        AccessKind::Load => {
            let result = inst.results.first().ok_or("expected result on ReadMem")?;
            // Value rather than Site avoids seeding the read's outbound bus state.
            let slice = graph.forward(Seed::Value(result.id))?;
            let writes = slice.sites.iter().copied().filter(|&s| {
                instruction(body, s).is_some_and(|inst| matches!(inst.op, Op::WriteMem(_)))
            });
            println!("  {label} forward from read result at {}: {} may-dependence sites", location.label(module), slice.sites.len());
            println!("    branch conditions reached: {}", slice_sites(module, function, branch_sites(body, &slice)));
            println!("    downstream memory writes (may include control/host dependencies): {}", slice_sites(module, function, writes));
        }
        AccessKind::Store => {
            let [address, value] = inst.args.as_slice() else { return Err("expected WriteMem address and payload".into()); };
            let operands = [("address", address), ("payload", value)];
            let slice = graph.backward(Seed::Site(site))?;
            println!("  {label} backward from store at {}: {} may-dependence sites", location.label(module), slice.sites.len());
            for (kind, arg) in operands {
                let data = graph.backward(Seed::Operand(arg))?;
                println!("    {kind} operand {}, entry registers {:?}; memory reads: {}", operand(arg), data.input_regs,
                    slice_sites(module, function, data.memory_reads));
            }
            println!("    branch decisions in store slice: {}", slice_sites(module, function, branch_sites(body, &slice)));
            println!("    generic entry memory={}, host state={}; neither the trace nor a label implies plain RAM", slice.entry_memory, slice.entry_host_state);
        }
    }
    Ok(())
}

fn report_memory(captures: &[Capture], program: &Program<'_>, module: &Module<'_>) {
    let index = memory_index(module);
    let mut samples = BTreeMap::new();
    let mut tally = BTreeMap::<_, usize>::new();
    let mut counts = (0, 0);
    let mut printed = 0;
    let mut dma = BTreeMap::new();
    let mut irq = (0, 0);
    println!("\nObserved CPU hardware bus events (physical addresses, not static facts):");
    for (capture, data) in captures.iter().enumerate() {
        let mut boundary = |event: &Boundary, step: Option<(Occurrence, Address)>| match event {
            Boundary::Dma { channel, event } => {
                let (count, _, _, _) = dma.entry((*channel, event.write, event.bytes))
                    .or_insert((0usize, capture, step, *event));
                *count += 1;
            }
            Boundary::Irq { entered: true, .. } => irq.0 += 1,
            Boundary::Irq { entered: false, .. } => irq.1 += 1,
        };
        for event in &data.trace.initial_events {
            boundary(event, None);
        }
        for (i, step) in data.trace.steps.iter().enumerate() {
            let hit = Occurrence { capture, step: i };
            for bus in step.bus.iter().filter(|bus| hardware(bus.address)) {
                counts.0 += 1;
                let located = if program.entry_containing(step.address).is_none() {
                    Err("step outside admitted executable ROM")
                } else {
                    correlate(&index, step, bus)
                };
                match located {
                    Ok(site) => {
                        counts.1 += 1;
                        let key_read = !bus.write && registers_at(bus.address, u16::from(bus.bytes))
                            .iter().any(|reg| reg.name == "KEYINPUT");
                        if bus.write || key_read {
                            samples.entry((!key_read, site, bus.address)).or_insert((*bus, hit));
                        }
                    }
                    Err(reason) => *tally.entry(reason).or_default() += 1,
                }
                if printed < ROWS {
                    let bytes = u16::from(bus.bytes);
                    let evidence = located.map_or_else(|reason| format!("uncertain: {reason}"), |site| site.label(module));
                    println!("  {} {} {}{} {} [{:#010x}] = {:#x}; {evidence}", hit.label(), pc(step.address),
                        rw(bus_kind(bus)), bytes * 8, Label(bus.address, bytes), bus.address, bus.value);
                    printed += 1;
                }
            }
            for event in &step.after {
                boundary(event, Some((hit, step.address)));
            }
        }
    }
    println!("  {} events; {} correlated, {} without a site, {} display rows omitted", counts.0, counts.1, counts.0 - counts.1, counts.0 - printed);
    for (reason, count) in tally {
        println!("    {count}: {reason}");
    }
    println!("External boundaries (no CPU memory site): DMA transactions {}, IRQ enter/return {}/{}",
        dma.values().map(|entry| entry.0).sum::<usize>(), irq.0, irq.1);
    for ((channel, _, _), (count, capture, step, bus)) in dma {
        let point = step.map_or_else(|| format!("T{} initial boundary", capture + 1), |(hit, at)| format!("{} boundary after {}", hit.label(), pc(at)));
        let bytes = u16::from(bus.bytes);
        println!("  DMA{channel} {}{} x{count}: first {} [{:#010x}] at {point} (external device transaction)",
            rw(bus_kind(&bus)), bytes * 8, Label(bus.address, bytes), bus.address);
    }
    println!("\nSlices seeded by correlated hardware observations (generic bus; may-dependence on seed success):");
    let mut graphs = BTreeMap::new();
    rows(samples, ROWS, "  ", |((_, location, _), (bus, hit))| {
        let graph = graphs.entry(location.function).or_insert_with(|| SliceGraph::new(&module.functions[&location.function]));
        println!("  {} {} [{:#010x}] = {:#x}", hit.label(), Label(bus.address, u16::from(bus.bytes)), bus.address, bus.value);
        match graph {
            Ok(graph) => {
                if let Err(e) = show_slice(module, location, graph, &bus) {
                    println!("    slice unavailable: {e}");
                }
            }
            Err(e) => println!("    slice unavailable: {e}"),
        }
    });
}

pub(super) fn run(dir: &Path, paths: impl IntoIterator<Item = PathBuf>) -> Result<(), String> {
    let mut paths = paths.into_iter().peekable();
    if paths.peek().is_none() {
        return Err(super::USAGE.into());
    }
    let real::Images { elf: elf_bytes, rom } = real::read_images(dir)?
        .ok_or_else(|| format!("missing pokeemerald.elf or pokeemerald.gba in {}", dir.display()))?;
    let elf = real::parse_elf(&elf_bytes)?;
    let readonly = real::verified_rom(&elf, &rom)?;
    let digest = image_sha1(&rom);
    let captures = paths.map(|path| Capture::load(path, &rom, digest, &readonly))
        .collect::<Result<Vec<_>, _>>()?;
    println!("=== Emerald hardware inspection — validated ROM SHA-1 {} ===", hex_digest(digest));
    for (i, data) in captures.iter().enumerate() {
        println!("T{} {}: mGBA {}, frame {}, keys {:#05x}; ROM opcodes checked {}, replay-only steps {}; verified {}",
            i + 1, data.path.display(), data.trace.version, data.trace.frame, data.trace.keys,
            data.rom_steps, data.trace.steps.len() - data.rom_steps, data.replay);
    }
    let addresses: BTreeSet<_> = captures.iter().flat_map(|data| &data.trace.steps)
        .flat_map(|step| std::iter::once(step.address).chain(step.indirect)).collect();
    let program = Program::for_hardware(&elf, &rom, &addresses)?;
    let mut no_root = 0;
    let roots: BTreeSet<_> = captures.iter().filter_map(|data| {
        let root = data.trace.steps.first().and_then(|step| program.entry_containing(step.address));
        no_root += usize::from(root.is_none());
        root
    }).collect();
    println!("{} trace-entry roots; {no_root} captures without a mapped start; decoding restricted to {} sampled ELF function extents and their executable mappings", roots.len(), program.names.len());
    let (observed, transfers) = observations(&captures, &program);
    let mut discovered = discover_with_observed(
        &roots.into_iter().collect::<Vec<_>>(), &AAPCS, &readonly, Limits::default(),
        |address| program.decode(address), Some(&mut PathSatResolver::default()), &observed,
    )?;
    report_edges(&discovered, &program.names, &transfers);
    // Edge sites above belong to their original windows/canonical discovery.
    // Move the functions out before optimization; final L1 has its own site map.
    let mut functions = std::mem::take(&mut discovered.functions);
    let mut source = std::mem::take(&mut discovered.provenance);
    let mut provenance = BTreeMap::new();
    for (&address, body) in &mut functions {
        let original = source.remove(&address).unwrap_or_default();
        provenance.insert(address, optimize_with_fact_sources(body, &original)
            .map_err(|err| format!("optimize {}: {err}", named(&program.names, address)))?);
    }
    let analysis = analyze_with_provenance(&functions, &AAPCS, &provenance)?;
    let module = Module { names: &program.names, functions: &functions, provenance: &provenance, diagnostics: &discovered.diagnostics };
    show_constants(&module, &analysis);
    report_memory(&captures, &program, &module);
    report::show_module("Emerald hardware, fact-guided L1", &AAPCS, module, &analysis, false)
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::{Lifter, Window};
    use arch_gba::Gba;
    use ir_analysis::discover::discover;

    #[test]
    fn correlates_only_unique_memory_sites_after_fact_optimization() -> Result<(), String> {
        // ldrh r1, [r0]; strh r1, [r0]; bx lr
        let code = [0x01, 0x88, 0x01, 0x80, 0x70, 0x47];
        let entry = Address { context: THUMB, pc: ROM };
        assert!(check_opcode(&code, entry, 0x8801)?);
        assert!(check_opcode(&code, entry, 0x8001).is_err());
        let mut discovered = discover(&[entry], &AAPCS, &[], Limits::default(), |address| {
            let Some(offset) = address.pc.checked_sub(entry.pc) else { return Ok(None); };
            let offset = offset as usize;
            if address.context != THUMB || offset >= code.len() || !offset.is_multiple_of(2) {
                return Ok(None);
            }
            Gba.lift(Window { address, bytes: &code[offset..] }).map(Some)
        }, None)?;
        let body = discovered.functions.get_mut(&entry).ok_or("missing fixture function")?;
        let before = discovered.provenance.get(&entry).ok_or("missing fixture provenance")?;
        let after = optimize_with_fact_sources(body, before)?;
        let module = Module { names: &BTreeMap::new(), functions: &discovered.functions,
            provenance: &BTreeMap::from([(entry, after)]), diagnostics: &[] };
        let mut index = memory_index(&module);
        let bus = Bus { write: true, bytes: 2, address: 0x0400_0016, value: 0 };
        let mut step = Step { address: Address { pc: ROM + 2, ..entry }, opcode: 0x8001,
            bus: vec![bus], state: arch_gba::trace::Cpu { cpsr: 0, regs: [0; 16] },
            indirect: None, after: Vec::new() };
        let location = correlate(&index, &step, &bus)?;
        assert_eq!(location.function, entry);
        let body = module.functions.get(&entry).ok_or("missing optimized fixture function")?;
        assert_eq!(instruction(body, location.site).and_then(memory_kind), Some((AccessKind::Store, 2)));
        assert!(correlate(&index, &step, &Bus { bytes: 4, ..bus }).is_err());
        assert!(correlate(&index, &step, &Bus { write: false, ..bus }).is_err());
        step.address.context = ARM;
        assert!(correlate(&index, &step, &bus).is_err());
        step.address.context = THUMB;
        step.bus.push(bus);
        assert!(correlate(&index, &step, &bus).is_err());
        step.bus.pop();
        let candidates = index.get_mut(&(step.address, AccessKind::Store, 2)).ok_or("missing candidate")?;
        candidates.insert(LocatedSite { function: step.address, ..location }, true);
        assert_eq!(correlate(&index, &step, &bus), Err("ambiguous memory sites or composite source bundle"));
        Ok(())
    }
}
