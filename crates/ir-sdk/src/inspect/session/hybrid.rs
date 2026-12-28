use arch_common::MachineTarget;
use std::{
    collections::{BTreeMap, BTreeSet},
    fs::File,
    io::{self, BufReader, Write},
    path::PathBuf,
};

use arch_common::abi::AAPCS;
use arch_common::image_sha1;
use arch_common::registers::gba::{ARM, THUMB};
use arch_gba::{
    Gba, assume_aligned_loads,
    bus::{Region, region},
    hardware::{Label, registers_at},
    trace::{Boundary, Bus, Step, Trace},
};
use gba_image::{ROM, ROM_END, rom_bytes};
use gba_replay::{Stats, verify};
use ir_analysis::{
    AccessKind,
    discover::{
        DiagnosticKind, Discovery, EdgeEvidence, ObservedTargetKind, ObservedTargets,
        discover_with_observed,
    },
    frame::FrameContract,
    slice::{Seed, Slice, SliceGraph},
};
use ir_core::{
    ast::{BlockId, Function, Inst, Op, Operand, Term, ValueId},
    provenance::{Address, Site},
};
use ir_report::dossier::Image;
use ir_sat::resolve::PathSatResolver;

use super::super::{
    dossier::hardware,
    report::{Module, ir_site, operand, pc, preview, reg, rows},
};
use super::{Format, Inspection, Options, View, inspect_static, report_discovery};
use arch_common::{Lifted, Lifter, Window};
use ir_image::hex_digest;
use ir_report::dossier::ImageMapping;

mod structured;

const ROWS: usize = 16;
const WITNESSES: usize = 5;

struct Capture {
    path: PathBuf,
    trace: Trace,
    rom_steps: usize,
    replay: Stats,
    root: Option<Address>,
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
    let image = rom_bytes(rom, address.pc, bytes)?;
    if image != &opcode.to_le_bytes()[..bytes] {
        return Err(format!(
            "recorded opcode {opcode:#x} disagrees with ROM bytes {image:02x?}"
        ));
    }
    Ok(true)
}

fn check_rom_reads(step: &Step, readonly: &[(u64, &[u8])]) -> Result<(), String> {
    // Strict replay consumes observed cartridge reads. Where the static loader
    // has independently verified immutable bytes, also check those against ROM.
    for bus in step.bus.iter().filter(|bus| !bus.write) {
        let address = u64::from(bus.address);
        let Some(idx) = readonly
            .partition_point(|(start, _)| *start <= address)
            .checked_sub(1)
        else {
            continue;
        };
        let (start, image) = readonly[idx];
        let offset = (address - start) as usize;
        let len = usize::from(bus.bytes);
        if let Some(expected) = image.get(offset..offset + len)
            && expected != &bus.value.to_le_bytes()[..len]
        {
            return Err(format!(
                "recorded ROM read at {address:#x} disagrees with ROM bytes {expected:02x?}"
            ));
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
            let trace = Trace::parse(BufReader::new(
                File::open(&path).map_err(|e| e.to_string())?,
            ))?;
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
                rom_steps +=
                    usize::from(check_opcode(rom, step.address, step.opcode).map_err(error)?);
                check_rom_reads(step, readonly).map_err(error)?;
            }
            let replay = verify(&trace)?;
            Ok((trace, rom_steps, replay))
        };
        let (trace, rom_steps, replay) =
            checked().map_err(|e| format!("{}: {e}", path.display()))?;
        Ok(Self {
            path,
            trace,
            rom_steps,
            replay,
            root: None,
        })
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
                format!(
                    "{hit} (from sampled {} in {})",
                    pc(address),
                    named(names, function)
                )
            }
            None => hit,
        }
    }
}

type Transfers = BTreeMap<(Address, Address), Vec<TransferWitness>>;
type UnusedTransfers = BTreeMap<(Address, Address, &'static str), Vec<Occurrence>>;

#[derive(Default)]
struct Observations {
    targets: ObservedTargets,
    transfers: Transfers,
    unused: UnusedTransfers,
}

fn thunk(names: &BTreeMap<Address, String>, mapped_entry: Option<Address>, step: &Step) -> bool {
    // A trace logs other BX instructions too, including returns that pop a
    // dynamically chosen register. Only named register-call thunks seed entries.
    let Some((_, register)) = names
        .get(&step.address)
        .and_then(|name| name.rsplit_once("_call_via_r"))
    else {
        return false;
    };
    let Ok(register) = register.parse::<u32>() else {
        return false;
    };
    step.address.context == THUMB
        && register <= 12
        && step.opcode == (0x4700 | register << 3)
        && mapped_entry == Some(step.address)
}

fn observations(
    captures: &[Capture],
    names: &BTreeMap<Address, String>,
    entry_containing: impl Fn(Address) -> Option<Address>,
) -> Observations {
    let mut report = Observations::default();
    for (capture, data) in captures.iter().enumerate() {
        for (index, step) in data.trace.steps.iter().enumerate() {
            let Some(target) = step.indirect else {
                continue;
            };
            let hit = Occurrence {
                capture,
                step: index,
            };
            let reason = if !thunk(names, entry_containing(step.address), step) {
                Some("not a recognized register-call thunk")
            } else if target == step.address || entry_containing(target) != Some(target) {
                Some("no independent executable destination entry")
            } else {
                None
            };
            if let Some(reason) = reason {
                report.targets.insert_witness(step.address, target);
                report
                    .unused
                    .entry((step.address, target, reason))
                    .or_default()
                    .push(hit);
                continue;
            }
            report
                .targets
                .insert(step.address, target, ObservedTargetKind::ExternalEntry);
            let previous = index
                .checked_sub(1)
                .map(|before| &data.trace.steps[before])
                .filter(|before| before.state.address() == step.address)
                .and_then(|before| {
                    entry_containing(before.address).map(|entry| (before.address, entry))
                });
            report
                .transfers
                .entry((step.address, target))
                .or_default()
                .push(TransferWitness { hit, previous });
        }
    }
    report
}

fn show_observation_hints(
    out: &mut impl Write,
    report: &Observations,
    program: &Program<'_>,
) -> io::Result<()> {
    let not_used = report.unused.values().map(Vec::len).sum::<usize>();
    writeln!(
        out,
        "Thunk hints: {} distinct transfers; {not_used} observations not used as hints",
        report.transfers.len()
    )?;
    rows(
        out,
        &report.unused,
        ROWS,
        "  ",
        |out, (&(source, target, reason), hits)| {
            let destination = match program.entry_containing(target) {
                Some(entry) if entry == target => named(&program.names, target),
                Some(entry) => format!("{} inside {}", pc(target), named(&program.names, entry)),
                None => format!("{} (outside mapped executable ROM)", pc(target)),
            };
            writeln!(
                out,
                "  observation only: {} -> {destination}; {reason}; {}",
                named(&program.names, source),
                preview(hits, WITNESSES, |hit| hit.label()),
            )
        },
    )
}

fn named(names: &BTreeMap<Address, String>, address: Address) -> String {
    match names.get(&address) {
        Some(name) => format!("{name}@{}", pc(address)),
        None => pc(address),
    }
}

fn report_edges(
    out: &mut impl Write,
    discovery: &Discovery,
    names: &BTreeMap<Address, String>,
    observations: &Observations,
) -> io::Result<()> {
    let transfers = &observations.transfers;
    let mut groups = BTreeMap::<_, Vec<_>>::new();
    let mut admitted = BTreeSet::new();
    for edge in discovery.edges() {
        let label = match edge.evidence {
            EdgeEvidence::Direct => "direct call",
            EdgeEvidence::RomStatic { exhaustive: false } => "interval/ROM candidate",
            EdgeEvidence::RomStatic { exhaustive: true } => {
                "interval/ROM complete overapproximation"
            }
            EdgeEvidence::SatExhaustive => "SAT-complete projection",
            EdgeEvidence::ExternallyResolved { exhaustive: false } => "external resolver candidate",
            EdgeEvidence::ExternallyResolved { exhaustive: true } => "external resolver complete",
            EdgeEvidence::Dynamic(ObservedTargetKind::SameFunction) => "dynamic guarded target",
            EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry) => {
                "dynamic independent entry (not a call)"
            }
            EdgeEvidence::ObservedReturn => "dynamic machine return",
            EdgeEvidence::ProjectHint { .. } => "project target candidate (not exhaustive)",
        };
        if edge.evidence.is_observed() {
            admitted.insert((edge.source, edge.target));
        }
        groups.entry(label).or_default().push(edge);
    }
    writeln!(
        out,
        "Machine-edge evidence from capture correlation (dynamic observations are not exhaustive):"
    )?;
    for (label, edges) in groups {
        writeln!(out, "  {label}: {}", edges.len())?;
        rows(out, edges, ROWS, "    ", |out, edge| {
            let witness = transfers
                .get(&(edge.source, edge.target))
                .filter(|_| edge.evidence.is_observed())
                .map_or_else(
                    || {
                        if edge.evidence != EdgeEvidence::ObservedReturn {
                            return String::new();
                        }
                        let hits = observations
                            .unused
                            .iter()
                            .filter(|((from, to, _), _)| (*from, *to) == (edge.source, edge.target))
                            .flat_map(|(_, hits)| hits);
                        format!("; {}", preview(hits, WITNESSES, |hit| hit.label()))
                    },
                    |hits| format!("; {}", preview(hits, WITNESSES, |hit| hit.label(names))),
                );
            writeln!(
                out,
                "    {} in {} -> {}; original window {} {}{witness}",
                named(names, edge.source),
                named(names, edge.function),
                named(names, edge.target),
                pc(edge.window),
                ir_site(edge.site),
            )
        })?;
    }
    let omitted: Vec<_> = transfers
        .iter()
        .filter(|(edge, _)| !admitted.contains(edge))
        .collect();
    writeln!(
        out,
        "  {} hinted transfers not admitted during discovery",
        omitted.len()
    )?;
    rows(
        out,
        omitted,
        ROWS,
        "    ",
        |out, (&(source, target), hits)| {
            writeln!(
                out,
                "    {} -> {}: {}",
                pc(source),
                pc(target),
                preview(hits, WITNESSES, |hit| hit.label(names))
            )
        },
    )?;
    let mut residuals: Vec<_> = discovery
        .graph
        .diagnostics
        .iter()
        .filter(|d| d.kind == DiagnosticKind::ResidualIndirect)
        .collect();
    let dynamic_sources: BTreeSet<_> = admitted.into_iter().map(|(source, _)| source).collect();
    residuals.sort_by_key(|d| !dynamic_sources.contains(&d.source));
    writeln!(
        out,
        "  {} residual indirect transfer diagnostics",
        residuals.len()
    )?;
    rows(out, residuals, ROWS, "    ", |out, d| {
        let note = if dynamic_sources.contains(&d.source) {
            " despite sampled targets"
        } else {
            ""
        };
        writeln!(
            out,
            "    {} in {}: still indirect{note}",
            named(names, d.source),
            named(names, d.function)
        )
    })
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct LocatedSite {
    function: Address,
    site: Site,
}

impl LocatedSite {
    fn label(self, module: &Module<'_>) -> String {
        let source = module
            .provenance
            .get(&self.function)
            .and_then(|p| p.get(&self.site))
            .filter(|bundle| !bundle.is_empty())
            .map_or_else(
                || "no surviving source".into(),
                |bundle| {
                    preview(
                        bundle.iter().map(|s| s.address).collect::<BTreeSet<_>>(),
                        WITNESSES,
                        pc,
                    )
                },
            );
        format!(
            "{} {} (source {source})",
            named(module.names, self.function),
            ir_site(self.site)
        )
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
            let Some((kind, bytes)) =
                instruction(&module.functions[&function], site).and_then(memory_kind)
            else {
                continue;
            };
            for source in bundle.iter() {
                index
                    .entry((source.address, kind, bytes))
                    .or_default()
                    .insert(LocatedSite { function, site }, bundle.len() == 1);
            }
        }
    }
    index
}

fn bus_kind(bus: &Bus) -> AccessKind {
    if bus.write {
        AccessKind::Store
    } else {
        AccessKind::Load
    }
}

fn rw(kind: AccessKind) -> &'static str {
    match kind {
        AccessKind::Load => "R",
        AccessKind::Store => "W",
    }
}

fn correlate(index: &MemorySites, step: &Step, bus: &Bus) -> Result<LocatedSite, &'static str> {
    if region(bus.address) == Region::GamePakSave {
        return Err("physical save bus width can differ from CPU width");
    }
    let (kind, bytes) = (bus_kind(bus), bus.bytes);
    if step
        .bus
        .iter()
        .filter(|other| other.bytes == bytes && bus_kind(other) == kind)
        .nth(1)
        .is_some()
    {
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

fn slice_sites(
    module: &Module<'_>,
    function: Address,
    sites: impl IntoIterator<Item = Site>,
) -> String {
    preview(sites, WITNESSES, |site| {
        LocatedSite { function, site }.label(module)
    })
}

fn branch_sites<'a>(body: &'a Function, slice: &'a Slice) -> impl Iterator<Item = Site> + 'a {
    slice.sites.iter().copied().filter(|&site| match site {
        Site::Term(BlockId(block)) => {
            matches!(body.blocks[block as usize].term, Term::BranchIf { .. })
        }
        Site::Inst(..) => false,
    })
}

struct HardwareSlice<'a> {
    read_result: Option<ValueId>,
    primary: Slice,
    operands: Option<[(&'static str, &'a Operand, Slice); 2]>,
}

fn hardware_slice<'a>(
    body: &'a Function,
    site: Site,
    graph: &SliceGraph,
) -> Result<HardwareSlice<'a>, String> {
    let inst = instruction(body, site).ok_or("expected matching memory instruction")?;
    let (kind, _) = memory_kind(inst).ok_or("slice seed is not a CPU memory instruction")?;
    match kind {
        AccessKind::Load => {
            let result = inst.results.first().ok_or("expected result on ReadMem")?;
            // Value rather than Site avoids seeding the read's outbound bus state.
            Ok(HardwareSlice {
                read_result: Some(result.id),
                primary: graph.forward(Seed::Value(result.id))?,
                operands: None,
            })
        }
        AccessKind::Store => {
            let [address, value] = inst.args.as_slice() else {
                return Err("expected WriteMem address and payload".into());
            };
            Ok(HardwareSlice {
                read_result: None,
                primary: graph.backward(Seed::Site(site))?,
                operands: Some([
                    ("address", address, graph.backward(Seed::Operand(address))?),
                    ("payload", value, graph.backward(Seed::Operand(value))?),
                ]),
            })
        }
    }
}

fn show_slice(
    module: &Module<'_>,
    out: &mut impl Write,
    location: LocatedSite,
    result: HardwareSlice<'_>,
    bus: &Bus,
) -> io::Result<()> {
    let function = location.function;
    let body = &module.functions[&function];
    let label = Label(bus.address, u16::from(bus.bytes));
    let HardwareSlice {
        primary: slice,
        operands,
        ..
    } = result;
    if let Some(operands) = operands {
        writeln!(
            out,
            "  {label} backward from store at {}: {} may-dependence sites",
            location.label(module),
            slice.sites.len()
        )?;
        for (kind, arg, data) in operands {
            writeln!(
                out,
                "    {kind} operand {}, entry registers [{}]; memory reads: {}",
                operand(arg),
                preview(data.input_regs.iter().copied(), WITNESSES, |id| reg(
                    MachineTarget::GBA,
                    id
                )),
                slice_sites(module, function, data.memory_reads)
            )?;
        }
        writeln!(
            out,
            "    branch decisions in store slice: {}",
            slice_sites(module, function, branch_sites(body, &slice))
        )?;
        writeln!(
            out,
            "    generic entry memory={}, host state={}; neither the trace nor a label implies plain RAM",
            slice.entry_memory, slice.entry_host_state
        )
    } else {
        let writes = slice.sites.iter().copied().filter(|&s| {
            instruction(body, s).is_some_and(|inst| matches!(inst.op, Op::WriteMem(_)))
        });
        writeln!(
            out,
            "  {label} forward from read result at {}: {} may-dependence sites",
            location.label(module),
            slice.sites.len()
        )?;
        writeln!(
            out,
            "    branch conditions reached: {}",
            slice_sites(module, function, branch_sites(body, &slice))
        )?;
        writeln!(
            out,
            "    downstream memory writes (may include control/host dependencies): {}",
            slice_sites(module, function, writes)
        )
    }
}

#[derive(Clone, Copy)]
struct CpuEvent {
    hit: Occurrence,
    address: Address,
    bus_index: usize,
    bus: Bus,
    location: Result<LocatedSite, &'static str>,
}

#[derive(Clone, Copy)]
struct DmaEvent {
    capture: usize,
    after: Option<(Occurrence, Address)>,
    boundary_index: usize,
    bus: Bus,
}

#[derive(Default)]
struct MemoryReport {
    cpu_total: usize,
    correlated: usize,
    correlation_reasons: BTreeMap<&'static str, usize>,
    cpu_rows: Vec<CpuEvent>,
    slices: BTreeMap<(bool, LocatedSite, u32, u8), CpuEvent>,
    dma: BTreeMap<(u8, bool, u8), (usize, DmaEvent)>,
    irq_enter: usize,
    irq_return: usize,
}

impl MemoryReport {
    fn collect(
        captures: &[Capture],
        module: &Module<'_>,
        contains: impl Fn(Address) -> bool,
    ) -> Self {
        let index = memory_index(module);
        let mut report = Self::default();
        for (capture, data) in captures.iter().enumerate() {
            report.boundaries(capture, None, &data.trace.initial_events);
            for (i, step) in data.trace.steps.iter().enumerate() {
                let hit = Occurrence { capture, step: i };
                for (bus_index, bus) in step
                    .bus
                    .iter()
                    .enumerate()
                    .filter(|(_, bus)| hardware(bus.address))
                {
                    report.cpu_total += 1;
                    let location = if contains(step.address) {
                        correlate(&index, step, bus)
                    } else {
                        Err("step outside admitted executable ROM")
                    };
                    let event = CpuEvent {
                        hit,
                        address: step.address,
                        bus_index,
                        bus: *bus,
                        location,
                    };
                    match location {
                        Ok(site) => {
                            report.correlated += 1;
                            let key_read = !bus.write
                                && registers_at(bus.address, u16::from(bus.bytes))
                                    .iter()
                                    .any(|reg| reg.name == "KEYINPUT");
                            if bus.write || key_read {
                                report
                                    .slices
                                    .entry((!key_read, site, bus.address, bus.bytes))
                                    .or_insert(event);
                            }
                        }
                        Err(reason) => *report.correlation_reasons.entry(reason).or_default() += 1,
                    }
                    if report.cpu_rows.len() < ROWS {
                        report.cpu_rows.push(event);
                    }
                }
                report.boundaries(capture, Some((hit, step.address)), &step.after);
            }
        }
        report
    }

    fn boundaries(
        &mut self,
        capture: usize,
        after: Option<(Occurrence, Address)>,
        events: &[Boundary],
    ) {
        for (boundary_index, event) in events.iter().enumerate() {
            match event {
                Boundary::Dma { channel, event } => {
                    let (count, _) = self
                        .dma
                        .entry((*channel, event.write, event.bytes))
                        .or_insert((
                            0,
                            DmaEvent {
                                capture,
                                after,
                                boundary_index,
                                bus: *event,
                            },
                        ));
                    *count += 1;
                }
                Boundary::Irq { entered: true, .. } => self.irq_enter += 1,
                Boundary::Irq { entered: false, .. } => self.irq_return += 1,
            }
        }
    }
}

fn report_memory(
    out: &mut impl Write,
    memory: MemoryReport,
    module: &Module<'_>,
) -> io::Result<()> {
    writeln!(
        out,
        "\nObserved CPU hardware bus events (physical addresses, not static facts; sites refer to capture-correlated canonical L1):"
    )?;
    for event in &memory.cpu_rows {
        let CpuEvent {
            hit,
            address,
            bus,
            location,
            ..
        } = *event;
        let bytes = u16::from(bus.bytes);
        let evidence = location.map_or_else(
            |reason| format!("uncertain: {reason}"),
            |site| site.label(module),
        );
        writeln!(
            out,
            "  {} {} {}{} {} [{:#010x}] = {:#x}; {evidence}",
            hit.label(),
            pc(address),
            rw(bus_kind(&bus)),
            bytes * 8,
            Label(bus.address, bytes),
            bus.address,
            bus.value
        )?;
    }
    writeln!(
        out,
        "  {} events; {} correlated, {} without a site, {} display rows omitted",
        memory.cpu_total,
        memory.correlated,
        memory.cpu_total - memory.correlated,
        memory.cpu_total - memory.cpu_rows.len()
    )?;
    for (reason, count) in memory.correlation_reasons {
        writeln!(out, "    {count}: {reason}")?;
    }
    writeln!(
        out,
        "External boundaries (no CPU memory site): DMA transactions {}, IRQ enter/return {}/{}",
        memory.dma.values().map(|entry| entry.0).sum::<usize>(),
        memory.irq_enter,
        memory.irq_return
    )?;
    for ((channel, _, _), (count, event)) in memory.dma {
        let DmaEvent {
            capture,
            after,
            bus,
            ..
        } = event;
        let point = after.map_or_else(
            || format!("T{} initial boundary", capture + 1),
            |(hit, at)| format!("{} boundary after {}", hit.label(), pc(at)),
        );
        let bytes = u16::from(bus.bytes);
        writeln!(
            out,
            "  DMA{channel} {}{} x{count}: first {} [{:#010x}] at {point} (external device transaction)",
            rw(bus_kind(&bus)),
            bytes * 8,
            Label(bus.address, bytes),
            bus.address
        )?;
    }
    writeln!(
        out,
        "\nSlices seeded by correlated hardware observations (generic bus; may-dependence on seed success):"
    )?;
    let mut graphs = BTreeMap::new();
    rows(
        out,
        memory.slices,
        ROWS,
        "  ",
        |out, ((_, location, _, _), event)| {
            let CpuEvent { bus, hit, .. } = event;
            let body = &module.functions[&location.function];
            let graph = graphs
                .entry(location.function)
                .or_insert_with(|| SliceGraph::new(body));
            writeln!(
                out,
                "  {} {} [{:#010x}] = {:#x}",
                hit.label(),
                Label(bus.address, u16::from(bus.bytes)),
                bus.address,
                bus.value
            )?;
            match graph
                .as_ref()
                .map_err(Clone::clone)
                .and_then(|graph| hardware_slice(body, location.site, graph))
            {
                Ok(slice) => show_slice(module, out, location, slice, &bus),
                Err(error) => writeln!(out, "    slice unavailable: {error}"),
            }
        },
    )
}

struct Code<'a> {
    start: Address,
    entry: Address,
    bytes: &'a [u8],
}

pub(super) struct Program<'a> {
    pub(super) names: BTreeMap<Address, String>,
    code: Vec<Code<'a>>,
}

impl<'a> Program<'a> {
    // Intersect sampled function extents with the admitted ARM/Thumb code windows.
    fn sampled(
        cartridge: &gba_image::ExecutableRom<'_, 'a>,
        addresses: &BTreeSet<Address>,
    ) -> Result<Self, String> {
        let mut code = Vec::new();
        let mut names = BTreeMap::new();
        let pcs = addresses.iter().map(|a| a.pc).collect::<BTreeSet<_>>();
        let mut extents = Vec::new();
        for (entry, (name, len)) in cartridge.function_catalog() {
            let end = entry
                .pc
                .checked_add(len)
                .ok_or("ELF function extent overflow")?;
            if pcs.range(entry.pc..end).next().is_none() {
                continue;
            }
            extents.push((entry.pc, end, entry));
            names.insert(entry, name);
        }
        extents.sort_unstable();
        if extents.windows(2).any(|p| p[0].1 > p[1].0) {
            return Err("overlapping sampled ELF functions".into());
        }
        for (window, width) in cartridge.code_windows() {
            let lo = window.address.pc;
            let hi = lo + window.bytes.len() as u64;
            for &(begin, end, entry) in
                &extents[extents.partition_point(|&(_, end, _)| end <= lo)..]
            {
                if begin >= hi {
                    break;
                }
                let begin = begin.max(lo);
                let end = end.min(hi);
                if !begin.is_multiple_of(u64::from(width)) || !end.is_multiple_of(u64::from(width))
                {
                    return Err("misaligned sampled code mapping".into());
                }
                code.push(Code {
                    start: Address {
                        pc: begin,
                        ..window.address
                    },
                    entry,
                    bytes: &window.bytes[(begin - lo) as usize..(end - lo) as usize],
                });
            }
        }
        code.sort_unstable_by_key(|r| r.start.pc);
        Ok(Self { names, code })
    }
    fn code_at(&self, pc: u64) -> Option<&Code<'a>> {
        let index = self
            .code
            .partition_point(|range| range.start.pc <= pc)
            .checked_sub(1)?;
        let range = &self.code[index];
        (pc - range.start.pc < range.bytes.len() as u64).then_some(range)
    }

    fn range(&self, address: Address) -> Option<&Code<'a>> {
        let range = self.code_at(address.pc)?;
        let width = if address.context == THUMB { 2 } else { 4 };
        (range.start.context == address.context && address.pc.is_multiple_of(width))
            .then_some(range)
    }

    pub(super) fn entry_containing(&self, address: Address) -> Option<Address> {
        self.range(address).map(|range| range.entry)
    }

    pub(super) fn decode(
        &self,
        address: Address,
        lifter: &dyn Lifter,
    ) -> Result<Option<Lifted>, String> {
        let Some(range) = self.range(address) else {
            return Ok(None);
        };
        let offset = address.pc - range.start.pc;
        lifter
            .lift(Window {
                address,
                bytes: &range.bytes[offset as usize..],
            })
            .map(Some)
    }

    pub(super) fn mappings(&self) -> Vec<ImageMapping> {
        self.code
            .iter()
            .map(|range| ImageMapping {
                guest: range.start,
                file_offset: range.start.pc - ROM,
                len: range.bytes.len() as u64,
            })
            .collect()
    }
}
/// Correlate recorded hardware evidence with exact canonical sites. Independent
/// project and aligned-load reports never inherit the replayed transfer hints.
pub fn inspect_captures(
    image: &ir_image::AdmittedImage,
    paths: impl IntoIterator<Item = PathBuf>,
    options: &Options<'_>,
    out: &mut impl Write,
) -> Result<(), String> {
    options.validate()?;
    if matches!(
        options.format,
        Format::IrJson | Format::SliceJson | Format::Ir
    ) || options.directional_or_specialized()
    {
        return Err("replay requires text, brief, pseudo or dossier output".into());
    }
    let ir_image::ImageBytes::Gba { rom, .. } = image.bytes() else {
        return Err("hardware replay requires a matched GBA image".into());
    };
    let elf = crate::eval::cartridge_elf(image)?;
    let guest = crate::eval::Guest::new(image, elf.as_ref())?;
    let cartridge = guest
        .cartridge
        .as_ref()
        .ok_or("hardware replay requires an unpatched matched ELF and ROM")?;
    let readonly = cartridge.readonly();
    let digest_bytes = image_sha1(rom);
    let digest = hex_digest(digest_bytes);
    let identity = ir_workbench::workspace::Identity::image(image);
    if let Some(idx) = options.resources.index {
        super::check_index(image, idx, options)?;
    }
    let frame = if matches!(
        options.view,
        View::Clean {
            private_stack: true
        }
    ) {
        FrameContract::AbiPrivateLocals
    } else {
        FrameContract::StrictFlatMemory
    };
    if let Some(project) = options.resources.project {
        let project_frame = identity.bind(Some(project))?.frame(frame);
        if matches!(
            options.view,
            View::Clean {
                private_stack: true
            }
        ) && project_frame != FrameContract::AbiPrivateLocals
        {
            return Err("--mem2reg requires private stack locals; omit --mem2reg because this project requires strict flat memory".into());
        }
    }
    let mut captures = paths
        .into_iter()
        .map(|path| Capture::load(path, rom, digest_bytes, readonly))
        .collect::<Result<Vec<_>, _>>()?;
    if captures.is_empty() {
        return Err("hardware replay requires a capture".into());
    }
    let addresses: BTreeSet<_> = captures
        .iter()
        .flat_map(|data| &data.trace.steps)
        .flat_map(|step| std::iter::once(step.address).chain(step.indirect))
        .collect();
    let program = Program::sampled(cartridge, &addresses)?;
    for data in &mut captures {
        data.root = data
            .trace
            .steps
            .first()
            .and_then(|step| program.entry_containing(step.address));
    }
    let roots: Vec<_> = captures
        .iter()
        .filter_map(|data| data.root)
        .collect::<BTreeSet<_>>()
        .into_iter()
        .collect();
    let observations = observations(&captures, &program.names, |addr| {
        program.entry_containing(addr)
    });
    if options.format == Format::PseudoJson {
        return Err("--format pseudo-json is not supported with --hardware; use --format dossier for structured replay data or --format pseudo for pseudocode".into());
    }
    let io_err = |error: io::Error| error.to_string();
    if options.format != Format::Dossier {
        writeln!(
            out,
            "=== GBA hardware inspection — validated ROM SHA-1 {digest} ==="
        )
        .map_err(io_err)?;
        for (i, data) in captures.iter().enumerate() {
            writeln!(out, "T{} {}: mGBA {}, frame {}, keys {:#05x}; ROM opcodes checked {}, replay-only steps {}; verified recorded execution only: {}",
                i + 1, data.path.display(), data.trace.version, data.trace.frame, data.trace.keys,
                data.rom_steps, data.trace.steps.len() - data.rom_steps, data.replay).map_err(io_err)?;
        }
        writeln!(
            out,
            "Replay does not validate aligned loads or promoted stack accesses."
        )
        .map_err(io_err)?;
        if options.format == Format::Text {
            let no_root = captures.iter().filter(|data| data.root.is_none()).count();
            writeln!(out, "{} trace-entry roots; {no_root} captures without a mapped start; decoding restricted to {} sampled ELF function extents and their executable mappings", roots.len(), program.names.len()).map_err(io_err)?;
            show_observation_hints(out, &observations, &program).map_err(io_err)?;
        }
    }
    let discovered = discover_with_observed(
        &roots,
        &AAPCS,
        readonly,
        options.limits,
        |address| program.decode(address, &Gba),
        Some(&mut PathSatResolver::default()),
        &observations.targets,
    )?;
    // Recorded evidence always refers to this exact, unprojected discovery
    // with its own PC provenance, regardless of report options or frame assumptions.
    let module = Module {
        names: &program.names,
        functions: &discovered,
        provenance: &discovered,
        diagnostics: &discovered.graph.diagnostics,
    };
    let memory = MemoryReport::collect(&captures, &module, |address| {
        program.entry_containing(address).is_some()
    });
    let mappings = program.mappings();
    let image = Image {
        origin: "GBA cartridge ROM matched by ROM SHA-1 and checked opcodes; decode restricted to sampled ELF function extents and executable mappings; readonly bytes cross-checked with ELF, excluding first 0x100 cartridge bytes",
        digest: Some(&digest),
        placement: ir_index::ImagePlacement::Cartridge {
            load_base: gba_image::ROM,
        },
        readonly_contract: Default::default(),
        mappings: &mappings,
        readonly,
    };
    let exact = Inspection {
        label: "GBA hardware — exact-load report (trace target hints are non-exhaustive)",
        target: MachineTarget::GBA,
        abi: &AAPCS,
        names: &program.names,
        roots: &roots,
        image,
        initial_data: &[],
        frame,
        index: options.resources.index,
        starts: &|_| false,
        decode_admission: None,
        local_tables: None,
        same_function: None,
        ast: None,
    };
    if options.resources.project.is_some() {
        // The project restricts an independent report, not what the capture
        // recorded. Don't mix trace target hints with project evidence.
        inspect_static(
            out,
            options,
            Inspection {
                label: "GBA hardware — independent project exact-load report",
                image: Image {
                    origin: "matched cartridge bytes; project-restricted view of sampled ELF function extents without trace target hints",
                    ..image
                },
                ..exact
            },
            |_, address| program.decode(address, &Gba),
            super::Indirect::Resolve,
            arch_common::Loads::Architectural,
        )?;
    } else {
        report_discovery(
            out,
            options,
            exact,
            &discovered,
            &super::Declarations::default(),
            |_, address| program.decode(address, &Gba),
            arch_common::Loads::Architectural,
            &ir_passes::CANONICAL,
        )?;
    }
    match options.format {
        Format::IrJson => Ok(()),
        Format::SliceJson | Format::Ir => unreachable!("analysis-only formats require static inspection"),
        Format::Dossier => structured::write(out, &captures, &digest, &discovered, &observations, &module, &memory)
            .map_err(io_err),
        Format::Brief | Format::Pseudo => writeln!(out, "Recorded hardware evidence (capture-correlated canonical GBA L1): {} CPU bus events, {} correlated; {} DMA transactions; IRQ enter/return {}/{}",
                memory.cpu_total, memory.correlated, memory.dma.values().map(|entry| entry.0).sum::<usize>(),
                memory.irq_enter, memory.irq_return)
            .map_err(io_err),
        Format::PseudoJson => unreachable!("rejected before hybrid output"),
        Format::Text => {
            report_edges(out, &discovered, &program.names, &observations).map_err(io_err)?;
            report_memory(out, memory, &module).map_err(io_err)
        }
    }?;
    if options.assume_aligned_loads {
        // The capture does not prove the alignment precondition. Do not feed
        // replay observations into the independent static aligned-load query.
        let lifter = assume_aligned_loads();
        inspect_static(
            out,
            options,
            Inspection {
                label: "GBA hardware — independent aligned-load query",
                image: Image {
                    origin: "matched cartridge bytes; static aligned-load query over sampled ELF function extents without trace target hints; readonly bytes cross-checked with ELF, excluding first 0x100 cartridge bytes",
                    ..image
                },
                ..exact
            },
            |_, address| program.decode(address, &lifter),
            super::Indirect::Resolve,
            arch_common::Loads::Aligned,
        )?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    use ir_analysis::discover::{Limits, discover};
    use ir_analysis::{analyze_with_readonly, view::IrView};
    use ir_report::{dossier::Input, dossier::Supplements};

    #[test]
    fn correlates_only_unique_canonical_memory_sites() -> Result<(), String> {
        // ldrh r1, [r0]; strh r1, [r0]; bx lr
        let code = [0x01, 0x88, 0x01, 0x80, 0x70, 0x47];
        let entry = Address {
            context: THUMB,
            pc: ROM,
        };
        assert!(check_opcode(&code, entry, 0x8801)?);
        assert!(check_opcode(&code, entry, 0x8001).is_err());
        let discovered = discover(
            &[entry],
            &AAPCS,
            &[],
            Limits::default(),
            |address| {
                let Some(offset) = address.pc.checked_sub(entry.pc) else {
                    return Ok(None);
                };
                let offset = offset as usize;
                if address.context != THUMB || offset >= code.len() || !offset.is_multiple_of(2) {
                    return Ok(None);
                }
                Gba.lift(Window {
                    address,
                    bytes: &code[offset..],
                })
                .map(Some)
            },
            None,
        )?;
        let module = Module {
            names: &BTreeMap::new(),
            functions: &discovered,
            provenance: &discovered,
            diagnostics: &[],
        };
        let mut index = memory_index(&module);
        let bus = Bus {
            write: true,
            bytes: 2,
            address: 0x0400_0016,
            value: 0,
        };
        let mut step = Step {
            address: Address {
                pc: ROM + 2,
                ..entry
            },
            opcode: 0x8001,
            bus: vec![bus],
            state: arch_gba::trace::Cpu {
                cpsr: 0,
                regs: [0; 16],
            },
            indirect: None,
            after: Vec::new(),
        };
        let location = correlate(&index, &step, &bus)?;
        assert_eq!(location.function, entry);
        let body = module
            .functions
            .get(&entry)
            .ok_or("missing fixture function")?;
        assert_eq!(
            instruction(body, location.site).and_then(memory_kind),
            Some((AccessKind::Store, 2))
        );
        assert!(correlate(&index, &step, &Bus { bytes: 4, ..bus }).is_err());
        assert!(
            correlate(
                &index,
                &step,
                &Bus {
                    write: false,
                    ..bus
                }
            )
            .is_err()
        );
        step.address.context = ARM;
        assert!(correlate(&index, &step, &bus).is_err());
        step.address.context = THUMB;
        step.bus.push(bus);
        assert!(correlate(&index, &step, &bus).is_err());
        step.bus.pop();
        let candidates = index
            .get_mut(&(step.address, AccessKind::Store, 2))
            .ok_or("missing candidate")?;
        candidates.insert(
            LocatedSite {
                function: step.address,
                ..location
            },
            true,
        );
        assert_eq!(
            correlate(&index, &step, &bus),
            Err("ambiguous memory sites or composite source bundle")
        );
        Ok(())
    }

    #[test]
    fn replayed_thumb_dossier_attaches_edge_slice_and_dma_to_their_occurrences()
    -> Result<(), String> {
        use super::super::super::dossier::{self, rows};
        use arch_gba::trace::Cpu;

        // The thunk jumps into a separately mapped function:
        // bx r4; ldrh r1,[r0]; strh r1,[r2]; bx lr.
        let code = [0x20, 0x47, 0x01, 0x88, 0x11, 0x80, 0x70, 0x47];
        let base = Address {
            context: THUMB,
            pc: ROM,
        };
        let entry = Address {
            pc: ROM + 2,
            ..base
        };
        let digest = image_sha1(&code);
        let keys = Bus {
            write: false,
            bytes: 2,
            address: 0x0400_0130,
            value: 0x03fe,
        };
        let write = Bus {
            write: true,
            address: 0x0400_0016,
            ..keys
        };
        let dma = Bus {
            value: 0x20,
            ..write
        };
        let mut initial = Cpu {
            cpsr: 0x3f,
            regs: [0; 16],
        };
        initial.regs[0] = keys.address;
        initial.regs[2] = write.address;
        initial.regs[4] = ROM as u32 + 3;
        initial.regs[14] = ROM as u32 + 9;
        initial.regs[15] = ROM as u32;
        let mut cpu = initial;
        let mut steps = Vec::new();
        for (i, (op, bus)) in [0x4720, 0x8801, 0x8011, 0x4770]
            .into_iter()
            .zip([None, Some(keys), Some(write), None])
            .enumerate()
        {
            let address = cpu.address();
            if bus == Some(keys) {
                cpu.regs[1] = keys.value;
            }
            cpu.regs[15] += 2;
            let indirect = (i == 0 || i == 3).then(|| cpu.address());
            assert!(check_opcode(&code, address, op)?);
            steps.push(Step {
                address,
                opcode: op,
                bus: bus.into_iter().collect(),
                state: cpu,
                indirect,
                after: if i == 2 {
                    vec![Boundary::Dma {
                        channel: 3,
                        event: dma,
                    }]
                } else {
                    Vec::new()
                },
            });
        }
        let trace = Trace {
            version: "offline-thumb".into(),
            rom_sha1: digest,
            frame: 23,
            keys: 1,
            initial,
            final_state: cpu,
            initial_ram: BTreeMap::new(),
            final_ram: BTreeMap::new(),
            initial_events: Vec::new(),
            steps,
        };
        let replay = verify(&trace)?;
        let captures = [Capture {
            path: "offline-thumb.trace".into(),
            trace,
            rom_steps: 4,
            replay,
            root: Some(base),
        }];
        let names = BTreeMap::from([
            (base, "_call_via_r4".into()),
            (entry, "replayed_body".into()),
        ]);
        let entry_containing = |address: Address| {
            if address.context != THUMB || !address.pc.is_multiple_of(2) {
                return None;
            }
            match address.pc.checked_sub(ROM) {
                Some(0) => Some(base),
                Some(2 | 4 | 6) => Some(entry),
                _ => None,
            }
        };
        let observations = observations(&captures, &names, entry_containing);
        let limits = Limits::default();
        let discovery = discover_with_observed(
            &[base],
            &AAPCS,
            &[],
            limits,
            |address| {
                if entry_containing(address).is_none() {
                    return Ok(None);
                }
                Gba.lift(Window {
                    address,
                    bytes: &code[(address.pc - ROM) as usize..],
                })
                .map(Some)
            },
            None,
            &observations.targets,
        )?;
        let functions = &discovery;
        let provenance = &discovery;
        let frame = FrameContract::StrictFlatMemory;
        let analysis = analyze_with_readonly(functions, &AAPCS, 100_000, provenance, frame, &[])?;
        assert!(
            analysis.constant_accesses.is_empty(),
            "capture addresses must not become static facts"
        );
        assert!(
            analysis.immutable_literals.is_empty(),
            "capture bytes are not a readonly declaration"
        );
        let module = Module {
            names: &names,
            functions,
            provenance,
            diagnostics: &discovery.graph.diagnostics,
        };
        let memory =
            MemoryReport::collect(&captures, &module, |addr| entry_containing(addr).is_some());
        let digest = hex_digest(digest);
        let generate = || -> Result<Vec<u8>, String> {
            let mut out = Vec::new();
            dossier::write(
                &mut out,
                Input {
                    module: "replayed Thumb",
                    isa: MachineTarget::GBA.identity().0,
                    abi_name: MachineTarget::GBA.identity().1,
                    abi: &AAPCS,
                    image: Image {
                        origin: "embedded Thumb replay",
                        digest: Some(&digest),
                        mappings: &[],
                        readonly: &[],
                        placement: ir_index::ImagePlacement::Unmapped,
                        readonly_contract: Default::default(),
                    },
                    discovery: &discovery,
                    view: IrView::Canonical,
                    functions,
                    provenance,
                    analysis: &analysis,
                    memory: ir_passes::MemoryContract::Normal,
                    frame,
                    limits,
                    supplements: Supplements {
                        names: Some(&names),
                        hardware: dossier::hardware_map(MachineTarget::GBA),
                        ..Default::default()
                    },
                },
            )?;
            structured::write(
                &mut out,
                &captures,
                &digest,
                &discovery,
                &observations,
                &module,
                &memory,
            )
            .map_err(|error| error.to_string())?;
            Ok(out)
        };
        let first = generate()?;
        assert_eq!(first, generate()?);
        let records = rows(&first);
        let find = |kind: &str| {
            records
                .iter()
                .find(|r| r["kind"] == kind)
                .expect("dossier row")
        };
        assert_eq!(find("header")["contracts"]["frame"], "strict_flat_memory");
        let edge = find("edge");
        assert_eq!(edge["transfer"], "observed_function_entry");
        assert_eq!(edge["certainty"], "observed");
        assert_eq!(edge["window_site"]["kind"], "term");
        assert!(records.iter().any(|r| r["kind"] == "diagnostic"
            && r["code"] == "residual_indirect"
            && r["certainty"] == "unknown"));
        let admitted = find("gba_observed_transfer");
        let at = &admitted["witnesses"]["items"][0]["occurrence"];
        assert_eq!(
            at,
            &serde_json::json!({"capture": 1, "frame": 23, "rom_sha1": digest, "step": 1})
        );
        assert_eq!(admitted["source"], edge["source"]);
        assert_eq!(admitted["target"], edge["target"]);
        assert_eq!(admitted["asserts_call"], false);
        let ret = records
            .iter()
            .find(|r| r["kind"] == "edge" && r["transfer"] == "machine_return")
            .expect("observed return edge");
        assert_eq!(ret["source"]["pc"], "0x8000006");
        assert_eq!(ret["target"]["pc"], "0x8000008");
        assert_eq!(ret["certainty"], "observed");
        assert!(records.iter().any(|r| r["kind"] == "gba_observed_transfer"
            && r["admission"] == "machine_return_witness"
            && r["source"] == ret["source"]
            && r["asserts_call"] == false
            && r["witnesses"]["items"][0]["occurrence"]["step"] == 4));
        let read = find("gba_cpu_bus");
        assert_eq!(read["event"]["bus"]["label"], "KEYINPUT");
        assert_eq!(read["cpu_memory_site"]["pcs"][0]["pc"], "0x8000002");
        let slice = find("gba_hardware_slice");
        assert_eq!(slice["direction"], "forward");
        assert_eq!(slice["observed_seed_event"], read["event"]);
        assert_eq!(slice["seed_location"], read["cpu_memory_site"]);
        assert_eq!(slice["slice"]["seed"]["kind"], "read_result");
        assert_eq!(
            slice["slice"]["memory_writes"]["items"][0]["pcs"][0]["pc"],
            "0x8000004"
        );
        let dma = find("gba_external_dma");
        assert!(dma["cpu_memory_site"].is_null());
        assert_eq!(dma["first"]["occurrence"]["step"], 3);
        assert_eq!(dma["first"]["after_instruction_pc"]["pc"], "0x8000004");
        assert_eq!(dma["first"]["bus"]["physical_address"], "0x4000016");
        Ok(())
    }
}
