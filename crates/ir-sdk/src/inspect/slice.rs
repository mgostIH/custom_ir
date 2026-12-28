//! Directional may-dependence reports over one selected L1 function.
use std::{
    collections::BTreeSet,
    io::{self, Write},
};

use arch_common::{Abi, Lifter, RegDesc};
use ir_analysis::{
    discover::Discovery,
    frame::{self, FrameContract},
    project::{MemoryKind, Project},
    slice::{MemoryPolicy, Seed, Slice, SliceGraph},
    view::IrView,
};
use ir_core::{
    MemoryContract,
    ast::{BlockId, Function, Op, Operand, Term, ValueId},
    provenance::{Address, Provenance, Site},
};
use ir_index::{GuestSite, overlay::PcSelector};
use ir_report::dossier::RegNameFn;
use serde::Serialize;

pub(crate) const SELECTORS: &str =
    "return|indirect[@0xPC]|site:bbN:M|site:bbN:term|pc:0xPC|reg:NAME|store[@0xPC]|val:%N";

use super::SliceDirection as Direction;

impl Direction {
    fn name(self) -> &'static str {
        match self {
            Self::Backward => "backward",
            Self::Forward => "forward",
        }
    }
}

enum Selector {
    Return,
    Indirect(Option<PcSelector>),
    Site(Site),
    Pc(PcSelector),
    Register(String),
    Store(Option<PcSelector>),
    Value(ValueId),
}

pub struct Query {
    direction: Direction,
    spec: String,
    selector: Selector,
    pub strict_flat_memory: bool,
    pub full_memory: bool,
}

fn decimal<T: std::str::FromStr>(s: &str) -> Option<T> {
    (!s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()))
        .then(|| s.parse().ok())
        .flatten()
}

fn hex(s: &str) -> Option<PcSelector> {
    s.strip_prefix("0x")?;
    PcSelector::parse(s)
}

fn parse(s: &str) -> Option<Selector> {
    if let Some((kind, value)) = s.split_once(':') {
        return Some(match kind {
            "site" => {
                let (block, point) = value.strip_prefix("bb")?.split_once(':')?;
                let block = BlockId(decimal(block)?);
                Selector::Site(if point == "term" {
                    Site::Term(block)
                } else {
                    Site::Inst(block, decimal(point)?)
                })
            }
            "pc" => Selector::Pc(hex(value)?),
            "val" => Selector::Value(ValueId(decimal(value.strip_prefix('%')?)?)),
            "reg" if register_token(value) => Selector::Register(value.to_owned()),
            _ => return None,
        });
    }
    let (kind, pc) = match s.split_once('@') {
        Some((kind, pc)) => (kind, Some(hex(pc)?)),
        None => (s, None),
    };
    match kind {
        "return" if pc.is_none() => Some(Selector::Return),
        "indirect" => Some(Selector::Indirect(pc)),
        "store" => Some(Selector::Store(pc)),
        _ => None,
    }
}

pub(crate) fn register_token(s: &str) -> bool {
    !s.is_empty()
        && s.bytes()
            .all(|b| b.is_ascii_alphanumeric() || matches!(b, b'_' | b'$'))
}

pub(crate) fn register(lifter: &dyn Lifter, name: &str) -> Result<RegDesc, String> {
    // RegId is a small closed ID domain; do not assume target banks are dense.
    (0..=u16::MAX)
        .filter_map(|raw| lifter.register(ir_core::ast::RegId(raw)))
        .find(|r| r.name.eq_ignore_ascii_case(name))
        .ok_or_else(|| format!("unknown architectural register {name:?}"))
}

impl Query {
    pub fn new(direction: Direction, spec: String) -> Result<Self, String> {
        let selector = parse(&spec)
            .ok_or_else(|| format!("invalid slice selector {spec:?}; expected {SELECTORS}"))?;
        Ok(Self {
            direction,
            spec,
            selector,
            strict_flat_memory: false,
            full_memory: false,
        })
    }

    pub(crate) fn frame(
        &self,
        frame: FrameContract,
        project: Option<&Project>,
        view: super::InspectionView,
    ) -> FrameContract {
        if self.strict_flat_memory {
            FrameContract::StrictFlatMemory
        } else {
            discovery_frame(frame, project, view)
        }
    }

    pub(crate) fn memory(&self) -> MemoryContract {
        if self.full_memory {
            MemoryContract::PreciseFaults
        } else {
            MemoryContract::Normal
        }
    }
}

pub(crate) struct Body<'a> {
    pub(crate) entry: Address,
    pub(crate) name: &'a str,
    pub(crate) function: &'a Function,
    pub(crate) source: &'a Provenance,
    pub(crate) discovery: &'a Discovery,
    pub(crate) lifter: &'a dyn Lifter,
    pub(crate) abi: &'a Abi<'a>,
    pub(crate) view: IrView,
    pub(crate) frame: FrameContract,
    pub(crate) memory: MemoryContract,
    pub(crate) image_contract: &'a str,
    pub(crate) aligned_loads: bool,
    pub(crate) non_ram: Option<&'static str>,
}

fn declares_mmio(project: Option<&Project>) -> bool {
    project.is_some_and(|p| p.manifest.memory.iter().any(|r| r.kind == MemoryKind::Mmio))
}

pub(crate) fn non_ram(project: Option<&Project>, target: arch_common::MachineTarget) -> Option<&'static str> {
    if declares_mmio(project) {
        Some(
            "project declares MMIO ranges; ordinary memory operations may share device or bus state",
        )
    } else {
        (target.profile().isa() == arch_common::Isa::Gba).then_some("console address space; ordinary memory operations may access devices")
    }
}

pub(crate) fn discovery_frame(
    frame: FrameContract,
    project: Option<&Project>,
    view: super::InspectionView,
) -> FrameContract {
    if declares_mmio(project)
        && !matches!(view, super::InspectionView::Clean { private_stack: true })
        && project.and_then(|p| p.manifest.frame_contract()).is_none()
    {
        FrameContract::StrictFlatMemory
    } else {
        frame
    }
}

pub(crate) fn generic_reason(
    non_ram: Option<&'static str>,
    frame: FrameContract,
    memory: MemoryContract,
) -> Option<&'static str> {
    non_ram.or_else(|| {
        if frame != FrameContract::AbiPrivateLocals {
            Some("strict flat memory")
        } else if memory != MemoryContract::Normal {
            Some("non-normal memory contract")
        } else {
            None
        }
    })
}

#[derive(Serialize)]
struct MachinePc {
    pc: String,
    context: u32,
}

impl From<Address> for MachinePc {
    fn from(at: Address) -> Self {
        Self {
            pc: format!("{:#x}", at.pc),
            context: at.context.0,
        }
    }
}

#[derive(Serialize)]
struct Location {
    site: String,
    block: u32,
    instruction: Option<usize>,
    machine_pcs: Vec<MachinePc>,
    text: String,
    #[serde(skip)]
    raw_site: Site,
}

#[derive(Serialize)]
struct Register {
    id: u16,
    name: Option<&'static str>,
}

#[derive(Serialize)]
struct BlockParam {
    block: u32,
    value: u32,
}

#[derive(Serialize)]
pub(crate) struct Report<'a> {
    entry: MachinePc,
    function: &'a str,
    direction: Direction,
    seed: &'a str,
    seed_sites: Vec<Location>,
    pc_provenance_note: Option<&'static str>,
    memory_policy: &'static str,
    memory_contract: String,
    memory_policy_reason: &'static str,
    fixed_return_link_bits: Vec<(BlockId, bool)>,
    frame_contract: String,
    private_stack_mem2reg: Option<&'static str>,
    image_contract: &'a str,
    assume_aligned_loads: bool,
    view: String,
    total_blocks: usize,
    total_sites: usize,
    retained_blocks: Vec<u32>,
    retained_sites: Vec<Location>,
    input_regs: Vec<Register>,
    params: BTreeSet<ValueId>,
    block_params: Vec<BlockParam>,
    memory_reads: Vec<Location>,
    input_reads: Vec<Location>,
    opaque_sites: Vec<Location>,
    entry_memory: bool,
    other_input_regs: bool,
    entry_host_state: bool,
}

fn seed_sites(f: &Function, v: ValueId) -> Option<Site> {
    for (n, b) in f.blocks.iter().enumerate() {
        let block = BlockId(n as u32);
        if let Some(idx) = b
            .insts
            .iter()
            .position(|i| i.results.iter().any(|r| r.id == v))
        {
            return Some(Site::Inst(block, idx));
        }
    }
    // Function and block parameters are not instruction sites. Their SSA IDs
    // are emitted in the corresponding parameter lists in the report.
    None
}

pub(crate) fn run<'a>(body: Body<'a>, query: &'a Query) -> Result<Report<'a>, String> {
    let Body {
        entry,
        name,
        function,
        source,
        discovery,
        lifter,
        abi,
        view,
        frame,
        memory,
        image_contract,
        aligned_loads,
        non_ram,
    } = body;
    let generic_reason = generic_reason(non_ram, frame, memory);
    let private = generic_reason.is_none();
    let found_frame = frame::recover_at(function, abi, frame, entry.context)?;
    let (policy, memory_policy) = if private {
        (
            MemoryPolicy::PlainRam {
                frame: Some(&found_frame),
            },
            "plain_ram",
        )
    } else {
        (MemoryPolicy::Generic, "generic")
    };
    let machine_return = |id| {
        ir_workbench::claim::machine_return(&found_frame, id)
            || found_frame.fixed_return_link_bit(id).is_some()
    };
    let returns = || {
        function.blocks.iter().enumerate().filter_map(|(n, b)| {
            let id = BlockId(n as u32);
            (matches!(b.term, Term::Return(_)) || machine_return(id)).then_some(id)
        })
    };
    let pc_matches = |site, at: GuestSite| {
        source
            .get(&site)
            .is_some_and(|bundle| bundle.iter().any(|inst| at.matches(inst.address)))
    };
    let backward = query.direction == Direction::Backward;
    let mut seeds = Vec::new();
    let mut sites = BTreeSet::new();
    let mut seed_site = |site, seed| {
        sites.insert(site);
        seeds.push(seed);
    };
    let mut entry_reg = None;
    match &query.selector {
        Selector::Return => {
            for id in returns() {
                let site = Site::Term(id);
                seed_site(site, Seed::Site(site));
            }
            if backward {
                seeds.extend(returns().flat_map(|id| {
                    abi.all_result_registers_with_companions()
                        .map(move |reg| Seed::RegisterAtExit(id, reg))
                }));
            }
        }
        Selector::Register(reg) => {
            let reg = register(lifter, reg)?.id;
            if backward {
                for id in returns() {
                    seed_site(Site::Term(id), Seed::RegisterAtExit(id, reg));
                }
            } else {
                entry_reg = Some(reg);
                seeds.push(Seed::EntryRegister(reg));
            }
        }
        Selector::Indirect(pc) => {
            let pc = pc.map(|s| GuestSite::resolve(abi, s)).transpose()?;
            let canonical = view == IrView::Canonical;
            let original_source = discovery.source(&entry);
            let recovered: BTreeSet<_> = discovery
                .indirect_jumps(entry)
                .iter()
                .flat_map(|jump| jump.block.into_iter().chain(jump.residual))
                .collect();
            let recovered_sources: BTreeSet<_> = recovered
                .iter()
                .filter_map(|&id| original_source?.transfer(id))
                .collect();
            let folded = discovery.folded_computed_calls(entry);
            let folded_sources: BTreeSet<_> = folded
                .iter()
                .filter_map(|&(id, _)| original_source?.transfer(id))
                .collect();
            for (n, b) in function.blocks.iter().enumerate() {
                let id = BlockId(n as u32);
                if ir_workbench::claim::machine_return(&found_frame, id) {
                    continue;
                }
                let site = Site::Term(id);
                if pc.is_some_and(|at| !pc_matches(site, at)) {
                    continue;
                }
                let recovered = if canonical {
                    recovered.contains(&id)
                } else {
                    source
                        .transfer(id)
                        .is_some_and(|t| recovered_sources.contains(&t))
                };
                let target = match &b.term {
                    Term::IndirectJump { context, target } => {
                        !matches!((context, target), (Operand::Imm(_), Operand::Imm(_)))
                            || recovered
                    }
                    Term::Call {
                        target, context, ..
                    } => {
                        !matches!((target, context), (Operand::Imm(_), Operand::Imm(_)))
                            || if canonical {
                                folded
                                    .binary_search_by_key(&id, |(block, _)| *block)
                                    .is_ok()
                            } else {
                                source
                                    .transfer(id)
                                    .is_some_and(|t| folded_sources.contains(&t))
                            }
                    }
                    Term::BranchIf { .. } | Term::Jump(_) | Term::Return(_) | Term::TrapExit(_) => {
                        false
                    }
                };
                if target {
                    seed_site(site, Seed::TransferTarget(id));
                } else if recovered && matches!(b.term, Term::BranchIf { .. } | Term::Jump(_)) {
                    seed_site(site, Seed::Site(site));
                }
            }
        }
        Selector::Store(pc) => {
            let pc = pc.map(|s| GuestSite::resolve(abi, s)).transpose()?;
            for (n, b) in function.blocks.iter().enumerate() {
                for (i, inst) in b.insts.iter().enumerate() {
                    let site = Site::Inst(BlockId(n as u32), i);
                    if matches!(inst.op, Op::WriteMem(_) | Op::DeviceWrite(..))
                        && pc.is_none_or(|at| pc_matches(site, at))
                    {
                        seed_site(site, Seed::Site(site));
                    }
                }
            }
        }
        Selector::Pc(at) => {
            let pc = GuestSite::resolve(abi, *at)?;
            for &site in source.keys().filter(|&&site| pc_matches(site, pc)) {
                seed_site(site, Seed::Site(site));
            }
            if seeds.is_empty() {
                return Err(format!(
                    "no surviving L1 site has PC provenance for {at} in {name}; simplification can remove the PC mapping. Select a site:bbN:I or val:%N from the same L1 view"
                ));
            }
        }
        Selector::Site(site) => seed_site(*site, Seed::Site(*site)),
        Selector::Value(value) => {
            sites.extend(seed_sites(function, *value));
            seeds.push(Seed::Value(*value));
        }
    }
    if seeds.is_empty() {
        return Err(format!(
            "slice selector {:?} matches no sites in {name}; check the selected function and L1 view",
            query.spec
        ));
    }
    let edge_args = |site| {
        let body = if let Site::Term(block) = site {
            function.blocks.get(block.0 as usize)
        } else {
            None
        };
        body.into_iter()
            .flat_map(|b| b.term.edges())
            .flat_map(|edge| edge.args.iter().map(Seed::Operand))
    };
    if backward && matches!(query.selector, Selector::Pc(_) | Selector::Site(_)) {
        for &site in &sites {
            seeds.extend(edge_args(site));
        }
    }
    let graph = SliceGraph::with_policy_and_seeds(function, policy, &seeds)?;
    let mut slice = if backward {
        graph.backward_all(seeds)?
    } else {
        graph.forward_all(seeds)?
    };
    if let Some(reg) = entry_reg {
        sites = graph.entry_reads(reg)?;
    }
    if !backward {
        // Disclose the other entry state these observations may depend on,
        // without adding incoming sites to the forward slice itself.
        let inputs = graph.backward_all(
            slice
                .sites
                .iter()
                .copied()
                .flat_map(|site| std::iter::once(Seed::Site(site)).chain(edge_args(site))),
        )?;
        slice.entry_memory |= inputs.entry_memory;
        slice.other_input_regs |= inputs.other_input_regs;
        slice.entry_host_state |= inputs.entry_host_state;
    }
    let reg_name = |reg| lifter.register(reg).map(|d| d.name);
    let locate = |sites: BTreeSet<Site>| {
        let mut points: Vec<_> = sites
            .into_iter()
            .map(|site| location(site, function, source, &reg_name))
            .collect();
        points.sort_unstable_by_key(|point| (point.block, point.instruction.unwrap_or(usize::MAX)));
        points
    };
    let Slice {
        sites: retained,
        blocks,
        input_regs,
        params,
        block_params,
        memory_reads,
        input_reads,
        opaque_sites,
        entry_memory,
        other_input_regs,
        entry_host_state,
    } = slice;
    Ok(Report {
        entry: entry.into(), function: name, direction: query.direction, seed: &query.spec,
        pc_provenance_note: matches!(query.selector, Selector::Pc(_)).then_some(
            "PC selection uses surviving memory, control and effect provenance; pure operations and register accesses from that instruction may have no separate PC mapping."),
        memory_policy_reason: generic_reason.unwrap_or("ABI-private locals and ordinary RAM"),
        fixed_return_link_bits: sites.iter().filter_map(|site| match *site {
            Site::Term(block) => found_frame.fixed_return_link_bit(block).map(|bit| (block, bit)),
            Site::Inst(..) => None,
        }).collect(),
        seed_sites: locate(sites), frame_contract: format!("{frame:?}"), memory_policy, memory_contract: format!("{memory:?}"),
        private_stack_mem2reg: matches!(view, IrView::Clean { private_stack: true, .. })
            .then_some(ir_analysis::view::PRIVATE_STACK_CONTRACT),
        image_contract, assume_aligned_loads: aligned_loads, view: format!("{view:?}"),
        total_blocks: function.blocks.len(),
        total_sites: function.blocks.iter().map(|b| 1 + b.insts.len()).sum(),
        retained_blocks: blocks.into_iter().map(|b| b.0).collect(), retained_sites: locate(retained),
        input_regs: input_regs.into_iter().map(|r| Register { id: r.0, name: reg_name(r) }).collect(), params,
        block_params: block_params.into_iter().map(|(b, v)| BlockParam { block: b.0, value: v.0 }).collect(),
        memory_reads: locate(memory_reads), input_reads: locate(input_reads), opaque_sites: locate(opaque_sites),
        entry_memory, other_input_regs, entry_host_state,
    })
}

fn location(
    site: Site,
    function: &Function,
    source: &Provenance,
    reg_name: &RegNameFn<'_>,
) -> Location {
    let (block, instruction, text) = match site {
        Site::Inst(b, i) => (
            b,
            Some(i),
            ir_core::text::display_inst(&function.blocks[b.0 as usize].insts[i], Some(reg_name))
                .to_string(),
        ),
        Site::Term(b) => (b, None, function.blocks[b.0 as usize].term.to_string()),
    };
    Location {
        site: super::report::slice_site(block, instruction),
        block: block.0,
        instruction,
        text,
        machine_pcs: source
            .get(&site)
            .into_iter()
            .flat_map(|bundle| bundle.iter().map(|inst| inst.address.into()))
            .collect(),
        raw_site: site,
    }
}

impl Report<'_> {
    pub(super) fn compact(self) -> super::SliceReport {
        super::SliceReport {
            name: self.function.into(),
            direction: self.direction,
            seed: self.seed.into(),
            site_count: self.retained_sites.len(),
            blocks: self.retained_blocks,
            sites: self
                .retained_sites
                .into_iter()
                .map(|loc| loc.site)
                .collect(),
            entry_memory: self.entry_memory,
            entry_host_state: self.entry_host_state,
        }
    }

    pub(crate) fn pseudo_window(
        &self,
        radius_blocks: Option<usize>,
        limit_blocks: Option<usize>,
    ) -> ir_report::pseudo::PseudoWindow {
        let mut header_notes = vec![format!(
            "view={}; memory_policy={}; memory_contract={}; frame_contract={}; aligned_loads={}",
            self.view,
            self.memory_policy,
            self.memory_contract,
            self.frame_contract,
            self.assume_aligned_loads
        )];
        if let Some(premise) = self.private_stack_mem2reg {
            header_notes.push(premise.to_string());
        }
        for &(block, bit) in &self.fixed_return_link_bits {
            header_notes.push(format!(
                "bb{} is a return only if the incoming link bit is {}",
                block.0,
                u8::from(bit)
            ));
        }
        header_notes.push(format!(
            "entry_memory={}; other_input_regs={}; entry_host_state={}",
            self.entry_memory, self.other_input_regs, self.entry_host_state
        ));
        ir_report::pseudo::PseudoWindow::Slice {
            direction: self.direction.name(),
            seed: self.seed.to_string(),
            seed_sites: self.seed_sites.iter().map(|p| p.raw_site).collect(),
            retained_sites: self.retained_sites.iter().map(|p| p.raw_site).collect(),
            retained_blocks: self.retained_blocks.iter().map(|&b| b as usize).collect(),
            radius_blocks,
            limit_blocks,
            header_notes,
        }
    }

    pub(crate) fn write(&self, out: &mut impl Write, format: super::InspectionFormat) -> Result<(), String> {
        if format == super::InspectionFormat::SliceJson {
            serde_json::to_writer(&mut *out, self).map_err(|error| error.to_string())?;
            return writeln!(out).map_err(|error| error.to_string());
        }
        self.text(out).map_err(|error| error.to_string())
    }

    fn text(&self, out: &mut impl Write) -> io::Result<()> {
        writeln!(
            out,
            "Function {}@{}/ctx{}; {} slice; seed={}",
            self.function,
            self.entry.pc,
            self.entry.context,
            self.direction.name(),
            self.seed
        )?;
        writeln!(
            out,
            "May-dependence on normal success at the seed, not executable IR or a reachability proof."
        )?;
        writeln!(
            out,
            "view={}; memory_policy={}; memory_contract={}; frame_contract={}; aligned_loads={}",
            self.view,
            self.memory_policy,
            self.memory_contract,
            self.frame_contract,
            self.assume_aligned_loads
        )?;
        if let Some(premise) = self.private_stack_mem2reg {
            writeln!(out, "{premise}")?;
        }
        writeln!(out, "memory_policy_reason={}", self.memory_policy_reason)?;
        if let Some(note) = self.pc_provenance_note {
            writeln!(out, "{note}")?;
        }
        for &(block, bit) in &self.fixed_return_link_bits {
            writeln!(
                out,
                "bb{} is a return only if the incoming link bit is {}",
                block.0,
                u8::from(bit)
            )?;
        }
        writeln!(out, "image_contract={}", self.image_contract)?;
        writeln!(
            out,
            "scope: {} of {} blocks; {} of {} sites",
            self.retained_blocks.len(),
            self.total_blocks,
            self.retained_sites.len(),
            self.total_sites
        )?;
        writeln!(out, "retained_blocks: {:?}", self.retained_blocks)?;
        writeln!(
            out,
            "input_regs: {}",
            self.input_regs
                .iter()
                .map(|r| r.name.map_or_else(|| format!("r{}", r.id), str::to_owned))
                .collect::<Vec<_>>()
                .join(", ")
        )?;
        writeln!(
            out,
            "params: {}",
            self.params
                .iter()
                .map(|v| format!("%{}", v.0))
                .collect::<Vec<_>>()
                .join(", ")
        )?;
        writeln!(
            out,
            "block_params: {}",
            self.block_params
                .iter()
                .map(|v| format!("bb{}:%{}", v.block, v.value))
                .collect::<Vec<_>>()
                .join(", ")
        )?;
        writeln!(
            out,
            "entry_memory: {}; other_input_regs: {}; entry_host_state: {}",
            self.entry_memory, self.other_input_regs, self.entry_host_state
        )?;
        for (key, locations) in [
            ("seed_sites", &self.seed_sites),
            ("memory_reads", &self.memory_reads),
            ("input_reads", &self.input_reads),
            ("opaque_sites", &self.opaque_sites),
            ("retained_sites", &self.retained_sites),
        ] {
            writeln!(out, "{key} ({}):", locations.len())?;
            for point in locations {
                let pcs = point
                    .machine_pcs
                    .iter()
                    .map(|pc| format!("{}/ctx{}", pc.pc, pc.context))
                    .collect::<Vec<_>>()
                    .join(", ");
                writeln!(
                    out,
                    "  {}{}  {}",
                    point.site,
                    if pcs.is_empty() {
                        String::new()
                    } else {
                        format!(" [{pcs}]")
                    },
                    point.text
                )?;
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests;
