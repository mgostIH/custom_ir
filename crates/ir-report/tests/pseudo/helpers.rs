use ir_index::IndirectReason;
use arch_common::{Abi, ArgBankLayout, PointerDisplacement, ReturnAddress};
use ir_analysis::{
    Pc,
    discover::{Discovery, Limits},
    frame::FrameContract,
    view::IrView,
};
use ir_core::{
    ast::*,
    memory::MemoryContract,
    provenance::{Address, Provenance, Site, SourceInst},
    text::parse,
};
use ir_index::{
    Completeness, PublishedSummary, Header, Index, IndirectEvidence, IndirectRecord, SiteKind,
    SiteOrigin,
};
use ir_report::{
    brief::CalleeIndex,
    dossier::{Image, Input, ReadonlyContract, Supplements},
    pseudo::{PresentationOverlay, PseudoOptions, render_pseudo_to_string},
};
use std::{collections::BTreeMap, fmt::Write as _, io::Cursor, sync::Arc};

const ENTRY: Address = address(0x1000);
const CALLEE: Address = address(0x2000);
const DIGEST: &str = "aaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa";
const FIXTURE_READONLY: &[(u64, &[u8])] = &[(0x3000, b"immutable text\0")];
const ABI: Abi<'static> = Abi {
    name: "win64",
    stack_pointer: RegId(4),
    program_counter: None,
    stack_alignment: 8,
    entry_stack: Some(arch_common::StackCongruence { modulus: 16, residue: 8 }),
    open_call_flags: &[RegId(17), RegId(20), RegId(21), RegId(22), RegId(18), RegId(19)],
    call_return_stack_adjust: 8,
    call_stack_home: 32,
    pointer_width: Width::B64,
    pointer_displacement: PointerDisplacement::Native,
    return_address: ReturnAddress::Stack {
        context: ContextId(0),
        endian: Endian::Little,
    },
    literal_pool_address: None,
    code_pointer: arch_common::CodePointerKind::X86Long,
    args: &[RegId(1), RegId(2)],
    results: &[RegId(0)],
    fp_args: &[],
    fp_results: &[],
    callee_saved: &[RegId(3)],
    arg_banks: ArgBankLayout::PositionalPaired,
};
fn reg_name(reg: RegId) -> Option<&'static str> {
    match reg.0 {
        3 => Some("rbx"),
        0 => Some("rax"),
        1 => Some("rcx"),
        2 => Some("rdx"),
        4 => Some("rsp"),
        7 => Some("rdi"),
        10 => Some("r10"),
        11 => Some("r11"),
        16 => Some("rip"),
        17 => Some("cf"),
        18 => Some("pf"),
        19 => Some("af"),
        20 => Some("zf"),
        21 => Some("sf"),
        22 => Some("of"),
        23 => Some("mxcsr"),
        24 => Some("xmm0"),
        _ => None,
    }
}
const fn address(pc: u64) -> Address {
    Address {
        context: ContextId(0),
        pc,
    }
}
const fn term(n: u32) -> Site {
    Site::Term(BlockId(n))
}
const fn inst(n: u32, i: usize) -> Site {
    Site::Inst(BlockId(n), i)
}

fn fixture_isa(abi: &Abi<'_>) -> &'static str {
    match abi.name {
        "aapcs" => "gba",
        "o32" => "mips",
        _ => "x86",
    }
}

struct Fixture {
    functions: BTreeMap<Address, Function>,
    provenance: BTreeMap<Address, Provenance>,
    discovery: Discovery,
    view: IrView,
    placement: ir_index::ImagePlacement,
    readonly_contract: ReadonlyContract,
}

impl Fixture {
    fn new(source: &str) -> Self {
        Self {
            functions: [(ENTRY, parse(source).unwrap())].into(),
            provenance: BTreeMap::new(),
            discovery: Discovery::default(),
            view: IrView::Canonical,
            placement: ir_index::ImagePlacement::Unmapped,
            readonly_contract: ReadonlyContract::Supplied,
        }
    }

    fn pc(self, site: Site, pc: u64) -> Self {
        self.source(site, pc, &[])
    }

    fn source(mut self, site: Site, pc: u64, bytes: &[u8]) -> Self {
        self.provenance.entry(ENTRY).or_default().insert(
            site,
            Arc::from([SourceInst {
                address: address(pc),
                bytes: bytes.into(),
            }]),
        );
        self
    }

    fn discover(&self) -> Self {
        let discovery = ir_analysis::discover::discover(&[ENTRY], &ABI, &[], Limits::default(), |entry| {
            Ok(self.functions.get(&entry).cloned().map(|body| {
                let provenance = self.provenance.get(&entry).cloned().unwrap_or_default();
                arch_common::Lifted::new(body, provenance, 1)
            }))
        }, None).unwrap();
        Self { functions: discovery.bodies.iter().map(|(&a, b)| (a, b.function().clone())).collect(),
            provenance: discovery.bodies.iter().map(|(&a, b)| (a, b.provenance().clone())).collect(), discovery,
            view: self.view, placement: self.placement, readonly_contract: self.readonly_contract }
    }

    fn prepare_view(&mut self, abi: &Abi<'_>, view: IrView) {
        assert_eq!(self.view, IrView::Canonical);
        if view == IrView::Canonical { return; }
        for (&entry, f) in &mut self.functions {
            let sources = self.provenance.entry(entry).or_default();
            (*f, *sources) = ir_analysis::view::prepare(f, sources, abi, FrameContract::AbiPrivateLocals, view).unwrap();
        }
        self.view = view;
    }

    fn show(&self, strict: bool) -> String {
        self.render(
            &PseudoOptions {
                strict,
                ..PseudoOptions::default()
            },
            MemoryContract::Normal,
            None,
            None,
        )
    }

    fn render(
        &self,
        opts: &PseudoOptions,
        memory: MemoryContract,
        overlay: Option<&dyn PresentationOverlay>,
        index: Option<&CalleeIndex>,
    ) -> String {
        self.render_frame(
            opts,
            memory,
            overlay,
            index,
            FrameContract::AbiPrivateLocals,
        )
    }

    fn render_frame(
        &self,
        opts: &PseudoOptions,
        memory: MemoryContract,
        overlay: Option<&dyn PresentationOverlay>,
        index: Option<&CalleeIndex>,
        frame: FrameContract,
    ) -> String {
        self.render_abi(opts, memory, overlay, index, (frame, &ABI))
    }

    fn render_with_body_id(
        &self,
        opts: &PseudoOptions<'_>,
        memory: MemoryContract,
        overlay: Option<&dyn PresentationOverlay>,
        index: Option<&CalleeIndex>,
    ) -> (ir_analysis::body::BodyId, String) {
        self.with_prepared(memory, index, |input| render_pseudo_to_string(input, opts, overlay).unwrap())
    }

    fn with_prepared<T>(&self, memory: MemoryContract, index: Option<&CalleeIndex>, render: impl FnOnce(&Input<'_>) -> T)
        -> (ir_analysis::body::BodyId, T)
    {
        self.with_prepared_abi(&arch_common::abi::WIN64, memory, index, render)
    }

    fn with_prepared_abi<T>(&self, abi: &Abi<'_>, memory: MemoryContract, index: Option<&CalleeIndex>, render: impl FnOnce(&Input<'_>) -> T)
        -> (ir_analysis::body::BodyId, T)
    {
        let frame = FrameContract::AbiPrivateLocals;
        let module = ir_analysis::view::PreparedModule::single(
            ENTRY,
            self.functions[&ENTRY].clone(),
            self.provenance.get(&ENTRY).cloned().unwrap_or_default(),
        )
        .unwrap();
        let body_id = module.bodies[&ENTRY].id();
        let analysis = module.analyze(abi, 1000, frame, FIXTURE_READONLY).unwrap();
        let output = render(
            &Input {
                module: "fixture",
                isa: fixture_isa(abi),
                abi_name: abi.name,
                abi,
                image: Image {
                    origin: "fixture",
                    digest: Some(DIGEST),
                    placement: self.placement,
                    readonly_contract: self.readonly_contract,
                    mappings: &[],
                    readonly: FIXTURE_READONLY,
                },
                discovery: &self.discovery,
                view: self.view,
                functions: &module,
                provenance: &module,
                analysis: &analysis,
                memory,
                frame,
                limits: Limits::default(),
                supplements: Supplements {
                    reg_names: Some(&reg_name),
                    register_admission: Some(ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY)),
                    index,
                    ..Supplements::default()
                },
            },
        );
        (body_id, output)
    }

    fn render_abi(
        &self,
        opts: &PseudoOptions,
        memory: MemoryContract,
        overlay: Option<&dyn PresentationOverlay>,
        index: Option<&CalleeIndex>,
        (frame, abi): (FrameContract, &Abi<'_>),
    ) -> String {
        let analysis = ir_analysis::analyze_with_options(
            &self.functions,
            abi,
            100_000,
            &self.provenance,
            frame,
        )
        .unwrap();
        render_pseudo_to_string(
            &Input {
                module: "fixture",
                isa: fixture_isa(abi),
                abi_name: abi.name,
                abi,
                image: Image {
                    origin: "fixture",
                    digest: Some(DIGEST),
                    placement: self.placement,
                    readonly_contract: self.readonly_contract,
                    mappings: &[],
                    readonly: FIXTURE_READONLY,
                },
                discovery: &self.discovery,
                view: self.view,
                functions: &self.functions,
                provenance: &self.provenance,
                analysis: &analysis,
                memory,
                frame,
                limits: Limits::default(),
                supplements: Supplements {
                    reg_names: Some(if abi.name == arch_common::abi::AAPCS.name {
                        &|reg| arch_common::Lifter::register(&arch_gba::Gba, reg).map(|d| d.name)
                    } else if abi.name == arch_common::abi::O32.name {
                        &|reg| arch_common::Lifter::register(&arch_mips::Vr4300, reg).map(|d| d.name)
                    } else {
                        &reg_name
                    }),
                    register_admission: Some(ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY)),
                    index,
                    ..Supplements::default()
                },
            },
            opts,
            overlay,
        )
        .unwrap()
    }
}

struct Overlay;
impl PresentationOverlay for Overlay {
    fn function_name(&self, entry: Address) -> Option<&str> {
        (entry == ENTRY).then_some("named_entry")
    }
    fn param_name(&self, _: Address, reg: &str) -> Option<&str> {
        (reg == "rcx").then_some("receiver")
    }
    fn param_type(&self, _: Address, reg: &str) -> Option<&str> {
        (reg == "rcx").then_some("Record")
    }
    fn function_comment(&self, _: Address) -> Option<&str> {
        Some("function comment")
    }
    fn global_name(&self, addr: u64) -> Option<&str> {
        (addr == 0x3090).then_some("global_slot")
    }
    fn struct_field(&self, hint: &str, off: i64) -> Option<(&str, Option<&str>)> {
        (hint == "Record" && off == 0x128).then_some(("callback", Some("slot")))
    }
    fn struct_access(
        &self,
        hint: &str,
        off: i64,
        access_bits: u16,
        _endian: ir_core::ast::Endian,
    ) -> Option<ir_report::pseudo::FieldMatch<'_>> {
        (hint == "Record" && off == 0x128 && access_bits == 64).then_some(
            ir_report::pseudo::FieldMatch::Exact(ir_report::pseudo::FieldCandidate {
                name: "callback",
                offset: 0x128,
                width_bits: 64,
                type_hint: Some("slot"),
            }),
        )
    }
    fn site_note(&self, _: Address, pc: Address) -> Option<&str> {
        (pc.pc == 0x1020).then_some("analyst note")
    }
    fn image_preview(&self, addr: u64) -> Option<String> {
        (addr == 0x3008).then(|| "decoded string".into())
    }
}

fn observer_index(functions: Vec<PublishedSummary>) -> CalleeIndex {
    observer_index_with_contract(ir_index::SnapshotView::Canonical, false, "fixture", functions)
}

fn observer_index_with_contract(view: ir_index::SnapshotView, assumed_mxcsr: bool, prose: &str, functions: Vec<PublishedSummary>) -> CalleeIndex {
    observer_index_with_frame(view, assumed_mxcsr, prose, FrameContract::AbiPrivateLocals, functions)
}

fn observer_index_with_frame(view: ir_index::SnapshotView, assumed_mxcsr: bool, prose: &str, frame: FrameContract, functions: Vec<PublishedSummary>) -> CalleeIndex {
    let mut semantic_contract = ir_index::SemanticContract::new(DIGEST, "x86", "win64", Default::default());
    semantic_contract.admission = ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY);
    semantic_contract.view = view;
    semantic_contract.assumptions.frame = frame;
    if assumed_mxcsr { semantic_contract.assumptions.assume_default_mxcsr = ir_index::MxcsrAssumption::DefaultControlsAtOpSites; }
    observer_index_with_semantics(semantic_contract, prose, functions)
}

fn observer_index_with_semantics(semantic_contract: ir_index::SemanticContract, prose: &str, functions: Vec<PublishedSummary>) -> CalleeIndex {
    let snapshot = Index {
        header: Header {
            semantic_contract,
            contracts: vec![prose.into()],
        },
        functions,
        ..Default::default()
    };
    let contract = &snapshot.header.semantic_contract;
    CalleeIndex::from_snapshot(&snapshot, DIGEST, &contract.isa, &contract.abi).unwrap()
}

fn joined_edge(source: u64, target: Pc) -> ir_index::CallEdge {
    ir_index::CallEdge { target, source: address(source).into(), kind: ir_index::EdgeKind::IndirectTableRun,
        reads: None, location: None, args: vec![] }
}

fn observer_site(source: u64, kind: SiteKind, targets: &[Address]) -> IndirectRecord {
    IndirectRecord {
        block: Some(0), source: Some(address(source).into()), kind, origin: SiteOrigin::Table,
        completeness: Completeness::Corroborated, location: None,
        targets: targets.iter().copied().map(Pc::from).collect(), reason: None,
        evidence: IndirectEvidence::default(),
    }
}

fn fixture_views(abi: &Abi<'_>) -> [IrView; 2] {
    use ir_passes::saturate::RulePacks;
    let packs = match fixture_isa(abi) {
        "gba" => RulePacks::for_gba(),
        "mips" => RulePacks::for_mips(),
        _ => RulePacks::for_x86(),
    };
    [IrView::Canonical, IrView::Clean { packs, private_stack: false }]
}

fn graph_index(abi: &Abi<'_>, rows: Vec<PublishedSummary>, compatible: bool) -> CalleeIndex {
    let mut contract = ir_index::SemanticContract::new(DIGEST, fixture_isa(abi), abi.name, Default::default());
    contract.admission = ir_index::ImageAdmission::from_ranges(&[], FIXTURE_READONLY);
    if !compatible { contract.view = ir_index::SnapshotView::FactGuided; }
    observer_index_with_semantics(contract, "generated graph", rows)
}

fn seeded_choices(mut seed: u32) -> impl FnMut() -> u32 {
    move || {
        seed ^= seed << 13;
        seed ^= seed >> 17;
        seed ^= seed << 5;
        seed
    }
}

const TAIL_DISPATCH: &str = "
    %this: bv64 = read_reg[1, bv64]
    %table: bv64 = read_mem[bv64, le, align=1] %this
    %slot: bv64 = add %table, 16:bv64
    %target: bv64 = read_mem[bv64, le, align=1] %slot
    indirect_jump 0:bv32, %target";

fn spill_store_at(text: &str, pc: &str) -> bool {
    text.lines().any(|line| {
        let line = line.trim_start();
        (line.starts_with("*(bv64*)(") || line.starts_with("bv64 local_")) && line.contains(pc)
    })
}
