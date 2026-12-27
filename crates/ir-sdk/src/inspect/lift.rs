//! Discipline-preserving function lifting: IR, CFG, pseudo-C, slice, and specialization.

use std::collections::BTreeMap;

use ir_analysis::{
    discover::{self, Discovery, Limits},
    frame::FrameContract,
    slice::{MemoryPolicy, Seed, Slice, SliceGraph},
    view::{IrView, PreparedModule},
};
use ir_core::{
    ast::{BlockId, Function, ValueId},
    memory::MemoryContract,
    observation::HostBus,
    provenance::{Address, Provenance, Site},
};
use ir_image::ImageBytes;
use ir_passes::{
    ReadOnlyImage,
    specialize::{self, Budget},
};
use ir_report::{
    dossier::{Image as DossierImage, Input as DossierInput, ReadonlyContract},
    pseudo::{DecompFunc, DecompRequest, PseudoOptions, decompile, render_pseudo_to_string},
};
use serde::{Deserialize, Serialize};

use super::bytes::{admitted_elf_decode, elf_start};
use crate::{
    error::{Result, SdkError},
    options::PseudoStyle,
    program::CodeState,
    target::Target,
    view::FuncRef,
    view::LiftDiscipline,
};

// ---------------------------------------------------------------------------
// Discipline-preserving function lifting: IR, CFG, pseudo-C, slice, specialize
// ---------------------------------------------------------------------------

/// Discovered single-function snapshot retaining its exact [`LiftDiscipline`].
///
/// All fields are private so callers cannot relabel a [`LiftDiscipline::StaticDispatch`]
/// or [`LiftDiscipline::MatchedCartridge`] lift as [`LiftDiscipline::Numeric`].
pub struct LiftedFunction {
    entry: Address,
    name: String,
    discipline: LiftDiscipline,
    discovery: Discovery,
    readonly: Vec<(u64, Vec<u8>)>,
    target: (&'static str, &'static str),
    machine: arch_common::MachineTarget,
    readonly_contract: ReadonlyContract,
    placement: ir_index::ImagePlacement,
    limits: Limits,
    digest: String,
}

/// Owned textual and structural IR listing for a lifted function.
#[derive(Clone, Debug, Serialize)]
pub struct IrListing {
    /// Function display name.
    pub name: String,
    /// Hex-formatted entry PC with architectural context.
    pub entry: String,
    /// Lifting discipline name.
    pub discipline: String,
    /// Canonical `ir-core` textual representation.
    pub text: String,
    /// Basic-block count.
    pub block_count: usize,
    /// Total L1 instruction count across all basic blocks.
    pub inst_count: usize,
}

/// Summary of one basic block inside a [`CfgSummary`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct CfgBlockSummary {
    /// Numeric basic-block ID.
    pub id: u32,
    /// Instruction count in this block.
    pub inst_count: usize,
    /// Formatted terminator string.
    pub terminator: String,
    /// Outgoing successor block IDs.
    pub successors: Vec<u32>,
}

/// Owned control-flow-graph summary extracted from a [`LiftedFunction`].
#[derive(Clone, Debug, Eq, PartialEq, Serialize)]
pub struct CfgSummary {
    /// Function display name.
    pub name: String,
    /// Entry basic block ID.
    pub entry_block: u32,
    /// Total number of basic blocks.
    pub block_count: usize,
    /// Total number of control-flow edges between blocks.
    pub edge_count: usize,
    /// Per-block summary records.
    pub blocks: Vec<CfgBlockSummary>,
}

/// Rendered pseudo-C listing derived from a [`LiftedFunction`].
#[derive(Clone, Debug, Serialize)]
pub struct PseudoListing {
    /// Function display name.
    pub name: String,
    /// Hex-formatted entry PC with context.
    pub entry: String,
    /// True when strict L1 control-flow preservation was requested.
    pub strict: bool,
    /// Rendered pseudo-C text.
    pub text: String,
}

/// Direction for [`LiftedFunction::slice`].
#[derive(Clone, Copy, Debug, Eq, PartialEq, Deserialize, Serialize)]
#[serde(rename_all = "lowercase")]
pub enum SliceDirection {
    /// Trace backward from seed sites to possible causes.
    Backward,
    /// Trace forward from seed sites to possible effects.
    Forward,
}

/// Owned directional may-dependence slice report.
#[derive(Clone, Debug, Serialize)]
pub struct SliceReport {
    /// Function display name.
    pub name: String,
    /// Slice direction (`Backward` or `Forward`).
    pub direction: SliceDirection,
    /// Formatted seed descriptor.
    pub seed: String,
    /// Number of IR sites reached by the slice.
    pub site_count: usize,
    /// Sorted basic block IDs touched by the slice.
    pub blocks: Vec<u32>,
    /// Sorted formatted IR site labels (`"bbN:I"` or `"bbN:term"`).
    pub sites: Vec<String>,
    /// True when memory reads may observe entry memory.
    pub entry_memory: bool,
    /// True when opaque effects may depend on external state at entry.
    pub entry_host_state: bool,
}

/// Owned result of bounded constant specialization on a [`LiftedFunction`].
#[derive(Clone, Debug, Serialize)]
pub struct SpecializeReport {
    /// Function display name.
    pub name: String,
    /// Residual block count after specialization.
    pub remaining_blocks: usize,
    /// Number of blocks removed by specialization.
    pub removed_blocks: usize,
    /// Formatted residual IR text.
    pub residual_ir: String,
}

/// Lift one [`FuncRef`] while strictly preserving its [`LiftDiscipline`].
pub fn lift_function<T: Target, K: CodeState>(
    func: FuncRef<'_, T, K>,
    discipline: LiftDiscipline,
    limits: Limits,
) -> Result<LiftedFunction> {
    let image = func.code().image();
    let entry = func.address();
    let name = func
        .symbol_name()
        .map_or_else(|| format!("sub_{:#x}", entry.pc), str::to_owned);

    if discipline == LiftDiscipline::MatchedCartridge {
        match image.bytes() {
            ImageBytes::Gba {
                symbols: Some(_), ..
            } => {}
            ImageBytes::Gba { symbols: None, .. }
            | ImageBytes::Elf(_)
            | ImageBytes::Pe(_)
            | ImageBytes::N64(_) => {
                return Err(SdkError::invalid_argument(
                    "LiftDiscipline::MatchedCartridge requires a GBA image admitted with matched ELF symbols",
                ));
            }
        }
    }

    if matches!(image.bytes(), ImageBytes::N64(_))
        && entry.context == arch_common::registers::mips::MIPS_FR1
    {
        return Err(SdkError::target(
            "N64 FR1 (context 1) lifting/indexing is not yet supported",
        ));
    }

    let static_view = image.static_dispatch();
    let numeric_view = image.numeric();
    let (ro_slices, readonly_contract) = match discipline {
        LiftDiscipline::Numeric => {
            let relro = matches!(
                image.bytes(),
                ImageBytes::Elf(elf) if elf.eval_relro.is_some()
            );
            (
                numeric_view.spans(),
                ReadonlyContract::Eval {
                    relro,
                    initial_data: false,
                },
            )
        }
        LiftDiscipline::StaticDispatch | LiftDiscipline::MatchedCartridge => (
            static_view.spans(),
            ReadonlyContract::LoadBound,
        ),
        LiftDiscipline::ProofLossless | LiftDiscipline::LeanCanonical => {
            let relro = matches!(
                image.bytes(),
                ImageBytes::Elf(elf) if elf.eval_relro.is_some()
            );
            (
                numeric_view.spans(),
                ReadonlyContract::Eval {
                    relro,
                    initial_data: false,
                },
            )
        }
    };

    let use_mxcsr = false;
    let use_aligned = false;
    let starts = |at: Address| match image.bytes() {
        ImageBytes::Elf(elf) => elf_start(elf, at),
        ImageBytes::Pe(pe) => pe.roots.contains(&at),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
            image.symbols().functions().contains_key(&at)
        }
    };
    let single_limit = Limits {
        max_functions: limits.max_functions.max(1),
        ..limits
    };
    let discovery = discover::discover_scoped(
        &[entry],
        image.abi(),
        ro_slices,
        single_limit,
        |root, at| match image.bytes() {
            ImageBytes::Elf(elf) => {
                // Proof and Lean-canonical disciplines retain canonicality guards (including RET).
                let lifter = match discipline {
                    LiftDiscipline::ProofLossless | LiftDiscipline::LeanCanonical => {
                        ir_image::elf::proof_lifter(use_mxcsr)
                    }
                    LiftDiscipline::Numeric
                    | LiftDiscipline::StaticDispatch
                    | LiftDiscipline::MatchedCartridge => {
                        ir_image::elf::analysis_lifter(use_mxcsr)
                    }
                };
                admitted_elf_decode(elf, root, at, &lifter)
            }
            ImageBytes::Pe(pe) => {
                let lifter = match discipline {
                    LiftDiscipline::ProofLossless | LiftDiscipline::LeanCanonical => {
                        ir_image::elf::proof_lifter(use_mxcsr)
                    }
                    LiftDiscipline::Numeric
                    | LiftDiscipline::StaticDispatch
                    | LiftDiscipline::MatchedCartridge => {
                        ir_image::elf::analysis_lifter(use_mxcsr)
                    }
                };
                pe.decode_admitted(root, at, &lifter)
            }
            ImageBytes::Gba { .. } => {
                let pc = image
                    .target()
                    .pc(at.context, at.pc)
                    .map_err(|e| e.to_string())?;
                image.decode(pc).map_err(|e| e.to_string())
            }
            ImageBytes::N64(n64) => {
                if at.context == arch_common::registers::mips::MIPS_FR1 {
                    return Err("N64 FR1 (context 1) lifting/indexing is not yet supported".into());
                }
                let span = n64.kernel_range();
                if at.context != arch_common::registers::mips::MIPS
                    || !at.pc.is_multiple_of(4)
                    || !span.contains(&at.pc)
                {
                    return Ok(None);
                }
                n64.decode_with_contract(at, Some(span.end), use_aligned)
            }
        },
        None,
        discover::Tails {
            starts: &starts,
            contract: FrameContract::AbiPrivateLocals,
            ..discover::Tails::REFUSED
        },
    )
    .map_err(SdkError::analysis)?;

    if discovery.function(&entry).is_none() {
        return Err(SdkError::analysis(format!(
            "failed to lift function {name} at {:#x}/ctx{}",
            entry.pc, entry.context.0
        )));
    }

    let readonly = ro_slices
        .iter()
        .map(|&(start, bytes)| (start, bytes.to_vec()))
        .collect();

    Ok(LiftedFunction {
        entry,
        name,
        discipline,
        discovery,
        readonly,
        target: image.target().identity(),
        machine: image.target(),
        readonly_contract,
        placement: ir_workbench::claim::index_placement(image.mapping().placement()),
        limits: single_limit,
        digest: image.digest().to_owned(),
    })
}

impl LiftedFunction {
    /// Entry address (including architectural context).
    pub fn entry(&self) -> Address {
        self.entry
    }

    /// Display name for the lifted function.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// Lifting discipline enforced during discovery.
    pub fn discipline(&self) -> LiftDiscipline {
        self.discipline
    }

    /// Borrow the underlying discovery result.
    pub fn discovery(&self) -> &Discovery {
        &self.discovery
    }

    /// Target ISA and ABI identity tuple.
    pub fn target(&self) -> (&'static str, &'static str) {
        self.target
    }

    /// Machine target descriptor for register naming and formatting.
    pub fn machine(&self) -> arch_common::MachineTarget {
        self.machine
    }

    /// Read-only contract recorded during lifting.
    pub fn readonly_contract(&self) -> ReadonlyContract {
        self.readonly_contract
    }

    /// Digest of the source image.
    pub fn digest(&self) -> &str {
        &self.digest
    }

    /// Borrow the discovered L1 [`Function`].
    pub fn function(&self) -> Result<&Function> {
        self.discovery
            .function(&self.entry)
            .ok_or_else(|| SdkError::analysis("lifted function body missing"))
    }

    /// Borrow the provenance map for the lifted function.
    pub fn provenance(&self) -> Result<&Provenance> {
        self.discovery
            .source(&self.entry)
            .ok_or_else(|| SdkError::analysis("lifted function provenance missing"))
    }

    /// Build a structured [`IrListing`] for this function.
    pub fn ir_listing(&self) -> Result<IrListing> {
        let f = self.function()?;
        let inst_count = f.blocks.iter().map(|b| b.insts.len()).sum();
        Ok(IrListing {
            name: self.name.clone(),
            entry: format!("{:#x}/ctx{}", self.entry.pc, self.entry.context.0),
            discipline: format!("{:?}", self.discipline),
            text: f.to_string(),
            block_count: f.blocks.len(),
            inst_count,
        })
    }

    /// Build an owned [`CfgSummary`] for this function.
    pub fn cfg_summary(&self) -> Result<CfgSummary> {
        let f = self.function()?;
        let mut blocks = Vec::with_capacity(f.blocks.len());
        let mut edge_count = 0usize;
        for (idx, bb) in f.blocks.iter().enumerate() {
            let successors: Vec<u32> = bb
                .term
                .edges()
                .map(|edge| edge.block.0)
                .collect();
            edge_count += successors.len();
            blocks.push(CfgBlockSummary {
                id: idx as u32,
                inst_count: bb.insts.len(),
                terminator: bb.term.to_string(),
                successors,
            });
        }
        Ok(CfgSummary {
            name: self.name.clone(),
            entry_block: 0,
            block_count: blocks.len(),
            edge_count,
            blocks,
        })
    }

    fn readonly_spans(&self) -> Vec<(u64, &[u8])> {
        self.readonly.iter().map(|(start, bytes)| (*start, bytes.as_slice())).collect()
    }

    fn pseudo_input<'a>(&'a self, readonly: &'a [(u64, &'a [u8])]) -> PseudoInput<'a> {
        PseudoInput {
            request: DecompRequest::Image {
                entry: self.entry,
                target: self.machine,
                discipline: self.discipline,
            },
            name: self.name.clone(),
            discovery: &self.discovery,
            limits: self.limits,
            image: DossierImage {
                origin: "ir-sdk",
                digest: Some(&self.digest),
                mappings: &[],
                readonly,
                readonly_contract: self.readonly_contract,
                placement: self.placement,
            },
        }
    }

    /// Render pseudo-C for this function via `ir-report`.
    pub fn pseudo_listing(&self, style: PseudoStyle) -> Result<PseudoListing> {
        self.pseudo_input(&self.readonly_spans()).listing(style)
    }

    /// Lower the already lifted canonical body to an owned, verified pseudocode AST.
    pub fn decompile(&self, style: PseudoStyle) -> Result<DecompFunc> {
        self.pseudo_input(&self.readonly_spans()).decompile(style)
    }

    /// Compute a directional may-dependence slice for this function.
    ///
    /// Supported `seed_spec` forms: `"return"`, `"reg:NAME"`, `"site:bbN:M"`,
    /// `"site:bbN:term"`, and `"val:%N"`.
    pub fn slice(&self, direction: SliceDirection, seed_spec: &str) -> Result<SliceReport> {
        let f = self.function()?;
        let graph =
            SliceGraph::with_policy(f, MemoryPolicy::Generic).map_err(SdkError::analysis)?;
        let seeds = parse_slice_seeds(f, self.machine, seed_spec)?;
        let slice: Slice = match direction {
            SliceDirection::Backward => graph.backward_all(seeds).map_err(SdkError::analysis)?,
            SliceDirection::Forward => graph.forward_all(seeds).map_err(SdkError::analysis)?,
        };
        let sites = slice
            .sites
            .iter()
            .map(|site| match site {
                Site::Inst(bb, i) => format!("bb{}:{i}", bb.0),
                Site::Term(bb) => format!("bb{}:term", bb.0),
            })
            .collect();
        let blocks = slice.blocks.iter().map(|b| b.0).collect();
        Ok(SliceReport {
            name: self.name.clone(),
            direction,
            seed: seed_spec.to_owned(),
            site_count: slice.sites.len(),
            blocks,
            sites,
            entry_memory: slice.entry_memory,
            entry_host_state: slice.entry_host_state,
        })
    }

    /// Run bounded constant specialization on this function under its concrete numeric read-only view.
    ///
    /// Rejects [`LiftDiscipline::StaticDispatch`] and [`LiftDiscipline::MatchedCartridge`]
    /// so static-dispatch bytes are never folded as concrete numeric inputs.
    pub fn specialize(&self, bindings: &[(String, String)]) -> Result<SpecializeReport> {
        if matches!(
            self.discipline,
            LiftDiscipline::StaticDispatch | LiftDiscipline::MatchedCartridge
        ) {
            return Err(SdkError::invalid_argument(
                "cannot specialize under LiftDiscipline::StaticDispatch or MatchedCartridge; lift with LiftDiscipline::Numeric",
            ));
        }
        let f = self.function()?;
        let source = self.provenance()?;
        let mut parsed = BTreeMap::new();
        for (reg_name, raw) in bindings {
            let desc = find_register(self.machine, reg_name)?;
            let bits = ir_core::ast::Bits::parse(desc.width, raw)
                .map_err(|e| SdkError::invalid_argument(format!("specialize {reg_name}: {e}")))?;
            parsed.insert(desc.id, bits);
        }
        let ro_refs = self.readonly_spans();
        let readonly = ReadOnlyImage::new(&ro_refs).map_err(SdkError::analysis)?;
        let observation =
            ir_passes::ObservationContract::canonical(MemoryContract::Normal, HostBus::GenericBus);
        let residual = ir_passes::specialize(
            ir_passes::SpecializationInput {
                function: f,
                source,
                bindings: &parsed,
                image: &readonly,
                budget: Budget::default(),
                calls: None,
            },
            &observation,
        )
        .map_err(SdkError::analysis)?;
        let removed_blocks = f.blocks.len().saturating_sub(residual.blocks.len());
        Ok(SpecializeReport {
            name: self.name.clone(),
            remaining_blocks: residual.blocks.len(),
            removed_blocks,
            residual_ir: residual.function.to_string(),
        })
    }
}

/// Both projections borrow the same canonical entry. The full discovery graph
/// remains available for diagnostics, not as a second table of analyzed peers.
pub(crate) struct PseudoInput<'a> {
    pub request: DecompRequest<'a>,
    pub name: String,
    pub discovery: &'a Discovery,
    pub limits: Limits,
    pub image: DossierImage<'a>,
}

impl PseudoInput<'_> {
    fn with_input<R>(
        self,
        style: PseudoStyle,
        emit: impl FnOnce(&DossierInput<'_>, &PseudoOptions<'_>) -> std::io::Result<R>,
    ) -> Result<R> {
        let entry = self.request.entry();
        let module = PreparedModule::canonical_entry(self.discovery, entry).map_err(SdkError::analysis)?;
        let frame = FrameContract::AbiPrivateLocals;
        let machine = self.request.target();
        let abi = machine.abi();
        let analysis = module.analyze(abi, 100_000, frame, self.image.readonly)
            .map_err(SdkError::analysis)?;
        let names = BTreeMap::from([(entry, self.name)]);
        let reg_names = |id| machine.bank().name(id);
        let (isa, abi_name) = machine.identity();
        let input = DossierInput {
            module: &names[&entry],
            isa,
            abi_name,
            abi,
            image: self.image,
            discovery: self.discovery,
            view: IrView::Canonical,
            functions: &module,
            provenance: &module,
            analysis: &analysis,
            memory: module.bodies[&entry].observation().memory(),
            frame,
            limits: self.limits,
            supplements: ir_report::dossier::Supplements {
                names: Some(&names),
                reg_names: Some(&reg_names),
                ..Default::default()
            },
        };
        let opts = PseudoOptions { strict: style == PseudoStyle::Strict, ..Default::default() };
        emit(&input, &opts).map_err(|error| SdkError::analysis(error.to_string()))
    }

    pub fn listing(self, style: PseudoStyle) -> Result<PseudoListing> {
        let entry = self.request.entry();
        self.with_input(style, |input, opts| Ok(PseudoListing {
            name: input.module.to_owned(),
            entry: format!("{:#x}/ctx{}", entry.pc, entry.context.0),
            strict: opts.strict,
            text: render_pseudo_to_string(input, opts, None)?,
        }))
    }

    pub fn decompile(self, style: PseudoStyle) -> Result<DecompFunc> {
        let request = self.request;
        self.with_input(style, |input, opts| decompile(input, request, opts))
    }
}

fn find_register(machine: arch_common::MachineTarget, name: &str) -> Result<arch_common::RegDesc> {
    let bank = machine.bank();
    for raw in 0..=u16::MAX {
        let id = ir_core::ast::RegId(raw);
        if let Some(desc) = bank.register(id)
            && desc.name.eq_ignore_ascii_case(name)
        {
            return Ok(desc);
        }
    }
    Err(SdkError::invalid_argument(format!(
        "unknown architectural register {name:?}"
    )))
}

fn parse_slice_seeds<'a>(
    function: &Function,
    machine: arch_common::MachineTarget,
    spec: &'a str,
) -> Result<Vec<Seed<'a>>> {
    if spec == "return" {
        let returns: Vec<Seed<'a>> = function
            .blocks
            .iter()
            .enumerate()
            .filter_map(|(idx, bb)| {
                matches!(bb.term, ir_core::ast::Term::Return(_))
                    .then_some(Seed::Site(Site::Term(BlockId(idx as u32))))
            })
            .collect();
        return Ok(returns);
    }
    if let Some((kind, value)) = spec.split_once(':') {
        match kind {
            "reg" => {
                let desc = find_register(machine, value)?;
                return Ok(vec![Seed::EntryRegister(desc.id)]);
            }
            "val" => {
                let id_str = value.strip_prefix('%').ok_or_else(|| {
                    SdkError::invalid_argument(format!("invalid val seed {spec:?}"))
                })?;
                let id: u32 = id_str.parse().map_err(|_| {
                    SdkError::invalid_argument(format!("invalid val seed {spec:?}"))
                })?;
                return Ok(vec![Seed::Value(ValueId(id))]);
            }
            "site" => {
                let (blk, point) = value
                    .strip_prefix("bb")
                    .and_then(|s| s.split_once(':'))
                    .ok_or_else(|| {
                        SdkError::invalid_argument(format!("invalid site seed {spec:?}"))
                    })?;
                let blk_id: u32 = blk.parse().map_err(|_| {
                    SdkError::invalid_argument(format!("invalid site seed {spec:?}"))
                })?;
                let site = if point == "term" {
                    Site::Term(BlockId(blk_id))
                } else {
                    let idx: usize = point.parse().map_err(|_| {
                        SdkError::invalid_argument(format!("invalid site seed {spec:?}"))
                    })?;
                    Site::Inst(BlockId(blk_id), idx)
                };
                return Ok(vec![Seed::Site(site)]);
            }
            _ => {}
        }
    }
    Err(SdkError::invalid_argument(format!(
        "invalid slice seed {spec:?}; expected return, reg:NAME, val:%N, site:bbN:M, or site:bbN:term"
    )))
}

// Re-export specialize types needed by callers without exposing internal helper paths.
pub use specialize::Budget as SpecializeBudget;
