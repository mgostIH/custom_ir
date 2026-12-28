//! Non-generic guest image adapter, lifting helpers, resolver, and SMT concretization.

use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    sync::Arc,
};

use arch_common::{Abi, Lifted, Lifter, PointerDisplacement, RegDesc, ReturnAddress};
use ir_core::{
    ast::{
        Bits, Block, BlockId, Endian, Function, Inst, ObservationOp, Op, Operand, RegId, Term,
        TrapReason, Width,
    },
    provenance::{Address, Bundle, Provenance, Site as IrSite, SourceInst},
};
use ir_eval::sandbox::{
    self, BumpAllocatorConfig, CalleeResolver, MemoryRegion, ResolvedFunction, SandboxConfig,
    ScratchBufferSpec,
};
use ir_image::{AdmittedImage, ImageBytes};
use ir_passes::cfg;
use ir_sat::deobf::{self, ConcretizeConfig, ConcretizeVerdict};
use ir_workbench::eval_status as status;

pub use ir_workbench::eval_status::normalize_x86;

use crate::error::{Result, SdkError};

use super::{
    EvalResult, GuestEvalSpec, ProjectContext, SmtConcretizeReport, SmtConcretizeVerdict,
    SmtWitness, project_sandbox_result, snapshot,
};

/// Maximum IR step budget for a single concrete evaluation.
pub const MAX_STEPS: usize = 1_000_000;
/// Maximum combined IR step budget for batch call-site evaluation.
pub const MAX_TOTAL_STEPS: usize = 10_000_000;
/// Maximum call sites executed by a single batch run.
pub const MAX_SITES: usize = 256;
/// Maximum byte size of a single scratch buffer.
pub const MAX_BUFFER: usize = 64 << 10;
/// Maximum number of scratch buffers per run.
pub const MAX_BUFFERS: usize = 8;
/// Maximum number of pointer memory inspections per run.
pub const MAX_INSPECTIONS: usize = 8;
/// Maximum number of explicit register bindings per run.
pub const MAX_REGS: usize = 64;
/// Maximum total mapped guest bytes (image + analyst memory + snapshot).
pub const MAX_MAPPED_BYTES: usize = 128 << 20;
/// Maximum number of analyst `--mem` regions per run.
pub const MAX_MEMORY_REGIONS: usize = 256;
/// Maximum aggregate byte size across analyst `--mem` regions.
pub const MAX_MEMORY_BYTES: usize = 1 << 20;
/// Maximum number of lifted functions across one evaluation session.
pub const MAX_FUNCTIONS: usize = 64;
/// Maximum predecessor leaf lifts used during call-site argument verification.
pub const MAX_PREDECESSOR_LIFTS: usize = 8;
/// Function-lift slots reserved for runtime bodies during batch evaluation.
pub const RESERVED_EXECUTION_LIFTS: usize = 8;
/// Extra writable bytes reserved past the furthest caller-frame argument pointer.
pub const FRAME_BUFFER: usize = 256;
/// Synthetic register ID backing shared caller-frame scratch storage.
pub const FRAME_BACKING: RegId = RegId(u16::MAX);
/// Synthetic buffer name for shared caller-frame scratch storage.
pub const FRAME_BACKING_NAME: &str = "caller_frame_backing";
/// Mapping label for analyst-supplied writable memory.
pub const ANALYST_MEM: &str = "analyst_mem";
/// Mapping label for immutable image bytes.
pub const IMMUTABLE: &str = "immutable-image-bytes";
/// Mapping label for initial writable ELF/PE data copies.
pub const INITIAL: &str = "initial-data-bytes";
/// Mapping label for read-only N64 boot code/payload bytes.
pub const INITIAL_CODE: &str = "initial-code-bytes";

const MAX_BLOCKS: usize = 4096;

/// Parse an embedded matched-cartridge ELF symbol file when present.
pub fn cartridge_elf(
    image: &AdmittedImage,
) -> std::result::Result<Option<gba_image::Elf<'_>>, String> {
    match image.bytes() {
        ImageBytes::Gba {
            symbols: Some(elf), ..
        } => gba_image::parse_elf(elf).map(Some),
        ImageBytes::Pe(_)
        | ImageBytes::Elf(_)
        | ImageBytes::Gba { symbols: None, .. }
        | ImageBytes::N64(_) => Ok(None),
    }
}

/// Borrow immutable image byte spans for numeric evaluation and folding.
pub fn concrete_readonly(image: &AdmittedImage) -> Vec<(u64, &[u8])> {
    image.numeric().into_spans()
}

/// Guard instruction decoding so unverified loader bytes never decode silently.
pub fn guard_loader_bytes(
    image: &AdmittedImage,
    at: Address,
    decode: impl FnOnce() -> std::result::Result<Option<Lifted>, String>,
    unverified: impl FnOnce(Bundle, usize) -> std::result::Result<Option<Lifted>, String>,
) -> std::result::Result<Option<Lifted>, String> {
    ir_image::guard_instruction(
        |len| image.overlaps_unverified_bytes(at.pc, len),
        decode,
        |unit| {
            if let Some(unit) = unit {
                let bundle = unit
                    .provenance
                    .values()
                    .next()
                    .cloned()
                    .ok_or("relocated instruction has no provenance")?;
                return unverified(bundle, unit.len);
            }
            let (_, span) = image
                .locate(at.pc)
                .ok_or("unverified instruction has no backing byte")?;
            let point = SourceInst {
                address: at,
                bytes: span.bytes[..1].into(),
            };
            unverified([point].into(), 1)
        },
    )
}

/// Construct a trapping placeholder window covering unverified loader bytes.
pub fn unverified_instruction(bundle: Bundle, len: usize) -> Lifted {
    Lifted::new(
        Function {
            name: String::new(),
            params: Vec::new(),
            returns: Vec::new(),
            blocks: vec![Block {
                params: Vec::new(),
                insts: vec![Inst {
                    results: Vec::new(),
                    op: Op::Trap(TrapReason::Unimplemented),
                    args: Vec::new(),
                }],
                term: Term::TrapExit(TrapReason::Unimplemented),
            }],
        },
        Provenance::from([
            (IrSite::Inst(BlockId(0), 0), bundle.clone()),
            (IrSite::Term(BlockId(0)), bundle),
        ]),
        len,
    )
}

/// Verify that a decoded instruction lies completely inside immutable bytes.
pub fn verified_instruction(image: &AdmittedImage, at: Address, unit: &Lifted) -> bool {
    match image.bytes() {
        ImageBytes::Elf(image) => image.immutable_bytes(at.pc, unit.len),
        ImageBytes::Pe(image) => image.immutable_bytes(at.pc, unit.len),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => true,
    }
}

/// Encode an ARM or Thumb return address with the ARM interworking bit.
pub fn interwork_return(at: Address) -> Option<u64> {
    match at.context {
        arch_common::registers::gba::ARM => Some(at.pc),
        arch_common::registers::gba::THUMB => Some(at.pc | 1),
        _ => None,
    }
}

/// Install x86 status-validity guards before normalizing instruction-local zero idioms.
pub fn prepare_x86(unit: &mut Lifted) -> std::result::Result<(), String> {
    status::guard(unit)?;
    if unit.exits.call_site().is_none() {
        normalize_x86(unit, &status::NORMALIZE)?;
    }
    Ok(())
}

/// Collect distinct widths of ABI callee-saved registers used as opaque tokens.
pub fn token_widths(abi: &Abi<'_>, lifter: &dyn Lifter) -> Vec<Width> {
    let mut widths = Vec::new();
    for &id in abi.callee_saved {
        if let Some(reg) = lifter.register(id)
            && !widths.contains(&reg.width)
        {
            widths.push(reg.width);
        }
    }
    widths
}

/// Insert `RequireConcrete` guards on the first arithmetic use of opaque values.
pub fn preserve_uses(unit: &mut Lifted, widths: &[Width]) -> std::result::Result<(), String> {
    let mut sources = BTreeMap::new();
    for block in &unit.function.blocks {
        for inst in &block.insts {
            if matches!(inst.op, Op::ReadReg(..) | Op::ReadMem(_)) {
                let result = inst.results[0];
                if widths.contains(&result.width) {
                    sources.insert(result.id, result.width);
                }
            }
        }
        for p in &block.params {
            if widths.contains(&p.width) {
                sources.insert(p.id, p.width);
            }
        }
    }
    if sources.is_empty() {
        return Ok(());
    }
    for (i, block) in unit.function.blocks.iter_mut().enumerate() {
        let id = BlockId(i as u32);
        if !block.insts.iter().any(|inst| {
            inst.op.is_total_pure()
                && inst
                    .args
                    .iter()
                    .any(|arg| matches!(arg, Operand::Value(v) if sources.contains_key(v)))
        }) {
            continue;
        }
        let original = std::mem::take(&mut block.insts);
        let bundles: Vec<_> = (0..original.len())
            .map(|n| unit.provenance.remove(&IrSite::Inst(id, n)))
            .collect();
        let mut checks = BTreeSet::new();
        block.insts.reserve(original.len() + sources.len());
        for (inst, source) in original.into_iter().zip(bundles) {
            if let Op::Observe(ObservationOp::RequireConcrete(_)) = inst.op
                && let [Operand::Value(v)] = inst.args.as_slice()
            {
                checks.insert(*v);
            }
            if inst.op.is_total_pure() {
                for arg in &inst.args {
                    if let Operand::Value(v) = arg
                        && let Some(&width) = sources.get(v)
                        && checks.insert(*v)
                    {
                        if let Some(bundle) = &source {
                            unit.provenance
                                .insert(IrSite::Inst(id, block.insts.len()), bundle.clone());
                        }
                        block.insts.push(Inst {
                            results: vec![],
                            op: Op::Observe(ObservationOp::RequireConcrete(width)),
                            args: vec![arg.clone()],
                        });
                    }
                }
            }
            if let Some(bundle) = source {
                unit.provenance
                    .insert(IrSite::Inst(id, block.insts.len()), bundle);
            }
            block.insts.push(inst);
        }
    }
    Ok(())
}

/// Status handling after attaching a machine call's resume edge.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CallNormalization {
    /// Keep the decoder's status representation, including custom proof guards.
    Preserve,
    /// Normalize x86 status after linking calls for concrete execution.
    X86,
}

/// Opt-in assumptions and initial memory for concrete image evaluation.
#[derive(Clone, Copy, Debug, Default)]
pub struct GuestMappings {
    pub assume_default_mxcsr: bool,
    pub include_initial_data: bool,
}

/// Link bounded, individually lifted machine windows without cross-window register promotion.
pub fn lift_body(
    entry: Address,
    width: Width,
    normalization: CallNormalization,
    mut decode: impl FnMut(Address) -> std::result::Result<Option<Lifted>, String>,
) -> std::result::Result<Option<ResolvedFunction>, String> {
    let mut pending = VecDeque::from([entry]);
    let mut visited = BTreeSet::from([entry]);
    let mut units = BTreeMap::new();
    let mut remaining = MAX_BLOCKS;
    while let Some(at) = pending.pop_front() {
        let Some(mut unit) = decode(at)? else {
            continue;
        };
        if let Some(resume) = ir_analysis::view::attach_call(&mut unit, width)? {
            if !unit.provenance.contains_key(&IrSite::Term(resume)) {
                return Err("lifted call has no provenance".into());
            }
            if normalization == CallNormalization::X86 {
                normalize_x86(&mut unit, &status::NORMALIZE)?;
            }
        }
        let (blocks, exits) = cfg::window_exits(at, &unit)?;
        remaining = remaining
            .checked_sub(blocks)
            .ok_or("eval lifted block limit reached")?;
        units.insert(at, unit);
        for (_, target) in exits {
            if visited.insert(target) {
                if visited.len() > MAX_BLOCKS {
                    return Err("eval instruction window limit reached".into());
                }
                pending.push_back(target);
            }
        }
    }
    if !units.contains_key(&entry) {
        return Ok(None);
    }
    let (function, provenance) = cfg::link_with_provenance(entry, &units)?;
    Ok(Some(ResolvedFunction {
        function: Arc::new(function),
        provenance: Arc::new(provenance),
    }))
}

fn x86_subregister_hint(name: &str) -> Option<String> {
    let lower = name.to_ascii_lowercase();
    let parent = match lower.as_str() {
        "eax" | "ax" | "al" | "ah" => "rax",
        "ebx" | "bx" | "bl" | "bh" => "rbx",
        "ecx" | "cx" | "cl" | "ch" => "rcx",
        "edx" | "dx" | "dl" | "dh" => "rdx",
        "esi" | "si" | "sil" => "rsi",
        "edi" | "di" | "dil" => "rdi",
        "ebp" | "bp" | "bpl" => "rbp",
        "esp" | "sp" | "spl" => "rsp",
        "r8d" | "r8w" | "r8b" => "r8",
        "r9d" | "r9w" | "r9b" => "r9",
        "r10d" | "r10w" | "r10b" => "r10",
        "r11d" | "r11w" | "r11b" => "r11",
        "r12d" | "r12w" | "r12b" => "r12",
        "r13d" | "r13w" | "r13b" => "r13",
        "r14d" | "r14w" | "r14b" => "r14",
        "r15d" | "r15w" | "r15b" => "r15",
        _ => return None,
    };
    Some(format!(
        "subregister alias; use full architectural register {parent}"
    ))
}

/// Non-generic target adapter binding an [`AdmittedImage`] to its lifter and ABI.
pub struct Guest<'a, 'e> {
    /// Active admitted image (base or patched).
    pub image: &'a AdmittedImage,
    /// Optional matched GBA cartridge ELF handle.
    pub cartridge: Option<gba_image::ExecutableRom<'e, 'a>>,
    /// Architecture lifter matching the image format.
    pub lifter: &'static dyn Lifter,
    /// Architectural calling convention matching the image format.
    pub abi: &'static Abi<'static>,
}

impl<'a, 'e> Guest<'a, 'e> {
    /// Bind an admitted image (and optional matched GBA ELF) to its lifter and ABI.
    pub fn new(
        image: &'a AdmittedImage,
        elf: Option<&'e gba_image::Elf<'e>>,
    ) -> std::result::Result<Self, String> {
        let (lifter, abi): (&dyn Lifter, _) = match image.bytes() {
            ImageBytes::Pe(_) => (&arch_x86::X86, &arch_common::abi::WIN64),
            ImageBytes::Elf(_) => (&arch_x86::X86, &arch_common::abi::SYSV),
            ImageBytes::Gba { .. } => (&arch_gba::Gba, &arch_common::abi::AAPCS),
            ImageBytes::N64(_) => (&arch_mips::Vr4300, &arch_common::abi::O32),
        };
        let cartridge = match (image.bytes(), elf) {
            (ImageBytes::Gba { rom: bytes, .. }, Some(elf)) if !image.is_patched() => {
                Some(gba_image::ExecutableRom::new(elf, bytes)?)
            }
            _ => None,
        };
        Ok(Self {
            image,
            cartridge,
            lifter,
            abi,
        })
    }

    /// Look up a full architectural register by name (case-insensitive, optional `$`).
    pub fn register(&self, text: &str) -> std::result::Result<RegDesc, String> {
        let needle = text.trim_start_matches('$');
        if let Some(reg) = (0..=u16::from(u8::MAX))
            .filter_map(|id| self.lifter.register(RegId(id)))
            .find(|r| r.name.trim_start_matches('$').eq_ignore_ascii_case(needle))
        {
            return Ok(reg);
        }
        if self.x86()
            && let Some(hint) = x86_subregister_hint(needle)
        {
            return Err(format!("unknown architectural register {text:?} ({hint})"));
        }
        Err(format!("unknown architectural register {text:?}"))
    }

    /// Return the canonical architectural name for register `id`.
    pub fn reg_name(&self, id: RegId) -> std::result::Result<&'static str, String> {
        self.lifter
            .register(id)
            .map(|reg| reg.name)
            .ok_or_else(|| format!("unknown register ID {}", id.0))
    }

    /// Resolve a raw code PC and optional context into an architectural [`Address`].
    pub fn code_pc(&self, raw: u64, context: Option<u32>) -> std::result::Result<Address, String> {
        ir_index::GuestCodePc::resolve(self.abi, ir_index::overlay::PcSelector { pc: raw, context })
            .map(ir_index::GuestCodePc::address)
    }

    /// Validate a captured PC from a runtime trace snapshot.
    pub fn captured_pc(&self, raw: u64) -> std::result::Result<Address, String> {
        let at = self.code_pc(raw, None)?;
        if !matches!(self.image.bytes(), ImageBytes::Gba { .. }) && at.pc != raw {
            return Err(format!(
                "non-canonical captured instruction address {raw:#x}"
            ));
        }
        Ok(at)
    }

    /// Resolve a symbol directly from the admitted image (or matched cartridge ELF).
    pub fn symbol(&self, text: &str) -> std::result::Result<Address, String> {
        match self.image.bytes() {
            ImageBytes::Elf(image) => {
                crate::inspect::elf_symbol(image, text).map_err(|e| e.to_string())
            }
            ImageBytes::Pe(image) => {
                crate::inspect::pe_symbol(image, text).map_err(|e| e.to_string())
            }
            ImageBytes::Gba { .. } => {
                if let Some(rom) = &self.cartridge {
                    let selected = rom.select(&[text.to_owned()], &[], None)?;
                    let &[entry] = selected.roots.as_slice() else {
                        return Err(format!("ambiguous cartridge symbol {text:?}"));
                    };
                    return Ok(entry);
                }
                if self.image.is_patched() && self.image.identity().matched_symbols() {
                    let hits: Vec<Address> = self
                        .image
                        .symbols()
                        .functions()
                        .iter()
                        .filter(|(_, (name, _))| name == text)
                        .map(|(&addr, _)| addr)
                        .collect();
                    return match hits.as_slice() {
                        &[entry] => Ok(entry),
                        [] => Err(format!("unknown patched cartridge symbol {text:?}")),
                        _ => Err(format!("ambiguous cartridge symbol {text:?}")),
                    };
                }
                Err("cartridge symbols require a matched image directory or index".into())
            }
            ImageBytes::N64(_) => Err(format!("symbol {text:?} needs a matching index")),
        }
    }

    /// Returns `true` for x86-64 ELF64 and PE32+ guests.
    pub fn x86(&self) -> bool {
        matches!(self.image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_))
    }

    pub(crate) fn call_normalization(&self) -> CallNormalization {
        if self.x86() { CallNormalization::X86 } else { CallNormalization::Preserve }
    }

    /// Decode one machine window with x86 status guards installed for replay.
    pub fn decode(
        &self,
        root: Address,
        at: Address,
    ) -> std::result::Result<Option<Lifted>, String> {
        let mut unit = self.decode_machine(root, at)?;
        if self.x86()
            && let Some(unit) = &mut unit
        {
            prepare_x86(unit)?;
        }
        Ok(unit)
    }

    pub(crate) fn execution_pc(
        &self,
        at: Address,
    ) -> std::result::Result<arch_common::target::ExecutionPc, String> {
        self.image.target().pc(at.context, at.pc).map_err(|e| e.to_string())
    }

    /// Decode one raw machine window without replay status instrumentation.
    pub fn decode_machine(
        &self,
        root: Address,
        at: Address,
    ) -> std::result::Result<Option<Lifted>, String> {
        match self.image.bytes() {
            ImageBytes::Pe(image) => image.decode_scoped(root, at, self.lifter),
            ImageBytes::Elf(image) => {
                ir_workbench::claim::receipts::elf_decode(image, root, at, self.lifter)
            }
            ImageBytes::N64(image) => image.decode(at, None),
            ImageBytes::Gba { .. } => self.image
                .decode(self.execution_pc(at)?)
                .map_err(|error| error.to_string()),
        }
    }

    /// Build the replay observation layout without allocating guest memory mappings.
    pub fn replay_layout(&self) -> ir_core::observation::ReplayLayout {
        let widths = token_widths(self.abi, self.lifter);
        status::layout(self.x86(), &widths)
    }

    /// Build a [`SandboxConfig`] for this guest with immutable and optional initial data mapped.
    pub fn config(
        &self,
        max_steps: usize,
        mappings: GuestMappings,
    ) -> std::result::Result<SandboxConfig, String> {
        let GuestMappings { assume_default_mxcsr: assume_mxcsr, include_initial_data: initial_data } = mappings;
        let (endian, link_reg, encode_return_pointer) = match self.abi.return_address {
            ReturnAddress::Stack { endian, .. } => (endian, None, None),
            ReturnAddress::Interwork { reg } => (
                Endian::Little,
                Some(reg),
                Some(interwork_return as fn(Address) -> Option<u64>),
            ),
            ReturnAddress::Link { reg, .. } => (Endian::Big, Some(reg), None),
            ReturnAddress::None => return Err("guest ABI has no return address model".into()),
        };
        if assume_mxcsr && !self.x86() {
            return Err("default MXCSR applies only to x86 guests".into());
        }
        let mut config = SandboxConfig {
            addr_bits: self.abi.pointer_width.bits(),
            sign_extended_pointers: matches!(
                self.abi.pointer_displacement,
                PointerDisplacement::SignExtended(_)
            ),
            endian,
            sp_reg: self.abi.stack_pointer,
            link_reg,
            encode_return_pointer,
            pc_reg: self.abi.program_counter,
            stack_home_size: self.abi.call_stack_home,
            has_delay_slots: matches!(self.image.bytes(), ImageBytes::N64(_)),
            max_steps,
            assume_default_mxcsr: assume_mxcsr,
            mxcsr_reg: self.x86().then_some(arch_common::registers::x86::MXCSR),
            ..Default::default()
        };
        config.callee_saved = self
            .abi
            .callee_saved
            .iter()
            .filter_map(|&id| self.lifter.register(id).map(|reg| (id, reg.width)))
            .collect();
        config.result_regs = self.abi.all_result_registers_with_companions().collect();
        config.register_name = Some(match self.image.bytes() {
            ImageBytes::Pe(_) | ImageBytes::Elf(_) => {
                |id| arch_x86::X86.register(id).map(|r| r.name)
            }
            ImageBytes::Gba { .. } => |id| arch_gba::Gba.register(id).map(|r| r.name),
            ImageBytes::N64(_) => |id| arch_mips::Vr4300.register(id).map(|r| r.name),
        });
        config.replay = Some(self.replay_layout());
        let mut remaining = MAX_MAPPED_BYTES;
        let (immutable, initial) = match self.image.bytes() {
            ImageBytes::Pe(image) => (
                concrete_readonly(self.image),
                if initial_data {
                    image.initial_data_spans()
                } else {
                    Vec::new()
                },
            ),
            ImageBytes::Elf(image) => (
                concrete_readonly(self.image),
                if initial_data {
                    image.initial_data_spans()
                } else {
                    Vec::new()
                },
            ),
            ImageBytes::Gba { .. } => (concrete_readonly(self.image), Vec::new()),
            ImageBytes::N64(image) => {
                if initial_data {
                    let range = image.kernel_range();
                    let bytes = image.payload();
                    remaining = remaining
                        .checked_sub(bytes.len())
                        .ok_or("guest image mappings exceed the 128 MiB eval cap")?;
                    config.regions.push(MemoryRegion {
                        start: range.start,
                        bytes: bytes.to_vec(),
                        writable: false,
                        name: INITIAL_CODE.into(),
                    });
                }
                (Vec::new(), Vec::new())
            }
        };
        for (spans, writable, label) in [(immutable, false, IMMUTABLE), (initial, true, INITIAL)] {
            for (start, bytes) in spans {
                remaining = remaining
                    .checked_sub(bytes.len())
                    .ok_or("guest image mappings exceed the 128 MiB eval cap")?;
                config.regions.push(MemoryRegion {
                    start,
                    bytes: bytes.to_vec(),
                    writable,
                    name: label.into(),
                });
            }
        }
        Ok(config)
    }
}

/// Caching callee resolver enforcing [`MAX_FUNCTIONS`] and code-overlap checks.
pub struct Resolver<'g, 'a, 'e> {
    /// Owning guest adapter.
    pub guest: &'g Guest<'a, 'e>,
    /// Snapshot or analyst memory spans checked against dynamically lifted N64 code.
    pub captured_code: &'g [MemoryRegion],
    /// Optional fixed output extent `(start, len)` checked against raw decoded N64 instructions.
    fixed_output: Option<(u64, usize)>,
    /// Retain the executed edge role for a materializer stopping at a transfer.
    pub(crate) track_transfer_roles: bool,
    /// Fatal input-mapping error captured during resolution.
    pub mapping_error: Option<String>,
    /// Cached executable bodies lifted with replay observers.
    pub functions: BTreeMap<Address, Option<ResolvedFunction>>,
    /// Cached discovery results, including errors so retries still count against the lift cap.
    pub analysis: BTreeMap<Address, std::result::Result<Option<ResolvedFunction>, String>>,
}

impl<'g, 'a, 'e> Resolver<'g, 'a, 'e> {
    /// Create a new resolver over `guest` and any analyst/captured memory spans.
    pub fn new(guest: &'g Guest<'a, 'e>, captured_code: &'g [MemoryRegion]) -> Self {
        Self::new_with_fixed_output(guest, captured_code, None)
    }

    /// Create a new resolver that also rejects any raw decoded N64 instruction
    /// overlapping `fixed_output` before CFG linking.
    pub fn new_with_fixed_output(
        guest: &'g Guest<'a, 'e>,
        captured_code: &'g [MemoryRegion],
        fixed_output: Option<(u64, usize)>,
    ) -> Self {
        Self {
            guest,
            captured_code,
            fixed_output,
            track_transfer_roles: false,
            mapping_error: None,
            functions: BTreeMap::new(),
            analysis: BTreeMap::new(),
        }
    }

    /// Total number of lifted functions cached across runtime and analysis views.
    pub fn lift_count(&self) -> usize {
        self.functions.len() + self.analysis.len()
    }

    /// Lift and cache one closed native function body for static caller analysis.
    /// `Ok(None)` means no closed body is available, not that discovery failed.
    pub fn analysis_body(
        &mut self,
        entry: Address,
    ) -> std::result::Result<Option<ResolvedFunction>, String> {
        if let Some(body) = self.analysis.get(&entry) {
            return body.clone();
        }
        if self.lift_count() >= MAX_FUNCTIONS {
            return Err("caller analysis exhausted the shared function lift limit".into());
        }
        let body = self.discover_body(entry);
        self.analysis.insert(entry, body.clone());
        body
    }

    fn discover_body(&self, entry: Address) -> std::result::Result<Option<ResolvedFunction>, String> {
        use ir_analysis::discover::{DiagnosticKind, Limits, Tails, discover_scoped};
        let readonly = concrete_readonly(self.guest.image);
        let limits = Limits {
            max_functions: 1,
            ..Limits::default()
        };
        let mut native_calls = BTreeMap::new();
        let found = discover_scoped(
            &[entry],
            self.guest.abi,
            &readonly,
            limits,
            |root, at| {
                if root != entry {
                    return Ok(None);
                }
                let unit = match self.guest.image.bytes() {
                    ImageBytes::Elf(image) => image.decode(at, None, self.guest.lifter),
                    ImageBytes::Pe(image) => image.decode(at, None, self.guest.lifter),
                    ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
                        self.guest.decode_machine(root, at)
                    }
                }?;
                if unit
                    .as_ref()
                    .is_some_and(|unit| !verified_instruction(self.guest.image, at, unit))
                {
                    return Ok(None);
                }
                if let Some(unit) = &unit
                    && let Some((block, _)) = unit.exits.call_site()
                    && let Some(bundle) = unit.provenance.get(&IrSite::Term(block))
                    && let Some(point) = bundle.last()
                    && let Some(end) = at.pc.checked_add(unit.len as u64)
                    && point.address.context == at.context
                    && (at.pc..end).contains(&point.address.pc)
                {
                    native_calls.insert(point.address, Arc::clone(bundle));
                }
                Ok(unit)
            },
            None,
            Tails::REFUSED,
        )?;
        let mut closed = true;
        for d in found.graph.diagnostics.iter().filter(|d| d.function == entry) {
            if let Some(error) = super::discovery_error(d) {
                return Err(error);
            }
            closed &= matches!(
                d.kind,
                DiagnosticKind::MachineReturn
                    | DiagnosticKind::FunctionLimit
                    | DiagnosticKind::MxcsrControlGuard
            );
        }
        let Some(body) = found.bodies.get(&entry).filter(|_| closed) else {
            return Ok(None);
        };
        let function = body.verified().shared_function();
        let provenance = body.shared_provenance();
        for (id, block) in function.blocks.iter().enumerate() {
            if !matches!(block.term, Term::Call { .. }) {
                continue;
            }
            if ir_analysis::extract::destination(&block.term).is_none() {
                return Ok(None);
            }
            let site = IrSite::Term(BlockId(id as u32));
            if !provenance.get(&site).is_some_and(|bundle| {
                bundle.last().is_some_and(|point| native_calls.get(&point.address) == Some(bundle))
            }) {
                return Err(format!("unverified native call provenance at {} bb{id}", ir_analysis::Pc::from(entry)));
            }
        }
        Ok(Some(ResolvedFunction { function, provenance }))
    }
}

impl CalleeResolver for Resolver<'_, '_, '_> {
    fn resolve(&mut self, entry: Address) -> std::result::Result<Option<ResolvedFunction>, String> {
        if let Some(body) = self.functions.get(&entry) {
            return Ok(body.clone());
        }
        if self.lift_count() >= MAX_FUNCTIONS {
            return Ok(None);
        }
        let resolved = lift_body(
            entry,
            self.guest.abi.pointer_width,
            self.guest.call_normalization(),
            |at| {
                let mut unit = guard_loader_bytes(
                    self.guest.image,
                    at,
                    || self.guest.decode(entry, at),
                    |bundle, len| Ok(Some(unverified_instruction(bundle, len))),
                )?;
                // Only native jumps and calls can hand off. In particular a
                // RET is also an IR IndirectJump, but is not a native jump.
                // Bind before attach_call derives the separate Resume exit.
                if self.track_transfer_roles
                    && let Some(unit) = &mut unit
                    && (unit.exits.is_jump() || unit.exits.call_site().is_some())
                {
                    unit.bind_origins(at);
                }
                if (!self.captured_code.is_empty() || self.fixed_output.is_some())
                    && let (ImageBytes::N64(image), Some(unit)) = (self.guest.image.bytes(), &unit)
                {
                    if let Some((out_start, out_len)) = self.fixed_output
                        && let Some(out_last) = out_len
                            .checked_sub(1)
                            .and_then(|last| out_start.checked_add(last as u64))
                        && let Some(inst_last) = unit
                            .len
                            .checked_sub(1)
                            .and_then(|last| at.pc.checked_add(last as u64))
                        && at.pc <= out_last
                        && inst_last >= out_start
                    {
                        let overlap = at.pc.max(out_start);
                        let error = format!(
                            "snapshot memory overlaps N64 executable code at {overlap:#x} with writable or modified bytes"
                        );
                        self.mapping_error = Some(error.clone());
                        return Err(error);
                    }
                    if !self.captured_code.is_empty() {
                        let bytes = image
                            .payload_slice(at.pc..at.pc + unit.len as u64)
                            .ok_or("decoded boot instruction missing payload slice")?;
                        snapshot::check_captured_code(self.captured_code, at.pc, bytes, "N64 ")
                            .inspect_err(|error| self.mapping_error = Some(error.clone()))?;
                    }
                }
                Ok(unit)
            },
        )?;
        self.functions.insert(entry, resolved.clone());
        Ok(resolved)
    }
}

/// Execute a validated, non-generic single guest evaluation (optionally replaying
/// a captured snapshot or caller-supplied inline machine IR).
pub(crate) fn execute_guest_eval(
    image: &AdmittedImage,
    spec: GuestEvalSpec,
    captured: Option<&ir_index::trace::Snapshot>,
    inline_body: Option<(ResolvedFunction, BTreeMap<u32, Bits>)>,
    index: Option<&mut ir_index::WorkspaceSession>,
) -> Result<EvalResult> {
    if !(1..=MAX_STEPS).contains(&spec.max_steps) {
        return Err(SdkError::invalid_argument(format!(
            "max_steps must be in 1..={MAX_STEPS}"
        )));
    }
    if spec.registers.len() > MAX_REGS
        || spec.buffers.len() > MAX_BUFFERS
        || spec.inspect_mem.len() > MAX_INSPECTIONS
    {
        return Err(SdkError::invalid_argument(format!(
            "at most {MAX_REGS} registers, {MAX_BUFFERS} buffers, and {MAX_INSPECTIONS} memory inspections are allowed"
        )));
    }
    if spec.memory.len() > MAX_MEMORY_REGIONS {
        return Err(SdkError::invalid_argument(format!(
            "at most {MAX_MEMORY_REGIONS} memory regions are allowed"
        )));
    }
    let elf = cartridge_elf(image).map_err(SdkError::analysis)?;
    let guest = Guest::new(image, elf.as_ref()).map_err(SdkError::analysis)?;
    let mut cfg = guest
        .config(
            spec.max_steps,
            GuestMappings {
                assume_default_mxcsr: spec.assume_default_mxcsr,
                include_initial_data: spec.include_initial_data,
            },
        )
        .map_err(SdkError::invalid_argument)?;

    let supplied_start = if let Some(capture) = captured {
        if !spec.memory.is_empty() {
            return Err(SdkError::invalid_argument(
                "captured snapshot replay does not accept explicit memory regions",
            ));
        }
        let captured_entry = snapshot::resolve_captured_entry(&guest, capture, &spec.registers)
            .map_err(SdkError::target)?;
        if spec.entry != captured_entry {
            return Err(SdkError::invalid_argument(format!(
                "snapshot entry {:#x}/ctx{} does not match requested entry {:#x}/ctx{}",
                captured_entry.pc, captured_entry.context.0, spec.entry.pc, spec.entry.context.0
            )));
        }
        snapshot::prepare_capture(&guest, &mut cfg, capture).map_err(SdkError::invalid_argument)?
    } else {
        let first = cfg.regions.len();
        if !spec.memory.is_empty() {
            let mut remaining = MAX_MEMORY_BYTES;
            cfg.regions.reserve(spec.memory.len());
            for (addr, bytes) in spec.memory {
                if bytes.is_empty() {
                    return Err(SdkError::invalid_argument(
                        "memory region bytes cannot be empty",
                    ));
                }
                remaining = remaining.checked_sub(bytes.len()).ok_or_else(|| {
                    SdkError::invalid_argument("memory regions exceed the 1 MiB cap")
                })?;
                let len = bytes.len() as u64;
                let start = ir_index::GuestDataAddr::span(guest.abi, addr, len)
                    .map_err(SdkError::invalid_argument)?
                    .get();
                start
                    .checked_add(len)
                    .ok_or_else(|| SdkError::invalid_argument("memory region address overflows"))?;
                cfg.regions.push(MemoryRegion {
                    start,
                    bytes,
                    writable: true,
                    name: ANALYST_MEM.into(),
                });
            }
            let supplied = &mut cfg.regions[first..];
            supplied.sort_unstable_by_key(|r| r.start);
            if supplied
                .windows(2)
                .any(|w| w[0].start + w[0].bytes.len() as u64 > w[1].start)
            {
                return Err(SdkError::invalid_argument("overlapping --mem regions"));
            }
            if cfg.regions.iter().map(|r| r.bytes.len()).sum::<usize>() > MAX_MAPPED_BYTES {
                return Err(SdkError::invalid_argument(
                    "memory regions and image exceed the 128 MiB eval cap",
                ));
            }
        }
        first
    };
    if supplied_start < cfg.regions.len() {
        snapshot::check_image_code(guest.image, &cfg.regions[supplied_start..])
            .map_err(SdkError::invalid_argument)?;
        if captured.is_none()
            && let ImageBytes::N64(n64) = guest.image.bytes()
        {
            snapshot::check_boot_code(n64, spec.entry, index, &cfg.regions[supplied_start..])
                .map_err(SdkError::invalid_argument)?;
        }
    }

    let mut used = BTreeSet::new();
    for (reg_id, value) in spec.registers {
        let reg = guest.lifter.register(reg_id).ok_or_else(|| {
            SdkError::target(format!("unknown architectural register {}", reg_id.0))
        })?;
        if reg.id == cfg.sp_reg
            || Some(reg.id) == cfg.link_reg
            || Some(reg.id) == cfg.pc_reg
            || !used.insert(reg.id)
        {
            return Err(SdkError::invalid_argument(format!(
                "conflicting or reserved input register {}",
                reg.name
            )));
        }
        if value.width() != reg.width {
            return Err(SdkError::invalid_argument(format!(
                "register {} expects width {}, got {}",
                reg.name,
                reg.width,
                value.width()
            )));
        }
        cfg.initial_regs.insert(reg.id, value);
    }

    if let Some(stop) = spec.stop_at {
        cfg.stop_at = Some(stop);
    }
    if let Some((alloc_entries, free_entries)) = spec.allocator {
        cfg.allocator = Some(BumpAllocatorConfig {
            alloc_entries,
            free_entries,
            size_arg_reg: guest.abi.args[0],
            result_reg: guest.abi.results[0],
            heap_base: if cfg.addr_bits == 64 && !cfg.sign_extended_pointers {
                0x7100_0000_0000
            } else {
                0x7100_0000
            },
            heap_size: 1 << 20,
        });
    }

    for buf in spec.buffers {
        let reg = guest.lifter.register(buf.reg).ok_or_else(|| {
            SdkError::target(format!("unknown architectural register {}", buf.reg.0))
        })?;
        if reg.id == cfg.sp_reg
            || Some(reg.id) == cfg.link_reg
            || Some(reg.id) == cfg.pc_reg
            || !used.insert(reg.id)
        {
            return Err(SdkError::invalid_argument(format!(
                "conflicting or reserved input register {}",
                reg.name
            )));
        }
        if !guest.abi.args.contains(&reg.id) {
            return Err(SdkError::invalid_argument(format!(
                "{} is not an ABI integer argument register",
                reg.name
            )));
        }
        if !(1..=MAX_BUFFER).contains(&buf.size) || buf.initial_bytes.len() > buf.size {
            return Err(SdkError::invalid_argument(format!(
                "buffer {} size must be in 1..={MAX_BUFFER}",
                reg.name
            )));
        }
        let buf_name = if buf.name.is_empty() {
            reg.name.to_owned()
        } else {
            buf.name
        };
        cfg.buffers.push((
            reg.id,
            ScratchBufferSpec {
                name: buf_name,
                initial_bytes: buf.initial_bytes,
                size: buf.size,
                uninitialized: buf.uninitialized,
            },
        ));
    }
    cfg.buffers.sort_unstable_by_key(|(reg, _)| *reg);

    let mut inspections = Vec::with_capacity(spec.inspect_mem.len());
    for (reg_id, len) in spec.inspect_mem {
        if !(1..=super::MAX_PREVIEW_BYTES).contains(&len) {
            return Err(SdkError::invalid_argument(format!(
                "inspect_mem length must be in 1..={}",
                super::MAX_PREVIEW_BYTES
            )));
        }
        let reg = guest.lifter.register(reg_id).ok_or_else(|| {
            SdkError::target(format!("unknown architectural register {}", reg_id.0))
        })?;
        cfg.observed_regs.push(reg.id);
        inspections.push((reg.id, reg.name.to_owned(), len));
    }
    let concretize_reg =
        spec.smt_concretize
            .map(|id| {
                guest.lifter.register(id).ok_or_else(|| {
                    SdkError::target(format!("unknown architectural register {}", id.0))
                })
            })
            .transpose()?;
    if let Some(reg) = concretize_reg {
        cfg.observed_regs.push(reg.id);
    }

    let entry = spec.entry;
    let source = if inline_body.is_some() { BodySource::Inline } else { BodySource::Decoded };
    if let Some((_, ref inputs)) = inline_body {
        cfg.inputs = inputs.clone();
    }
    let supplied_memory = &cfg.regions[supplied_start..];
    let mut resolver = Resolver::new(&guest, supplied_memory);
    let body = if let Some((body, _)) = inline_body {
        body
    } else {
        resolver
            .resolve(entry)
            .map_err(SdkError::analysis)?
            .ok_or_else(|| SdkError::target(format!("no executable body at {:#x}", entry.pc)))?
    };

    let run = if source == BodySource::Inline {
        sandbox::evaluate_inline(&body.function, &body.provenance, entry, &cfg, &mut resolver)
    } else {
        sandbox::evaluate(&body.function, &body.provenance, entry, &cfg, &mut resolver)
    }
    .map_err(SdkError::analysis)?;
    if let Some(error) = resolver.mapping_error.take() {
        return Err(SdkError::invalid_argument(error));
    }
    let smt_concretization = concretize_reg.map(|reg| {
        smt_concretize(
            &guest,
            &body,
            entry,
            &cfg,
            reg,
            &mut resolver,
            source,
        )
    });
    if let Some(error) = resolver.mapping_error {
        return Err(SdkError::invalid_argument(error));
    }

    Ok(project_sandbox_result(
        &run,
        &cfg,
        ProjectContext {
            image: Some(image),
            abi: guest.abi.name,
            entry: Some(entry),
            inspections: &inspections,
            include_initial_data: spec.include_initial_data,
            include_memory: true,
            captured: captured.is_some(),
            inline_ir: source == BodySource::Inline,
            smt_concretization,
            supplied_memory: supplied_memory.to_vec(),
        },
    ))
}

#[derive(Clone, Copy, Eq, PartialEq)]
enum BodySource { Decoded, Inline }

fn smt_concretize(
    guest: &Guest<'_, '_>,
    body: &ResolvedFunction,
    entry: Address,
    cfg: &SandboxConfig,
    reg: RegDesc,
    resolver: &mut impl CalleeResolver,
    source: BodySource,
) -> SmtConcretizeReport {
    if guest.x86() && status::may_be_undefined(&body.function, reg.id) {
        return SmtConcretizeReport {
            reg: reg.id,
            register: reg.name.to_owned(),
            verdict: SmtConcretizeVerdict::Unknown {
                reason: "output status bit may be undefined".to_owned(),
                solver_calls: 0,
            },
        };
    }
    let mut observation = ConcretizeConfig {
        abi: Some((cfg, entry)),
        addr_bits: cfg.addr_bits,
        stop_at: cfg.stop_at,
        output_reg: reg.id,
        output_width: Some(reg.width),
        ..Default::default()
    };
    observation.limits.max_steps = observation.limits.max_steps.min(cfg.max_steps);
    let symbolic = if guest.x86() && source == BodySource::Decoded {
        if let Err(reason) = status::check_reads(&body.function) {
            return SmtConcretizeReport {
                reg: reg.id,
                register: reg.name.to_owned(),
                verdict: SmtConcretizeVerdict::Unknown {
                    reason,
                    solver_calls: 0,
                },
            };
        }
        let mut proof = status::ProofStatus::default();
        let decoded = lift_body(entry, guest.abi.pointer_width, CallNormalization::Preserve, |at| {
            let mut unit = guard_loader_bytes(
                guest.image,
                at,
                || guest.decode_machine(entry, at),
                |_, _| Err("unverified instruction bytes".into()),
            )?;
            if let Some(unit) = &mut unit {
                proof.prepare(unit, at)?;
            }
            Ok(unit)
        });
        match decoded.and_then(|body| body.ok_or_else(|| "missing proof entry".into())) {
            Ok(body) => Some(body),
            Err(reason) => {
                return SmtConcretizeReport {
                    reg: reg.id,
                    register: reg.name.to_owned(),
                    verdict: SmtConcretizeVerdict::Unknown {
                        reason,
                        solver_calls: 0,
                    },
                };
            }
        }
    } else {
        None
    };
    let solver_body = symbolic.as_ref().unwrap_or(body);
    let result =
        deobf::concretize_output(&solver_body.function, &solver_body.provenance, &observation);
    let mut replay = |inputs: &deobf::WitnessInputs, value: &Bits| {
        deobf::verify_witness(
            &body.function,
            &body.provenance,
            entry,
            cfg.clone(),
            resolver,
            &observation,
            (inputs, value),
        )?;
        Ok::<_, String>(SmtWitness {
            inputs: inputs.clone(),
            value: value.clone(),
        })
    };
    let verdict = match result {
        ConcretizeVerdict::Unique {
            value,
            witness_inputs,
            solver_calls,
        } => match replay(&witness_inputs, &value) {
            Ok(witness) => SmtConcretizeVerdict::Unique {
                value,
                witness,
                solver_calls,
            },
            Err(reason) => SmtConcretizeVerdict::Unknown {
                reason: format!("witness replay failed: {reason}"),
                solver_calls,
            },
        },
        ConcretizeVerdict::Ambiguous {
            witness_a: (a, av),
            witness_b: (b, bv),
            solver_calls,
        } => match replay(&a, &av).and_then(|wa| replay(&b, &bv).map(|wb| (wa, wb))) {
            Ok((witness_a, witness_b)) => SmtConcretizeVerdict::Ambiguous {
                witness_a,
                witness_b,
                solver_calls,
            },
            Err(reason) => SmtConcretizeVerdict::Unknown {
                reason: format!("witness replay failed: {reason}"),
                solver_calls,
            },
        },
        ConcretizeVerdict::Unfeasible { solver_calls } => {
            SmtConcretizeVerdict::Unfeasible { solver_calls }
        }
        ConcretizeVerdict::Unknown {
            reason,
            solver_calls,
        } => SmtConcretizeVerdict::Unknown {
            reason,
            solver_calls,
        },
    };
    SmtConcretizeReport {
        reg: reg.id,
        register: reg.name.to_owned(),
        verdict,
    }
}
