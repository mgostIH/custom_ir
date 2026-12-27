//! Standalone and image-backed L1 IR evaluation helpers.

use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Abi, ArgBankLayout, Lifted, PointerDisplacement, ReturnAddress};
use ir_core::{
    ast::{Bits, BlockId, ContextId, Function, Op, Operand, RegId, Term, Width},
    provenance::{Address, Bundle, Provenance, Site as IrSite, SourceInst},
    text::{Names, parse_with_names},
};
use ir_eval::sandbox::{self, ResolvedFunction, SandboxConfig, ScratchBufferSpec};
use ir_image::{AdmittedImage, ImageBytes};
use ir_workbench::eval_status as status;

use crate::error::{Result, SdkError};

use super::{
    EvalBufferSpec, EvalResult, GuestEvalSpec, ProjectContext,
    guest::{
        Guest, MAX_BUFFER, MAX_BUFFERS, MAX_INSPECTIONS, MAX_REGS, MAX_STEPS, cartridge_elf,
        concrete_readonly, execute_guest_eval, guard_loader_bytes, interwork_return, preserve_uses,
    },
    project_sandbox_result,
};

/// Maximum UTF-8 byte length for inline IR inputs.
pub const MAX_INLINE_IR_BYTES: usize = 256 * 1024;
/// Maximum bit width permitted in inline IR inputs.
pub const MAX_INLINE_WIDTH: u16 = 1024;
/// Maximum SIMD lane count permitted in inline IR inputs.
pub const MAX_INLINE_LANES: u16 = 256;
/// Source tag emitted for standalone L1 IR evaluations.
pub const STANDALONE_SOURCE: &str = "standalone-ir";
/// Source tag emitted for image-backed inline L1 IR evaluations.
pub const IMAGE_IR_SOURCE: &str = "image-backed-ir";
/// Synthetic entry address for standalone IR evaluations.
pub const STANDALONE_ENTRY: Address = Address {
    pc: 0,
    context: ContextId(0),
};

/// Neutral ABI placeholder for standalone L1 functions without a guest image.
pub const STANDALONE_ABI: Abi<'static> = Abi {
    name: "none",
    stack_pointer: RegId(u16::MAX),
    program_counter: None,
    stack_alignment: 1,
    call_return_stack_adjust: 0,
    call_stack_home: 0,
    entry_stack: None,
    open_call_flags: &[],
    pointer_width: Width::B64,
    pointer_displacement: PointerDisplacement::Native,
    return_address: ReturnAddress::None,
    literal_pool_address: None,
    code_pointer: arch_common::CodePointerKind::None,
    args: &[],
    results: &[],
    fp_args: &[],
    fp_results: &[],
    arg_banks: ArgBankLayout::Independent,
    callee_saved: &[],
};

const MAX_RETURNS: usize = 64;
const MAX_RETURN_BITS: usize = 65_536;

pub use ir_workbench::claim::parse::parameter as parameter_index;

/// Parse and verify an inline L1 IR function subject to inline size/width/lane limits.
pub fn inline_ir(text: &str) -> std::result::Result<(Function, Names), String> {
    let input = inline_ir_structure(text)?;
    ir_core::verify::verify(&input.0)?;
    Ok(input)
}

/// Parse and structurally check an inline L1 IR function without status verification.
pub fn inline_ir_structure(text: &str) -> std::result::Result<(Function, Names), String> {
    if !(1..=MAX_INLINE_IR_BYTES).contains(&text.len()) {
        return Err(format!("ir must contain 1..={MAX_INLINE_IR_BYTES} UTF-8 bytes"));
    }
    let (function, names) = parse_with_names(text)?;
    let width_ok = |width: Width| width.bits() <= MAX_INLINE_WIDTH;
    let operand_ok = |op: &Operand| !matches!(op, Operand::Imm(bits) if !width_ok(bits.width()));
    if !function
        .params
        .iter()
        .map(|p| p.width)
        .chain(function.returns.iter().copied())
        .all(width_ok)
    {
        return Err(format!("inline IR bit width exceeds {MAX_INLINE_WIDTH}"));
    }
    for block in &function.blocks {
        let mut operands_ok = true;
        block
            .term
            .visit_operands(|operand| operands_ok &= operand_ok(operand));
        if !operands_ok || block.params.iter().any(|p| !width_ok(p.width)) {
            return Err(format!("inline IR bit width exceeds {MAX_INLINE_WIDTH}"));
        }
        for inst in &block.insts {
            if !inst.args.iter().all(operand_ok)
                || inst.results.iter().any(|r| !width_ok(r.width))
                || matches!(&inst.op, Op::Const(bits) if !width_ok(bits.width()))
            {
                return Err(format!("inline IR bit width exceeds {MAX_INLINE_WIDTH}"));
            }
            if let Op::LaneMap { lane, .. } = inst.op
                && inst
                    .results
                    .first()
                    .is_some_and(|r| r.width.bits() / lane.bits() > MAX_INLINE_LANES)
            {
                return Err(format!("inline IR lane count exceeds {MAX_INLINE_LANES}"));
            }
        }
    }
    ir_core::verify::check_structure(&function)?;
    Ok((function, names))
}

/// Request options for evaluating a standalone verified L1 IR function.
#[derive(Clone, Debug)]
pub struct StandaloneIrEvalRequest {
    /// Positional SSA parameter bindings matching `function.params`.
    pub arguments: Vec<Bits>,
    /// Initial register values keyed by `RegId`.
    pub registers: BTreeMap<RegId, Bits>,
    /// Scratch buffers bound to pointer registers.
    pub buffers: Vec<EvalBufferSpec>,
    /// Registers inspected as memory pointers at termination `(reg, display_name, len)`.
    pub inspect_mem: Vec<(RegId, String, usize)>,
    /// Address width in bits (32 or 64).
    pub addr_bits: u16,
    /// Optional ABI label recorded in the resulting [`EvalContract`](super::EvalContract).
    pub abi_label: String,
    /// Maximum IR step budget.
    pub max_steps: usize,
}

impl Default for StandaloneIrEvalRequest {
    fn default() -> Self {
        Self {
            arguments: Vec::new(),
            registers: BTreeMap::new(),
            buffers: Vec::new(),
            inspect_mem: Vec::new(),
            addr_bits: 64,
            abi_label: "none".to_owned(),
            max_steps: super::DEFAULT_EVAL_STEPS,
        }
    }
}

/// Evaluate a standalone verified L1 IR function with default options and positional arguments.
pub fn eval_ir(function: &Function, arguments: Vec<Bits>) -> Result<EvalResult> {
    eval_ir_with_options(
        function,
        StandaloneIrEvalRequest {
            arguments,
            ..StandaloneIrEvalRequest::default()
        },
    )
}

/// Evaluate a standalone verified L1 IR function with explicit registers, buffers, and limits.
pub fn eval_ir_with_options(
    function: &Function,
    req: StandaloneIrEvalRequest,
) -> Result<EvalResult> {
    if !(1..=MAX_STEPS).contains(&req.max_steps) {
        return Err(SdkError::invalid_argument(format!(
            "max_steps must be in 1..={MAX_STEPS}"
        )));
    }
    if req.arguments.len() > MAX_REGS
        || req.registers.len() + req.buffers.len() > MAX_REGS
        || req.buffers.len() > MAX_BUFFERS
        || req.inspect_mem.len() > MAX_INSPECTIONS
    {
        return Err(SdkError::invalid_argument(format!(
            "standalone eval exceeds register/buffer/inspection limits ({MAX_REGS}/{MAX_BUFFERS}/{MAX_INSPECTIONS})"
        )));
    }
    if req
        .inspect_mem
        .iter()
        .any(|(_, _, len)| !(1..=super::MAX_PREVIEW_BYTES).contains(len))
    {
        return Err(SdkError::invalid_argument(format!(
            "inspect_mem length must be in 1..={}",
            super::MAX_PREVIEW_BYTES
        )));
    }
    if function.returns.len() > MAX_RETURNS
        || function
            .returns
            .iter()
            .map(|width| usize::from(width.bits()))
            .sum::<usize>()
            > MAX_RETURN_BITS
    {
        return Err(SdkError::invalid_argument(format!(
            "standalone eval allows at most {MAX_RETURNS} return values and {MAX_RETURN_BITS} total return bits"
        )));
    }
    let mut buffers = Vec::with_capacity(req.buffers.len());
    for buf in req.buffers {
        if !(1..=MAX_BUFFER).contains(&buf.size) || buf.initial_bytes.len() > buf.size {
            return Err(SdkError::invalid_argument(format!(
                "buffer {} size must be in 1..={MAX_BUFFER}",
                buf.name
            )));
        }
        buffers.push((
            buf.reg,
            ScratchBufferSpec {
                name: buf.name,
                initial_bytes: buf.initial_bytes,
                size: buf.size,
                uninitialized: buf.uninitialized,
            },
        ));
    }
    buffers.sort_unstable_by_key(|(reg, _)| *reg);
    let config = SandboxConfig {
        addr_bits: req.addr_bits,
        arguments: req.arguments,
        initial_regs: req.registers,
        buffers,
        observed_regs: req.inspect_mem.iter().map(|(id, _, _)| *id).collect(),
        max_steps: req.max_steps,
        ..SandboxConfig::default()
    };
    let run = sandbox::evaluate_standalone(function, &config).map_err(SdkError::analysis)?;
    Ok(project_sandbox_result(
        &run,
        &config,
        ProjectContext {
            image: None,
            abi: &req.abi_label,
            entry: None,
            inspections: &req.inspect_mem,
            include_initial_data: false,
            include_memory: true,
            captured: false,
            inline_ir: false,
            smt_concretization: None,
            supplied_memory: Vec::new(),
        },
    ))
}

/// Classify an L1 instruction op for diagnostic `// <kind>-site` attribution.
///
/// Only diagnostic sites use empty source bytes on replay; calls always require
/// separate validation against a decoded machine instruction.
pub fn diagnostic_kind(op: &Op) -> Option<&'static str> {
    match op {
        Op::ReadMem(_) | Op::WriteMem(_) => Some("mem"),
        Op::ReadInput(..) => Some("input"),
        Op::Fp(_) => Some("fp"),
        Op::DeviceRead(..) | Op::DeviceWrite(..) => Some("device"),
        Op::Barrier(_) => Some("barrier"),
        Op::Trap(_) => Some("trap"),
        Op::ReadReg(..) | Op::WriteReg(..) => Some("reg"),
        Op::Havoc(_) => Some("havoc"),
        Op::Observe(_) => Some("observe"),
        Op::Const(_)
        | Op::Unary(_)
        | Op::Binary(_)
        | Op::Adc
        | Op::Sbb
        | Op::Select
        | Op::Extract { .. }
        | Op::Concat
        | Op::ZExt(_)
        | Op::SExt(_)
        | Op::Trunc(_)
        | Op::LaneMap { .. }
        | Op::ByteSelect => None,
    }
}

/// Classify an L1 block terminator for diagnostic `// <kind>-site` attribution.
pub fn diagnostic_term(term: &Term) -> Option<&'static str> {
    match term {
        Term::TrapExit(_) => Some("trap"),
        Term::IndirectJump { .. } => Some("indirect"),
        Term::BranchIf { .. } => Some("branch"),
        Term::Return(values) if !values.is_empty() => Some("return"),
        // Empty returns may be synthetic tail continuations.
        Term::Return(_) | Term::Jump(_) | Term::Call { .. } => None,
    }
}

/// Parse inline machine IR and return the declared `Op::ReadInput` widths keyed by input ID.
///
/// Rejects malformed inline IR or conflicting widths for the same input ID.
pub fn image_ir_input_widths(text: &str) -> Result<BTreeMap<u32, Width>> {
    let (function, _) = inline_ir_structure(text).map_err(SdkError::invalid_argument)?;
    collect_input_widths(&function).map_err(SdkError::invalid_argument)
}

fn collect_input_widths(function: &Function) -> std::result::Result<BTreeMap<u32, Width>, String> {
    let mut widths = BTreeMap::new();
    for inst in function.blocks.iter().flat_map(|b| &b.insts) {
        if let Op::ReadInput(id, width) = inst.op
            && widths.insert(id, width).is_some_and(|w| w != width)
        {
            return Err(format!("conflicting widths for input {id}"));
        }
    }
    Ok(widths)
}

/// Replay a caller-supplied machine L1 IR text against `image`.
///
/// All admission checks execute inside `ir-sdk`: inline size/width/lane limits,
/// zero-parameter/zero-return machine signature, architectural register existence
/// and widths, consistent `read_input` widths, input-binding ID and width checks,
/// authenticated call-site / tail-jump / delay-slot provenance reconstruction,
/// x86 status guards, opaque-use preservation, and layout verification.
pub fn eval_image_ir(
    image: &AdmittedImage,
    spec: GuestEvalSpec,
    text: &str,
    inputs: BTreeMap<u32, Bits>,
) -> Result<EvalResult> {
    if inputs.len() > MAX_REGS {
        return Err(SdkError::invalid_argument(format!(
            "too many read_input bindings; supply at most {MAX_REGS} root inputs"
        )));
    }
    if !(1..=MAX_STEPS).contains(&spec.max_steps) {
        return Err(SdkError::invalid_argument(format!(
            "max_steps must be in 1..={MAX_STEPS}"
        )));
    }
    let elf = cartridge_elf(image).map_err(SdkError::analysis)?;
    let guest = Guest::new(image, elf.as_ref()).map_err(SdkError::analysis)?;
    image
        .target()
        .pc(spec.entry.context, spec.entry.pc)
        .map_err(|e| SdkError::invalid_argument(format!("invalid entry coordinate: {e}")))?;
    if spec.assume_default_mxcsr && !guest.x86() {
        return Err(SdkError::invalid_argument(
            "default MXCSR applies only to x86 guests",
        ));
    }
    let (function, _) = inline_ir_structure(text).map_err(SdkError::invalid_argument)?;
    if !function.params.is_empty() || !function.returns.is_empty() {
        return Err(SdkError::invalid_argument(
            "image-backed replay requires a machine L1 signature with no parameters or return values; use standalone --ir for SSA arguments",
        ));
    }
    for inst in function.blocks.iter().flat_map(|b| &b.insts) {
        if let Op::ReadReg(id, width) | Op::WriteReg(id, width) = inst.op
            && guest.lifter.register(id).is_none_or(|reg| reg.width != width)
        {
            return Err(SdkError::invalid_argument(format!(
                "invalid machine register {} or width",
                id.0
            )));
        }
    }
    let widths = collect_input_widths(&function).map_err(SdkError::invalid_argument)?;
    for (&id, bits) in &inputs {
        let expected = *widths
            .get(&id)
            .ok_or_else(|| SdkError::invalid_argument(format!("unknown root input {id}")))?;
        if bits.width() != expected {
            return Err(SdkError::invalid_argument(format!(
                "root input {id} expects width {expected}, got {}",
                bits.width()
            )));
        }
    }
    let provenance = replay_provenance(text, &function, &guest, spec.entry)
        .map_err(SdkError::invalid_argument)?;
    let mut root = Lifted::new(function, provenance, 0);
    let layout = guest.replay_layout();
    if guest.x86() {
        status::guard(&mut root).map_err(SdkError::analysis)?;
    }
    preserve_uses(&mut root, layout.opaque_widths()).map_err(SdkError::analysis)?;
    ir_core::verify::verify_with_layout(&root.function, &layout)
        .map_err(SdkError::invalid_argument)?;
    let body = ResolvedFunction {
        function: root.function.into(),
        provenance: root.provenance.into(),
    };
    execute_guest_eval(image, spec, None, Some((body, inputs)), None)
}

fn valid_address(guest: &Guest<'_, '_>, at: Address) -> bool {
    let pointer = if matches!(guest.image.bytes(), ImageBytes::Gba { .. }) {
        interwork_return(at)
    } else {
        Some(at.pc)
    };
    pointer.and_then(|v| guest.abi.code_pointer.decode(v)) == Some(at)
}

// A jump through a register may be constant only in its predecessor's
// context. Rediscover once from the machine entry, without supplied IR.
fn resolved_tails(
    guest: &Guest<'_, '_>,
    entry: Address,
    spans: &[(u64, &[u8])],
) -> std::result::Result<BTreeSet<(Address, Address)>, String> {
    use ir_analysis::discover::{Limits, Tails, discover_scoped};
    let starts = |at| match guest.image.bytes() {
        ImageBytes::Elf(image) => crate::inspect::elf_start(image, at),
        ImageBytes::Pe(image) => image.roots.contains(&at),
        ImageBytes::Gba { .. } | ImageBytes::N64(_) => false,
    };
    let found = discover_scoped(
        &[entry],
        guest.abi,
        spans,
        Limits {
            max_functions: 1,
            ..Limits::default()
        },
        |root, at| {
            if root != entry {
                return Ok(None);
            }
            guard_loader_bytes(
                guest.image,
                at,
                || guest.decode_machine(root, at),
                |_, _| Ok(None),
            )
        },
        None,
        Tails {
            starts: &starts,
            ..Tails::REFUSED
        },
    )?;
    let body = found.function(&entry).ok_or("missing machine entry")?;
    let sources = found.source(&entry).ok_or("missing machine provenance")?;
    Ok(body
        .blocks
        .iter()
        .enumerate()
        .filter_map(|(i, b)| {
            let dest = ir_analysis::extract::destination(&b.term)?;
            let at = sources.get(&IrSite::Term(BlockId(i as u32)))?.first()?.address;
            Some((at, dest))
        })
        .collect())
}

fn tail_bundle(
    guest: &Guest<'_, '_>,
    mut unit: Lifted,
    at: Address,
    term: &Term,
    image: &ir_passes::ReadOnlyImage<'_>,
    resolved: impl Fn(Address) -> bool,
) -> std::result::Result<Bundle, String> {
    let invalid = "call-site PC is neither a machine call nor a matching tail jump";
    let dest = ir_analysis::extract::destination(term)
        .filter(|&dest| unit.exits.is_jump() && valid_address(guest, dest))
        .ok_or(invalid)?;
    let input = ir_passes::VerifiedBody::canonical(unit.function, unit.provenance)?;
    (unit.function, unit.provenance) =
        ir_passes::canonicalize(input, image)?.transformed.body.into_parts();
    let matches = |operand: &Operand, expected: u64| match operand {
        Operand::Imm(bits) => bits.low_u64() == expected,
        Operand::Value(_) => resolved(dest),
    };
    unit.function
        .blocks
        .iter()
        .enumerate()
        .find_map(|(i, block)| {
            let Term::IndirectJump { context, target } = &block.term else {
                return None;
            };
            if !matches(context, dest.context.0.into()) || !matches(target, dest.pc) {
                return None;
            }
            unit.provenance
                .get(&IrSite::Term(BlockId(i as u32)))
                .filter(|bundle| bundle.first().is_some_and(|s| s.address == at))
                .cloned()
        })
        .ok_or_else(|| invalid.into())
}

fn replay_provenance(
    text: &str,
    function: &Function,
    guest: &Guest<'_, '_>,
    entry: Address,
) -> std::result::Result<Provenance, String> {
    let mut provenance = Provenance::new();
    let spans = std::cell::LazyCell::new(|| concrete_readonly(guest.image));
    let image = std::cell::LazyCell::new(|| ir_passes::ReadOnlyImage::new(&spans));
    let tails = std::cell::LazyCell::new(|| resolved_tails(guest, entry, &spans));
    for line in text.lines() {
        if let Some((site, point)) = diagnostic_source(guest, function, line)? {
            if provenance.insert(site, [point].into()).is_some() {
                return Err("duplicate diagnostic site".into());
            }
            continue;
        }
        let Some(line) = line.strip_prefix("// call-site bb") else {
            continue;
        };
        let (index, pc) = line.split_once(" 0x").ok_or("invalid call-site metadata")?;
        let block = BlockId(index.parse().map_err(|_| "invalid call-site block")?);
        let at = provenance_address(guest, pc)?;
        let Some(term @ Term::Call { continuation, .. }) =
            function.blocks.get(block.0 as usize).map(|b| &b.term)
        else {
            return Err("invalid call-site block".into());
        };
        if provenance.contains_key(&IrSite::Term(block)) {
            return Err("duplicate call-site block".into());
        }
        let unit = guard_loader_bytes(
            guest.image,
            at,
            || guest.decode_machine(entry, at),
            |_, _| Err("call-site overlaps unverified loader bytes".into()),
        )?
        .ok_or("unavailable call site")?;
        let bundle = if let Some((site, resume)) = unit.exits.call_site() {
            let parts = call_fallthrough(
                &unit,
                site,
                at,
                resume,
                matches!(guest.image.bytes(), ImageBytes::N64(_)),
            )?;
            if unit.function.blocks.len() > 1 {
                let input = ir_passes::VerifiedBody::canonical(unit.function, unit.provenance)?;
                let view = ir_passes::canonicalize(input, image.as_ref().map_err(Clone::clone)?)?;
                if !view.terminators.contains(&site) {
                    return Err("infeasible machine call exit".into());
                }
            }
            parts
        } else {
            let next = &function.blocks[continuation.block.0 as usize];
            let bundle = tail_bundle(
                guest,
                unit,
                at,
                term,
                image.as_ref().map_err(Clone::clone)?,
                |dest| tails.as_ref().is_ok_and(|set| set.contains(&(at, dest))),
            )?;
            if !next.params.is_empty()
                || !next.insts.is_empty()
                || !matches!(&next.term, Term::Return(v) if v.is_empty())
            {
                return Err(
                    "call-site PC is neither a machine call nor a matching tail jump".into(),
                );
            }
            if provenance
                .insert(IrSite::Term(continuation.block), bundle.clone())
                .is_some_and(|prior| prior != bundle)
            {
                return Err("ambiguous tail continuation".into());
            }
            bundle
        };
        provenance.insert(IrSite::Term(block), bundle);
    }
    if function.blocks.iter().enumerate().any(|(i, b)| {
        matches!(b.term, Term::Call { .. }) && !provenance.contains_key(&IrSite::Term(BlockId(i as u32)))
    }) {
        return Err(
            "missing call-site metadata; preserve the // call-site comments in exported machine IR"
                .into(),
        );
    }
    Ok(provenance)
}

fn provenance_address(guest: &Guest<'_, '_>, text: &str) -> std::result::Result<Address, String> {
    let (pc, context) = text.split_once("/ctx").ok_or("missing site context")?;
    let at = Address {
        pc: u64::from_str_radix(pc, 16).map_err(|_| "invalid site PC")?,
        context: ContextId(context.parse().map_err(|_| "invalid site context")?),
    };
    if !valid_address(guest, at) {
        return Err("invalid site PC/context".into());
    }
    Ok(at)
}

fn diagnostic_source(
    guest: &Guest<'_, '_>,
    function: &Function,
    line: &str,
) -> std::result::Result<Option<(IrSite, SourceInst)>, String> {
    let Some((kind, metadata)) = line.strip_prefix("// ").and_then(|s| s.split_once("-site bb"))
    else {
        return Ok(None);
    };
    if !matches!(
        kind,
        "mem"
            | "input"
            | "fp"
            | "device"
            | "barrier"
            | "trap"
            | "reg"
            | "havoc"
            | "indirect"
            | "branch"
            | "return"
            | "observe"
    ) {
        return Ok(None);
    }
    let (location, pc) = metadata
        .split_once(" 0x")
        .ok_or("invalid diagnostic site metadata")?;
    let (block, index) = location
        .split_once(':')
        .map_or((location, None), |(b, n)| (b, Some(n)));
    let block = BlockId(block.parse().map_err(|_| "invalid diagnostic site block")?);
    let body = function
        .blocks
        .get(block.0 as usize)
        .ok_or("missing diagnostic site block")?;
    let site = if let Some(index) = index {
        let index = index
            .parse::<usize>()
            .map_err(|_| "invalid diagnostic site index")?;
        let op = &body
            .insts
            .get(index)
            .ok_or("missing diagnostic site instruction")?
            .op;
        if diagnostic_kind(op) != Some(kind) {
            return Err("diagnostic site does not match the operation".into());
        }
        IrSite::Inst(block, index)
    } else if diagnostic_term(&body.term) == Some(kind) {
        IrSite::Term(block)
    } else {
        return Err("invalid diagnostic terminator site".into());
    };
    let point = SourceInst {
        address: provenance_address(guest, pc)?,
        bytes: Box::default(),
    };
    Ok(Some((site, point)))
}

fn call_fallthrough(
    unit: &Lifted,
    site: BlockId,
    at: Address,
    resume: Address,
    delay_slot: bool,
) -> std::result::Result<Bundle, String> {
    let bundle = unit
        .provenance
        .get(&IrSite::Term(site))
        .ok_or("missing machine call provenance")?;
    let parts = if delay_slot {
        let [branch] = bundle.as_ref() else {
            return Err("invalid delayed call bundle".into());
        };
        let slot = at.pc.checked_add(4).ok_or("call-site offset overflows")?;
        let point = unit
            .provenance
            .values()
            .flat_map(|b| b.iter())
            .find(|s| s.address == Address { pc: slot, ..at })
            .ok_or("missing decoded delay slot")?;
        [branch.clone(), point.clone()].into()
    } else {
        bundle.clone()
    };
    let end = parts.iter().try_fold(at, |pc, source| {
        if pc != source.address || source.bytes.is_empty() {
            return None;
        }
        Some(Address {
            pc: pc.pc.checked_add(source.bytes.len() as u64)?,
            ..pc
        })
    });
    if resume.context != at.context
        || at.pc.checked_add(unit.len as u64) != Some(resume.pc)
        || end != Some(resume)
    {
        return Err("call-site fallthrough differs from decoded resume".into());
    }
    Ok(parts)
}
