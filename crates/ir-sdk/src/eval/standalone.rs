//! Standalone and image-backed L1 IR evaluation helpers.

use std::collections::BTreeMap;

use arch_common::{Abi, ArgBankLayout, PointerDisplacement, ReturnAddress};
use ir_core::{
    ast::{Bits, ContextId, Function, Op, Operand, RegId, Width},
    provenance::Address,
    text::{Names, parse_with_names},
};
use ir_eval::sandbox::{self, ResolvedFunction, SandboxConfig, ScratchBufferSpec};
use ir_image::AdmittedImage;

use crate::error::{Result, SdkError};

use super::{
    EvalBufferSpec, EvalResult, GuestEvalSpec, ProjectContext,
    guest::{MAX_BUFFER, MAX_BUFFERS, MAX_INSPECTIONS, MAX_REGS, MAX_STEPS, execute_guest_eval},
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

/// Verified inline machine L1 IR body ready for image-backed sandbox replay.
#[derive(Clone, Debug)]
pub struct ImageIrInput {
    /// Verified machine IR function and reconstructed provenance.
    pub body: ResolvedFunction,
    /// Root `read_input` bindings validated against the IR.
    pub inputs: BTreeMap<u32, Bits>,
}

/// Replay a caller-supplied verified machine L1 IR function against `image`.
pub fn eval_image_ir(
    image: &AdmittedImage,
    spec: GuestEvalSpec,
    input: ImageIrInput,
) -> Result<EvalResult> {
    if input.inputs.len() > MAX_REGS {
        return Err(SdkError::invalid_argument(format!(
            "too many read_input bindings; supply at most {MAX_REGS} root inputs"
        )));
    }
    execute_guest_eval(image, spec, None, Some((input.body, input.inputs)))
}
