//! Standalone L1 has no guest image, ambient architectural state, or calling convention.
use std::path::Path;

use arch_common::{Abi, ArgBankLayout, PointerDisplacement, ReturnAddress};
use ir_core::{ast::{ContextId, Function, Op, Operand, RegId, ValueId, Width}, provenance::Address, text::{Names, parse_with_names}};

pub(super) const MAX_INLINE_IR_BYTES: usize = 256 * 1024;
pub(super) const MAX_INLINE_WIDTH: u16 = 1024;
pub(super) const MAX_INLINE_LANES: u16 = 256;
pub(super) const SOURCE: &str = "standalone-ir";
pub(super) const ENTRY: Address = Address { pc: 0, context: ContextId(0) };

pub(super) const ABI: Abi<'static> = Abi {
    name: "none", stack_pointer: RegId(u16::MAX), program_counter: None,
    stack_alignment: 1, call_return_stack_adjust: 0, call_stack_home: 0,
    entry_stack: None, open_call_flags: &[],
    pointer_width: Width::B64, pointer_displacement: PointerDisplacement::Native,
    return_address: ReturnAddress::None, literal_pool_address: None, code_pointer: arch_common::CodePointerKind::None,
    args: &[], results: &[], fp_args: &[], fp_results: &[],
    arg_banks: ArgBankLayout::Independent, callee_saved: &[],
};

/// A positional (`pN` or `N`) or SSA (`%N`, `%name`, `name`) parameter selector.
pub(super) fn parameter(f: &Function, names: &Names, key: &str) -> Option<usize> {
    let id = if let Some(source) = key.strip_prefix('%') {
        names.values.get(source).copied().or_else(|| source.parse().ok().map(ValueId))?
    } else {
        let digits = key.strip_prefix('p').unwrap_or(key);
        if !digits.is_empty() && digits.bytes().all(|b| b.is_ascii_digit()) {
            return digits.parse().ok().filter(|&i| i < f.params.len());
        }
        *names.values.get(key)?
    };
    f.params.iter().position(|p| p.id == id)
}

pub(super) fn load(path: &Path) -> Result<(Function, Names), String> {
    let load = || {
        let data = ir_core::io::read_file(path, 16 << 20).map_err(|e| e.to_string())?;
        let text = std::str::from_utf8(&data).map_err(|e| e.to_string())?;
        parse(text)
    };
    load().map_err(|e| format!("{}: {e}", path.display()))
}

fn parse(text: &str) -> Result<(Function, Names), String> {
    let (function, names) = parse_with_names(text)?;
    ir_core::verify::verify(&function)?;
    Ok((function, names))
}

pub(super) fn inline(text: &str) -> Result<(Function, Names), String> {
    let input = inline_structure(text)?;
    ir_core::verify::verify(&input.0)?;
    Ok(input)
}

/// The image-backed importer must instrument raw status and opaque uses
/// before checking the resulting program against the selected layout.
pub(super) fn inline_structure(text: &str) -> Result<(Function, Names), String> {
    if !(1..=MAX_INLINE_IR_BYTES).contains(&text.len()) {
        return Err(format!("ir must contain 1..={MAX_INLINE_IR_BYTES} UTF-8 bytes"));
    }
    let (function, names) = parse_with_names(text)?;
    let width_ok = |width: Width| width.bits() <= MAX_INLINE_WIDTH;
    let operand_ok = |op: &Operand| !matches!(op, Operand::Imm(bits) if !width_ok(bits.width()));
    if !function.params.iter().map(|p| p.width).chain(function.returns.iter().copied()).all(width_ok) {
        return Err(format!("inline IR bit width exceeds {MAX_INLINE_WIDTH}"));
    }
    for block in &function.blocks {
        let mut operands_ok = true;
        block.term.visit_operands(|operand| operands_ok &= operand_ok(operand));
        if !operands_ok || block.params.iter().any(|p| !width_ok(p.width)) {
            return Err(format!("inline IR bit width exceeds {MAX_INLINE_WIDTH}"));
        }
        for inst in &block.insts {
            if !inst.args.iter().all(operand_ok) || inst.results.iter().any(|r| !width_ok(r.width))
                || matches!(&inst.op, Op::Const(bits) if !width_ok(bits.width()))
            {
                return Err(format!("inline IR bit width exceeds {MAX_INLINE_WIDTH}"));
            }
            if let Op::LaneMap { lane, .. } = inst.op
                && inst.results.first().is_some_and(|r| r.width.bits() / lane.bits() > MAX_INLINE_LANES)
            {
                return Err(format!("inline IR lane count exceeds {MAX_INLINE_LANES}"));
            }
        }
    }
    ir_core::verify::check_structure(&function)?;
    Ok((function, names))
}
