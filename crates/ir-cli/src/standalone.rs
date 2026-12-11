//! Standalone L1 has no guest image, ambient architectural state, or calling convention.
use std::path::Path;

use arch_common::{Abi, ArgBankLayout, PointerDisplacement, ReturnAddress};
use ir_core::{ast::{ContextId, Function, RegId, Width}, provenance::Address, text::{Names, parse_with_names}};

pub(super) const MAX_INLINE_IR_BYTES: usize = 256 * 1024;
pub(super) const SOURCE: &str = "standalone-ir";
pub(super) const ENTRY: Address = Address { pc: 0, context: ContextId(0) };

pub(super) const ABI: Abi<'static> = Abi {
    name: "none", stack_pointer: RegId(u16::MAX), program_counter: None,
    stack_alignment: 1, call_return_stack_adjust: 0, call_stack_home: 0,
    pointer_width: Width::B64, pointer_displacement: PointerDisplacement::Native,
    return_address: ReturnAddress::None, literal_pool_address: None, code_pointer: |_| None,
    args: &[], results: &[], fp_args: &[], fp_results: &[],
    arg_banks: ArgBankLayout::Independent, callee_saved: &[],
};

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
    if !(1..=MAX_INLINE_IR_BYTES).contains(&text.len()) {
        return Err(format!("ir must contain 1..={MAX_INLINE_IR_BYTES} UTF-8 bytes"));
    }
    parse(text)
}
