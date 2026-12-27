//! Standalone L1 has no guest image, ambient architectural state, or calling convention.
pub use crate::eval::{
    MAX_INLINE_IR_BYTES, MAX_INLINE_LANES, MAX_INLINE_WIDTH, STANDALONE_ABI as ABI,
    STANDALONE_ENTRY as ENTRY, STANDALONE_SOURCE as SOURCE, inline_ir as inline,
    inline_ir_structure as inline_structure, parameter_index,
};
use ir_core::{
    ast::Function,
    text::{Names, parse_with_names},
};
pub use ir_workbench::claim::parse::parameter;
use std::path::Path;

pub fn load(path: &Path) -> Result<(Function, Names), String> {
    let load = || {
        let data = ir_core::io::read_file(path, 16 << 20).map_err(|e| e.to_string())?;
        let text = std::str::from_utf8(&data).map_err(|e| e.to_string())?;
        parse(text)
    };
    load().map_err(|e| format!("{}: {e}", path.display()))
}

pub fn parse(text: &str) -> Result<(Function, Names), String> {
    let (function, names) = parse_with_names(text)?;
    ir_core::verify::verify(&function)?;
    Ok((function, names))
}
