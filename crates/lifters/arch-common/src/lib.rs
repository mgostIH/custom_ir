//! A lifter consumes one architectural instruction or ordered instruction bundle.
use ir_core::{
    ast::{Function, RegId, Width},
    provenance::{Address, Provenance},
};

#[derive(Clone, Copy, Debug)]
pub struct Window<'a> {
    pub address: Address,
    pub bytes: &'a [u8],
}
#[derive(Clone, Debug)]
pub struct Lifted {
    pub function: Function,
    pub provenance: Provenance,
    /// The architecture's statically recognized taken call exit, if any.
    pub direct_call: Option<DirectCall>,
    /// Number of original bytes consumed. Bytes beyond this belong to subsequent windows.
    pub len: usize,
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RegDesc {
    pub id: RegId,
    pub width: Width,
    pub name: &'static str,
}
pub trait Lifter {
    fn register(&self, id: RegId) -> Option<RegDesc>;
    fn lift(&self, window: Window<'_>) -> Result<Lifted, String>;
}

/// A direct machine call recognized by the architecture. This describes one taken exit, not
/// the predicate's not-taken path. It does not replace the original L0 terminator.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct DirectCall {
    pub block: ir_core::ast::BlockId,
    pub target: Address,
    pub resume: Address,
}

/// Register-based ABI evidence for analyses. `stack_alignment` describes SP itself at entry.
#[derive(Clone, Copy, Debug)]
pub struct Abi<'a> {
    pub stack_pointer: RegId,
    pub stack_alignment: u16,
    /// Bytes added to SP by an ABI-conforming return on a `Term::Call` continuation.
    /// The call instruction's explicit effects, such as pushing a return address, precede it.
    pub call_return_stack_adjust: u16,
    pub pointer_width: Width,
    pub args: &'a [RegId],
    pub results: &'a [RegId],
    pub callee_saved: &'a [RegId],
}
