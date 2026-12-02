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
