//! Instruction bytes and locations belong to an immutable L0 artifact, not its algebraic AST.
use crate::ast::{BlockId, ContextId, Pc};
use std::{collections::BTreeMap, sync::Arc};

/// An address in one architecture's address space. Context IDs distinguish modes within it;
/// they are not globally unique architecture IDs. Keep different address spaces in separate maps.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub struct Address {
    pub context: ContextId,
    pub pc: Pc,
}
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, serde::Serialize, serde::Deserialize)]
pub enum Site {
    Inst(BlockId, usize),
    Term(BlockId),
}
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct SourceInst {
    pub address: Address,
    pub bytes: Box<[u8]>,
}
/// A bundle lists original instructions in execution order; micro-ops can share one bundle.
pub type Bundle = Arc<[SourceInst]>;
pub type Provenance = BTreeMap<Site, Bundle>;
