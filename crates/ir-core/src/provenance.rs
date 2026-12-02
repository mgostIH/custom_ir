//! Instruction bytes and locations belong to an immutable L0 artifact, not its algebraic AST.
use crate::ast::{BlockId, ContextId, Pc};
use std::{collections::BTreeMap, sync::Arc};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct Address {
    pub context: ContextId,
    pub pc: Pc,
}
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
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
