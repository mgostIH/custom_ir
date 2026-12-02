//! Retypd-style type evidence over immutable verified L1. Function boundaries and ABI are
//! caller-supplied. Field offsets are candidates from effective-address arithmetic; no guessed
//! type, stack slot, or call signature changes the executable program.
use arch_common::Abi;
use ir_core::{ast::*, provenance::Address};
use std::collections::BTreeMap;
mod extract;
pub mod frame;
pub mod model;
mod module;
pub mod solve;
pub mod view;
pub use model::{AccessKind, Field, Graph, Inferred, Node, Tag};
#[derive(Clone, Debug, Default)]
pub struct Signature {
    /// ABI registers actually observed as live-ins; outputs are possible returned registers,
    /// not a claim about a C prototype. Explicit IR params/results remain separately ordered.
    pub inputs: BTreeMap<RegId, Node>,
    pub outputs: BTreeMap<RegId, Node>,
    pub params: Vec<Node>,
    pub returns: Vec<Node>,
}
#[derive(Clone, Debug)]
pub struct CallInfo {
    pub target: Option<Address>,
    pub signature: Signature,
}
pub struct Analysis {
    pub types: Vec<Inferred>,
    pub values: BTreeMap<(Address, ValueId), Node>,
    pub signatures: BTreeMap<Address, Signature>,
    pub frames: BTreeMap<Address, frame::Frame>,
    pub calls: BTreeMap<(Address, BlockId), CallInfo>,
    pub constraints: Graph,
}
/// Analyze each function as its own root. A known callee's register interface is instantiated
/// separately at each call site; recursion shares only the instance active on that call chain.
pub fn analyze(functions: &BTreeMap<Address, Function>, abi: &Abi<'_>) -> Result<Analysis, String> {
    analyze_bounded(functions, abi, 100_000)
}

/// Bound polymorphic expansion on large call DAGs. Exceeding the node limit produces an
/// error, not a partially solved graph or a conflated monomorphic call signature.
pub fn analyze_bounded(
    functions: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    max_nodes: usize,
) -> Result<Analysis, String> {
    module::analyze(functions, abi, max_nodes)
}
