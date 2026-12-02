//! Retypd-style type evidence over immutable verified L1. Function boundaries and ABI are
//! caller-supplied. Field offsets are candidates from effective-address arithmetic; no guessed
//! type, stack slot, or call signature changes the executable program.
//!
//! This is a finite, direct-call analysis of observed capabilities, not Retypd's
//! full pushdown constraint-language inference or a C type reconstruction pass.
use arch_common::Abi;
use ir_core::{
    ast::*,
    provenance::{Address, Site},
};
use std::collections::BTreeMap;
mod extract;
pub mod frame;
pub mod model;
mod module;
pub mod solve;
pub mod stride;
pub mod value;
pub mod view;
pub use model::{AccessKind, ConstantAccess, Field, Graph, Inferred, Node, StridedAccess, Tag};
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
    /// Content type of each non-escaping def-use web, indexed by `ScopedSlot::web_id`.
    pub scoped_nodes: BTreeMap<(Address, usize), Node>,
    pub calls: BTreeMap<(Address, BlockId), CallInfo>,
    /// Constant effective addresses in the analyzed IR, keyed by function and IR site.
    /// Sites are not source-machine provenance and are not stable across IR transforms.
    pub constant_accesses: BTreeMap<(Address, Site), ConstantAccess>,
    pub ranges: BTreeMap<Address, value::ValueAnalysis>,
    pub inductions: BTreeMap<Address, Vec<stride::Induction>>,
    pub strided: BTreeMap<(Address, Site), StridedAccess>,
    pub constraints: Graph,
}
/// Analyze direct calls from callees to callers. Mutually recursive functions share a
/// constraint region; calls from outside that region get independent register-interface
/// summaries, including observable field witnesses and address displacements. Each
/// function's original SSA metadata and explicit parameter/result nodes are kept once.
pub fn analyze(functions: &BTreeMap<Address, Function>, abi: &Abi<'_>) -> Result<Analysis, String> {
    analyze_bounded(functions, abi, 100_000)
}

/// Bound the total nodes in the analysis graph, including local nodes and fresh call
/// interface nodes. Exceeding the limit returns an error, not partial or conflated types.
pub fn analyze_bounded(
    functions: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    max_nodes: usize,
) -> Result<Analysis, String> {
    module::analyze(functions, abi, max_nodes)
}
