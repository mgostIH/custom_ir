//! Retypd-style type evidence over immutable verified L1. Function boundaries and ABI are
//! caller-supplied. Field offsets are candidates from effective-address arithmetic; no guessed
//! type, stack slot, or call signature changes the executable program.
//!
//! This is a finite, direct-call analysis of observed capabilities, not Retypd's
//! full pushdown constraint-language inference or a C type reconstruction pass.
//! Whole-program streaming, persistence and queries live in `ir-index`;
//! human and LLM presentation in `ir-report`.
use arch_common::Abi;
use ir_core::{
    ast::*,
    provenance::{Address, Provenance, Site},
};
use ir_passes::ReadOnlyImage;
use serde::{Deserialize, Serialize};
use std::{collections::BTreeMap, fmt};
pub mod body;
pub mod codeptr;
pub mod discover;
pub mod effects;
pub mod error;
mod fx;
pub mod extract;
pub mod frame;
pub mod globals;
pub mod l3;
pub mod layout;
mod literal;
pub mod mem2reg;
pub mod memory;
pub mod model;
pub mod module;
mod partition;
pub mod project;
pub mod region;
pub mod slice;
pub mod solve;
pub mod stride;
pub mod strided;
pub mod specialization;
pub mod timing;
pub mod value;
pub mod view;
pub use body::{AnalyzedBody, AnalyzedModule, BodyError, BodyId, CanonicalBody, CanonicalMap};
pub use error::{AnalysisBudget, AnalysisError};
pub use literal::ImmutableLiteral;
pub use model::{
    AccessKind, Claim, ConstantAccess, Direction, Field, Graph, Inferred, Node, Origin, Strength,
    StridedAccess, Tag, Witnesses,
};
pub use strided::{
    AccessProvenance, AxisExtent, IndexArithmetic, MemoryAccessKind, MemoryObservation,
    StridedAxis, StridedLayout,
};

/// A code address in serialized evidence: context, then program counter.
#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct Pc(pub u32, pub u64);

impl From<Address> for Pc {
    fn from(value: Address) -> Self {
        Self(value.context.0, value.pc)
    }
}

impl From<Pc> for Address {
    fn from(value: Pc) -> Self {
        Self { context: ContextId(value.0), pc: value.1 }
    }
}

impl fmt::Display for Pc {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{:#x}/ctx{}", self.1, self.0)
    }
}

#[derive(Clone, Debug, Default)]
pub struct Signature {
    /// Data registers observed as live-ins; outputs are possible returned registers,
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
    /// Matched stateful L3 contract, or the reason this site kept the unknown-callee boundary.
    pub stateful: Option<l3::StatefulCall>,
    /// Mode bit established by the actual architectural link write at this site.
    pub return_token_bit: Option<bool>,
    /// Proved displacement of SP between this call and its continuation.
    pub(crate) return_stack_delta: Option<i64>,
}
impl CallInfo {
    /// Proved stack displacement from callee entry to the call continuation.
    pub fn return_stack_delta(&self) -> Option<i64> {
        self.return_stack_delta
    }
}

pub struct Analysis {
    /// Word and machine address widths when this ABI encodes pointers by sign extension.
    pub signed_pointer_word: Option<(Width, Width)>,
    pub types: Vec<Inferred>,
    pub values: BTreeMap<(Address, ValueId), Node>,
    pub signatures: BTreeMap<Address, Signature>,
    /// Closed net may-writes on returning paths, including bookkeeping.
    /// Missing entries have unknown clobbers.
    pub closed_writes: BTreeMap<Address, std::collections::BTreeSet<RegId>>,
    /// Individually proved returning lanes in otherwise open bodies.
    pub returning_preserved: BTreeMap<Address, std::collections::BTreeSet<RegId>>,
    /// Closed returning may-writes conditional on the checked interwork bit.
    pub fixed_writes: BTreeMap<Address, (bool, std::collections::BTreeSet<RegId>)>,
    pub frames: BTreeMap<Address, frame::Frame>,
    /// Unconditional return stack deltas certified by analyzed interfaces.
    pub return_stack_deltas: BTreeMap<Address, i64>,
    /// Content type of each non-escaping def-use web, indexed by `ScopedSlot::web_id`.
    pub scoped_nodes: BTreeMap<(Address, usize), Node>,
    pub calls: BTreeMap<(Address, BlockId), CallInfo>,
    /// Other constant effective addresses in the analyzed IR, keyed by function and IR site.
    /// Sites are not source-machine provenance and are not stable across IR transforms.
    pub constant_accesses: BTreeMap<(Address, Site), ConstantAccess>,
    /// Ordered reads with exact addresses and successful values in the caller's image.
    pub immutable_literals: BTreeMap<(Address, Site), ImmutableLiteral>,
    pub ranges: BTreeMap<Address, value::ValueAnalysis>,
    /// Members whose type constraints depend on a receipt, including imported variants.
    pub receipt_types: std::collections::BTreeSet<Address>,
    pub inductions: BTreeMap<Address, Vec<stride::Induction>>,
    pub strided: BTreeMap<(Address, Site), StridedAccess>,
    /// Argument registers that hold an element address of a strided sequence at
    /// a call, by caller and call block. Value evidence only: no type constraint.
    pub strided_arguments: BTreeMap<(Address, BlockId), Vec<stride::IndexedArgument>>,
    /// Proved return-register values of the analyzed functions and of their
    /// imported direct callees. Use [`Analysis::returns_at`] at a call site: a
    /// mode-fixed summary holds only where the link write establishes its bit.
    pub return_values: BTreeMap<Address, std::sync::Arc<value::ReturnValues>>,
    /// Analyzed or imported callees with no normal continuation under a declaration.
    pub declared_noreturn: std::collections::BTreeSet<Address>,
    /// Analyzed functions whose body, or a body they call, holds an instruction
    /// the lifter did not model. The IR stops there; the machine does not, so
    /// their calls are open: no register is proved kept across them and they
    /// export no return values.
    pub unmodeled: std::collections::BTreeSet<Address>,
    /// Their calls to such a body, by caller and call block. Past one, the
    /// stack pointer is not known to be the one frame recovery assumes.
    pub unmodeled_calls: std::collections::BTreeSet<(Address, BlockId)>,
    pub widths: BTreeMap<Node, Width>,
    /// Constants and non-top ranges at definitions, never path-only facts at an arbitrary use.
    pub facts: BTreeMap<Node, value::AbsVal>,
    pub constraints: Graph,
}

impl Analysis {
    /// Unconditional return stack delta certified by the function interface.
    pub fn return_stack_delta(&self, entry: Address) -> Option<i64> {
        self.return_stack_deltas.get(&entry).copied()
    }

    /// Value-preservation proof, not an ABI assumption about an open call.
    pub fn preserves_at_call(&self, callee: Address, reg: RegId) -> bool {
        self.closed_writes.get(&callee).map_or_else(
            || self.returning_preserved.get(&callee).is_some_and(|regs| regs.contains(&reg)),
            |writes| !writes.contains(&reg),
        )
    }

    /// The callee return values that hold on the continuation of this direct call.
    pub fn returns_at(&self, caller: Address, block: BlockId) -> Option<&value::ReturnValues> {
        let call = self.calls.get(&(caller, block))?;
        let values = self.return_values.get(&call.target?)?;
        values.applies(call.return_token_bit).then_some(&**values)
    }

    pub(crate) fn returning_writes_at(
        &self, caller: Address, block: BlockId, callee: Address,
    ) -> Option<&std::collections::BTreeSet<RegId>> {
        self.closed_writes.get(&callee).or_else(|| {
            let (required, writes) = self.fixed_writes.get(&callee)?;
            (self.calls.get(&(caller, block))?.return_token_bit == Some(*required)).then_some(writes)
        })
    }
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
    analyze_with_options(
        functions,
        abi,
        max_nodes,
        &BTreeMap::new(),
        frame::FrameContract::default(),
    )
}

/// Resolve evidence to guest addresses only when the caller provides provenance for
/// these exact functions and instruction sites. Never reuse an L0 map for optimized L1.
pub fn analyze_with_provenance(
    functions: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    provenance: &BTreeMap<Address, Provenance>,
) -> Result<Analysis, String> {
    analyze_with_options(
        functions,
        abi,
        100_000,
        provenance,
        frame::FrameContract::default(),
    )
}

/// Configure the stack-isolation assumption independently of provenance and graph budget.
pub fn analyze_with_options(
    functions: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    max_nodes: usize,
    provenance: &BTreeMap<Address, Provenance>,
    frame_contract: frame::FrameContract,
) -> Result<Analysis, String> {
    analyze_with_readonly(functions, abi, max_nodes, provenance, frame_contract, &[])
}

/// Analyze the supplied IR without changing its operations or site identities. Only
/// naturally aligned reads that satisfy IR alignment and fit within a single declared
/// immutable slice have a literal value. See [`ReadOnlyImage`] for range validation.
pub fn analyze_with_readonly(
    functions: &BTreeMap<Address, Function>,
    abi: &Abi<'_>,
    max_nodes: usize,
    provenance: &BTreeMap<Address, Provenance>,
    frame_contract: frame::FrameContract,
    readonly: &[(u64, &[u8])],
) -> Result<Analysis, String> {
    let image = ReadOnlyImage::new(readonly)?;
    let image = (!image.is_empty()).then_some(&image);
    module::analyze_with_error(functions, abi, max_nodes, provenance, frame_contract, image)
        .map_err(|error| error.to_string())
}

/// Analyze verified canonical bodies and retain ownership of them alongside the facts.
pub fn analyze_module(
    bodies: Vec<CanonicalBody>,
    abi: &Abi<'_>,
    max_nodes: usize,
    frame_contract: frame::FrameContract,
    readonly: &[(u64, &[u8])],
) -> Result<AnalyzedModule, BodyError> {
    AnalyzedModule::analyze(bodies, abi, max_nodes, frame_contract, readonly)
}
