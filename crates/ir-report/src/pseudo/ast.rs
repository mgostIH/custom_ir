//! Owned, non-executable projection of a completed plan. Node ownership is a
//! tree; transfers and SSA references are edges, never additional owners.
use std::sync::Arc;

use ir_analysis::{
    body::{AnalysisContext, BodyId, CanonicalBody},
    discover::{Diagnostic, Limits},
    snapshot::{SnapshotDiscovery, SnapshotKey},
    view::LiftDiscipline,
};
use ir_core::{
    ast::{Bits, BlockId, Op, TrapReason, ValueId, Width},
    provenance::{Address, Site},
    verified::DefSite,
};

use super::{
    DisplayProgram, ProofAnnotation, ProvenanceMap,
    schedule::{EdgeId, Recipe, SiteProjection},
    verify::PlanWitnesses,
};

/// The immutable owner to select from a report. A frozen request carries the
/// actual snapshot discovery, not a string pretending to be an image digest.
#[derive(Clone, Copy)]
pub enum DecompRequest<'a> {
    Image {
        entry: Address,
        target: arch_common::MachineTarget,
        discipline: LiftDiscipline,
    },
    Frozen(&'a SnapshotDiscovery),
}

impl DecompRequest<'_> {
    pub fn entry(self) -> Address {
        match self {
            Self::Image { entry, .. } => entry,
            Self::Frozen(snapshot) => snapshot.entry(),
        }
    }

    pub fn target(self) -> arch_common::MachineTarget {
        match self {
            Self::Image { target, .. } => target,
            Self::Frozen(snapshot) => snapshot.snapshot().placement().target(),
        }
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum DecompSource {
    Image {
        /// Effective digest, including patches for a revision.
        digest: String,
        placement: ir_index::ImagePlacement,
        discipline: LiftDiscipline,
    },
    Frozen(SnapshotKey),
    /// A prepared report projection, not an admission token for a static
    /// or frozen image. Carries the source identity across verified rewrites.
    Report {
        digest: Option<String>,
        placement: ir_index::ImagePlacement,
        original: Option<BodyId>,
    },
}

/// Presentation revisions and runtime epochs are deliberately not semantic keys.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DecompSubject {
    pub entry: Address,
    pub target: arch_common::MachineTarget,
    pub body_id: BodyId,
    pub context: AnalysisContext,
    pub source: DecompSource,
    pub limits: Limits,
    pub readonly_contract: crate::dossier::ReadonlyContract,
    pub assume_aligned_loads: bool,
    pub mxcsr: ir_index::MxcsrAssumption,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct NodeId(pub usize);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ExprId(pub usize);

/// Each SSA value has one expression, including multi-result instructions and
/// loop parameters. Follow its definition to the operation, never recursively
/// substitute a backedge or duplicate an effect.
#[derive(Debug, Eq, PartialEq)]
pub enum ExprKind {
    Value { id: ValueId, definition: DefSite },
    Literal(Bits),
}

#[derive(Debug, Eq, PartialEq)]
pub struct DecompExpr {
    pub width: Width,
    pub kind: ExprKind,
}

impl DecompExpr {
    pub fn value(&self) -> Option<ValueId> {
        match self.kind {
            ExprKind::Value { id, .. } => Some(id),
            ExprKind::Literal(_) => None,
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ParallelBind {
    pub parameter: ValueId,
    pub argument: ExprId,
}

/// All RHSs on one edge are evaluated before *any* of its parameters change.
/// Parallel CFG edges to the same block remain distinct and in L1 order.
#[derive(Debug, Eq, PartialEq)]
pub struct DecompEdge {
    pub target: BlockId,
    pub bindings: Vec<ParallelBind>,
}

/// Structured tests come from the plan's layout. Edge order remains the
/// original true/false order even when the displayed condition is inverted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TransferKind {
    Jump,
    Branch,
    If { inverted: bool },
    While { inverted: bool },
    DoWhile { inverted: bool },
    Case { context: Option<u64>, key: u64 },
    Guard,
    Call,
    IndirectJump,
    Return,
    TrapExit(TrapReason),
}

#[derive(Debug)]
pub enum NodeKind {
    Function {
        name: String,
        comment: Option<String>,
        parameters: Vec<ExprId>,
    },
    Loop {
        header: BlockId,
        latches: Vec<BlockId>,
    },
    /// A multi-entry SCC remains explicit labels and transfers, not a loop
    /// with an invented header, and not duplicated single-entry bodies.
    Labels { entries: Vec<BlockId> },
    Block {
        block: BlockId,
        parameters: Vec<ExprId>,
    },
    /// The operation itself is borrowed via [`DecompFunc::operation`].
    Statement {
        block: BlockId,
        index: usize,
        results: Vec<ExprId>,
        operands: Vec<ExprId>,
    },
    Transfer {
        block: BlockId,
        kind: TransferKind,
        operands: Vec<ExprId>,
        edges: Vec<DecompEdge>,
    },
}

#[derive(Debug)]
pub struct DecompNode {
    pub parent: Option<NodeId>,
    pub children: Vec<NodeId>,
    pub kind: NodeKind,
}

impl DecompNode {
    pub fn site(&self) -> Option<Site> {
        match self.kind {
            NodeKind::Statement { block, index, .. } => Some(Site::Inst(block, index)),
            NodeKind::Transfer { block, .. } => Some(Site::Term(block)),
            NodeKind::Function { .. }
            | NodeKind::Loop { .. }
            | NodeKind::Labels { .. }
            | NodeKind::Block { .. } => None,
        }
    }
}

/// Immutable semantic arenas with a checked presentation layer. The only
/// retained L1 allocation is the selected canonical owner; the discovery,
/// analysis graph, and image do not have to outlive this value.
pub type DecompFunc = Arena<DecompSubject, PlanWitnesses>;

// Standalone L1 has no machine identity. Keep its temporary rendering arena
// unbound at the type level; it cannot escape as a DecompFunc or Zoom.
#[derive(Debug)]
pub struct Arena<S, W> {
    pub(super) subject: S,
    pub(super) owner: Arc<CanonicalBody>,
    pub(super) nodes: Vec<DecompNode>,
    pub(super) expressions: Vec<DecompExpr>,
    pub(super) root: NodeId,
    pub(super) provenance: ProvenanceMap,
    pub(super) display: DisplayProgram,
    pub(super) witnesses: W,
    pub(super) diagnostics: Vec<Diagnostic>,
    pub(super) type_notice: Option<Box<str>>,
    pub(super) strict: bool,
    pub(super) proof: Option<ProofAnnotation>,
    pub(super) revision: u64,
    pub(super) presentation: super::presentation::Presentation,
    pub(super) status: super::ProofStatus,
    pub(super) facts: Option<Box<super::FunctionProofs>>,
    pub(super) blocks: Vec<NodeId>,
    pub(super) predecessors: Vec<Vec<BlockId>>,
    // Report-wide contracts and diagnostics, never the displayed body.
    pub(super) preamble: String,
    pub(super) metadata: super::render::Metadata,
}

impl DecompFunc {
    pub fn subject(&self) -> &DecompSubject {
        &self.subject
    }
}

impl<S, W> Arena<S, W> {
    pub fn body(&self) -> &CanonicalBody {
        &self.owner
    }
    pub fn nodes(&self) -> &[DecompNode] {
        &self.nodes
    }
    pub fn node(&self, id: NodeId) -> Option<&DecompNode> {
        self.nodes.get(id.0)
    }
    pub fn expressions(&self) -> &[DecompExpr] {
        &self.expressions
    }
    pub fn expression(&self, id: ExprId) -> Option<&DecompExpr> {
        self.expressions.get(id.0)
    }
    pub fn root(&self) -> NodeId {
        self.root
    }
    pub fn provenance(&self) -> &ProvenanceMap {
        &self.provenance
    }
    pub fn display_program(&self) -> &DisplayProgram {
        &self.display
    }

    /// The schedule references this single, ordered parallel assignment.
    /// Decoding by destination would conflate parallel arms of a branch.
    pub fn edge(&self, id: EdgeId) -> Option<&DecompEdge> {
        let term = self.provenance.statement(Site::Term(id.source))?;
        let NodeKind::Transfer { edges, .. } = &self.node(term)?.kind else {
            return None;
        };
        edges.get(id.ordinal)
    }

    /// Follow a display alias and then an SSA definition. Parameters (including
    /// loop-carried phis) and literals are leaves, never recursive edge uses.
    pub fn definition_recipe(&self, id: ExprId) -> Option<&Recipe> {
        let ExprKind::Value {
            definition: DefSite::InstResult { block, inst },
            ..
        } = self.expression(self.display.resolve(id))?.kind
        else {
            return None;
        };
        self.display.site(Site::Inst(block, inst))
    }

    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }
    /// Only the unedited strict listing has the byte-compatibility contract.
    /// Any presentation edit produces a non-strict projection; the original
    /// strict site's no-elision invariant still applies in the verifier.
    pub fn strict(&self) -> bool {
        self.strict && self.revision == 0
    }

    pub fn proof_status(&self) -> &super::ProofStatus {
        &self.status
    }

    pub fn block(&self, block: BlockId) -> Option<NodeId> {
        self.blocks.get(block.0 as usize).copied()
    }

    /// Iterative ownership preorder. SSA references and CFG cycles are not
    /// children, even when two arms carry different arguments to one target.
    pub fn walk(&self) -> impl Iterator<Item = (NodeId, &DecompNode)> {
        let mut stack = vec![self.root];
        std::iter::from_fn(move || {
            let id = stack.pop()?;
            let node = &self.nodes[id.0];
            stack.extend(node.children.iter().rev());
            Some((id, node))
        })
    }
    pub fn presentation_revision(&self) -> u64 {
        self.revision
    }
    pub fn proof_annotation(&self) -> Option<&ProofAnnotation> {
        self.proof.as_ref()
    }

    pub fn operation(&self, node: NodeId) -> Option<&Op> {
        let Site::Inst(block, index) = self.node(node)?.site()? else {
            return None;
        };
        self.owner
            .function()
            .blocks
            .get(block.0 as usize)?
            .insts
            .get(index)
            .map(|inst| &inst.op)
    }

    pub fn name(&self) -> &str {
        let NodeKind::Function { name, .. } = &self.nodes[self.root.0].kind else {
            unreachable!()
        };
        name
    }

    pub fn comment(&self) -> Option<&str> {
        let NodeKind::Function { comment, .. } = &self.nodes[self.root.0].kind else {
            unreachable!()
        };
        comment.as_deref()
    }
}

#[derive(Debug)]
pub struct BoundaryEdge<'a> {
    pub from: BlockId,
    /// Edge ordinal in the original terminator, not the displayed arm order.
    pub ordinal: usize,
    /// Retains the exact target and every parallel binding, even on a cut edge.
    pub edge: &'a DecompEdge,
}

#[derive(Debug)]
pub struct OmittedRegion<'a> {
    pub blocks: usize,
    pub sites: usize,
    pub boundary: Vec<BoundaryEdge<'a>>,
}

/// A read-only projection, not a new function with discarded effects.
pub type Zoom<'a> = Projection<'a, DecompSubject, PlanWitnesses>;

#[derive(Debug)]
pub struct Projection<'a, S, W> {
    pub(super) function: &'a Arena<S, W>,
    pub(super) blocks: Vec<NodeId>,
    pub(super) entry_omitted: bool,
    /// Values needed by visible instructions or cut-edge parallel assignments
    /// whose defining statement/parameter is outside the selection.
    pub(super) external_defs: Vec<ExprId>,
    pub(super) omitted: Option<OmittedRegion<'a>>,
}

impl<'a, S, W> Projection<'a, S, W> {
    pub fn function(&self) -> &'a Arena<S, W> {
        self.function
    }
    pub fn blocks(&self) -> &[NodeId] {
        &self.blocks
    }
    pub fn entry_omitted(&self) -> bool {
        self.entry_omitted
    }
    pub fn external_defs(&self) -> &[ExprId] {
        &self.external_defs
    }
    /// Selection never changes a site's full-program accounting.
    pub fn site_projection(&self, site: Site) -> Option<SiteProjection> {
        let row = self.function.display.site(site)?;
        let block = match site {
            Site::Inst(b, _) | Site::Term(b) => b,
        };
        let id = self.function.block(block)?;
        Some(if self.blocks.binary_search(&id).is_ok() {
            SiteProjection::Selected(row.disposition)
        } else {
            SiteProjection::OmittedBySelection
        })
    }

    pub fn omitted(&self) -> Option<&OmittedRegion<'a>> {
        self.omitted.as_ref()
    }
}
