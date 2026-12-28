//! Checked, non-executable presentation schedule. The node arena is in display
//! preorder; the recipe arena is in canonical (block, instruction, term) order.
//! IDs are local to one DecompFunc. Neither arena borrows the plan or the image.
mod build;
#[cfg(test)]
#[path = "tests/schedule.rs"]
mod tests;

use std::{collections::BTreeMap, ops::Range, sync::Arc};

use ir_analysis::{discover::Diagnostic, frame::FrameContract};
use ir_core::{
    MemoryContract,
    ast::{Access, Binary, Bits, BlockId, FpFormat, FpPolicy, RegId, TrapReason, Width},
    provenance::{Address, Site},
};

use super::{ExprId, NodeId, PlanDisposition, ProofCompleteness};

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct DisplayId(pub usize);

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RecipeId(pub usize);

/// The ordinal is in the *original* terminator, never the displayed arm order.
/// Resolve with [`super::DecompFunc::edge`] for the target and simultaneous RHSs.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct EdgeId {
    pub source: BlockId,
    pub ordinal: usize,
}

/// Not a PlanDisposition: there is no way to install a selection omission in
/// the full schedule or to pass one off as an evidence-backed elision.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SiteProjection {
    Selected(PlanDisposition),
    OmittedBySelection,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Sequence {
    Root,
    Then(EdgeId),
    Else(EdgeId),
    ImplicitElse(EdgeId),
    ElseIf(EdgeId),
    Snapshot(EdgeId),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LoopForm {
    While { enter: EdgeId },
    DoWhile,
    Endless,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TransferStyle {
    Explicit,
    Fallthrough,
    Bind,
    Call,
    Preheader,
    SplitBackedge,
    GuardExit,
    ReturnJoin,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum EdgeAction {
    Bind,
    Goto,
}

/// Control nodes own their test, not the definitions used by that test.
/// Edge actions reference the original transfer; they never own it again.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum DisplayKind {
    Sequence(Sequence),
    Label(BlockId),
    Statement(Site),
    Verbatim(Site),
    Conditional {
        first: EdgeId,
        structured: bool,
    },
    Loop {
        header: BlockId,
        form: LoopForm,
    },
    LoopTest {
        again: EdgeId,
        capture: bool,
    },
    Switch {
        context: Option<ExprId>,
        selector: ExprId,
    },
    Case {
        matched: EdgeId,
        context: Option<u64>,
        key: u64,
    },
    Default(EdgeId),
    Guard {
        fault: EdgeId,
        goto_success: bool,
    },
    Transfer {
        block: BlockId,
        style: TransferStyle,
    },
    Edge {
        id: EdgeId,
        action: EdgeAction,
    },
    Break,
    Continue,
    Join(BlockId),
    /// A shared return corridor has one owner, even when printed on many
    /// incoming edges. The edge argument, not the join parameter, is returned.
    ReturnJoin {
        entry: BlockId,
        exit: BlockId,
    },
}

impl DisplayKind {
    pub fn site(self) -> Option<Site> {
        match self {
            Self::Statement(site) | Self::Verbatim(site) => Some(site),
            Self::Conditional { first: edge, .. }
            | Self::Case { matched: edge, .. }
            | Self::Guard { fault: edge, .. }
            | Self::LoopTest { again: edge, .. } => Some(Site::Term(edge.source)),
            Self::Loop { header: block, form: LoopForm::While { .. } } | Self::Transfer { block, .. } => {
                Some(Site::Term(block))
            }
            Self::Sequence(_)
            | Self::Label(_)
            | Self::Loop { .. }
            | Self::Switch { .. }
            | Self::Default(_)
            | Self::Edge { .. }
            | Self::Break
            | Self::Continue
            | Self::Join(_)
            | Self::ReturnJoin { .. } => None,
        }
    }
}

#[derive(Debug, Eq, PartialEq)]
pub struct DisplayNode {
    pub kind: DisplayKind,
    pub recipe: Option<RecipeId>,
    // Exclusive subtree end. Sibling traversal and skipping a collapsed
    // subtree take constant space, even for long else-if ladders.
    pub(super) end: usize,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Field {
    pub name: Box<str>,
    pub ty: Option<Box<str>>,
    pub evidence: &'static str,
    pub alternatives: Option<Box<str>>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum AddressForm {
    Original,
    Field { base: ExprId, offset: i64 },
    Indexed { index: ExprId, address: u64 },
    Local(i64),
    Stack(i64),
}

/// An admitted, mapped, aligned, total immutable access. `assumed` marks
/// the explicit observer exclusion rather than a plain-memory host bus.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ImmutableRead {
    pub address: u64,
    pub word: Bits,
    pub mapped_start: u64,
    pub mapped_length: u64,
    pub assumed: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct MemoryRecipe {
    pub access: Access,
    pub address: ExprId,
    pub form: AddressForm,
    pub field: Option<Field>,
    pub array_note: Option<Box<str>>,
    pub discharge: Option<ImmutableRead>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Denormal {
    None,
    Always,
    One(FpFormat, ExprId),
    Two(FpFormat, ExprId, ExprId),
    Other(ExprId),
}

/// Typed operations selected by the expression planner. Synthetic constants
/// have their own width; original literals and SSA leaves use existing ExprIds.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Rewrite {
    Slice { base: ExprId, lo: u16, take: u16, signed: bool },
    Binary(Binary, ExprId, ExprId),
    Broadcast(ExprId),
    EqMask(ExprId, ExprId, u16),
    HighBits(ExprId, u16),
    Multiply(ExprId, Bits),
    BorrowMask { condition: ExprId, nonzero: bool },
    SignedZero(ExprId, &'static str),
    Extend { base: ExprId, bits: u16, signed: bool },
    Offset { base: ExprId, sext: bool, delta: Bits },
    Literal(Bits),
    Rounding(ExprId),
    FpStatus { base: ExprId, flags: ExprId, trap: ExprId, condition: Option<ExprId> },
    SseStatus { base: Option<ExprId>, flags: ExprId, denormal: Denormal },
    InsertLow { base: ExprId, value: ExprId, bits: u16 },
    EntryStack(i64),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Predicate {
    Integer {
        lhs: ExprId,
        rhs: ExprId,
        operator: &'static str,
        signed: bool,
        test: bool,
    },
    /// Bits for LT, EQ, GT and UNORDERED, before any presentation inversion.
    Float {
        lhs: ExprId,
        rhs: ExprId,
        format: FpFormat,
        mask: u8,
    },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum GuardTest {
    Alignment { pointer: ExprId, bytes: u64 },
    Control { register: RegId, capture: ExprId, origin: ExprId, mask: u64, expected: u64 },
    Fault { condition: ExprId, trap_on_true: bool },
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GuardRecipe {
    pub test: GuardTest,
    pub fault: EdgeId,
    pub success: EdgeId,
    pub reason: TrapReason,
    pub callback: Option<Site>,
    pub resumes: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Dispatch {
    pub base: ExprId,
    pub vptr: Option<i64>,
    pub offset: i64,
    pub field: Option<Field>,
    pub inline: bool,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct Argument {
    pub register: RegId,
    pub assignment: Option<Site>,
    pub entry: Option<RegId>,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReturnPush {
    pub store: Site,
    pub sp_write: Site,
    pub bits: u16,
    pub return_pc: u64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CallRecipe {
    pub target: Option<Address>,
    pub known: bool,
    pub tail: bool,
    pub dispatch: Option<Dispatch>,
    pub arguments: Box<[Argument]>,
    pub results: Box<[RegId]>,
    pub stack: Option<(ExprId, i64)>,
    pub push: Option<ReturnPush>,
    pub commits: Box<[Site]>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReturnLane {
    Value(ExprId),
    /// A named machine lane. An inherited value has a proved width even
    /// when there is no expression at the return site.
    State(RegId, Width, Option<ExprId>),
    Register(RegId, Width),
}

/// Original operands/results, including FP operations and all parallel edge
/// bindings, live once on `Recipe::statement`. An Original recipe is a direct
/// reference to that typed operation, never a rendered string.
/// Heap payloads are immutable and shared with the verifier's private plan
/// witnesses. Changing a displayed choice cannot change its witness.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Recovery {
    Original,
    FloatingPoint(FpPolicy),
    Capture { entry: Option<RegId>, stack: Option<i64> },
    Rewrite(Arc<Rewrite>),
    Memory(Arc<MemoryRecipe>),
    Predicate(Predicate),
    Guard(Arc<GuardRecipe>),
    Call(Arc<CallRecipe>),
    Return(Arc<[ReturnLane]>),
}

impl Recovery {
    /// Extra expression references selected by recovery, distinct from the
    /// original operands on the semantic node. Never follows CFG edges.
    pub fn visit_expressions(&self, mut visit: impl FnMut(ExprId)) {
        match self {
            Self::Original | Self::Capture { .. } | Self::FloatingPoint(_) => {}
            Self::Memory(m) => {
                visit(m.address);
                if let AddressForm::Field { base, .. } | AddressForm::Indexed { index: base, .. } = m.form {
                    visit(base);
                }
            }
            Self::Rewrite(r) => match **r {
                Rewrite::Slice { base, .. } | Rewrite::Broadcast(base) | Rewrite::HighBits(base, _)
                | Rewrite::Multiply(base, _)
                | Rewrite::SignedZero(base, _)
                | Rewrite::Extend { base, .. }
                | Rewrite::Offset { base, .. }
                | Rewrite::BorrowMask { condition: base, .. }
                | Rewrite::Rounding(base) => visit(base),
                Rewrite::Literal(_) | Rewrite::EntryStack(_) => {}
                Rewrite::Binary(_, base, value) | Rewrite::EqMask(base, value, _)
                | Rewrite::InsertLow { base, value, .. } => {
                    visit(base);
                    visit(value);
                }
                Rewrite::FpStatus { base, flags, trap, condition } => {
                    visit(base);
                    visit(flags);
                    visit(trap);
                    if let Some(c) = condition {
                        visit(c);
                    }
                }
                Rewrite::SseStatus { base, flags, denormal } => {
                    if let Some(b) = base {
                        visit(b);
                    }
                    visit(flags);
                    match denormal {
                        Denormal::None | Denormal::Always => {}
                        Denormal::One(_, a) | Denormal::Other(a) => visit(a),
                        Denormal::Two(_, a, b) => {
                            visit(a);
                            visit(b);
                        }
                    }
                }
            },
            Self::Predicate(Predicate::Integer { lhs, rhs, .. } | Predicate::Float { lhs, rhs, .. }) => {
                visit(*lhs);
                visit(*rhs);
            }
            Self::Guard(g) => match g.test {
                GuardTest::Alignment { pointer, .. } => visit(pointer),
                GuardTest::Control { capture, origin, .. } => {
                    visit(capture);
                    visit(origin);
                }
                GuardTest::Fault { condition, .. } => visit(condition),
            },
            Self::Call(call) => {
                if let Some(d) = &call.dispatch {
                    visit(d.base);
                }
                if let Some((base, _)) = call.stack {
                    visit(base);
                }
            }
            Self::Return(lanes) => {
                for lane in lanes.iter() {
                    if let ReturnLane::Value(id) | ReturnLane::State(_, _, Some(id)) = lane {
                        visit(*id);
                    }
                }
            }
        }
    }
}

#[derive(Debug, Eq, PartialEq)]
pub struct Recipe {
    pub statement: NodeId,
    pub owner: DisplayId,
    pub disposition: PlanDisposition,
    pub recovery: Recovery,
    pub result_count: usize,
    pub verbatim: bool,
    pub(super) pcs: Range<usize>,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Policy {
    pub strict: bool,
    pub infix: bool,
    pub verbose: bool,
    pub memory: MemoryContract,
    pub frame: FrameContract,
    pub aligned_loads: bool,
    pub unobserved_immutable_reads: bool,
    pub mxcsr: ir_index::MxcsrAssumption,
    pub fp_status: Option<RegId>,
    pub proof_completeness: ProofCompleteness,
}

#[derive(Debug, Eq, PartialEq)]
pub(super) struct BlockRange {
    pub recipes: Range<usize>,
    pub edges: Range<usize>,
    pub return_join: Option<BlockId>,
}

/// One frozen projection of SSA names and simultaneous parameter liveness.
/// The verifier holds the plan's reference independently of the display.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ExpressionProjection {
    pub aliases: BTreeMap<ExprId, ExprId>,
    pub live_params: Box<[ExprId]>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct DisplayProgram {
    pub(super) nodes: Vec<DisplayNode>,
    pub(super) blocks: Vec<BlockRange>,
    pub(super) recipes: Vec<Recipe>,
    pub(super) edges: Vec<EdgeId>,
    pub(super) pcs: Vec<Address>,
    pub(super) projection: Arc<ExpressionProjection>,
    pub(super) policy: Policy,
    pub(super) diagnostics: Vec<Diagnostic>,
    pub(super) effects_error: Option<Box<str>>,
}

impl DisplayProgram {
    pub fn root(&self) -> DisplayId {
        DisplayId(0)
    }
    pub fn nodes(&self) -> &[DisplayNode] {
        &self.nodes
    }
    pub fn node(&self, id: DisplayId) -> Option<&DisplayNode> {
        self.nodes.get(id.0)
    }
    pub fn children(&self, id: DisplayId) -> impl Iterator<Item = (DisplayId, &DisplayNode)> {
        let end = self.node(id).map_or(0, |n| n.end);
        let mut next = id.0.saturating_add(1);
        std::iter::from_fn(move || {
            if next >= end {
                return None;
            }
            let id = DisplayId(next);
            let node = self.node(id)?;
            next = node.end;
            Some((id, node))
        })
    }
    pub fn recipes(&self) -> &[Recipe] {
        &self.recipes
    }
    pub fn recipe(&self, id: RecipeId) -> Option<&Recipe> {
        self.recipes.get(id.0)
    }
    pub fn recipe_id(&self, site: Site) -> Option<RecipeId> {
        let (block, index) = match site {
            Site::Inst(b, i) => (b, Some(i)),
            Site::Term(b) => (b, None),
        };
        let range = &self.blocks.get(block.0 as usize)?.recipes;
        let term = range.end.checked_sub(1)?;
        match index {
            None => Some(RecipeId(term)),
            Some(i) => range.start.checked_add(i).filter(|&j| j < term).map(RecipeId),
        }
    }
    pub fn site(&self, site: Site) -> Option<&Recipe> {
        self.recipe(self.recipe_id(site)?)
    }
    /// Original bundle order, before folded-use provenance is added. An
    /// unsourced synthetic operation has no invented machine location.
    pub fn addresses(&self, site: Site) -> Option<&[Address]> {
        self.pcs.get(self.site(site)?.pcs.clone())
    }
    pub fn outgoing(&self, source: BlockId) -> Option<&[EdgeId]> {
        self.edges.get(self.blocks.get(source.0 as usize)?.edges.clone())
    }
    pub fn return_join(&self, entry: BlockId) -> Option<BlockId> {
        self.blocks.get(entry.0 as usize)?.return_join
    }
    pub fn resolve(&self, id: ExprId) -> ExprId {
        self.projection.aliases.get(&id).copied().unwrap_or(id)
    }
    pub fn live_parameter(&self, id: ExprId) -> bool {
        self.projection.live_params.binary_search(&id).is_ok()
    }
    pub fn policy(&self) -> Policy {
        self.policy
    }
    /// This function's mandatory diagnostics, independent of any selection.
    /// `DecompFunc::diagnostics` also includes the listing's discovery peers.
    pub fn diagnostics(&self) -> &[Diagnostic] {
        &self.diagnostics
    }
    pub fn effects_error(&self) -> Option<&str> {
        self.effects_error.as_deref()
    }
}
