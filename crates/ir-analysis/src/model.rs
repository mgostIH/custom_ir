//! A finite graph of observed capabilities, not source-language declarations. Evidence can
//! conflict: a value may be both dereferenced and used as a signed integer by optimized code.
use ir_core::ast::Width;
use std::collections::{BTreeMap, BTreeSet};
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Node(pub usize);
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub enum Tag {
    Integer,
    Signed,
    Unsigned,
    Pointer,
    Float32,
    Float64,
    Boolean,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub enum AccessKind {
    Load,
    Store,
}
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Field {
    pub offset: i64,
    pub width: Width,
    pub access: AccessKind,
}

/// One memory reference whose effective address is a literal or SSA constant. The number
/// is not a recovered symbol, object boundary, or alias class.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ConstantAccess {
    pub address: u64,
    /// The pointer evidence node for this address operand, not interned by numeric address.
    pub address_node: Node,
    /// The observed access at offset zero from the exact effective address.
    pub field: Field,
    /// The value read from or written to memory, indexing `Analysis::types`.
    pub payload: Node,
}

/// Observed `base + stride * index + offset` address, modulo its address width.
/// For a pointer induction variable the index denotes its iteration, not its raw address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StridedAccess {
    pub base: Node,
    pub constant_base: Option<u64>,
    pub offset: i64,
    pub stride: i64,
    pub index: ir_core::ast::ValueId,
    pub index_kind: crate::stride::IndexKind,
    /// Inclusive index range at this access, not an asserted loop trip count.
    pub count_bound: Option<(u64, u64)>,
    pub field: Field,
    pub payload: Node,
}

/// A directional address preimage, from a derived address back to its base.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Affine {
    pub base: Node,
    pub result: Node,
    pub delta: i64,
    pub width: Width,
    pub kind: AffineKind,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub enum AffineKind {
    /// `result = base + delta` modulo the arithmetic width.
    Exact,
    /// A local aligned access may describe the unmasked logical address.
    /// This is not an alias or a relation transferable through calls.
    Alignment,
}

impl Affine {
    /// Sign-extend a displacement from the address arithmetic width.
    pub(crate) fn shift(self, offset: i64) -> i64 {
        let bits = u32::from(self.width.bits());
        let sum = offset.wrapping_add(self.delta);
        if bits < 64 {
            let extension = 64 - bits;
            (sum << extension) >> extension
        } else {
            sum
        }
    }

    pub(crate) fn identity(self) -> bool {
        self.kind == AffineKind::Exact && self.shift(0) == 0
    }
}

#[derive(Clone, Debug, Default)]
pub struct Graph {
    pub count: usize,
    pub subtypes: BTreeSet<(Node, Node)>,
    pub fields: BTreeSet<(Node, Field, Node)>,
    pub affines: BTreeSet<Affine>,
    pub requires: BTreeSet<(Node, Tag)>,
    pub produces: BTreeSet<(Node, Tag)>,
}
impl Graph {
    pub fn fresh(&mut self) -> Node {
        let n = Node(self.count);
        self.count += 1;
        n
    }
    pub fn flow(&mut self, sub: Node, sup: Node) {
        if sub != sup {
            self.subtypes.insert((sub, sup));
        }
    }
    pub fn affine(&mut self, affine: Affine) {
        self.affines.insert(affine);
    }
    pub fn require(&mut self, node: Node, tag: Tag) {
        self.requires.insert((node, tag));
    }
    pub fn produce(&mut self, node: Node, tag: Tag) {
        self.produces.insert((node, tag));
    }
    pub fn field(&mut self, base: Node, field: Field, value: Node) {
        self.require(base, Tag::Pointer);
        self.fields.insert((base, field, value));
    }
}
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Inferred {
    pub tags: BTreeSet<Tag>,
    pub fields: BTreeMap<Field, BTreeSet<Node>>,
}
