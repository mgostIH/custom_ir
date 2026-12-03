//! A finite graph of observed capabilities, not source-language declarations. Evidence can
//! conflict: a value may be both dereferenced and used as a signed integer by optimized code.
use ir_core::{
    ast::Width,
    provenance::{Address, Provenance, Site},
};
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
pub enum Direction {
    Requires,
    Produces,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub enum Strength {
    Weak,
    Strong,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Claim {
    pub direction: Direction,
    pub strength: Strength,
    pub tag: Tag,
}

/// A site in the *originating* function, even on an instantiated callee summary.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash)]
pub struct Origin {
    pub function: Address,
    pub site: Site,
    /// Only populated from caller-supplied provenance matching the analyzed IR.
    pub address: Option<Address>,
}

/// Keep the four lexicographically smallest distinct origins. Union is deterministic,
/// associative and idempotent, including when a call-graph cycle reaches the cap.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Witnesses(Vec<Origin>);

impl Witnesses {
    pub const LIMIT: usize = 4;

    pub fn at(function: Address, site: Site, provenance: Option<&Provenance>) -> Self {
        let mut set = Self::default();
        if let Some(bundle) = provenance.and_then(|p| p.get(&site)) {
            for source in bundle.iter() {
                set.insert(Origin {
                    function,
                    site,
                    address: Some(source.address),
                });
            }
        }
        if set.is_empty() {
            set.insert(Origin {
                function,
                site,
                address: None,
            });
        }
        set
    }

    pub fn iter(&self) -> impl ExactSizeIterator<Item = &Origin> {
        self.0.iter()
    }

    pub fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    pub fn insert(&mut self, origin: Origin) -> bool {
        let Err(index) = self.0.binary_search(&origin) else {
            return false;
        };
        if index == Self::LIMIT {
            return false;
        }
        if self.0.len() == Self::LIMIT {
            self.0.pop();
        }
        self.0.insert(index, origin);
        true
    }

    pub fn merge(&mut self, other: &Self) -> bool {
        let mut changed = false;
        for &origin in &other.0 {
            changed |= self.insert(origin);
        }
        changed
    }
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

/// An indexed memory observation; see [`crate::stride::AddressArithmetic`]
/// for the exact effective address equation.
/// `field.offset` is the logical object coordinate, not necessarily `offset`.
/// For a pointer induction variable the index denotes its iteration, not its raw address.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct StridedAccess {
    pub base: Node,
    /// Known base in the address encoding, before applying either displacement.
    pub constant_base: Option<u64>,
    /// Offset added inside the selected arithmetic form's modular sum.
    pub offset: i64,
    pub arithmetic: crate::stride::AddressArithmetic,
    pub stride: i64,
    pub index: ir_core::ast::ValueId,
    pub index_kind: crate::stride::IndexKind,
    /// Inclusive index range at this access, not an asserted loop trip count.
    pub count_bound: Option<(u64, u64)>,
    pub symbolic_bound: Option<crate::stride::SymbolicBound>,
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
    /// `result = sext((low_word(base) + delta) mod 2^width)`.
    /// A logical ABI object projection, not full-width affine arithmetic or
    /// permission to alias the base with the result, even at zero displacement.
    AbiWord,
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
    pub tag_origins: BTreeMap<(Node, Claim), Witnesses>,
    pub field_origins: BTreeMap<(Node, Field, Node), Witnesses>,
    /// Extension of a narrow operand to a wide result. Not a subtype/copy edge.
    pub extensions: BTreeSet<(Node, Node, Tag)>,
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
        self.observe(
            node,
            Claim {
                direction: Direction::Requires,
                strength: Strength::Strong,
                tag,
            },
            &Witnesses::default(),
        );
    }
    pub fn produce(&mut self, node: Node, tag: Tag) {
        self.observe(
            node,
            Claim {
                direction: Direction::Produces,
                strength: Strength::Strong,
                tag,
            },
            &Witnesses::default(),
        );
    }
    pub fn observe(&mut self, node: Node, claim: Claim, origins: &Witnesses) {
        match claim.direction {
            Direction::Requires => self.requires.insert((node, claim.tag)),
            Direction::Produces => self.produces.insert((node, claim.tag)),
        };
        self.tag_origins
            .entry((node, claim))
            .or_default()
            .merge(origins);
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
    pub evidence: BTreeMap<Claim, Witnesses>,
    pub field_origins: BTreeMap<(Field, Node), Witnesses>,
}
