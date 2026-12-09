//! A finite graph of observed capabilities, not source-language declarations. Evidence can
//! conflict: a value may be both dereferenced and used as a signed integer by optimized code.
use ir_core::{
    ast::Width,
    provenance::{Address, Provenance, Site},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    ops::Index,
    sync::Arc,
};
use serde::{Deserialize, Serialize};
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash, Serialize, Deserialize)]
pub struct Node(pub usize);
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash, Serialize, Deserialize)]
pub enum Tag {
    Integer,
    Signed,
    Unsigned,
    Pointer,
    Float32,
    Float64,
    Boolean,
    /// An address code is called or jumped through (or a known function entry used
    /// as a value): a code pointer, not a data pointer.
    CodePointer,
}

/// All observed capability tags of a sketch, in `Tag` order. The bounded
/// vocabulary does not need a separate allocation per inferred node.
#[derive(Clone, Copy, Default, PartialEq, Eq)]
pub struct TagSet(u8);

impl TagSet {
    const ORDER: [Tag; 8] = [
        Tag::Integer, Tag::Signed, Tag::Unsigned, Tag::Pointer, Tag::Float32,
        Tag::Float64, Tag::Boolean, Tag::CodePointer,
    ];

    pub fn contains(&self, tag: &Tag) -> bool {
        self.0 & (1 << *tag as u8) != 0
    }

    pub fn is_empty(&self) -> bool { self.0 == 0 }

    pub fn insert(&mut self, tag: Tag) -> bool {
        let before = self.0;
        self.0 |= 1 << tag as u8;
        before != self.0
    }

    pub fn iter(&self) -> impl Iterator<Item = &'static Tag> + '_ {
        Self::ORDER.iter().filter(|tag| self.contains(tag))
    }
}

impl FromIterator<Tag> for TagSet {
    fn from_iter<T: IntoIterator<Item = Tag>>(iter: T) -> Self {
        let mut set = Self::default();
        for tag in iter { set.insert(tag); }
        set
    }
}

impl std::fmt::Debug for TagSet {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_set().entries(self.iter()).finish()
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash, Serialize, Deserialize)]
pub enum Direction {
    Requires,
    Produces,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash, Serialize, Deserialize)]
pub enum Strength {
    Weak,
    Strong,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash, Serialize, Deserialize)]
pub struct Claim {
    pub direction: Direction,
    pub strength: Strength,
    pub tag: Tag,
}

/// SHA-1 of the image in whose original coordinates a linked witness is stated.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash, Serialize, Deserialize)]
pub struct SourceImage(pub [u8; 20]);

impl std::str::FromStr for SourceImage {
    type Err = &'static str;
    fn from_str(source: &str) -> Result<Self, Self::Err> {
        if source.len() != 40 || !source.bytes().all(|b| b.is_ascii_hexdigit()) { return Err("invalid image SHA-1"); }
        let mut digest = [0; 20];
        for (i, byte) in digest.iter_mut().enumerate() {
            *byte = u8::from_str_radix(&source[i*2..i*2+2],16).expect("two hex digits");
        }
        Ok(Self(digest))
    }
}

impl std::fmt::Display for SourceImage {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        for byte in self.0 { write!(out, "{byte:02x}")?; }
        Ok(())
    }
}

/// A site in the *originating* function, even on an instantiated callee summary.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash, Serialize, Deserialize)]
pub struct Origin {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub image: Option<SourceImage>,
    pub function: Address,
    pub site: Site,
    /// Only populated from caller-supplied provenance matching the analyzed IR.
    pub address: Option<Address>,
}

/// Keep the four lexicographically smallest distinct origins. Union is deterministic,
/// associative and idempotent, including when a call-graph cycle reaches the cap.
#[derive(Clone, Debug, Default, PartialEq, Eq, PartialOrd, Ord)]
pub struct Witnesses(Arc<[Origin]>);

impl Witnesses {
    pub const LIMIT: usize = 4;

    pub fn at(function: Address, site: Site, provenance: Option<&Provenance>) -> Self {
        Self::at_origin(function, site, site, provenance)
    }

    pub(crate) fn at_origin(function: Address, lookup: Site, site: Site, provenance: Option<&Provenance>) -> Self {
        let mut set = Self::default();
        if let Some(bundle) = provenance.and_then(|p| p.get(&lookup)) {
            for source in bundle.iter() {
                set.insert(Origin {
                    image: None,
                    function,
                    site,
                    address: Some(source.address),
                });
            }
        }
        if set.is_empty() {
            set.insert(Origin {
                image: None,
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
        let len = (self.0.len() + 1).min(Self::LIMIT);
        let mut merged = [origin; Self::LIMIT];
        merged[..index].copy_from_slice(&self.0[..index]);
        merged[index + 1..len].copy_from_slice(&self.0[index..len - 1]);
        self.0 = Arc::from(&merged[..len]);
        true
    }

    pub fn merge(&mut self, other: &Self) -> bool {
        if other.is_empty() || Arc::ptr_eq(&self.0, &other.0) { return false; }
        if self.is_empty() {
            self.0 = other.0.clone();
            return true;
        }
        let mut changed = false;
        for &origin in other.iter() {
            changed |= self.insert(origin);
        }
        changed
    }

    pub(crate) fn added_origins(&self, other: &Self) -> usize {
        other
            .0
            .iter()
            .filter(|origin| self.0.binary_search(origin).is_err())
            .take(Self::LIMIT - self.0.len())
            .count()
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash, Serialize, Deserialize)]
pub enum AccessKind {
    Load,
    Store,
}
/// One observed memory field. `big_endian` marks a multi-byte big-endian view;
/// one-byte and little-endian accesses are `false`. Observations that differ in
/// it never share a closure label, so a store in one byte order cannot become a
/// scalar flow into a load of the same bytes in the other. Layouts still merge
/// them into one field by offset and width.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash, Serialize, Deserialize)]
pub struct Field {
    pub offset: i64,
    pub width: Width,
    pub access: AccessKind,
    pub big_endian: bool,
}

impl Field {
    /// The field observed at offset zero by a memory access of `width` and `endian`.
    pub fn observed(width: Width, endian: ir_core::ast::Endian, access: AccessKind) -> Self {
        Self { offset: 0, width, access, big_endian: width.bits() > 8 && endian == ir_core::ast::Endian::Big }
    }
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
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash, Serialize, Deserialize)]
pub struct Affine {
    pub base: Node,
    pub result: Node,
    pub delta: i64,
    pub width: Width,
    pub kind: AffineKind,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Hash, Serialize, Deserialize)]
pub enum AffineKind {
    /// `result = base + delta` modulo the arithmetic width.
    Exact,
    /// `result = sext((low_word(base) + delta) mod 2^width)`.
    /// A logical ABI object projection, not full-width affine arithmetic or
    /// permission to alias the base with the result, even at zero displacement.
    AbiWord,
    /// Logical resume-SP displacement under an ABI-conforming opaque call.
    /// This describes stack shape, not an exact address preimage.
    AbiCallStack,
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

/// Describes use of a computed target, not its formals or possible destinations.
/// Inputs are ABI lanes explicitly written before this transfer; outputs are
/// ABI lanes read before replacement in its immediate continuation.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct TransferUse {
    pub abi: String,
    pub jump: bool,
    pub inputs: Vec<(u16, Width)>,
    pub outputs: Vec<(u16, Width)>,
}

impl std::fmt::Display for TransferUse {
    fn fmt(&self, out: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(out, "observed {} {}", if self.jump { "jump" } else { "call" }, self.abi)?;
        for (name, ports) in [("prepared", &self.inputs), ("read-after", &self.outputs)] {
            write!(out, " {name}=(")?;
            for (i,(reg,width)) in ports.iter().enumerate() {
                if i != 0 { out.write_str(",")?; }
                write!(out, "r{reg}:{width}")?;
            }
            out.write_str(")")?;
        }
        Ok(())
    }
}

pub type TransferSites = BTreeMap<Origin, BTreeSet<TransferUse>>;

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
    pub transfer_sites: TransferSites,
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
pub(crate) struct SketchFields {
    pub(crate) targets: BTreeMap<Field, BTreeSet<Node>>,
    pub(crate) origins: BTreeMap<(Field, Node), Witnesses>,
}

impl SketchFields {
    pub(crate) fn insert(&mut self, field: Field, target: Node, origins: Option<&Witnesses>) {
        self.targets.entry(field).or_default().insert(target);
        if let Some(origins) = origins.filter(|set| !set.is_empty()) {
            self.origins.entry((field, target)).or_default().merge(origins);
        }
    }
}

#[derive(Clone, Debug, Default)]
pub struct Inferred {
    pub tags: TagSet,
    pub evidence: BTreeMap<Claim, Witnesses>,
    own: SketchFields,
    inherited: Option<Arc<SketchFields>>,
    pub(crate) additive_fields: bool,
}

impl Inferred {
    /// Effective field labels and targets, in label order. An own label completely
    /// replaces the inherited label, including its provenance.
    pub fn fields(&self) -> impl Iterator<Item = (&Field, &BTreeSet<Node>)> {
        let mut own = self.own.targets.iter().peekable();
        let mut inherited = self
            .inherited
            .as_ref()
            .map_or_else(Default::default, |fields| fields.targets.iter())
            .peekable();
        std::iter::from_fn(move || match (own.peek(), inherited.peek()) {
            (Some((a, _)), Some((b, _))) if a == b => {
                let _ = inherited.next();
                own.next()
            }
            (Some((a, _)), Some((b, _))) if a > b => inherited.next(),
            (Some(_), _) => own.next(),
            (None, _) => inherited.next(),
        })
    }

    pub fn field(&self, field: &Field) -> Option<&BTreeSet<Node>> {
        self.own.targets.get(field)
            .or_else(|| self.inherited.as_ref()?.targets.get(field))
    }

    pub fn field_origins(&self, field: Field, target: Node) -> Option<&Witnesses> {
        let fields = if self.own.targets.contains_key(&field) {
            &self.own
        } else {
            self.inherited.as_deref()?
        };
        fields.origins.get(&(field, target))
    }

    /// Identity of a shared effective field map, for comparing live sketches within
    /// an analysis. Mixed sketches and sketches without inherited fields have no key.
    pub fn inheritance_key(&self) -> Option<usize> {
        if self.own.targets.is_empty() {
            self.inherited.as_ref().map(|fields| Arc::as_ptr(fields) as usize)
        } else {
            None
        }
    }

    /// Add a target and optional origins to an own label when building a sketch.
    pub fn insert_own_field(&mut self, field: Field, target: Node, origins: Option<&Witnesses>) {
        if self.additive_fields && !self.own.targets.contains_key(&field)
            && let Some(shared) = &self.inherited && let Some(old) = shared.targets.get(&field)
        {
            for &payload in old { self.own.insert(field, payload, shared.origins.get(&(field, payload))); }
        }
        self.own.insert(field, target, origins);
    }

    pub(crate) fn own_fields(&self) -> &SketchFields {
        &self.own
    }

    pub(crate) fn own_fields_mut(&mut self) -> &mut SketchFields {
        &mut self.own
    }

    pub(crate) fn inherited_fields(&self) -> Option<&Arc<SketchFields>> {
        self.inherited.as_ref()
    }

    pub(crate) fn inherited_fields_mut(&mut self) -> &mut Option<Arc<SketchFields>> {
        &mut self.inherited
    }
}

impl Index<&Field> for Inferred {
    type Output = BTreeSet<Node>;

    fn index(&self, field: &Field) -> &Self::Output {
        self.field(field).expect("missing inferred field")
    }
}

impl PartialEq for Inferred {
    fn eq(&self, other: &Self) -> bool {
        if self.tags != other.tags || self.evidence != other.evidence {
            return false;
        }
        if self.inherited_fields().map(Arc::as_ptr) == other.inherited_fields().map(Arc::as_ptr)
            && self.own == other.own
        {
            return true;
        }
        let mut others = other.fields();
        self.fields().all(|(&field, targets)| {
            others.next() == Some((&field, targets))
                && targets.iter().all(|&target| {
                    self.field_origins(field, target) == other.field_origins(field, target)
                })
        }) && others.next().is_none()
    }
}

impl Eq for Inferred {}
