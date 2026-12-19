//! A presentation of observed L2 capabilities, not source declarations or alias classes.
use crate::{
    Analysis, frame::ScopedSlot, model::*, module::components::callee_first, stride::IndexKind,
    value::AbsVal,
};
use ir_core::{
    ast::{ValueId, Width},
    provenance::{Address, Site},
};
use std::{
    collections::{BTreeMap, BTreeSet},
    fmt::{self, Write},
    ops::Range,
    sync::Arc,
};

mod interior;
mod structure;

use structure::{FixedRows, Label, bisimulation};

const MAX_INHERITED_LAYOUT_WORK: usize = 1_000_000;

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ShapeId(pub usize);

impl fmt::Display for ShapeId {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Shape#{}", self.0)
    }
}

/// A pointer into an existing shape, at a signed byte displacement from its root.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct InteriorView {
    pub root: ShapeId,
    pub offset: i64,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum LayoutError {
    BudgetExceeded { max_work: usize },
    Other(String),
}

impl fmt::Display for LayoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::BudgetExceeded { max_work } => {
                write!(f, "inherited layout expansion exceeds the {max_work} row budget")
            }
            Self::Other(msg) => f.write_str(msg),
        }
    }
}

impl std::error::Error for LayoutError {}

impl From<String> for LayoutError {
    fn from(message: String) -> Self {
        Self::Other(message)
    }
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]

pub enum ScalarKind {
    Unknown,
    Integer,
    Signed,
    Unsigned,
    Pointer,
    CodePointer,
    Float32,
    Float64,
    Boolean,
    Conflict,
}

#[derive(Debug, Eq, PartialEq)]
pub struct Scalar<'a> {
    pub kind: ScalarKind,
    pub width: Option<Width>,
    pub fact: Option<AbsVal>,
    pub tags: &'a TagSet,
    pub evidence: &'a BTreeMap<Claim, Witnesses>,
    strong: Tags,
}

impl Scalar<'_> {
    /// Competing strong interpretations; absent unless the primary kind is `Conflict`.
    pub fn conflicts(&self) -> impl Iterator<Item = Tag> + '_ {
        let tags = if self.kind == ScalarKind::Conflict {
            self.strong.interpretations()
        } else {
            Tags::default()
        };
        TAGS.into_iter().filter(move |&tag| tags.contains(tag))
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FieldAccess {
    ReadOnly,
    WriteOnly,
    ReadWrite,
}

#[derive(Debug, Eq, PartialEq)]
pub struct LayoutField {
    pub offset: i64,
    pub width: Width,
    pub reads: BTreeMap<Node, Witnesses>,
    pub writes: BTreeMap<Node, Witnesses>,
}

impl LayoutField {
    pub fn access(&self) -> FieldAccess {
        if self.reads.is_empty() {
            FieldAccess::WriteOnly
        } else if self.writes.is_empty() {
            FieldAccess::ReadOnly
        } else {
            FieldAccess::ReadWrite
        }
    }

    fn end(&self) -> i128 {
        i128::from(self.offset) + i128::from(self.width.bits().div_ceil(8))
    }
}

#[derive(Debug, Eq, PartialEq)]
pub enum FieldGroup {
    Field(LayoutField),
    /// Connected byte overlaps, not a declaration that these accesses form a source union.
    Overlap {
        bytes: Range<i128>,
        fields: Vec<LayoutField>,
    },
}

#[derive(Debug, Eq, PartialEq)]
pub struct Shape {
    pub id: ShapeId,
    /// The displayed fields or regions lead back to this shape through one or more shape references.
    pub recursive: bool,
    pub fields: Vec<FieldGroup>,
    /// Indices in `Layout::regions()`, still distinguished by their originating base and index.
    pub regions: Vec<usize>,
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct RegionKey {
    pub function: Address,
    pub base: Node,
    pub constant_base: Option<u64>,
    pub stride: i64,
    pub index_kind: IndexKind,
    pub index: ValueId,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RegionAccess {
    pub site: Site,
    pub field: Field,
    pub payload: Node,
    /// Word arithmetic and any subsequent full-width displacement at this access.
    pub arithmetic: crate::stride::AddressArithmetic,
    /// Inclusive index bounds for this access only, not a region extent or a trip count.
    pub index_bound: Option<(u64, u64)>,
    pub symbolic_bound: Option<crate::stride::SymbolicBound>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct Region {
    pub key: RegionKey,
    pub fields: Vec<FieldGroup>,
    pub accesses: Vec<RegionAccess>,
}

#[derive(Debug, Eq, PartialEq)]
pub struct Local<'a> {
    pub slot: &'a ScopedSlot,
    pub node: Node,
}

#[derive(Debug, Eq, PartialEq)]
pub struct Layout<'a> {
    scalars: Vec<Scalar<'a>>,
    node_shapes: Vec<Option<ShapeId>>,
    node_views: Vec<Option<InteriorView>>,
    shapes: Vec<Shape>,
    regions: Vec<Region>,
    locals: BTreeMap<Address, Vec<Local<'a>>>,
    transfer_sites: &'a TransferSites,
}

const TAGS: [Tag; 8] = [
    Tag::Pointer,
    Tag::CodePointer,
    Tag::Signed,
    Tag::Unsigned,
    Tag::Float32,
    Tag::Float64,
    Tag::Boolean,
    Tag::Integer,
];

#[derive(Clone, Copy, Debug, Default, Eq, Ord, PartialEq, PartialOrd)]
struct Tags(u8);

impl Tags {
    fn bit(tag: Tag) -> u8 {
        match tag {
            Tag::Pointer => 1 << 0,
            Tag::Signed => 1 << 1,
            Tag::Unsigned => 1 << 2,
            Tag::Float32 => 1 << 3,
            Tag::Float64 => 1 << 4,
            Tag::Boolean => 1 << 5,
            Tag::Integer => 1 << 6,
            Tag::CodePointer => 1 << 7,
        }
    }

    fn insert(&mut self, tag: Tag) {
        self.0 |= Self::bit(tag);
    }

    fn contains(self, tag: Tag) -> bool {
        self.0 & Self::bit(tag) != 0
    }

    fn interpretations(self) -> Self {
        // Generic bitvector integer evidence adds no competing interpretation to a more
        // specific integer or Boolean observation. It is not dropped against Pointer/Float.
        if [Tag::Signed, Tag::Unsigned, Tag::Boolean]
            .into_iter()
            .any(|tag| self.contains(tag))
        {
            Self(self.0 & !Self::bit(Tag::Integer))
        } else {
            self
        }
    }

    fn kind(self) -> ScalarKind {
        let tags = self.interpretations();
        if tags.0.count_ones() > 1 {
            return ScalarKind::Conflict;
        }
        match TAGS.into_iter().find(|&tag| tags.contains(tag)) {
            Some(Tag::Integer) => ScalarKind::Integer,
            Some(Tag::Signed) => ScalarKind::Signed,
            Some(Tag::Unsigned) => ScalarKind::Unsigned,
            Some(Tag::Pointer) => ScalarKind::Pointer,
            Some(Tag::CodePointer) => ScalarKind::CodePointer,
            Some(Tag::Float32) => ScalarKind::Float32,
            Some(Tag::Float64) => ScalarKind::Float64,
            Some(Tag::Boolean) => ScalarKind::Boolean,
            None => ScalarKind::Unknown,
        }
    }
}

#[derive(Clone, Copy, Default)]
enum FieldWidth {
    #[default]
    Unobserved,
    Known(Width),
    Conflicting,
}

impl FieldWidth {
    fn observe(&mut self, width: Width) {
        *self = match *self {
            Self::Unobserved => Self::Known(width),
            Self::Known(previous) if previous == width => *self,
            Self::Known(_) | Self::Conflicting => Self::Conflicting,
        };
    }

    fn width(self) -> Option<Width> {
        match self {
            Self::Known(width) => Some(width),
            Self::Unobserved | Self::Conflicting => None,
        }
    }
}

impl<'a> Layout<'a> {
    /// Build deterministic shapes without changing the solved graph. Structural equivalence
    /// shares a name, not alias identity or scalar claims: payload nodes, directional evidence,
    /// and bounds stay separate.
    pub fn build(analysis: &'a Analysis) -> Result<Self, String> {
        Self::build_scoped(analysis, None).map_err(|error| error.to_string())
    }

    /// Materialize only reachable shapes for signature serialization. Retain
    /// scalar evidence; omit field witnesses and frame locals from this view.
    pub fn from_roots(analysis: &'a Analysis, roots: &[Node]) -> Result<Self, LayoutError> {
        Self::build_scoped(analysis, Some(roots))
    }

    /// No type interpretation was available. Structural effect/access facts
    /// may still refer to local metadata nodes, which have no layouts here.
    pub fn without_types(analysis: &'a Analysis) -> Self {
        Self {
            scalars: Vec::new(), node_shapes: Vec::new(), node_views: Vec::new(), shapes: Vec::new(),
            regions: Vec::new(), locals: BTreeMap::new(), transfer_sites: &analysis.constraints.transfer_sites,
        }
    }

    fn build_scoped(analysis: &'a Analysis, roots: Option<&[Node]>) -> Result<Self, LayoutError> {
        let count = analysis.types.len();
        let check = |node: Node| {
            if node.0 < count {
                Ok(())
            } else {
                Err(format!(
                    "layout references missing analysis node {}",
                    node.0
                ))
            }
        };
        let mut indexed = vec![Vec::new(); count];
        let mut payload_widths = vec![FieldWidth::default(); count];

        let mut regions = BTreeMap::<RegionKey, Vec<RegionAccess>>::new();
        for (&(function, site), access) in &analysis.strided {
            check(access.base)?;
            check(access.payload)?;
            regions
                .entry(RegionKey {
                    function,
                    base: access.base,
                    constant_base: access.constant_base,
                    stride: access.stride,
                    index_kind: access.index_kind,
                    index: access.index,
                })
                .or_default()
                .push(RegionAccess {
                    site,
                    field: access.field,
                    payload: access.payload,
                    index_bound: access.count_bound,
                    symbolic_bound: access.symbolic_bound,
                    arithmetic: access.arithmetic,
                });
            indexed[access.base.0]
                .push((Label::Indexed(access.stride, access.field), access.payload));
            payload_widths[access.payload.0].observe(access.field.width);
        }

        let mut scalars: Vec<_> = analysis
            .types
            .iter()
            .enumerate()
            .map(|(i, ty)| {
                let node = Node(i);
                let fact = analysis.facts.get(&node).copied();
                let mut strong = Tags::default();
                for &claim in ty.evidence.keys() {
                    if claim.strength == Strength::Strong {
                        strong.insert(claim.tag);
                    }
                }
                // Indexed observations independently ground a pointer, unlike a field inherited
                // through a sketch merge (which may belong to a different reaching value).
                if !indexed[i].is_empty() {
                    strong.insert(Tag::Pointer);
                }
                Scalar {
                    kind: strong.kind(),
                    width: analysis
                        .widths
                        .get(&node)
                        .copied()
                        .or_else(|| fact.map(AbsVal::width)),
                    fact,
                    tags: &ty.tags,
                    evidence: &ty.evidence,
                    strong,
                }
            })
            .collect();

        // Width inference keeps raw payload identities, but a common sketch
        // needs to be traversed only once, regardless of its target overlays.
        let mut shared_widths = SharedLabels::default();
        let mut observe_width = |field: Field, payload: Node| {
            check(payload)?;
            if scalars[payload.0].width.is_none() {
                payload_widths[payload.0].observe(field.width);
            }
            Ok::<_, String>(())
        };
        for (scalar, ty) in scalars.iter().zip(&analysis.types) {
            if !scalar.strong.contains(Tag::Pointer) {
                continue;
            }
            shared_widths.include((), ty);
            for (&field, payloads) in &ty.own_fields().targets {
                for &payload in payloads {
                    observe_width(field, payload)?;
                }
            }
        }
        for ((), _, &field, payloads) in shared_widths.fields() {
            for &payload in payloads {
                observe_width(field, payload)?;
            }
        }
        // Field widths can describe a payload sketch, but they do not prove
        // the arithmetic width of an address from which it was loaded.
        let mut projections = interior::candidates(analysis, &scalars, check)?;

        // Byte coordinates, access direction and field widths are edge labels.
        // Scalar interpretations describe individual payloads, not the shape;
        // concrete pointer targets are distinguished by their outgoing edges.
        // An opaque pointer or a widthless scalar leaf has too little structure
        // to show that it matches a different node.
        let keys: Vec<_> = scalars
            .iter_mut()
            .zip(&analysis.types)
            .zip(payload_widths)
            .enumerate()
            .map(|(i, ((scalar, ty), payload_width))| {
                scalar.width = scalar.width.or_else(|| payload_width.width());
                let pointer = scalar.strong.contains(Tag::Pointer);
                let leaf = (!pointer || ty.fields().next().is_none()) && indexed[i].is_empty();
                let opaque = leaf && (pointer || scalar.width.is_none());
                (scalar.width, leaf, opaque.then_some(Node(i)))
            })
            .collect();
        let fixed = {
            let targets = structure::canonical_targets(&keys);
            for edges in &mut indexed {
                for (_, target) in edges.iter_mut() {
                    *target = targets[target.0];
                }
                edges.sort_unstable();
                edges.dedup();
            }
            FixedRows::new(
                scalars
                    .iter()
                    .zip(&analysis.types)
                    .map(|(scalar, ty)| (scalar.strong.contains(Tag::Pointer), ty)),
                &targets,
            )
        };
        let colors = bisimulation(&fixed, &indexed, keys.into_iter());
        interior::verify(&mut projections, &fixed, &indexed, &colors);
        let mut selected = vec![roots.is_none(); count];
        if let Some(roots) = roots {
            let owner = |i: usize| colors[projections[i].map_or(i, |view| view.root.0)];
            let mut peers = vec![Vec::new(); count];
            for i in 0..count {
                if !fixed.is_empty(i) || !indexed[i].is_empty() || projections[i].is_some() {
                    peers[owner(i)].push(i);
                }
            }
            let mut pending = Vec::new();
            let mut enqueue = |i: usize, pending: &mut Vec<usize>| {
                let color = owner(i);
                if !std::mem::replace(&mut selected[color], true) { pending.push(color); }
            };
            for &node in roots { check(node)?; enqueue(node.0, &mut pending); }
            while let Some(color) = pending.pop() {
                let mut shared = SharedLabels::default();
                for &i in &peers[color] {
                    shared.include((), &analysis.types[i]);
                    for targets in analysis.types[i].own_fields().targets.values() {
                        for target in targets { enqueue(target.0, &mut pending); }
                    }
                    for &(_, target) in &indexed[i] { enqueue(target.0, &mut pending); }
                }
                for (_, _, _, targets) in shared.fields() {
                    for target in targets { enqueue(target.0, &mut pending); }
                }
            }
        }
        let mut ids = BTreeMap::new();
        let mut node_shapes = vec![None; count];
        let mut shape_fields = Vec::new();
        let mut inherited = ShapeInheritance::default();
        for (i, &color) in colors
            .iter()
            .enumerate()
            .filter(|&(i, _)| {
                selected[colors[i]] && (!fixed.is_empty(i) || !indexed[i].is_empty()) && projections[i].is_none()
            })
        {
            let id = *ids.entry(color).or_insert_with(|| {
                let id = ShapeId(shape_fields.len());
                shape_fields.push(Fields::default());
                id
            });
            node_shapes[i] = Some(id);
            inherited.record(id, 0, &analysis.types[i], &mut shape_fields, roots.is_none());
        }
        // Allocate standalone shapes only for colors still used by at least one
        // independent node. Fold each view's observations into its actual root.
        let mut node_views = Vec::with_capacity(count);
        for (i, projection) in projections.into_iter().enumerate() {
            let view = projection.and_then(|view| {
                let root = node_shapes[view.root.0]?;
                inherited.record(root, view.offset, &analysis.types[i], &mut shape_fields, roots.is_none());
                Some(InteriorView {
                    root,
                    offset: view.offset,
                })
            });
            node_views.push(view);
        }
        inherited.finish(&mut shape_fields, MAX_INHERITED_LAYOUT_WORK, roots.is_none())?;
        let mut shapes: Vec<_> = shape_fields
            .into_iter()
            .enumerate()
            .map(|(id, fields)| Shape {
                id: ShapeId(id),
                recursive: false,
                fields: fields.group(),
                regions: Vec::new(),
            })
            .collect();

        let regions: Vec<_> = regions
            .into_iter()
            .filter(|(key, _)| node_shapes[key.base.0].is_some())
            .enumerate()
            .map(|(index, (key, accesses))| {
                let id = node_shapes[key.base.0].expect("indexed base has a shape");
                shapes[id.0].regions.push(index);
                let mut fields = Fields::default();
                for access in &accesses {
                    let witnesses = fields.insert(access.field, access.payload, None);
                    if roots.is_none() {
                        witnesses.insert(Origin { image: None, function: key.function, site: access.site, address: None });
                    }
                }
                Region {
                    key,
                    fields: fields.group(),
                    accesses,
                }
            })
            .collect();
        mark_recursive(&mut shapes, &regions, &node_shapes, &node_views);

        let mut locals = BTreeMap::new();
        for (&function, frame) in &analysis.frames {
            if roots.is_some() || frame.scoped.is_empty() {
                continue;
            }
            let mut scoped = Vec::with_capacity(frame.scoped.len());
            for slot in &frame.scoped {
                let &node = analysis
                    .scoped_nodes
                    .get(&(function, slot.web_id))
                    .ok_or_else(|| {
                        format!(
                            "missing analysis node for scoped slot {} in {function:?}",
                            slot.web_id
                        )
                    })?;
                check(node)?;
                scoped.push(Local { slot, node });
            }
            scoped.sort_unstable_by_key(|s| (s.slot.realigned, s.slot.offset, s.slot.width, s.slot.web_id));
            locals.insert(function, scoped);
        }
        Ok(Self {
            transfer_sites: &analysis.constraints.transfer_sites,
            scalars,
            node_shapes,
            node_views,
            shapes,
            regions,
            locals,
        })
    }

    pub fn scalar(&self, node: Node) -> Option<&Scalar<'a>> {
        self.scalars.get(node.0)
    }

    /// The node's standalone shape, if any. See `interior_view` for shifted pointers.
    pub fn shape(&self, node: Node) -> Option<&Shape> {
        self.shape_by_id(self.node_shapes.get(node.0).copied().flatten()?)
    }

    /// The canonical shape and signed displacement for a proven interior pointer.
    pub fn interior_view(&self, node: Node) -> Option<InteriorView> {
        self.node_views.get(node.0).copied().flatten()
    }

    pub fn shape_by_id(&self, id: ShapeId) -> Option<&Shape> {
        self.shapes.get(id.0)
    }

    pub fn shapes(&self) -> &[Shape] {
        &self.shapes
    }

    pub fn regions(&self) -> &[Region] {
        &self.regions
    }

    pub fn locals(&self, function: Address) -> &[Local<'a>] {
        self.locals.get(&function).map_or(&[], Vec::as_slice)
    }

    /// Retained witnessed uses of this value as a computed transfer target.
    /// A reported lane is a call-site observation, not a proved callee formal.
    pub fn transfer_uses(&self, node: Node) -> impl Iterator<Item = (&Origin, &TransferUse)> {
        let claim = Claim { tag: Tag::CodePointer, strength: Strength::Strong, direction: Direction::Requires };
        self.scalar(node).and_then(|s| s.evidence.get(&claim)).into_iter().flat_map(Witnesses::iter)
            .flat_map(|origin| self.transfer_sites.get(origin).into_iter().flatten().map(move |usage| (origin, usage)))
    }

    pub fn write_transfer_uses(&self, text: &mut String, node: Node) {
        for (origin, usage) in self.transfer_uses(node) {
            let _ = write!(text, " [{usage}");
            write_site(text, origin);
            text.push(']');
        }
    }

    /// Concise type and definition-site facts; conflicts additionally show their witnesses.
    pub fn render_node(&self, node: Node) -> String {
        let Some(scalar) = self.scalar(node) else {
            return format!("unknown node {}", node.0);
        };
        let mut text = match scalar.kind {
            ScalarKind::Unknown => bits("bits", "unknown", scalar.width),
            ScalarKind::Integer => bits("bits", "integer", scalar.width),
            ScalarKind::Signed => bits("s", "signed", scalar.width),
            ScalarKind::Unsigned => bits("u", "unsigned", scalar.width),
            ScalarKind::Pointer => "ptr".into(),
            ScalarKind::CodePointer => "code".into(),
            ScalarKind::Float32 => "f32".into(),
            ScalarKind::Float64 => "f64".into(),
            ScalarKind::Boolean => "bool".into(),
            ScalarKind::Conflict => {
                let tags = scalar
                    .conflicts()
                    .map(tag_name)
                    .collect::<Vec<_>>()
                    .join(" vs ");
                format!("conflict({tags})")
            }
        };
        self.write_transfer_uses(&mut text, node);
        if let Some(view) = self.interior_view(node) {
            let sign = if view.offset < 0 { '-' } else { '+' };
            let _ = write!(
                text,
                " -> {} {sign} {:#x}",
                view.root,
                view.offset.unsigned_abs()
            );
        } else if let Some(shape) = self.shape(node) {
            let _ = write!(text, " -> {}", shape.id);
        }
        if let Some(fact) = scalar.fact {
            write_fact(&mut text, fact, scalar.kind == ScalarKind::Signed);
        }
        if scalar.kind == ScalarKind::Conflict {
            let competing = scalar.strong.interpretations();
            write_evidence(&mut text, scalar, |claim| {
                claim.strength == Strength::Strong && competing.contains(claim.tag)
            });
        }
        text
    }

    /// Direction, strength and witnesses even when the primary type has no conflict.
    pub fn render_evidence(&self, node: Node) -> String {
        let mut text = String::new();
        if let Some(scalar) = self.scalar(node) {
            write_evidence(&mut text, scalar, |_| true);
        }
        text
    }

    pub fn render_shape(&self, id: ShapeId) -> String {
        let Some(shape) = self.shape_by_id(id) else {
            return format!("unknown {id}");
        };
        let recursive = if shape.recursive { " (recursive)" } else { "" };
        let mut text = format!("{id}{recursive} {{\n");
        self.write_groups(&mut text, &shape.fields, "  ");
        for &region in &shape.regions {
            self.write_region(&mut text, &self.regions[region], "  ");
            text.push('\n');
        }
        text.push('}');
        text
    }

    pub fn render_region(&self, region: &Region) -> String {
        let mut text = String::new();
        self.write_region(&mut text, region, "");
        text
    }

    fn write_region(&self, text: &mut String, region: &Region, indent: &str) {
        let key = region.key;
        let index = match key.index_kind {
            IndexKind::Value => format!("%{}", key.index.0),
            IndexKind::Iteration => format!("iteration(%{})", key.index.0),
        };
        let _ = write!(
            text,
            "{indent}strided {:+} by {index} at {}",
            key.stride,
            address_label(key.function)
        );
        if let Some(base) = key.constant_base {
            let _ = write!(text, ", base {base:#x}");
        } else {
            let _ = write!(text, ", base n{}", key.base.0);
        }
        text.push_str(" {\n");
        let nested = format!("{indent}  ");
        self.write_groups(text, &region.fields, &nested);
        for access in &region.accesses {
            let _ = write!(
                text,
                "{nested}{} {:+} {} at {}",
                access_name(access.field.access),
                access.field.offset,
                access.field.width,
                site_label(access.site)
            );
            if let Some((lo, hi)) = access.index_bound {
                let _ = write!(text, ", index [{lo}..{hi}]");
            }
            if let Some(bound) = access.symbolic_bound {
                let _ = write!(text, ", {bound}");
            }
            if let crate::stride::AddressArithmetic::SignExtended { word, outer_offset } =
                access.arithmetic
            {
                let _ = write!(
                    text,
                    ", sign-extended {word} address, post-extension offset {outer_offset:+}"
                );
            }
            text.push('\n');
        }
        let _ = write!(text, "{indent}}}");
    }

    pub fn render_locals(&self, function: Address) -> String {
        let mut text = String::new();
        for local in self.locals(function) {
            let slot = local.slot;
            let blocks = slot
                .live_blocks
                .iter()
                .map(|b| format!("b{}", b.0))
                .collect::<Vec<_>>()
                .join(", ");
            let _ = writeln!(
                text,
                "entry SP{:+} {} web#{}: {}; live {{{blocks}}}",
                slot.offset,
                slot.width,
                slot.web_id,
                self.render_node(local.node)
            );
        }
        text
    }

    fn write_groups(&self, text: &mut String, groups: &[FieldGroup], indent: &str) {
        for group in groups {
            match group {
                FieldGroup::Field(field) => self.write_field(text, field, indent),
                FieldGroup::Overlap { bytes, fields } => {
                    let _ = writeln!(
                        text,
                        "{indent}overlap [{:+}..{:+}) {{",
                        bytes.start, bytes.end
                    );
                    let nested = format!("{indent}  ");
                    for field in fields {
                        self.write_field(text, field, &nested);
                    }
                    let _ = writeln!(text, "{indent}}}");
                }
            }
        }
    }

    fn write_field(&self, text: &mut String, field: &LayoutField, indent: &str) {
        let types = |payloads: &BTreeMap<Node, Witnesses>| {
            payloads
                .keys()
                .map(|&node| self.render_node(node))
                .collect::<BTreeSet<_>>()
        };
        let r = types(&field.reads);
        let w = types(&field.writes);
        let join = |types: BTreeSet<String>| types.into_iter().collect::<Vec<_>>().join(" | ");
        let _ = write!(text, "{indent}{:+} {} ", field.offset, field.width);
        match field.access() {
            FieldAccess::ReadOnly => {
                let _ = write!(text, "R: {}", join(r));
            }
            FieldAccess::WriteOnly => {
                let _ = write!(text, "W: {}", join(w));
            }
            FieldAccess::ReadWrite if r == w => {
                let _ = write!(text, "R/W: {}", join(r));
            }
            FieldAccess::ReadWrite => {
                let _ = write!(text, "R/W: read {}; write {}", join(r), join(w));
            }
        }
        text.push('\n');
    }
}

fn mark_recursive(
    shapes: &mut [Shape],
    regions: &[Region],
    node_shapes: &[Option<ShapeId>],
    node_views: &[Option<InteriorView>],
) {
    // Use the displayed graph: a reference to an interior view names its root,
    // and every payload alternative can contribute a return path.
    let shape_id =
        |node: Node| node_shapes[node.0].or_else(|| node_views[node.0].map(|view| view.root));
    let mut dependencies = vec![Vec::new(); shapes.len()];
    let mut seen = vec![None; shapes.len()];
    for shape in shapes.iter() {
        let mut add_target = |target| {
            if let Some(id) = shape_id(target)
                && seen[id.0].replace(shape.id) != Some(shape.id)
            {
                dependencies[shape.id.0].push(id.0);
            }
        };
        for group in &shape.fields {
            let fields = match group {
                FieldGroup::Field(field) => std::slice::from_ref(field),
                FieldGroup::Overlap { fields, .. } => fields,
            };
            for field in fields {
                for &target in field.reads.keys().chain(field.writes.keys()) {
                    add_target(target);
                }
            }
        }
        for &region in &shape.regions {
            for access in &regions[region].accesses {
                add_target(access.payload);
            }
        }
    }
    for component in callee_first(&dependencies) {
        let first = component[0];
        if component.len() > 1 || dependencies[first].contains(&first) {
            for id in component {
                shapes[id].recursive = true;
            }
        }
    }
}

fn bits(prefix: &str, unknown: &str, width: Option<Width>) -> String {
    width.map_or_else(|| unknown.into(), |w| format!("{prefix}{}", w.bits()))
}

fn write_fact(text: &mut String, fact: AbsVal, signed_first: bool) {
    let (Some((lo, hi)), Some((sl, sh))) = (fact.unsigned(), fact.signed()) else {
        return;
    };
    if lo == hi {
        let digits = usize::from(fact.width().bits().div_ceil(4));
        let _ = write!(text, " const 0x{lo:0digits$x}");
        return;
    }
    let top = AbsVal::top(fact.width());
    let signed = fact.signed() != top.signed();
    let unsigned = fact.unsigned() != top.unsigned();
    if signed && (signed_first || !unsigned) {
        let _ = write!(text, " signed range [{sl}..{sh}]");
    } else if unsigned {
        let _ = write!(text, " range [{lo}..{hi}]");
    }
}

fn write_evidence(text: &mut String, scalar: &Scalar<'_>, keep: impl Fn(Claim) -> bool) {
    for (&claim, witnesses) in scalar.evidence {
        if !keep(claim) {
            continue;
        }
        let direction = match claim.direction {
            Direction::Requires => "requires",
            Direction::Produces => "produces",
        };
        let strength = match claim.strength {
            Strength::Weak => "weak",
            Strength::Strong => "strong",
        };
        if !text.is_empty() {
            text.push(' ');
        }
        let _ = write!(text, "[{direction} {strength} {}", tag_name(claim.tag));
        for origin in witnesses.iter() {
            write_site(text, origin);
        }
        text.push(']');
    }
}

fn write_site(text: &mut String, origin: &Origin) {
    if let Some(image) = origin.image { let _ = write!(text, " linked({image})"); }
    let _ = write!(text, " @ {}/{}", address_label(origin.function), site_label(origin.site));
    if let Some(address) = origin.address {
        let _ = write!(text, " (guest {})", address_label(address));
    }
}

fn address_label(addr: Address) -> String {
    format!("{:#x}/ctx{}", addr.pc, addr.context.0)
}

fn site_label(site: Site) -> String {
    match site {
        Site::Inst(b, i) => format!("b{}.i{i}", b.0),
        Site::Term(b) => format!("b{}.term", b.0),
    }
}

fn access_name(access: AccessKind) -> &'static str {
    match access {
        AccessKind::Load => "R",
        AccessKind::Store => "W",
    }
}

fn tag_name(tag: Tag) -> &'static str {
    match tag {
        Tag::Integer => "Integer",
        Tag::Signed => "Signed",
        Tag::Unsigned => "Unsigned",
        Tag::Pointer => "Pointer",
        Tag::Float32 => "Float32",
        Tag::Float64 => "Float64",
        Tag::Boolean => "Boolean",
        Tag::CodePointer => "CodePointer",
    }
}

/// An inherited label contributes iff at least one group member inherits it,
/// even if other members of the group own the same label and target set.
struct SharedLabels<'a, K>(BTreeMap<(K, *const SketchFields), InheritedObservations<'a>>);

type ShapeInheritance<'a> = SharedLabels<'a, (ShapeId, i64)>;

struct InheritedObservations<'a> {
    sketch: &'a SketchFields,
    members: usize,
    overrides: BTreeMap<Field, usize>,
}

impl<'a> InheritedObservations<'a> {
    fn fields(self) -> impl Iterator<Item = (&'a Field, &'a BTreeSet<Node>)> {
        self.sketch.targets.iter().filter(move |&(field, _)| {
            self.overrides.get(field) != Some(&self.members)
        })
    }
}

impl<K> Default for SharedLabels<'_, K> {
    fn default() -> Self {
        Self(BTreeMap::new())
    }
}

impl<'a, K: Copy + Ord> SharedLabels<'a, K> {
    fn include(&mut self, key: K, ty: &'a Inferred) {
        let Some(sketch) = ty.inherited_fields() else {
            return;
        };
        let shared = self
            .0
            .entry((key, Arc::as_ptr(sketch)))
            .or_insert_with(|| InheritedObservations {
                sketch,
                members: 0,
                overrides: BTreeMap::new(),
            });
        shared.members += 1;
        for &field in ty.own_fields().targets.keys() {
            if sketch.targets.contains_key(&field) {
                *shared.overrides.entry(field).or_default() += 1;
            }
        }
    }

    fn fields(
        self,
    ) -> impl Iterator<Item = (K, &'a SketchFields, &'a Field, &'a BTreeSet<Node>)> {
        self.0.into_iter().flat_map(|((key, _), shared)| {
            let sketch = shared.sketch;
            shared.fields().map(move |(field, payloads)| (key, sketch, field, payloads))
        })
    }
}

impl<'a> ShapeInheritance<'a> {
    fn record(&mut self, shape: ShapeId, offset: i64, ty: &'a Inferred, fields: &mut [Fields], witnesses: bool) {
        self.include((shape, offset), ty);
        let own = ty.own_fields();
        for (&field, payloads) in &own.targets {
            let translated = displayed_field(field, offset);
            for &payload in payloads {
                fields[shape.0].insert(translated, payload, witnesses.then(|| own.origins.get(&(field, payload))).flatten());
            }
        }
    }

    fn finish(self, fields: &mut [Fields], max_work: usize, witnesses: bool) -> Result<(), LayoutError> {
        let mut remaining = max_work;
        let exhausted = || LayoutError::BudgetExceeded { max_work };
        for (((shape, offset), _), shared) in self.0 {
            let sketch = shared.sketch;
            // Charge the scan even if every label is shadowed. Different shape/displacement
            // groups can reuse a sketch, so its original size alone is not a bound.
            remaining = remaining.checked_sub(sketch.targets.len()).ok_or_else(exhausted)?;
            for (&field, payloads) in shared.fields() {
                remaining = remaining.checked_sub(payloads.len()).ok_or_else(exhausted)?;
                let translated = displayed_field(field, offset);
                for &payload in payloads {
                    let origins = witnesses.then(|| sketch.origins.get(&(field, payload))).flatten();
                    fields[shape.0].insert(translated, payload, origins);
                }
            }
        }
        Ok(())
    }
}

fn displayed_field(field: Field, offset: i64) -> Field {
    Field {
        // A nonzero displacement has passed the width and overflow check.
        offset: field
            .offset
            .checked_add(offset)
            .expect("accounted-for field"),
        ..field
    }
}

#[derive(Default)]
struct Fields(BTreeMap<(i64, Width), LayoutField>);

impl Fields {
    fn insert(&mut self, field: Field, payload: Node, evidence: Option<&Witnesses>) -> &mut Witnesses {
        // Both byte orders of the same bytes are one layout field.
        let Field {
            offset,
            width,
            access,
            big_endian: _,
        } = field;
        let item = self
            .0
            .entry((offset, width))
            .or_insert_with(|| LayoutField {
                offset,
                width,
                reads: BTreeMap::new(),
                writes: BTreeMap::new(),
            });
        let payloads = match access {
            AccessKind::Load => &mut item.reads,
            AccessKind::Store => &mut item.writes,
        };
        let witnesses = payloads.entry(payload).or_default();
        if let Some(evidence) = evidence {
            witnesses.merge(evidence);
        }
        witnesses
    }

    fn group(self) -> Vec<FieldGroup> {
        let mut groups = Vec::new();
        let mut fields = self.0.into_values().peekable();
        while let Some(first) = fields.next() {
            let start = i128::from(first.offset);
            let mut end = first.end();
            if !fields.peek().is_some_and(|f| i128::from(f.offset) < end) {
                groups.push(FieldGroup::Field(first));
                continue;
            }
            let mut overlap = vec![first];
            while let Some(field) = fields.next_if(|f| i128::from(f.offset) < end) {
                end = end.max(field.end());
                overlap.push(field);
            }
            groups.push(FieldGroup::Overlap {
                bytes: start..end,
                fields: overlap,
            });
        }
        groups
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::solve::solve;
    use ir_core::ast::{BlockId, ContextId};

    #[test]
    fn shared_observations_only_contribute_where_a_label_is_inherited() -> Result<(), String> {
        let mut graph = Graph::default();
        let [source, shadow, heir, payload] = std::array::from_fn(|_| graph.fresh());
        let field = Field {
            offset: 0,
            width: Width::B32,
            access: AccessKind::Load,
            big_endian: false,
        };
        let origin = Witnesses::at(
            Address {
                context: ContextId(0),
                pc: 0x1000,
            },
            Site::Inst(BlockId(0), 0),
            None,
        );
        graph.field(source, field, payload);
        graph.field(shadow, field, payload);
        graph
            .field_origins
            .insert((source, field, payload), origin.clone());
        graph.flow(source, shadow);
        graph.flow(source, heir);
        let types = crate::solve::solve_view(&graph, crate::solve::FieldView::RelatedCandidate)?;

        let mut observations = ShapeInheritance::default();
        let mut fields = [Fields::default(), Fields::default()];
        observations.record(ShapeId(0), 8, &types[shadow.0], &mut fields, true);
        observations.record(ShapeId(1), -4, &types[shadow.0], &mut fields, true);
        observations.record(ShapeId(1), -4, &types[heir.0], &mut fields, true);
        assert_eq!(observations.0.len(), 2);
        observations.finish(&mut fields, 3, true).map_err(|e| e.to_string())?;
        assert!(fields[0].0[&(8, Width::B32)].reads[&payload].is_empty());
        assert_eq!(fields[1].0[&(-4, Width::B32)].reads[&payload], origin);
        Ok(())
    }

    #[test]
    fn inherited_layout_budget_counts_sketch_reuse_before_inserting_payloads() -> Result<(), String> {
        let mut graph = Graph::default();
        let [source, heir, payload] = std::array::from_fn(|_| graph.fresh());
        graph.field(source, Field { offset: 0, width: Width::B32, access: AccessKind::Load, big_endian: false }, payload);
        graph.flow(heir, source);
        let types = solve(&graph)?;
        let mut observations = ShapeInheritance::default();
        let mut fields = [Fields::default(), Fields::default()];
        observations.record(ShapeId(0), 0, &types[heir.0], &mut fields, true);
        observations.record(ShapeId(1), 0, &types[heir.0], &mut fields, true);
        assert!(observations.finish(&mut fields, 3, true).expect_err("two groups need four rows").to_string().contains("row budget"));
        assert!(fields[0].0.contains_key(&(0, Width::B32)));
        assert!(fields[1].0.is_empty());
        Ok(())
    }
}

