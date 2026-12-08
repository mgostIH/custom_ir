use super::{Addr, At, indexed, list, provenance};
use ir_analysis::{Direction, Node, Origin, Strength, Tag, Witnesses, globals::{Accesses, Fields, Globals, Sites, overlapping_fields}, layout::{FieldGroup, Layout, LayoutField, ScalarKind, ShapeId}, stride::{AddressArithmetic, IndexKind}};
use crate::dossier::Input;
use ir_index::display::{HexRange, Offset};
use ir_core::{ast::Width, provenance::Address};
use std::{collections::BTreeMap, fmt, io::{self, Write}, ops::Range};

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
struct Type {
    kind: ScalarKind,
    width: Option<Width>,
    view: Option<(ShapeId, i64)>,
    conflicts: u8,
}

const TAGS: [(Tag, &str); 8] = [
    (Tag::Integer, "int"), (Tag::Signed, "signed"), (Tag::Unsigned, "unsigned"),
    (Tag::Pointer, "ptr"), (Tag::Float32, "f32"), (Tag::Float64, "f64"), (Tag::Boolean, "bool"),
    (Tag::CodePointer, "code"),
];

fn tag_name(tag: Tag) -> &'static str {
    TAGS.iter().find(|&&(known, _)| tag == known).expect("all tags have names").1
}

impl Type {
    fn of(layout: &Layout<'_>, node: Node) -> Self {
        let scalar = layout.scalar(node);
        let view = layout.interior_view(node).map(|view| (view.root, view.offset))
            .or_else(|| layout.shape(node).map(|shape| (shape.id, 0)));
        let conflicts = scalar.filter(|s| s.kind == ScalarKind::Conflict).map_or(0, |scalar| {
            scalar.conflicts().fold(0, |bits, tag| {
                bits | (1 << TAGS.iter().position(|&(known, _)| known == tag).expect("known tag"))
            })
        });
        Self { kind: scalar.map_or(ScalarKind::Unknown, |s| s.kind), width: scalar.and_then(|s| s.width), view, conflicts }
    }

    fn write(self, f: &mut fmt::Formatter<'_>, with_width: bool) -> fmt::Result {
        if self.kind == ScalarKind::Conflict {
            f.write_str("conflict(")?;
            let mut first = true;
            for (i, &(_, name)) in TAGS.iter().enumerate() {
                if self.conflicts & (1 << i) == 0 { continue; }
                if !first { f.write_str("|")?; }
                f.write_str(name)?;
                first = false;
            }
            f.write_str(")")?;
            if self.view.is_some() { f.write_str("/")?; }
        }
        if let Some((shape, offset)) = self.view {
            write!(f, "ptr<{shape}")?;
            if offset != 0 { write!(f, "{}", Offset(i128::from(offset)))?; }
            f.write_str(">")?;
        } else if self.kind != ScalarKind::Conflict {
            f.write_str(match self.kind {
                ScalarKind::Unknown => "?", ScalarKind::Integer => "int", ScalarKind::Signed => "signed",
                ScalarKind::Unsigned => "unsigned", ScalarKind::Pointer => "ptr", ScalarKind::CodePointer => "code", ScalarKind::Float32 => "f32",
                ScalarKind::Float64 => "f64", ScalarKind::Boolean => "bool", ScalarKind::Conflict => unreachable!(),
            })?;
        }
        if with_width && let Some(width) = self.width { write!(f, ":{width}")?; }
        Ok(())
    }
}

impl fmt::Display for Type {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { self.write(f, true) }
}

pub(super) fn node(layout: &Layout<'_>, node: Node) -> impl fmt::Display + use<> {
    Type::of(layout, node)
}

pub(super) fn annotation(layout: &Layout<'_>, node: Node) -> Option<impl fmt::Display + use<>> {
    struct Inline(Type);
    impl fmt::Display for Inline {
        fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result { self.0.write(f, false) }
    }
    let ty = Type::of(layout, node);
    (ty.view.is_some() || !matches!(ty.kind, ScalarKind::Unknown | ScalarKind::Integer | ScalarKind::Boolean)).then_some(Inline(ty))
}

pub(super) fn conflicts(out: &mut impl Write, layout: &Layout<'_>, node: Node, function: Address) -> io::Result<()> {
    let Some(scalar) = layout.scalar(node).filter(|s| s.kind == ScalarKind::Conflict) else { return Ok(()); };
    write!(out, " [")?;
    list(out, scalar.evidence.iter().filter(|(claim, _)| claim.strength == Strength::Strong
        && scalar.conflicts().any(|tag| tag == claim.tag)), "; ", |out, (claim, witnesses)| {
        let direction = match claim.direction { Direction::Requires => "needs", Direction::Produces => "produces" };
        write!(out, "{direction} {}", tag_name(claim.tag))?;
        if let Some(origin) = witnesses.iter().next() {
            write!(out, " at ")?;
            witness(out, origin, Some(function))?;
        }
        Ok(())
    })?;
    write!(out, "]")
}

fn witness(out: &mut (impl Write + ?Sized), origin: &Origin, same_function: Option<Address>) -> io::Result<()> {
    if let Some(image) = origin.image { write!(out, "linked({image}):")?; }
    if origin.image.is_some() || same_function != Some(origin.function) { write!(out, "{}:", Addr(origin.function))?; }
    write!(out, "{}", At(origin.site))?;
    if let Some(pc) = origin.address { write!(out, "@{}", Addr(pc))?; }
    Ok(())
}

fn field_group(out: &mut impl Write, group: &FieldGroup,
    mut field: impl FnMut(&mut dyn Write, &LayoutField) -> io::Result<()>,
) -> io::Result<()> {
    match group {
        FieldGroup::Field(layout) => field(out, layout),
        FieldGroup::Overlap { bytes, fields } => {
            write!(out, "overlap[{},{})(", Offset(bytes.start), Offset(bytes.end))?;
            for (i, layout) in fields.iter().enumerate() {
                if i != 0 { write!(out, ", ")?; }
                field(out, layout)?;
            }
            write!(out, ")")
        }
    }
}

fn field_evidence(out: &mut dyn Write, layout: &Layout<'_>, field: &LayoutField) -> io::Result<()> {
    write!(out, "{}:{}", Offset(i128::from(field.offset)), field.width)?;
    for (tag, payloads) in [("R", &field.reads), ("W", &field.writes)] {
        if !payloads.is_empty() {
            write!(out, " {tag}=")?;
            payload_types(out, layout, payloads)?;
        }
    }
    Ok(())
}

fn payload_types(out: &mut dyn Write, layout: &Layout<'_>, payloads: &BTreeMap<Node, Witnesses>) -> io::Result<()> {
    // Many accesses can produce identical scalar evidence or point at the same
    // shape. One representative per displayed type is enough for the sketch.
    let mut types: BTreeMap<Type, Option<&Origin>> = BTreeMap::new();
    for (&node, witnesses) in payloads {
        let origin = witnesses.iter().next();
        types.entry(Type::of(layout, node)).and_modify(|previous| {
            if let Some(origin) = origin && previous.is_none_or(|current| origin < current) {
                *previous = Some(origin);
            }
        }).or_insert(origin);
    }
    for (i, (ty, origin)) in types.into_iter().enumerate() {
        if i != 0 { write!(out, "|")?; }
        write!(out, "{ty}")?;
        if let Some(origin) = origin {
            write!(out, " at ")?;
            witness(out, origin, None)?;
        }
    }
    let calls: std::collections::BTreeSet<_> = payloads.keys().flat_map(|&node| layout.transfer_uses(node)).collect();
    for (site, usage) in calls {
        write!(out, " [{usage} at ")?;
        witness(out, site, None)?;
        write!(out, "]")?;
    }
    Ok(())
}

pub(super) fn write(out: &mut impl Write, input: &Input<'_>, layout: &Layout<'_>, globals: &Globals) -> io::Result<()> {
    if !layout.shapes().is_empty() {
        writeln!(out, "\nCandidate shapes (access capabilities, not alias classes):")?;
        for shape in layout.shapes() {
            write!(out, "  {}{}", shape.id, if shape.recursive { " recursive" } else { "" })?;
            for group in &shape.fields {
                write!(out, "; ")?;
                field_group(out, group, |out, field| field_evidence(out, layout, field))?;
            }
            if !shape.regions.is_empty() {
                write!(out, "; indexed region(s) ")?;
                list(out, &shape.regions, ",", |out, &id| write!(out, "#{id}"))?;
            }
            writeln!(out)?;
        }
    }
    if !layout.regions().is_empty() {
        writeln!(out, "\nStrided regions (indexed accesses, not extents or trip counts; bounds next to each access):")?;
        for (id, region) in layout.regions().iter().enumerate() {
            let key = region.key;
            write!(out, "  #{id} {} base=", Addr(key.function))?;
            if let Some(base) = key.constant_base { write!(out, "{}", indexed::address(input, base))?; }
            else { write!(out, "node#{} {}", key.base.0, node(layout, key.base))?; }
            let index = match key.index_kind { IndexKind::Value => "index", IndexKind::Iteration => "iteration via" };
            write!(out, " stride={:+}B {index} %{}", key.stride, key.index.0)?;
            for group in &region.fields {
                write!(out, "; ")?;
                field_group(out, group, |out, field| field_evidence(out, layout, field))?;
            }
            writeln!(out)?;
        }
    }
    if !globals.clusters.is_empty() || !globals.pointer_cells.is_empty() {
        writeln!(out, "\nGlobal accesses (connected observations, not object extents; excludes identified literal pools):")?;
        for (id, cluster) in globals.clusters.iter().enumerate() {
            write!(out, "  global#{id}")?;
            for bytes in &cluster.direct_bytes { write!(out, " {}", HexRange(bytes.start, bytes.end))?; }
            writeln!(out)?;
            memory_fields(out, input, &cluster.direct, |out, addr, width| {
                write!(out, "{}:{width}", indexed::address(input, addr))?;
                hardware_label(out, input, addr, width)
            }, |out, bytes| write!(out, "{}", HexRange(bytes.start as u128, bytes.end as u128)),
                |_, _| Ok(()))?;
            for (key, fields) in &cluster.strided {
                writeln!(out, "    table origin={} stride={:+}B (zero-index coordinates)", indexed::address(input, key.base), key.stride)?;
                memory_fields(out, input, fields, offset_field, relative_bytes, |out, access| {
                    indexed_expression(out, input, &access.observation, access.address_width)
                })?;
            }
        }
        for (key, cell) in &globals.pointer_cells {
            write!(out, "  pointer-cell {}:{} (loaded pointer use)", indexed::address(input, key.address), key.width)?;
            hardware_label(out, input, key.address, key.width)?;
            accesses(out, input, "R", &cell.loads, |_, _| Ok(()))?;
            writeln!(out)?;
            memory_fields(out, input, &cell.fields, offset_field, relative_bytes, |_, _| Ok(()))?;
            for (stride, fields) in &cell.strided {
                writeln!(out, "    referent stride={stride:+}B")?;
                memory_fields(out, input, fields, offset_field, relative_bytes, |out, access| {
                    indexed_expression(out, input, &access.observation, access.address_width)
                })?;
            }
        }
    }
    Ok(())
}

fn indexed_expression(out: &mut impl Write, input: &Input<'_>, access: &ir_analysis::StridedAccess, address_width: Width) -> io::Result<()> {
    write!(out, ", address:{address_width} = ")?;
    if let AddressArithmetic::SignExtended { word, .. } = access.arithmetic {
        write!(out, "sext({word}: ")?;
    }
    if let Some(base) = access.constant_base {
        write!(out, "{}", indexed::address(input, base))?;
    } else {
        write!(out, "node#{}", access.base.0)?;
    }
    write!(out, "{}{:+}*", Offset(i128::from(access.offset)), access.stride)?;
    match access.index_kind {
        IndexKind::Value => write!(out, "%{}", access.index.0)?,
        IndexKind::Iteration => write!(out, "iteration(%{})", access.index.0)?,
    }
    if let AddressArithmetic::SignExtended { outer_offset, .. } = access.arithmetic {
        write!(out, "){}", Offset(i128::from(outer_offset)))?;
    }
    if let Some((lo, hi)) = access.count_bound {
        write!(out, ", index {lo}..{hi}")?;
    }
    if let Some(bound) = access.symbolic_bound {
        write!(out, ", {bound}")?;
    }
    Ok(())
}

fn hardware_label(out: &mut impl Write, input: &Input<'_>, addr: u64, width: Width) -> io::Result<()> {
    if let Some(label) = input.supplements.hardware.and_then(|lookup| lookup(addr, width)) {
        write!(out, " ({label})")?;
    }
    Ok(())
}

fn offset_field(out: &mut impl Write, offset: i64, width: Width) -> io::Result<()> {
    write!(out, "{}:{width}", Offset(i128::from(offset)))
}

fn relative_bytes(out: &mut impl Write, bytes: Range<i128>) -> io::Result<()> {
    write!(out, "[{}, {})", Offset(bytes.start), Offset(bytes.end))
}

fn memory_fields<W: Write, O: Copy + Into<i128>, P>(out: &mut W, input: &Input<'_>, fields: &Fields<O, P>,
    field: impl Fn(&mut W, O, Width) -> io::Result<()>,
    span: impl Fn(&mut W, Range<i128>) -> io::Result<()>,
    evidence: impl Fn(&mut W, &P) -> io::Result<()>,
) -> io::Result<()> {
    for (&(offset, width), Accesses { reads, writes }) in fields {
        write!(out, "    ")?;
        field(out, offset, width)?;
        accesses(out, input, "R", reads, &evidence)?;
        accesses(out, input, "W", writes, &evidence)?;
        writeln!(out)?;
    }
    for bytes in overlapping_fields(fields) {
        write!(out, "    coordinate overlap ")?;
        span(out, bytes)?;
        writeln!(out)?;
    }
    Ok(())
}

fn accesses<W: Write, P>(out: &mut W, input: &Input<'_>, direction: &str, sites: &Sites<P>,
    evidence: impl Fn(&mut W, &P) -> io::Result<()>,
) -> io::Result<()> {
    if let Some((&(function, site), payload)) = sites.first_key_value() {
        write!(out, " {direction}={} ({}:{}", sites.len(), Addr(function), At(site))?;
        if let Some(name) = input.supplements.names.and_then(|names| names.get(&function)) {
            write!(out, " {name:?}")?;
        }
        provenance(out, input.provenance.get(&function), site)?;
        evidence(out, payload)?;
        write!(out, ")")?;
    }
    Ok(())
}
