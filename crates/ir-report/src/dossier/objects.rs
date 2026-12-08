use super::{Input, address, analyzed_site, hex, site, write_row};
use ir_analysis::{AccessKind, Direction, Node, Origin, Strength, StridedAccess, Tag, Witnesses, globals::{Accesses, Cluster, Fields, Globals, Payload, PointerCell, Sites, overlapping_fields}, layout::{FieldAccess, FieldGroup, Layout, LayoutField, Scalar, ScalarKind}, stride::{AddressArithmetic, IndexKind, SymbolicBound}, value::Relation};
use ir_core::{
    ast::{Endian, Width},
    provenance::{Address, Site},
};
use serde_json::{Value, json};
use std::{io, ops::Range};

const ROW_LIMIT: usize = 128;
const FIELD_LIMIT: usize = 16;
const SITE_LIMIT: usize = 8;
const PAYLOAD_LIMIT: usize = 4;

// Iterate through the remaining elements to report the exact count without rendering them.
fn sample<T>(
    items: impl IntoIterator<Item = T>,
    limit: usize,
    encode: impl FnMut(T) -> Value,
) -> Value {
    let mut items = items.into_iter();
    let shown: Vec<_> = items.by_ref().take(limit).map(encode).collect();
    json!({"omitted": items.count(), "items": shown})
}

fn rows<T>(
    out: &mut impl io::Write,
    items: impl IntoIterator<Item = T>,
    mut encode: impl FnMut(T) -> Value,
) -> io::Result<Value> {
    let mut items = items.into_iter();
    let mut emitted = 0;
    for item in items.by_ref().take(ROW_LIMIT) {
        write_row(out, &encode(item))?;
        emitted += 1;
    }
    Ok(json!({"emitted": emitted, "omitted": items.count()}))
}

fn tag(tag: Tag) -> &'static str {
    match tag {
        Tag::Integer => "integer",
        Tag::Signed => "signed",
        Tag::Unsigned => "unsigned",
        Tag::Pointer => "pointer",
        Tag::Float32 => "float32",
        Tag::Float64 => "float64",
        Tag::Boolean => "boolean",
        Tag::CodePointer => "code_pointer",
    }
}

fn origin(origin: &Origin) -> Value {
    let mut row = json!({
        "function": address(origin.function),
        "site": site(origin.site),
        "pc": origin.address.map(address),
    });
    if let Some(image) = origin.image { row["image_sha1"] = image.to_string().into(); }
    row
}

fn witnesses(witnesses: &Witnesses) -> Value {
    let origins: Vec<_> = witnesses.iter().map(origin).collect();
    // The analysis retains a deterministic prefix but does not track the union's size.
    let omitted = (origins.len() < Witnesses::LIMIT).then_some(0);
    json!({"items": origins, "analysis_limit": Witnesses::LIMIT, "omitted": omitted})
}

pub(super) fn scalar(scalar: &Scalar<'_>) -> Value {
    let kind = match scalar.kind {
        ScalarKind::Unknown => "unknown",
        ScalarKind::Integer => "integer",
        ScalarKind::Signed => "signed",
        ScalarKind::Unsigned => "unsigned",
        ScalarKind::Pointer => "pointer",
        ScalarKind::CodePointer => "code_pointer",
        ScalarKind::Float32 => "float32",
        ScalarKind::Float64 => "float64",
        ScalarKind::Boolean => "boolean",
        ScalarKind::Conflict => "conflict",
    };
    let claims: Vec<_> = scalar.evidence.iter().map(|(claim, origins)| {
        json!({
            "tag": tag(claim.tag),
            "direction": match claim.direction {
                Direction::Requires => "requires",
                Direction::Produces => "produces",
            },
            "strength": match claim.strength {
                Strength::Weak => "weak",
                Strength::Strong => "strong",
            },
            "witnesses": witnesses(origins),
        })
    }).collect();
    let fact = scalar.fact.map(|fact| json!({
        "scope": "definition",
        "width_bits": fact.width().bits(),
        "unsigned_inclusive": fact.unsigned().map(|(lo, hi)| [hex(lo), hex(hi)]),
        "signed_inclusive": fact.signed(),
        "known_bits": fact.known_bits().map(|(zero, one)| json!({
            "zero": hex(zero), "one": hex(one),
        })),
    }));
    json!({
        "kind": kind,
        "width_bits": scalar.width.map(Width::bits),
        "tags": scalar.tags.iter().copied().map(tag).collect::<Vec<_>>(),
        "conflicts": scalar.conflicts().map(tag).collect::<Vec<_>>(),
        "claims": claims,
        "fact": fact,
    })
}

pub(super) fn node_view(layout: &Layout<'_>, node: Node) -> Option<Value> {
    if let Some(view) = layout.interior_view(node) {
        return Some(json!({
            "kind": "interior",
            "root_shape_id": view.root.0,
            "offset_bytes": view.offset,
        }));
    }
    layout.shape(node).map(|shape| json!({"kind": "root", "shape_id": shape.id.0}))
}

fn node_payload(layout: &Layout<'_>, node: Node) -> Value {
    json!({
        "kind": "node",
        "node": node.0,
        "scalar": layout.scalar(node).map(scalar),
        "observed_transfers": layout.transfer_uses(node).map(|(site, usage)| json!({
            "use": usage, "witness": origin(site),
        })).collect::<Vec<_>>(),
        "view": node_view(layout, node),
    })
}

fn payload(layout: &Layout<'_>, payload: &Payload) -> Value {
    match payload {
        Payload::Node(node) => node_payload(layout, *node),
        Payload::Immediate(bits) => json!({
            "kind": "immediate",
            "width_bits": bits.width().bits(),
            "unsigned_decimal": bits.to_string(),
        }),
    }
}

fn direction(kind: AccessKind) -> &'static str {
    match kind {
        AccessKind::Load => "read",
        AccessKind::Store => "write",
    }
}

fn access_kind(access: FieldAccess) -> &'static str {
    match access {
        FieldAccess::ReadOnly => "read_only",
        FieldAccess::WriteOnly => "write_only",
        FieldAccess::ReadWrite => "read_write",
    }
}

fn groups(fields: &[FieldGroup], field: impl Fn(&LayoutField) -> Value) -> Value {
    sample(fields, FIELD_LIMIT, |group| match group {
        FieldGroup::Field(f) => json!({"kind": "field", "field": field(f)}),
        FieldGroup::Overlap { bytes, fields } => json!({
            "kind": "overlap",
            "offsets_half_open": [bytes.start.to_string(), bytes.end.to_string()],
            "fields": sample(fields, FIELD_LIMIT, &field),
        }),
    })
}

fn shape_field(layout: &Layout<'_>, field: &LayoutField) -> Value {
    let evidence = |payloads: &std::collections::BTreeMap<Node, Witnesses>| {
        sample(payloads, PAYLOAD_LIMIT, |(&node, origins)| json!({
            "payload": node_payload(layout, node), "witnesses": witnesses(origins),
        }))
    };
    json!({
        "offset_bytes": field.offset,
        "width_bits": field.width.bits(),
        "access": access_kind(field.access()),
        "reads": evidence(&field.reads),
        "writes": evidence(&field.writes),
    })
}

fn at(input: &Input<'_>, (function, site): (Address, Site)) -> Value {
    json!({
        "function": address(function),
        "function_label": input.supplements.names.and_then(|names| names.get(&function)),
        "location": analyzed_site(input, function, site),
    })
}

fn sites<P>(
    input: &Input<'_>,
    sites: &Sites<P>,
    evidence: impl Fn(&P) -> Value,
) -> Value {
    sample(sites, SITE_LIMIT, |(&location, info)| json!({
        "at": at(input, location), "evidence": evidence(info),
    }))
}

fn memory_fields<O: Ord + Copy, P>(
    input: &Input<'_>,
    fields: &Fields<O, P>,
    coordinate: impl Fn(O) -> Value,
    evidence: impl Fn(&P) -> Value,
) -> Value {
    sample(fields, FIELD_LIMIT, |(&(offset, width), Accesses { reads, writes })| json!({
        "coordinate": coordinate(offset),
        "width_bits": width.bits(),
        "reads": sites(input, reads, &evidence),
        "writes": sites(input, writes, &evidence),
    }))
}

fn span(bytes: &Range<u128>) -> Value {
    // The exclusive endpoint can be 2^64 even though all addresses are representable as u64.
    json!([format!("{:#x}", bytes.start), format!("{:#x}", bytes.end)])
}

fn overlaps<O: Copy + Into<i128>, P>(fields: &Fields<O, P>) -> Value {
    sample(overlapping_fields(fields), FIELD_LIMIT, |bytes| {
        json!([bytes.start.to_string(), bytes.end.to_string()])
    })
}

fn arithmetic(form: AddressArithmetic) -> Value {
    match form {
        AddressArithmetic::Native => json!({"kind": "native_modulo"}),
        AddressArithmetic::SignExtended { word, outer_offset } => json!({
            "kind": "sign_extended_word_modulo",
            "word_bits": word.bits(),
            "outer_offset_bytes": outer_offset,
        }),
    }
}

fn index_kind(kind: IndexKind) -> &'static str {
    match kind {
        IndexKind::Value => "ssa_value",
        IndexKind::Iteration => "iteration_ordinal",
    }
}

fn symbolic_bound(bound: SymbolicBound) -> Value {
    json!({
        "relation": match bound.relation {
            Relation::Ult => "ult", Relation::Ule => "ule", Relation::Slt => "slt",
            Relation::Sle => "sle", Relation::Eq => "eq", Relation::Ne => "ne",
        },
        "rhs_value": bound.rhs.0,
    })
}

fn indexed_evidence(layout: &Layout<'_>, observation: &StridedAccess, address_width: Width,
    envelope: Option<&Range<u128>>,
) -> Value {
    json!({
        "base_node": observation.base.0,
        "constant_base": observation.constant_base.map(hex),
        "index_value": observation.index.0,
        "index_kind": index_kind(observation.index_kind),
        "index_bound_inclusive": observation.count_bound.map(|(lo, hi)| [lo, hi]),
        "symbolic_bound": observation.symbolic_bound.map(symbolic_bound),
        "field_offset_bytes": observation.field.offset,
        "arithmetic_offset_bytes": observation.offset,
        "arithmetic": arithmetic(observation.arithmetic),
        "address_width_bits": address_width.bits(),
        "byte_envelope_half_open": envelope.map(span),
        "payload": node_payload(layout, observation.payload),
    })
}

fn cluster(input: &Input<'_>, layout: &Layout<'_>, id: usize, cluster: &Cluster) -> Value {
    json!({
        "kind": "global_cluster",
        "certainty": "static",
        "scope": "connected_memory_accesses_not_object_extent",
        "cluster_id": id,
        "direct_bytes_half_open": sample(&cluster.direct_bytes, FIELD_LIMIT, span),
        "direct": memory_fields(input, &cluster.direct, |addr| json!({"address": hex(addr)}), |access| json!({
            "arithmetic_base": access.anchor.map(hex),
            "payload": payload(layout, &access.payload),
        })),
        "direct_coordinate_overlaps_half_open": overlaps(&cluster.direct),
        "strided": sample(&cluster.strided, FIELD_LIMIT, |(key, fields)| json!({
            "scope": "same_stride_zero_index_coordinates_within_one_element_not_allocation",
            "base": hex(key.base),
            "stride_bytes": key.stride,
            "coordinate_overlaps_half_open": overlaps(fields),
            "fields": memory_fields(input, fields, |offset| json!({"offset_bytes": offset}), |a| {
                indexed_evidence(layout, &a.observation, a.address_width, a.byte_envelope.as_ref())
            }),
        })),
    })
}

fn pointer_cell(
    input: &Input<'_>,
    layout: &Layout<'_>,
    addr: u64,
    width: Width,
    cell: &PointerCell,
) -> Value {
    json!({
        "kind": "pointer_cell",
        "certainty": "static",
        "scope": "loaded_pointer_uses_not_cell_mutability_or_target_address",
        "address": hex(addr),
        "width_bits": width.bits(),
        "loads": sites(input, &cell.loads, |&node| node_payload(layout, node)),
        "referent_fields": memory_fields(input, &cell.fields, |offset| json!({"offset_bytes": offset}), |p| payload(layout, p)),
        "referent_coordinate_overlaps_half_open": overlaps(&cell.fields),
        "referent_strided": sample(&cell.strided, FIELD_LIMIT, |(stride, fields)| json!({
            "stride_bytes": stride,
            "coordinate_overlaps_half_open": overlaps(fields),
            "fields": memory_fields(input, fields, |offset| json!({"offset_bytes": offset}), |access| {
                indexed_evidence(layout, &access.observation, access.address_width, None)
            }),
        })),
    })
}

fn region(input: &Input<'_>, layout: &Layout<'_>, id: usize, region: &ir_analysis::layout::Region) -> Value {
    let key = region.key;
    let function = key.function;
    json!({
        "kind": "strided_region",
        "certainty": "static",
        "scope": "indexed_accesses_not_extent_or_trip_count",
        "region_id": id,
        "function": address(function),
        "base_node": key.base.0,
        "base_view": node_view(layout, key.base),
        "constant_base": key.constant_base.map(hex),
        "stride_bytes": key.stride,
        "index_value": key.index.0,
        "index_kind": index_kind(key.index_kind),
        "field_groups": groups(&region.fields, |field| json!({
            "offset_bytes": field.offset,
            "width_bits": field.width.bits(),
            "access": access_kind(field.access()),
        })),
        "accesses": sample(&region.accesses, SITE_LIMIT, |access| {
            let observed = &input.analysis.strided[&(function, access.site)];
            // An O32 base can be an immediate in the inner 32-bit sum. The memory
            // operand, not that base, determines the width of the final addition.
            let Site::Inst(block, inst) = access.site else {
                unreachable!("indexed access must be a memory instruction")
            };
            let address_operand = &input.functions[&function].blocks[block.0 as usize].insts[inst].args[0];
            let address_width = input.analysis.ranges[&function].operand(block, address_operand)
                .map(|fact| fact.width().bits());
            json!({
                "location": analyzed_site(input, function, access.site),
                "direction": direction(access.field.access),
                "width_bits": access.field.width.bits(),
                "field_offset_bytes": access.field.offset,
                "arithmetic_offset_bytes": observed.offset,
                "arithmetic": arithmetic(access.arithmetic),
                "address_width_bits": address_width,
                "index_bound_inclusive": access.index_bound.map(|(lo, hi)| [lo, hi]),
                "symbolic_bound": access.symbolic_bound.map(symbolic_bound),
                "payload": node_payload(layout, access.payload),
            })
        }),
    })
}

pub(super) fn write(
    out: &mut impl io::Write,
    input: &Input<'_>,
    layout: &Layout<'_>,
    globals: &Globals,
) -> io::Result<()> {
    let shapes = rows(out, layout.shapes(), |shape| json!({
        "kind": "shape",
        "certainty": "candidate",
        "scope": "structural_capabilities_not_source_type_or_alias_class",
        "shape_id": shape.id.0,
        "recursive": shape.recursive,
        "field_groups": groups(&shape.fields, |field| shape_field(layout, field)),
        "regions": sample(&shape.regions, FIELD_LIMIT, |&id| json!(id)),
    }))?;
    let interiors = (0..input.analysis.types.len()).filter_map(|id| {
        layout.interior_view(Node(id)).map(|view| (id, view))
    });
    let interiors = rows(out, interiors, |(id, view)| json!({
        "kind": "interior_view",
        "certainty": "candidate",
        "scope": "structural_projection",
        "node": id,
        "root_shape_id": view.root.0,
        "offset_bytes": view.offset,
    }))?;
    let regions = rows(out, layout.regions().iter().enumerate(), |(id, item)| region(input, layout, id, item))?;
    let clusters = rows(out, globals.clusters.iter().enumerate(), |(id, item)| cluster(input, layout, id, item))?;
    let cells = rows(out, &globals.pointer_cells, |(key, item)| pointer_cell(input, layout, key.address, key.width, item))?;
    let literals = rows(out, &input.analysis.immutable_literals, |(&location, literal)| json!({
        "kind": "immutable_literal",
        "certainty": "exact_under_declared_readonly_image",
        "scope": "successful_value_of_ordered_read",
        "local_literal_pool": literal.local_pool,
        "at": at(input, location),
        "pc": literal.pc.map(address),
        "address": hex(literal.address),
        "width_bits": literal.access.width.bits(),
        "alignment_bytes": literal.access.align,
        "endian": match literal.access.endian { Endian::Little => "little", Endian::Big => "big" },
        "value": literal.value_hex(),
    }))?;
    let mmio = input.supplements.hardware.map(|mapper| {
        let touches = input.analysis.constant_accesses.iter().filter_map(|(&location, access)| {
            mapper(access.address, access.field.width).map(|label| (location, access, label))
        });
        rows(out, touches, |(location, access, label)| json!({
            "kind": "mmio_touch",
            "certainty": "exact_static_address",
            "scope": "analyzed_ir_access_not_observed_transaction",
            "at": at(input, location),
            "address": hex(access.address),
            "width_bits": access.field.width.bits(),
            "direction": direction(access.field.access),
            "address_node": access.address_node.0,
            "payload_node": access.payload.0,
            "label": label,
        }))
    }).transpose()?;
    write_row(out, &json!({
        "kind": "object_counts",
        "shape": shapes,
        "interior_view": interiors,
        "strided_region": regions,
        "global_cluster": clusters,
        "pointer_cell": cells,
        "immutable_literal": literals,
        "mmio_touch": mmio,
    }))
}
