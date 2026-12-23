//! Whole-index struct-offset census across `param_fields` and Retypd `shapes`.
//! Two strictly separate evidence lanes: never synthesize instruction sites for
//! shape-only hits, and never treat function-local shape IDs as cross-function
//! type identity.
use std::{
    collections::{BTreeMap, BTreeSet},
    io::{self, Write},
};

use serde::Serialize;

use super::{Direction, FnName, Names};
use crate::{
    AddressArithmetic, FieldGuard, FieldType, Index, Pc, ShapeField, ShapeFieldGroup, ShapeRef,
    display::Offset,
};

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FieldEvidence {
    #[default]
    All,
    Sites,
    Shapes,
}

impl FieldEvidence {
    pub(crate) fn parse(text: &str) -> Result<Self, String> {
        match text {
            "all" => Ok(Self::All),
            "sites" => Ok(Self::Sites),
            "shapes" => Ok(Self::Shapes),
            _ => Err("--evidence expects all, sites, or shapes".into()),
        }
    }

    pub(crate) fn include_sites(self) -> bool {
        matches!(self, Self::All | Self::Sites)
    }

    pub(crate) fn include_shapes(self) -> bool {
        matches!(self, Self::All | Self::Shapes)
    }
}

#[derive(Clone, Copy, Debug)]
pub(super) struct SearchOptions {
    pub(super) offset: i128,
    pub(super) width: Option<u16>,
    pub(super) direction: Direction,
    pub(super) evidence: FieldEvidence,
    pub(super) limit: Option<usize>,
    pub(super) result_offset: usize,
}

#[derive(Serialize)]
struct SiteHit {
    function: Pc,
    function_name: String,
    register: u16,
    register_name: String,
    offset: i64,
    width: u16,
    write: bool,
    site: (u32, u32),
    #[serde(skip_serializing_if = "Option::is_none")]
    source: Option<Pc>,
    arithmetic: AddressArithmetic,
    #[serde(skip_serializing_if = "Option::is_none")]
    type_hint: Option<FieldType>,
    #[serde(skip_serializing_if = "crate::is_false")]
    guarded: bool,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    guards: Vec<FieldGuard>,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    guard_text: Vec<String>,
    #[serde(skip_serializing_if = "crate::is_false")]
    partial_types: bool,
    #[serde(skip_serializing_if = "crate::is_false")]
    param_fields_truncated: bool,
}

#[derive(Serialize)]
struct ShapeRoot {
    direction: &'static str,
    register: u16,
    register_name: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    offset: Option<i64>,
}

#[derive(Serialize)]
struct ShapeHit {
    function: Pc,
    function_name: String,
    shape_id: ShapeRef,
    kind: &'static str,
    #[serde(skip_serializing_if = "Vec::is_empty")]
    roots: Vec<ShapeRoot>,
    offset: i64,
    width: u16,
    has_read: bool,
    has_write: bool,
    #[serde(skip_serializing_if = "crate::is_false")]
    recursive: bool,
    #[serde(skip_serializing_if = "crate::is_false")]
    overlap: bool,
    #[serde(skip_serializing_if = "Option::is_none")]
    overlap_bounds: Option<(i128, i128)>,
    #[serde(skip_serializing_if = "Option::is_none")]
    stride: Option<i64>,
    #[serde(skip_serializing_if = "Option::is_none")]
    arithmetic: Option<AddressArithmetic>,
    #[serde(skip_serializing_if = "Option::is_none")]
    index_bound: Option<(u64, u64)>,
    #[serde(skip_serializing_if = "crate::is_false")]
    partial_types: bool,
}

#[derive(Serialize)]
struct FieldSearchReport {
    query: &'static str,
    offset: i128,
    #[serde(skip_serializing_if = "Option::is_none")]
    width: Option<u16>,
    direction: &'static str,
    evidence: FieldEvidence,
    scope_note: &'static str,
    total_site_hits: usize,
    total_shape_hits: usize,
    result_offset: usize,
    #[serde(skip_serializing_if = "Option::is_none")]
    limit: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    next_site_offset: Option<usize>,
    #[serde(skip_serializing_if = "Option::is_none")]
    next_shape_offset: Option<usize>,
    omitted_sites: usize,
    omitted_shapes: usize,
    truncated_presentation: bool,
    partial_type_functions: usize,
    param_fields_truncated_functions: usize,
    sites: Vec<SiteHit>,
    shapes: Vec<ShapeHit>,
}

fn shape_roots(names: &Names<'_>, row: &crate::PublishedSummary) -> BTreeMap<ShapeRef, Vec<ShapeRoot>> {
    let mut roots = BTreeMap::<ShapeRef, Vec<ShapeRoot>>::new();
    for (&reg, port) in &row.local().input_types {
        if let Some(id) = port.shape {
            roots.entry(id).or_default().push(ShapeRoot {
                direction: "input",
                register: reg,
                register_name: names.register(reg).to_string(),
                offset: port.offset,
            });
        }
    }
    for (&reg, port) in &row.local().output_types {
        if let Some(id) = port.shape {
            roots.entry(id).or_default().push(ShapeRoot {
                direction: "output",
                register: reg,
                register_name: names.register(reg).to_string(),
                offset: port.offset,
            });
        }
    }
    roots
}

fn field_matches_direction(direction: Direction, has_read: bool, has_write: bool) -> bool {
    match direction {
        Direction::Any => has_read || has_write,
        Direction::Reads => has_read,
        Direction::Writes => has_write,
    }
}

#[allow(clippy::too_many_arguments)]
fn collect_shape_field(
    out: &mut Vec<ShapeHit>,
    row: &crate::PublishedSummary,
    shape_id: ShapeRef,
    recursive: bool,
    roots: &BTreeMap<ShapeRef, Vec<ShapeRoot>>,
    field: &ShapeField,
    overlap: bool,
    overlap_bounds: Option<(i128, i128)>,
    opts: SearchOptions,
) {
    let has_read = !field.reads.is_empty();
    let has_write = !field.writes.is_empty();
    if i128::from(field.offset) != opts.offset
        || opts.width.is_some_and(|w| field.width != w)
        || !field_matches_direction(opts.direction, has_read, has_write)
    {
        return;
    }
    let shape_roots = roots
        .get(&shape_id)
        .map(|items| {
            items
                .iter()
                .map(|r| ShapeRoot {
                    direction: r.direction,
                    register: r.register,
                    register_name: r.register_name.clone(),
                    offset: r.offset,
                })
                .collect()
        })
        .unwrap_or_default();
    out.push(ShapeHit {
        function: row.entry,
        function_name: row.name.clone(),
        shape_id,
        kind: if overlap { "overlap_field" } else { "field" },
        roots: shape_roots,
        offset: field.offset,
        width: field.width,
        has_read,
        has_write,
        recursive,
        overlap,
        overlap_bounds,
        stride: None,
        arithmetic: None,
        index_bound: None,
        partial_types: row.local().partial_types,
    });
}

fn paginate<T>(mut items: Vec<T>, offset: usize, limit: Option<usize>) -> (Vec<T>, usize, Option<usize>) {
    let total = items.len();
    if offset >= total {
        return (Vec::new(), total, None);
    }
    let mut sliced = items.split_off(offset);
    if let Some(cap) = limit {
        sliced.truncate(cap);
    }
    let end = offset.saturating_add(sliced.len());
    let next_offset = (limit != Some(0) && end < total).then_some(end);
    let omitted = total.saturating_sub(sliced.len());
    (sliced, omitted, next_offset)
}

pub(super) fn render(
    index: &Index,
    names: &Names<'_>,
    opts: SearchOptions,
    json: bool,
    out: &mut impl Write,
) -> io::Result<()> {
    let mut functions: Vec<_> = index.functions.iter().collect();
    functions.sort_unstable_by_key(|f| f.entry);
    let partial_type_functions = functions.iter().filter(|f| f.local().partial_types).count();
    let param_fields_truncated_functions = functions
        .iter()
        .filter(|f| f.local().param_fields_truncated)
        .count();

    let mut sites = Vec::new();
    let mut shapes = Vec::new();
    let mut site_functions = BTreeSet::new();
    let mut shape_functions = BTreeSet::new();

    for f in functions {
        if opts.evidence.include_sites() {
            let mut matching: Vec<_> = f
                .local()
                .param_fields
                .iter()
                .filter(|p| {
                    i128::from(p.offset) == opts.offset
                        && opts.width.is_none_or(|w| p.width == w)
                        && opts.direction.accepts(p.write)
                })
                .collect();
            matching.sort_unstable_by_key(|p| (p.register, p.offset, p.width, p.write, p.site));
            for p in matching {
                site_functions.insert(f.entry);
                let guard_text = p
                    .guards
                    .iter()
                    .map(|g| {
                        format!(
                            "{}:{}{}{:#x}",
                            names.register(g.register),
                            g.width,
                            if g.equal { "==" } else { "!=" },
                            g.value
                        )
                    })
                    .collect();
                sites.push(SiteHit {
                    function: f.entry,
                    function_name: f.name.clone(),
                    register: p.register,
                    register_name: names.register(p.register).to_string(),
                    offset: p.offset,
                    width: p.width,
                    write: p.write,
                    site: p.site,
                    source: p.source,
                    arithmetic: p.arithmetic,
                    type_hint: p.type_hint,
                    guarded: p.guarded,
                    guards: p.guards.clone(),
                    guard_text,
                    partial_types: f.local().partial_types,
                    param_fields_truncated: f.local().param_fields_truncated,
                });
            }
        }
        if opts.evidence.include_shapes() {
            let roots = shape_roots(names, f);
            for (idx, shape) in f.local().shapes.iter().enumerate() {
                let shape_id = ShapeRef(idx as u32);
                let before = shapes.len();
                for group in &shape.fields {
                    match group {
                        ShapeFieldGroup::Field(field) => collect_shape_field(
                            &mut shapes,
                            f,
                            shape_id,
                            shape.recursive,
                            &roots,
                            field,
                            false,
                            None,
                            opts,
                        ),
                        ShapeFieldGroup::Overlap { fields } => {
                            let bounds = ShapeFieldGroup::overlap_bounds(fields);
                            for field in fields {
                                collect_shape_field(
                                    &mut shapes,
                                    f,
                                    shape_id,
                                    shape.recursive,
                                    &roots,
                                    field,
                                    true,
                                    bounds,
                                    opts,
                                );
                            }
                        }
                    }
                }
                for region in &shape.regions {
                    if i128::from(region.offset) == opts.offset
                        && opts.width.is_none_or(|w| region.width == w)
                        && opts.direction.accepts(region.write)
                    {
                        let r = roots
                            .get(&shape_id)
                            .map(|items| {
                                items
                                    .iter()
                                    .map(|r| ShapeRoot {
                                        direction: r.direction,
                                        register: r.register,
                                        register_name: r.register_name.clone(),
                                        offset: r.offset,
                                    })
                                    .collect()
                            })
                            .unwrap_or_default();
                        shapes.push(ShapeHit {
                            function: f.entry,
                            function_name: f.name.clone(),
                            shape_id,
                            kind: "strided_region",
                            roots: r,
                            offset: region.offset,
                            width: region.width,
                            has_read: !region.write,
                            has_write: region.write,
                            recursive: shape.recursive,
                            overlap: false,
                            overlap_bounds: None,
                            stride: Some(region.stride),
                            arithmetic: (region.arithmetic != AddressArithmetic::Native).then_some(region.arithmetic),
                            index_bound: region.index_bound,
                            partial_types: f.local().partial_types,
                        });
                    }
                }
                if shapes.len() > before {
                    shape_functions.insert(f.entry);
                }
            }
        }
    }

    let total_site_hits = sites.len();
    let total_shape_hits = shapes.len();
    let limit = if json { Some(opts.limit.unwrap_or(100)) } else { opts.limit };
    let (sites, omitted_sites, next_site_offset) = paginate(sites, opts.result_offset, limit);
    let (shapes, omitted_shapes, next_shape_offset) = paginate(shapes, opts.result_offset, limit);
    let more_sites = opts.result_offset.saturating_add(sites.len()) < total_site_hits;
    let more_shapes = opts.result_offset.saturating_add(shapes.len()) < total_shape_hits;
    let truncated_presentation = more_sites || more_shapes;

    let report = FieldSearchReport {
        query: "field-search",
        offset: opts.offset,
        width: opts.width,
        direction: match opts.direction {
            Direction::Any => "any",
            Direction::Reads => "reads",
            Direction::Writes => "writes",
        },
        evidence: opts.evidence,
        scope_note: "Two separate evidence lanes (parameter-relative sites vs. Retypd shape capabilities). Shape IDs are function-local; matching offsets across functions do not prove cross-function type identity. Missing hits do not prove absence (e.g., post-open-call origin loss or partial_types).",
        total_site_hits,
        total_shape_hits,
        result_offset: opts.result_offset,
        limit,
        next_site_offset,
        next_shape_offset,
        omitted_sites,
        omitted_shapes,
        truncated_presentation,
        partial_type_functions,
        param_fields_truncated_functions,
        sites,
        shapes,
    };

    if json {
        crate::display::write_address_json(out, &report)?;
        return writeln!(out);
    }

    write!(out, "Field search offset={}", Offset(report.offset))?;
    if let Some(w) = report.width {
        write!(out, " width={w}b")?;
    }
    writeln!(out, " ({}):", opts.direction.description())?;
    writeln!(
        out,
        "  Evidence scope: {} (shape IDs are function-local; offset matches do not prove cross-function type identity)",
        match opts.evidence {
            FieldEvidence::All => "sites + shapes (separate lanes)",
            FieldEvidence::Sites => "sites only",
            FieldEvidence::Shapes => "shapes only",
        }
    )?;
    if partial_type_functions != 0 || param_fields_truncated_functions != 0 {
        writeln!(
            out,
            "  Incomplete inventory: {partial_type_functions} functions with partial_types; {param_fields_truncated_functions} functions with truncated param_fields (post-open-call origin loss may also omit sites)"
        )?;
    }

    if opts.evidence.include_sites() {
        writeln!(
            out,
            "Parameter-relative sites ({total_site_hits} total across {} function(s)):",
            site_functions.len()
        )?;
        for hit in &report.sites {
            let label = FnName(names, names.callee_view().get(hit.function), hit.function);
            write!(
                out,
                "  {label} {}:{} (r{}) {} {}b {} bb{}:{}",
                hit.register_name,
                Offset(i128::from(hit.offset)),
                hit.register,
                hit.width,
                if hit.write { "write" } else { "read" },
                hit.function,
                hit.site.0,
                hit.site.1
            )?;
            if let Some(pc) = hit.source {
                write!(out, " at {pc}")?;
            }
            if let Some(ty) = hit.type_hint {
                write!(out, " Retypd:{}", ty.label())?;
            }
            if let AddressArithmetic::SignExtended { word, outer_offset } = hit.arithmetic {
                write!(out, " arithmetic=sext_word:{}:{outer_offset}", word.bits())?;
            }
            if hit.guarded {
                write!(out, " [guarded-effects]")?;
            }
            for g in &hit.guard_text {
                write!(out, " if {g}")?;
            }
            if hit.partial_types {
                write!(out, " [partial-types]")?;
            }
            if hit.param_fields_truncated {
                write!(out, " [param-fields-truncated]")?;
            }
            writeln!(out)?;
        }
        if omitted_sites != 0 {
            writeln!(
                out,
                "  … {omitted_sites} site hit(s) omitted (adjust --limit / --result-offset)"
            )?;
        }
    }

    if opts.evidence.include_shapes() {
        writeln!(
            out,
            "Retypd shape capabilities ({total_shape_hits} total across {} function(s); NO instruction site synthesized):",
            shape_functions.len()
        )?;
        for hit in &report.shapes {
            let label = FnName(names, names.callee_view().get(hit.function), hit.function);
            let rw = match (hit.has_read, hit.has_write) {
                (true, true) => "rw",
                (true, false) => "read",
                (false, true) => "write",
                (false, false) => "none",
            };
            write!(
                out,
                "  {label} local S{} ({}) {} {}b {rw}",
                hit.shape_id.0,
                hit.kind,
                Offset(i128::from(hit.offset)),
                hit.width
            )?;
            if !hit.roots.is_empty() {
                write!(out, " roots=[")?;
                for (i, r) in hit.roots.iter().enumerate() {
                    if i != 0 {
                        write!(out, ", ")?;
                    }
                    write!(out, "{}:{}", r.direction, r.register_name)?;
                    if let Some(off) = r.offset {
                        write!(out, "+{}", Offset(i128::from(off)))?;
                    }
                }
                write!(out, "]")?;
            }
            if hit.recursive {
                write!(out, " [recursive]")?;
            }
            if let Some((lo, hi)) = hit.overlap_bounds {
                write!(out, " [overlap {}..{}]", Offset(lo), Offset(hi))?;
            }
            if let Some(stride) = hit.stride {
                write!(out, " [stride={stride}]")?;
                if let Some(AddressArithmetic::SignExtended { word, outer_offset }) = hit.arithmetic {
                    write!(out, " arithmetic=sext_word:{}:{outer_offset}", word.bits())?;
                }
                if let Some((lo, hi)) = hit.index_bound {
                    write!(out, " [index={lo}..={hi}]")?;
                }
            }
            if hit.partial_types {
                write!(out, " [partial-types]")?;
            }
            writeln!(out)?;
        }
        if omitted_shapes != 0 {
            writeln!(
                out,
                "  … {omitted_shapes} shape hit(s) omitted (adjust --limit / --result-offset)"
            )?;
        }
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{
        Header, ObjectName, ObjectProvenance, ParamField, PortType, PublishedSummary,
        SemanticContract, Shape, ShapeField, ShapeFieldGroup, ShapeRef, IndirectRecord,
        SiteKind, Completeness, DispatchSlot,
    };

    #[test]
    fn field_search_keeps_sites_and_shapes_separate_without_synthesizing_sites() -> Result<(), String> {
        let mut f1 = PublishedSummary::fixture();
        f1.edit_identity().entry = Pc(0, 0x1000);
        f1.edit_identity().name = "site_fn".into();
        f1.edit_local().inputs = vec![1, 2];
        f1.edit_local().param_fields = vec![ParamField {
            site: (0, 3),
            register: 1,
            offset: 0x20,
            arithmetic: AddressArithmetic::Native,
            width: 8,
            write: true,
            source: Some(Pc(0, 0x1010)),
            type_hint: None,
            guarded: false,
            guards: Vec::new(),
        }];
        let mut f2 = PublishedSummary::fixture();
        f2.edit_identity().entry = Pc(0, 0x2000);
        f2.edit_identity().name = "shape_only_fn".into();
        f2.edit_local().inputs = vec![1];
        f2.edit_local().input_types.insert(1, PortType { shape: Some(ShapeRef(0)), ..Default::default() });
        f2.edit_local().shapes = vec![Shape {
            recursive: true,
            fields: vec![ShapeFieldGroup::Field(ShapeField {
                offset: 0x20,
                width: 8,
                reads: Vec::new(),
                writes: vec![PortType::default()],
            })],
            regions: Vec::new(),
        }];
        f2.edit_local().partial_types = true;
        let index = Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"a".repeat(40), "x86", "win64", Default::default()),
                ..Header::default()
            },
            functions: vec![f1, f2],
            ..Index::default()
        };
        let mut out = Vec::new();
        let q = crate::QueryRequest::FieldSearch {
            offset: "+0x20".into(),
            width: Some(8),
            reads_only: false,
            writes_only: true,
            evidence: Some("all".into()),
            limit: None,
            result_offset: None,
        }.validate()?;
        let mut session = crate::WorkspaceSession::from_index(index);
        session.execute(&q, true, &mut out)?;
        let json: serde_json::Value = serde_json::from_slice(&out).expect("json");
        assert_eq!(json["total_site_hits"], 1);
        assert_eq!(json["total_shape_hits"], 1);
        assert_eq!(json["partial_type_functions"], 1);
        assert_eq!(json["sites"][0]["register_name"], "rcx");
        assert_eq!(json["shapes"][0]["function_name"], "shape_only_fn");
        assert!(json["shapes"][0].get("site").is_none(), "must never synthesize instruction sites");
        Ok(())
    }

    #[test]
    fn register_selectors_support_arch_names_cpp_scope_and_actionable_errors() -> Result<(), String> {
        let mut f = PublishedSummary::fixture();
        f.edit_identity().entry = Pc(0, 0x1000);
        f.edit_identity().name = "ns::Widget::tick".into();
        f.edit_local().inputs = vec![1, 2];
        f.edit_local().param_fields = vec![ParamField {
            site: (0, 1),
            register: 1,
            offset: 0x18,
            arithmetic: AddressArithmetic::Native,
            width: 32,
            write: true,
            source: Some(Pc(0, 0x1004)),
            type_hint: None,
            guarded: false,
            guards: Vec::new(),
        }];
        let index = Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"b".repeat(40), "x86", "win64", Default::default()),
                ..Header::default()
            },
            functions: vec![f],
            ..Index::default()
        };
        let mut session = crate::WorkspaceSession::from_index(index);
        let mut ok_out = Vec::new();
        let q = crate::QueryRequest::FieldAccesses {
            selector: "ns::Widget::tick:rcx".into(),
            offset: Some("+0x18".into()),
            reads_only: false,
            writes_only: true,
        }.validate()?;
        session.execute(&q, true, &mut ok_out)?;
        let parsed: serde_json::Value = serde_json::from_slice(&ok_out).expect("json");
        assert_eq!(parsed["accesses"].as_array().map(Vec::len), Some(1));

        let mut err_out = Vec::new();
        let bad = crate::QueryRequest::FieldAccesses {
            selector: "0x1000/ctx0:r8".into(),
            offset: None,
            reads_only: false,
            writes_only: false,
        }.validate()?;
        let err = session.execute(&bad, false, &mut err_out).expect_err("r8 is not an input");
        assert!(err.contains("r1 (rcx)") && err.contains("r2 (rdx)"), "{err}");

        let (head, suffix) = super::super::split_register_suffix("ns::Widget::tick");
        assert_eq!((head, suffix), ("ns::Widget::tick", None));
        let idx = crate::Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"b".repeat(40), "x86", "win64", Default::default()),
                ..Header::default()
            },
            ..Index::default()
        };
        assert_eq!(super::super::parse_register_subject(&idx, "fn:rax")?, ("fn:rax", None));
        assert_eq!(super::super::parse_register_subject(&idx, "global:r0")?, ("global:r0", None));

        assert!(crate::QueryRequest::from_allowlisted_with_filters(
            "--open-breakdown", None, false, false, false, false, false, false, false,
            None, None, None, None, None, None, Some(2), None, Some(3), false,
        ).is_err());
        let ob = crate::QueryRequest::from_allowlisted_with_filters(
            "--open-breakdown", None, false, false, false, false, false, false, false,
            None, None, None, None, None, None, Some(2), None, None, false,
        )?;
        assert_eq!(ob, crate::QueryRequest::OpenBreakdown { by_loss: false, witness_limit: Some(2) });
        assert!(crate::QueryRequest::from_allowlisted_with_filters(
            "--field-search", Some("+0x20".into()), false, false, false, false, false, false, false,
            None, Some("+0x99".into()), None, None, None, None, None, None, None, false,
        ).is_err());
        Ok(())
    }

    #[test]
    fn table_entries_and_indirect_site_filters_keep_authority_separate() -> Result<(), String> {
        let mut method = PublishedSummary::fixture();
        method.edit_identity().entry = Pc(0, 0x5000);
        method.edit_identity().name = "PlayLayer::destroy".into();
        method.edit_joined().method_slots = vec![(0x9000, 2)];

        let mut caller = PublishedSummary::fixture();
        caller.edit_identity().entry = Pc(0, 0x6000);
        caller.edit_identity().name = "caller".into();
        caller.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();
        let mut open_site = IndirectRecord {
            block: Some(1),
            source: Some(Pc(0, 0x6010)),
            kind: SiteKind::ComputedCall,
            origin: crate::SiteOrigin::Field,
            completeness: Completeness::Open,
            location: None,
            reason: None,
            targets: Vec::new(),
            evidence: crate::IndirectEvidence::default(),
        };
        open_site.evidence.slot = Some(DispatchSlot { offset: 0x10, vptr: Some(0) });
        caller.edit_joined().indirect_sites = Some(vec![open_site]);

        let index = Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"c".repeat(40), "x86", "win64", Default::default()),
                ..Header::default()
            },
            functions: vec![method, caller],
            objects: vec![
                ObjectName { base: 0x8ff8, size: 0, name: "WrongPrev".into(), provenance: Some(ObjectProvenance::Rtti) },
                ObjectName { base: 0x9000, size: 0, name: "PlayLayer".into(), provenance: Some(ObjectProvenance::Rtti) },
            ],
            ..Index::default()
        };
        let mut session = crate::WorkspaceSession::from_index(index);

        let mut tbl_out = Vec::new();
        let q = crate::QueryRequest::TableEntries {
            selector: "0x9000".into(), limit: Some(10), result_offset: Some(0), witness_limit: Some(5),
        }.validate()?;
        session.execute(&q, true, &mut tbl_out)?;
        let tbl: serde_json::Value = serde_json::from_slice(&tbl_out).expect("json");
        assert_eq!(tbl["total_entries"], 1);
        assert_eq!(tbl["entries"][0]["slot_index"], 2);
        assert_eq!(tbl["entries"][0]["byte_offset"], 0x10);
        assert_eq!(tbl["entries"][0]["labels"].as_array().map(Vec::len), Some(1));
        assert_eq!(tbl["entries"][0]["labels"][0]["name"], "PlayLayer");

        let mut site_out = Vec::new();
        let q = crate::QueryRequest::IndirectSites {
            selector: None, open_only: true, slot: Some("+0x10".into()), vptr: Some("+0x0".into()),
            limit: Some(5), result_offset: Some(0), witness_limit: Some(3),
        }.validate()?;
        session.execute(&q, true, &mut site_out)?;
        let sites: serde_json::Value = serde_json::from_slice(&site_out).expect("json");
        assert_eq!(sites["total_sites"], 1);
        assert_eq!(sites["sites"][0]["slot"]["offset"], 0x10);

        let mut xref_out = Vec::new();
        let q = crate::QueryRequest::Xrefs {
            selector: "PlayLayer::destroy".into(), exact_only: false, witness_limit: Some(5),
        }.validate()?;
        session.execute(&q, true, &mut xref_out)?;
        let xref: serde_json::Value = serde_json::from_slice(&xref_out).expect("json");
        assert_eq!(xref["table_memberships"].as_array().map(Vec::len), Some(1));
        assert_eq!(xref["compatible_open_sites"].as_array().map(Vec::len), Some(1));
        Ok(())
    }

    #[test]
    fn sol_a_checkpoint_regressions() -> Result<(), Box<dyn std::error::Error>> {
        // 1. --limit is separate from witness flags on paged queries.
        crate::driver::IndexOptions::peel_query("x", ["--field-search", "+0x20", "--limit", "10"].map(str::to_owned))?;
        crate::driver::IndexOptions::peel_query("x", ["--indirect-sites", "--limit", "10", "--all-witnesses"].map(str::to_owned))?;

        let mut method = PublishedSummary::fixture();
        method.edit_identity().entry = Pc(0, 0x5000);
        method.edit_identity().name = "PlayLayer::vmethod".into();
        method.edit_joined().method_slots = vec![(0x9000, 2)];
        method.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();

        let mut hex_named = PublishedSummary::fixture();
        hex_named.edit_identity().entry = Pc(0, 0x7000);
        hex_named.edit_identity().name = "123abc".into();
        hex_named.edit_local().inputs = vec![1];
        hex_named.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();

        let mut caller = PublishedSummary::fixture();
        caller.edit_identity().entry = Pc(0, 0x6000);
        caller.edit_identity().name = "caller".into();
        caller.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();

        // Site with mixed target support (boot_memory premise tested on MappedBoot below).
        let mut mixed_site = IndirectRecord {
            block: Some(1),
            source: Some(Pc(0, 0x6010)),
            kind: SiteKind::ComputedCall,
            origin: crate::SiteOrigin::TableRun,
            completeness: Completeness::Exhaustive,
            location: Some(0x9000),
            reason: None,
            targets: vec![Pc(0, 0x5000), Pc(0, 0x7000)],
            evidence: crate::IndirectEvidence::default(),
        };
        mixed_site.evidence.derivation = Some(crate::TargetDerivation::Subset(vec![Pc(0, 0x5000)]));

        // Open site with negative vptr offset.
        let mut open_neg = IndirectRecord {
            block: Some(2),
            source: Some(Pc(0, 0x6020)),
            kind: SiteKind::ComputedCall,
            origin: crate::SiteOrigin::Field,
            completeness: Completeness::Open,
            location: None,
            reason: None,
            targets: Vec::new(),
            evidence: crate::IndirectEvidence::default(),
        };
        open_neg.evidence.slot = Some(DispatchSlot { offset: 0x10, vptr: Some(-0x10) });

        // Corroborated writer-backed placement at slot index >= 512, absent from slot_inventory.
        let mut high_slot = IndirectRecord {
            block: Some(3),
            source: Some(Pc(0, 0x6030)),
            kind: SiteKind::ComputedCall,
            origin: crate::SiteOrigin::Field,
            completeness: Completeness::Corroborated,
            location: Some(0x9100),
            reason: None,
            targets: vec![Pc(0, 0x5000)],
            evidence: crate::IndirectEvidence::default(),
        };
        high_slot.evidence.slot = Some(DispatchSlot { offset: 520 * 8, vptr: Some(0) });
        high_slot.evidence.conditions.open_call_preservation = true;
        high_slot.evidence.writers.push(crate::FieldWriter {
            function: Pc(0, 0x6000),
            source: Some(Pc(0, 0x6034)),
            block: 3,
            instruction: 1,
            base: 0x9100 + 520 * 8,
            stride: 0,
            count: Some(1),
            parameter: None,
            target: Pc(0, 0x5000),
            conditions: crate::CodePtrConditions { open_call_preservation: true, ..Default::default() },
        });

        caller.edit_joined().indirect_sites = Some(vec![mixed_site, open_neg, high_slot]);

        let index = Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"d".repeat(40), "x86", "win64", Default::default()),
                ..Header::default()
            },
            functions: vec![method, hex_named, caller],
            objects: vec![
                ObjectName { base: 0x9000, size: 0, name: "Line\nLabel".into(), provenance: Some(ObjectProvenance::Rtti) },
                ObjectName { base: 0xa000, size: 8, name: "arena:rcx".into(), provenance: None },
            ],
            ..Index::default()
        };

        // 2. Public Index::query("--field-search", Some("+0x20"), ...) parses the positional arg.
        let mut out = Vec::new();
        index.query("--field-search", Some("+0x20"), &mut out)?;
        assert!(String::from_utf8(out)?.contains("Field search offset=+0x20"));

        // 3. global:arena:rcx bypasses register parsing; fn:123abc:rcx resolves exact name, not address.
        let (subj, reg) = crate::query::parse_register_subject(&index, "global:arena:rcx")?;
        assert_eq!((subj, reg), ("global:arena:rcx", None));
        let dir = tempfile::tempdir()?;
        let (archive, cache) = (dir.path().join("idx"), dir.path().join("qidx"));
        index.write(std::fs::File::create(&archive)?)?;
        crate::WorkspaceSession::write_query_cache(&archive, &cache)?;
        for mut session in [crate::WorkspaceSession::open(&archive)?, crate::WorkspaceSession::open_with_cache(&archive, &cache)?] {
            let mut dep_out = Vec::new();
            session.query("--field-deps", Some("fn:123abc:rcx"), &mut dep_out)?;
            let err = session.query("--field-deps", Some("fn:123abc:rdx"), &mut Vec::new()).expect_err("rdx missing on QIDX too");
            assert!(err.contains("Unknown input register \"rdx\""), "{err}");
        }

        // 4. Target authority, boot_memory, limit=0 cursor, and nested witness truncation in indirect-sites JSON.
        let mut session = crate::WorkspaceSession::from_index(index);
        let q = crate::QueryRequest::IndirectSites {
            selector: None, open_only: false, slot: None, vptr: None, limit: Some(0), result_offset: Some(0), witness_limit: Some(1),
        }.validate()?;
        let mut zero_out = Vec::new();
        session.execute(&q, true, &mut zero_out)?;
        let zero: serde_json::Value = serde_json::from_slice(&zero_out)?;
        assert_eq!(zero["total_sites"], 3);
        assert!(zero.get("next_offset").is_none());
        assert_eq!(zero["truncated_presentation"], true);

        let q_all = crate::QueryRequest::IndirectSites {
            selector: Some("caller".into()), open_only: false, slot: None, vptr: None, limit: Some(10), result_offset: Some(0), witness_limit: Some(1),
        }.validate()?;
        let mut sites_out = Vec::new();
        session.execute(&q_all, true, &mut sites_out)?;
        let sites: serde_json::Value = serde_json::from_slice(&sites_out)?;
        assert_eq!(sites["truncated_presentation"], true);
        let mixed = &sites["sites"][0];
        assert_eq!(mixed["omitted_targets"], 1);
        assert_eq!(mixed["target_support"][0]["statically_supported"], true);
        assert_eq!(mixed["derivation_kind"], "subset");
        assert!(mixed.get("derivation").is_none());

        let q_full = crate::QueryRequest::IndirectSites {
            selector: Some("caller".into()), open_only: false, slot: None, vptr: None, limit: Some(10), result_offset: Some(0), witness_limit: Some(5),
        }.validate()?;
        let mut full_out = Vec::new();
        session.execute(&q_full, true, &mut full_out)?;
        let full: serde_json::Value = serde_json::from_slice(&full_out)?;
        assert_eq!(full["truncated_presentation"], false);
        assert_eq!(full["sites"][0]["target_support"][0]["statically_supported"], true);
        assert_eq!(full["sites"][0]["target_support"][1]["statically_supported"], false);

        // 4b. boot_memory premise serialized in indirect-sites JSON for a MappedBoot index.
        let mut boot_fn = PublishedSummary::fixture();
        boot_fn.edit_identity().entry = Pc(0, 0xffff_ffff_8000_1000);
        boot_fn.edit_identity().name = "boot_fn".into();
        let mut boot_site = IndirectRecord {
            block: Some(0),
            source: Some(Pc(0, 0xffff_ffff_8000_1008)),
            kind: SiteKind::ComputedCall,
            origin: crate::SiteOrigin::Constant,
            completeness: Completeness::Corroborated,
            location: None,
            reason: None,
            targets: vec![Pc(0, 0xffff_ffff_8000_2000)],
            evidence: crate::IndirectEvidence::default(),
        };
        boot_site.evidence.boot_memory = Some(crate::BootMemory::ImmutablePayload);
        boot_site.evidence.slot = Some(DispatchSlot { offset: 8, vptr: Some(0) });
        boot_site.evidence.writers.push(crate::FieldWriter {
            function: Pc(0, 0xffff_ffff_8000_1000),
            source: Some(Pc(0, 0xffff_ffff_8000_1004)),
            block: 0,
            instruction: 0,
            base: 0xffff_ffff_8000_9008,
            stride: 0,
            count: Some(1),
            parameter: None,
            target: Pc(0, 0xffff_ffff_8000_2000),
            conditions: Default::default(),
        });
        boot_fn.edit_joined().indirect_sites = Some(vec![boot_site]);
        let boot_idx = Index {
            header: Header {
                semantic_contract: SemanticContract::new(
                    &"e".repeat(40),
                    "mips",
                    arch_common::abi::O32.name,
                    crate::ImagePlacement::MappedBoot { entry: 0xffff_ffff_8000_1000, memory: crate::BootMemory::ImmutablePayload },
                ),
                ..Header::default()
            },
            functions: vec![boot_fn],
            ..Index::default()
        };
        let mut boot_session = crate::WorkspaceSession::from_index(boot_idx);
        let mut boot_out = Vec::new();
        let q_boot = crate::QueryRequest::IndirectSites {
            selector: None, open_only: false, slot: None, vptr: None, limit: Some(5), result_offset: Some(0), witness_limit: Some(5),
        }.validate()?;
        boot_session.execute(&q_boot, true, &mut boot_out)?;
        let boot_json: serde_json::Value = serde_json::from_slice(&boot_out)?;
        assert_eq!(boot_json["sites"][0]["boot_memory"]["policy"], "immutable_payload");
        // Placement keeps byte offset + boot_memory without dividing O32 by 4.
        let mut boot_xref = Vec::new();
        let q_bx = crate::QueryRequest::Xrefs { selector: "0xffffffff80002000".into(), exact_only: false, witness_limit: Some(5) }.validate()?;
        boot_session.execute(&q_bx, true, &mut boot_xref)?;
        let bx: serde_json::Value = serde_json::from_slice(&boot_xref)?;
        assert_eq!(bx["corroborated_placements"][0]["slot_offset"], 8);
        assert!(bx["corroborated_placements"][0].get("slot_index").is_none());
        assert_eq!(bx["corroborated_placements"][0]["boot_memory"]["policy"], "immutable_payload");
        let mut boot_xref_text = Vec::new();
        boot_session.execute(&q_bx, false, &mut boot_xref_text)?;
        let bxt = String::from_utf8(boot_xref_text)?;
        assert!(bxt.contains("boot_memory=ImmutablePayload") && !bxt.contains("slot["), "{bxt}");

        // 5. Bare PC --xrefs shows table nav with target context, byte offset (+0x1040) without invented slot[520],
        // negative vptr Offset, escaped label, and count at witness_limit=0.
        let q_xref = crate::QueryRequest::Xrefs { selector: "0x5000".into(), exact_only: false, witness_limit: Some(0) }.validate()?;
        let mut xref_text = Vec::new();
        session.execute(&q_xref, false, &mut xref_text)?;
        let text = String::from_utf8(xref_text)?;
        assert!(text.contains(r#""Line\nLabel""#), "{text}");
        assert!(text.contains("-> 0x5000/ctx0"), "{text}");
        assert!(text.contains("(+0x1040)") && !text.contains("slot[520]"), "{text}");
        assert!(text.contains("1 compatible open site(s)"), "{text}");

        let q_xref_open = crate::QueryRequest::Xrefs { selector: "0x5000".into(), exact_only: false, witness_limit: Some(5) }.validate()?;
        let mut open_text = Vec::new();
        session.execute(&q_xref_open, false, &mut open_text)?;
        let open = String::from_utf8(open_text)?;
        assert!(open.contains("vptr=-0x10"), "{open}");

        // 6. Table entries escapes newline-bearing labels and omits next_offset on limit=0.
        let q_tbl = crate::QueryRequest::TableEntries {
            selector: "0x9000".into(), limit: Some(10), result_offset: Some(0), witness_limit: Some(5),
        }.validate()?;
        let mut tbl_text = Vec::new();
        session.execute(&q_tbl, false, &mut tbl_text)?;
        assert!(String::from_utf8(tbl_text)?.contains(r#""Line\nLabel""#));

        // 7. Overlay-only aliases resolve cleanly when qualified with @PC/ctx in dependency selectors.
        let mut overlay = crate::overlay::Overlay::new(&"d".repeat(40))?;
        overlay.functions.insert("0x5000/ctx0".into(), crate::overlay::FunctionNote {
            name: Some(crate::overlay::Stamped::new("shared".into(), crate::overlay::OverlayProvenance::Analyst)),
            ..Default::default()
        });
        overlay.functions.insert("0x7000/ctx0".into(), crate::overlay::FunctionNote {
            name: Some(crate::overlay::Stamped::new("shared".into(), crate::overlay::OverlayProvenance::Analyst)),
            ..Default::default()
        });
        let q_dep_ambig = crate::QueryRequest::FieldDeps {
            selector: "fn:shared:rcx".into(), offset: None, direction: None, effect: None, hops: None,
        }.validate()?;
        let err = session.execute_bound(&q_dep_ambig, crate::QueryPresentation { overlay: Some(&overlay), ..Default::default() }, Vec::new())
            .expect_err("ambiguous overlay alias");
        assert!(err.contains("ambiguous"), "{err}");
        let q_dep_qual = crate::QueryRequest::FieldDeps {
            selector: "fn:shared@0x7000/ctx0:rcx".into(), offset: None, direction: None, effect: None, hops: None,
        }.validate()?;
        session.execute_bound(&q_dep_qual, crate::QueryPresentation { overlay: Some(&overlay), ..Default::default() }, Vec::new())?;

        // 8. Bare explicit PC beats a misleading overlay label (0x7000/ctx0 labeled "0x5000/ctx0").
        overlay.functions.insert("0x7000/ctx0".into(), crate::overlay::FunctionNote {
            name: Some(crate::overlay::Stamped::new("0x5000/ctx0".into(), crate::overlay::OverlayProvenance::Analyst)),
            ..Default::default()
        });
        let q_bare = crate::QueryRequest::FieldDeps {
            selector: "fn:0x5000/ctx0:rcx".into(), offset: None, direction: None, effect: None, hops: None,
        }.validate()?;
        let bare_err = session.execute_bound(&q_bare, crate::QueryPresentation { overlay: Some(&overlay), ..Default::default() }, Vec::new())
            .expect_err("0x5000/ctx0 has no rcx input, must not select 0x7000/ctx0");
        assert!(bare_err.contains("0x5000/ctx0"), "{bare_err}");
        Ok(())
    }

    #[test]
    fn unretained_table_placements_stay_separate_from_slot_inventory() -> Result<(), Box<dyn std::error::Error>> {
        let mut caller = PublishedSummary::fixture();
        caller.edit_identity().entry = Pc(0, 0x6000);
        caller.edit_identity().name = "caller".into();
        caller.edit_joined().transitive_globals = crate::GlobalFootprint::unknown();

        let make_site = |block, src, slot_off, target| {
            let mut site = IndirectRecord {
                block: Some(block),
                source: Some(Pc(0, src)),
                kind: SiteKind::ComputedCall,
                origin: crate::SiteOrigin::Field,
                completeness: Completeness::Corroborated,
                location: None,
                reason: None,
                targets: vec![Pc(0, target)],
                evidence: crate::IndirectEvidence::default(),
            };
            site.evidence.slot = Some(DispatchSlot { offset: slot_off, vptr: Some(0) });
            site.evidence.writers.push(crate::FieldWriter {
                function: Pc(0, 0x4000),
                source: Some(Pc(0, 0x4010)),
                block: 0,
                instruction: 0,
                base: 0x9000 + slot_off as u64,
                stride: 0,
                count: Some(1),
                target: Pc(0, target),
                parameter: None,
                conditions: crate::CodePtrConditions::default(),
            });
            site
        };
        caller.edit_joined().indirect_sites = Some(vec![
            make_site(1, 0x6010, 0x10, 0x5000),
            make_site(2, 0x6020, 0x20, 0x5010),
        ]);

        let index = Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"e".repeat(40), "x86", "win64", Default::default()),
                ..Header::default()
            },
            functions: vec![caller.clone()],
            objects: vec![
                ObjectName { base: 0x8ff8, size: 0, name: "WrongPrev".into(), provenance: Some(ObjectProvenance::Rtti) },
                ObjectName { base: 0x9000, size: 0, name: "PlayLayer".into(), provenance: Some(ObjectProvenance::Rtti) },
            ],
            ..Index::default()
        };
        let mut session = crate::WorkspaceSession::from_index(index);

        let q = crate::QueryRequest::TableEntries {
            selector: "0x9000".into(), limit: Some(1), result_offset: Some(0), witness_limit: Some(5),
        }.validate()?;
        let mut json_out = Vec::new();
        session.execute(&q, true, &mut json_out)?;
        let report: serde_json::Value = serde_json::from_slice(&json_out)?;
        assert_eq!(report["total_entries"], 0);
        assert_eq!(report["entries"].as_array().map(Vec::len), Some(0));
        assert_eq!(report["total_unretained_placements"], 2);
        assert_eq!(report["unretained_next_offset"], 1);
        assert_eq!(report["omitted_unretained_placements"], 1);
        assert_eq!(report["truncated_presentation"], true);
        let row = &report["unretained_placements"][0];
        assert_eq!(row["table"], 0x9000);
        assert_eq!(row["slot_offset"], 0x10);
        assert_eq!(row["word_addr"], 0x9010);
        assert_eq!(row["labels"].as_array().map(Vec::len), Some(1));
        assert_eq!(row["labels"][0]["name"], "PlayLayer");

        // Page 2 advances the unretained lane and terminates cleanly.
        let q_p2 = crate::QueryRequest::TableEntries {
            selector: "0x9000".into(), limit: Some(1), result_offset: Some(1), witness_limit: Some(5),
        }.validate()?;
        let mut p2_out = Vec::new();
        session.execute(&q_p2, true, &mut p2_out)?;
        let p2: serde_json::Value = serde_json::from_slice(&p2_out)?;
        assert_eq!(p2["unretained_placements"].as_array().map(Vec::len), Some(1));
        assert_eq!(p2["unretained_placements"][0]["word_addr"], 0x9020);
        assert!(p2.get("unretained_next_offset").is_none(), "{p2}");

        // --limit 0 counts matches without returning rows.
        let q_zero = crate::QueryRequest::TableEntries {
            selector: "0x9000".into(), limit: Some(0), result_offset: Some(0), witness_limit: Some(5),
        }.validate()?;
        let mut zero_out = Vec::new();
        session.execute(&q_zero, true, &mut zero_out)?;
        let zero: serde_json::Value = serde_json::from_slice(&zero_out)?;
        assert_eq!(zero["total_unretained_placements"], 2);
        assert_eq!(zero["omitted_unretained_placements"], 2);
        assert!(zero.get("unretained_placements").is_none(), "{zero}");
        assert!(zero.get("unretained_next_offset").is_none(), "{zero}");

        // Covering object with "(Phase)" must not suppress an exact overlay label "Phase".
        let index_cov = Index {
            header: Header {
                semantic_contract: SemanticContract::new(&"e".repeat(40), "x86", "win64", Default::default()),
                ..Header::default()
            },
            functions: vec![caller],
            objects: vec![
                ObjectName { base: 0x8ff8, size: 16, name: "Outer(Phase)".into(), provenance: None },
            ],
            ..Index::default()
        };
        let mut overlay = crate::overlay::Overlay::new(&"e".repeat(40))?;
        overlay.globals.insert("0x9000".into(), crate::overlay::GlobalNote {
            name: Some(crate::overlay::Stamped::new("Phase".into(), crate::overlay::OverlayProvenance::Analyst)),
            ..Default::default()
        });
        let mut cov_session = crate::WorkspaceSession::from_index(index_cov);
        let mut cov_buf = Vec::new();
        cov_session.execute_bound(
            &q, crate::QueryPresentation { overlay: Some(&overlay), ..Default::default() }, &mut cov_buf,
        )?;
        let cov_text = String::from_utf8(cov_buf)?;
        assert!(cov_text.contains("Table 0x9000 Phase [overlay]"), "{cov_text}");
        assert!(!cov_text.contains("Outer(Phase)"), "{cov_text}");
        let mut unlabeled_buf = Vec::new();
        cov_session.execute_bound(&q, crate::QueryPresentation::default(), &mut unlabeled_buf)?;
        let unlabeled_text = String::from_utf8(unlabeled_buf)?;
        assert!(unlabeled_text.contains("Table 0x9000\n"), "{unlabeled_text}");
        assert!(!unlabeled_text.contains("Outer(Phase)"), "{unlabeled_text}");

        let mut text_out = Vec::new();
        session.execute(&q, false, &mut text_out)?;
        let text = String::from_utf8(text_out)?;
        assert!(text.contains("(0 retained word(s))"), "{text}");
        assert!(text.contains("outside retained slot inventory"), "{text}");
        assert!(text.contains("Table 0x9000 PlayLayer [RTTI]"), "{text}");
        assert!(!text.contains("PlayLayer PlayLayer"), "{text}");
        assert!(!text.contains("WrongPrev"), "{text}");
        Ok(())
    }
}
