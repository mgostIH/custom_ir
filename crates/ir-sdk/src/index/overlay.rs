//! Imports return detached presentation proposals, never facts, proof
//! premises or mutations. Review the proposed edits before submitting them
//! through the identity-, revision- and layout-checked workspace transaction.
mod c_header;
mod dwarf;
use crate::error::{Result, SdkError};
pub use c_header::Abi;
pub use ir_index::overlay::{
    AnchoredLocal, EnumDef, Overlay, OverlayProvenance, SiteNote, Stamped, StructDef, StructField,
    pc_key, site_key,
};
pub use ir_workbench::workspace::tx::{ConflictPolicy, EditOp, PlacementExpectation, Revision};
use std::collections::BTreeSet;

#[derive(Debug)]
pub struct Proposal {
    pub edits: Vec<EditOp>,
    pub warnings: Vec<String>,
}

pub fn c_header(text: &str, abi: Abi) -> Result<Proposal> {
    let (structs, enums, warnings) = c_header::parse_all_with_warnings(text, abi.ptr(), Some(abi))
        .map_err(SdkError::invalid_argument)?;
    let edits = structs
        .into_iter()
        .map(|(name, def)| EditOp::SetStruct { name, def })
        .chain(
            enums
                .into_iter()
                .map(|(name, def)| EditOp::SetEnum { name, def }),
        )
        .collect();
    Ok(Proposal { edits, warnings })
}

pub fn dwarf(bytes: &[u8], explicit_base: Option<u64>) -> Result<Proposal> {
    let (_, edits) = dwarf::propose(bytes, explicit_base).map_err(SdkError::invalid_argument)?;
    Ok(Proposal {
        edits,
        warnings: Vec::new(),
    })
}

pub fn trace_hypotheses(
    index: &ir_index::Header,
    trace: ir_index::trace::Trace,
) -> Result<Proposal> {
    ir_index::trace::BoundTrace::bind(&trace, index)
        .map_err(|e| SdkError::invalid_argument(e.to_string()))?;
    let image_sha1 = &index.semantic_contract.sha1;
    use ir_index::overlay::{
        EvidenceRef, HYPOTHESES_VERSION, HypothesisRecord, HypothesisStatus, OverlayProvenance,
    };
    use serde_json::json;
    let mut ops = Vec::new();
    for row in trace.observations.into_values() {
        let unknown_mode = |pc| ir_index::overlay::PcSelector { pc, context: None }.to_string();
        let entry = unknown_mode(row.entry);
        let site = row.site.map(unknown_mode);
        let at = site.as_deref().unwrap_or("entry");
        let mut push = |id: String, kind: &str, claim| {
            let id = format!("trace-{entry}-{at}-{id}");
            let record = HypothesisRecord {
                format_version: HYPOTHESES_VERSION,
                id,
                entry: entry.clone(),
                entry_mode_unknown: true,
                kind: kind.into(),
                claim,
                evidence_refs: vec![EvidenceRef {
                    kind: "trace-import".into(),
                    reference: at.into(),
                    image_sha1: Some(image_sha1.to_ascii_lowercase()),
                }],
                legacy_status: Some(HypothesisStatus::Hypothesis),
                provenance: OverlayProvenance::ObservedHypothesis,
                notes: None,
            };
            ops.push(EditOp::UpsertHypothesis { record });
        };
        for reg in row.non_null_regs {
            push(
                format!("non-null-{reg}"),
                "non-null",
                json!({"site":site, "reg":reg}),
            );
        }
        for (reg, [min, max]) in row.reg_ranges {
            push(
                format!("reg-range-{reg}-{min:x}-{max:x}"),
                "reg-range",
                json!({"site":site, "reg":reg, "min":format!("{min:#x}"), "max":format!("{max:#x}")}),
            );
        }
    }
    Ok(Proposal {
        edits: ops,
        warnings: vec![],
    })
}

pub fn bind_local_keys(locals: &mut [AnchoredLocal], existing: &[AnchoredLocal]) -> Result<()> {
    let mut seen = BTreeSet::new();
    for local in locals {
        let key = local.body_id.as_deref().map(str::to_ascii_lowercase);
        if !seen.insert((&local.anchor, key)) {
            return Err("duplicate local anchor and body_id".into());
        }
        let mut matching = existing.iter().filter(|old| {
            old.anchor == local.anchor
                && match (old.body_id.as_deref(), local.body_id.as_deref()) {
                    (Some(a), Some(b)) => a.eq_ignore_ascii_case(b),
                    (None, None) => true,
                    _ => false,
                }
        });
        if let Some(old) = matching.next() {
            if matching.next().is_some() {
                return Err("ambiguous existing local anchor and body_id".into());
            }
            local.body_id.clone_from(&old.body_id);
        }
    }
    Ok(())
}

/// Build a canonical analyst layout before the transaction compares revisions.
/// Unlike debug information (which can name unions), explicit fields must be disjoint.
pub fn analyst_layout(size: Option<u64>, mut fields: Vec<StructField>) -> Result<StructDef> {
    if fields.is_empty() || size == Some(0) {
        return Err(SdkError::invalid_argument(
            "expected fields and a positive optional size",
        ));
    }
    fields.sort_unstable_by_key(|field| field.offset);
    let mut names = BTreeSet::new();
    let mut end = 0;
    for field in &mut fields {
        if field.offset < end
            || field.width == 0
            || !field.width.is_multiple_of(8)
            || field.name.trim().is_empty()
            || field
                .type_hint
                .as_deref()
                .is_some_and(|ty| ty.trim().is_empty())
            || !names.insert(&field.name)
        {
            return Err(SdkError::invalid_argument(format!(
                "invalid, overlapping or duplicate field {:?}",
                field.name
            )));
        }
        end = field
            .offset
            .checked_add(i64::from(field.width / 8))
            .ok_or_else(|| SdkError::invalid_argument("field extent overflow"))?;
        if size.is_some_and(|bytes| end as u64 > bytes) {
            return Err(SdkError::invalid_argument(format!(
                "field {:?} exceeds structure size",
                field.name
            )));
        }
        field.provenance = OverlayProvenance::Analyst;
    }
    Ok(StructDef {
        size: size.map(|n| Stamped::new(n, OverlayProvenance::Analyst)),
        fields,
    })
}

/// Parse kebab-case, snake_case and PascalCase aliases without changing wire spelling.
pub fn parse_provenance(raw: &str) -> Result<OverlayProvenance> {
    let normalize_prov = |s: &str| -> String {
        s.chars()
            .filter(|c| !matches!(c, '-' | '_'))
            .flat_map(char::to_lowercase)
            .collect()
    };
    let valid_provenances = [
        OverlayProvenance::Analyst,
        OverlayProvenance::Agent,
        OverlayProvenance::Imported,
        OverlayProvenance::EvaluatedConstant,
        OverlayProvenance::Rtti,
        OverlayProvenance::DebugInfo,
        OverlayProvenance::ObservedHypothesis,
    ];

    let key = normalize_prov(raw);
    valid_provenances
        .into_iter()
        .find(|p| normalize_prov(&p.to_string()) == key)
        .ok_or_else(|| SdkError::invalid_argument(format!("unknown overlay provenance {raw:?}")))
}

impl Matches {
    pub fn write_text(&self, mut out: impl std::io::Write) -> std::io::Result<()> {
        use ir_eval::bytes::escape_safe_text as safe;
        writeln!(
            out,
            "Overlay search: {} match(es) (presentation-only; not proof premises)",
            self.total_matches
        )?;
        for hit in &self.matches {
            writeln!(
                out,
                "  {} {} {}={} [{}]",
                hit.kind,
                safe(&hit.key),
                safe(&hit.field),
                safe(&hit.value),
                safe(&hit.provenance)
            )?;
        }
        if self.omitted_matches > 0 {
            writeln!(out, "  ... {} match(es) omitted", self.omitted_matches)?;
        }
        Ok(())
    }
}

#[derive(Default)]
pub struct Search<'a> {
    pub pattern: Option<&'a str>,
    pub kind: Option<&'a str>,
    pub provenance: Option<OverlayProvenance>,
    pub limit: Option<usize>,
}
#[derive(serde::Serialize)]
pub struct Hit {
    pub kind: &'static str,
    pub key: String,
    pub field: String,
    pub value: String,
    pub provenance: String,
}
#[derive(serde::Serialize)]
pub struct Matches {
    pub total_matches: usize,
    pub omitted_matches: usize,
    pub matches: Vec<Hit>,
}
pub fn search(overlay: &Overlay, filter: Search<'_>) -> Matches {
    let needle = filter.pattern.map(str::to_lowercase);
    let provenance = filter.provenance.map(|p| p.to_string());
    let mut total = 0;
    let mut hits = Vec::new();
    let mut push = |kind: &'static str, key: &str, field: &str, value: &str, prov: &str| {
        if filter.kind.is_some_and(|k| k != kind)
            || provenance.as_ref().is_some_and(|p| p != prov)
            || needle
                .as_ref()
                .is_some_and(|n| !value.to_lowercase().contains(n))
        {
            return;
        }
        total += 1;
        if filter.limit.is_none_or(|cap| hits.len() < cap) {
            hits.push(Hit {
                kind,
                key: key.into(),
                field: field.into(),
                value: value.into(),
                provenance: prov.into(),
            });
        }
    };
    for (key, note) in &overlay.functions {
        if let Some(s) = &note.name {
            push("fn", key, "name", &s.value, &s.provenance.to_string());
        }
        if let Some(s) = &note.comment {
            push("fn", key, "comment", &s.value, &s.provenance.to_string());
        }
        if let Some(s) = &note.return_hint {
            let prov = s.provenance.to_string();
            if let Some(name) = &s.value.name {
                push("fn", key, "return_name", name, &prov);
            }
            if let Some(ty) = &s.value.type_hint {
                push("fn", key, "return_type", ty, &prov);
            }
            if let Some(en) = &s.value.enum_ref {
                push("fn", key, "return_enum", en, &prov);
            }
        }
        for (reg, s) in &note.param_names {
            push(
                "fn",
                key,
                &format!("param:{reg}"),
                &s.value,
                &s.provenance.to_string(),
            );
        }
        for (reg, s) in &note.param_types {
            push(
                "fn",
                key,
                &format!("param_type:{reg}"),
                &s.value,
                &s.provenance.to_string(),
            );
        }
        for local in &note.locals {
            let prov = local.name.provenance.to_string();
            push("fn", key, "local", &local.name.value, &prov);
            if let Some(s) = &local.type_hint {
                push("fn", key, "local_type", &s.value, &s.provenance.to_string());
            }
            if let Some(en) = &local.enum_ref {
                push("fn", key, "local_enum", en, &prov);
            }
            if let Some(c) = &local.comment {
                push(
                    "fn",
                    key,
                    "local_comment",
                    &c.value,
                    &c.provenance.to_string(),
                );
            }
        }
    }
    for (key, note) in &overlay.globals {
        if let Some(s) = &note.name {
            push("global", key, "name", &s.value, &s.provenance.to_string());
        }
        if let Some(s) = &note.type_hint {
            push("global", key, "type", &s.value, &s.provenance.to_string());
        }
        if let Some(s) = &note.comment {
            push(
                "global",
                key,
                "comment",
                &s.value,
                &s.provenance.to_string(),
            );
        }
    }
    for (name, def) in &overlay.structs {
        // Struct and enum names carry no independent provenance stamp; do not borrow a child's stamp.
        push("struct", name, "name", name, "unstamped");
        for f in &def.fields {
            let fprov = f.provenance.to_string();
            let off = ir_index::display::Offset(i128::from(f.offset));
            push("struct", name, &format!("field:{off}"), &f.name, &fprov);
            if let Some(t) = &f.type_hint {
                push("struct", name, &format!("field_type:{off}"), t, &fprov);
            }
            if let Some(en) = &f.enum_ref {
                push("struct", name, &format!("field_enum:{off}"), en, &fprov);
            }
            if let Some(c) = &f.comment {
                push("struct", name, &format!("field_comment:{off}"), c, &fprov);
            }
        }
    }
    for (name, def) in &overlay.enums {
        push("enum", name, "name", name, "unstamped");
        for (val, label) in &def.members {
            push(
                "enum",
                name,
                &format!("member:{val:#x}"),
                &label.value,
                &label.provenance.to_string(),
            );
        }
    }
    for (key, note) in &overlay.site_notes {
        let eval_prov = note
            .evaluated_provenance
            .map_or_else(|| "unstamped".to_owned(), |p| p.to_string());
        if let Some(s) = &note.comment {
            push("site", key, "comment", &s.value, &s.provenance.to_string());
        }
        if let Some(s) = &note.decoded_string {
            push("site", key, "decoded_string", s, &eval_prov);
        }
        if let Some(s) = &note.decoded_utf16le {
            push("site", key, "decoded_utf16le", s, &eval_prov);
        }
        if let Some(s) = &note.evaluated_bytes_hex {
            push("site", key, "evaluated_bytes_hex", s, &eval_prov);
        }
    }
    Matches {
        total_matches: total,
        omitted_matches: total - hits.len(),
        matches: hits,
    }
}
