//! Independently versioned orthogonal JSONL stores for hypotheses and
//! assumption proposals, plus deterministic idempotent v1 -> v2 migration.
//! Neither store can ever construct checked proof or declaration authority.
use std::{
    collections::BTreeMap,
    fmt,
    fs::{self, File},
    io::{self, BufRead, BufReader, Read, Write},
    path::Path,
};

use serde::{Deserialize, Serialize};
use serde_json::Value;

use super::{
    Capped, EnumDef, FunctionNote, GlobalNote, MAX_OVERLAY_BYTES, Overlay, OverlayProvenance,
    SiteNote, Stamped, StructDef, StructField, parse_pc, pc_key,
};

pub const HYPOTHESES_VERSION: u32 = 1;
pub const ASSUMPTIONS_VERSION: u32 = 1;

pub fn hypotheses_path(overlay_path: &Path) -> std::path::PathBuf {
    let parent = overlay_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    parent.join("hypotheses.jsonl")
}

pub fn assumptions_path(overlay_path: &Path) -> std::path::PathBuf {
    let parent = overlay_path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    parent.join("assumptions.jsonl")
}

/// Untrusted historical status preserved strictly as metadata when migrating
/// Overlay v1 hypotheses. Never confers proof or declaration authority.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum HypothesisStatus {
    Hypothesis,
    ProvedReceipt,
    DeclaredContract,
    Refuted,
}

/// Explicit evidence pointer attached to a hypothesis record.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EvidenceRef {
    pub kind: String,
    pub reference: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub image_sha1: Option<String>,
}

/// Record stored in `hypotheses.jsonl` (`HYPOTHESES_VERSION = 1`).
/// Identified by a stable `id` (never by vector ordinal).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HypothesisRecord {
    pub format_version: u32,
    pub id: String,
    pub entry: String,
    /// Preserves unknown execution context instead of guessing context zero.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub entry_mode_unknown: bool,
    pub kind: String,
    pub claim: Value,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub evidence_refs: Vec<EvidenceRef>,
    /// Legacy v1 status label preserved purely as untrusted historical metadata.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub legacy_status: Option<HypothesisStatus>,
    pub provenance: OverlayProvenance,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub notes: Option<String>,
}

impl HypothesisRecord {
    pub fn validate(&self) -> Result<(), String> {
        let named = |s: &str| !s.trim().is_empty() && !s.chars().any(char::is_control);
        let canonical_pc = |key: &str| parse_pc(key).is_some_and(|pc| pc_key(pc).to_string() == key);
        if self.format_version != HYPOTHESES_VERSION {
            return Err(format!(
                "unsupported hypothesis format_version {}; expected {HYPOTHESES_VERSION}",
                self.format_version
            ));
        }
        if !named(&self.id) || !canonical_pc(&self.entry) || !named(&self.kind) || self.claim.is_null() {
            return Err(format!("invalid hypothesis record {:?}", self.id));
        }
        if self.entry_mode_unknown
            && (self.entry.contains("/ctx") || self.provenance != OverlayProvenance::ObservedHypothesis)
        {
            return Err(format!(
                "hypothesis {:?} marks entry_mode_unknown with explicit context or non-observed provenance",
                self.id
            ));
        }
        for ev in &self.evidence_refs {
            if !named(&ev.kind) || !named(&ev.reference) {
                return Err(format!("invalid evidence_ref on hypothesis {:?}", self.id));
            }
            if let Some(sha) = &ev.image_sha1
                && !crate::is_sha1(sha)
            {
                return Err(format!("invalid evidence_ref image_sha1 on hypothesis {:?}", self.id));
            }
        }
        Ok(())
    }
}

/// Proposal-only record stored in `assumptions.jsonl` (`ASSUMPTIONS_VERSION = 1`).
/// Contains no acceptance flag and no receipt premise ID (formal premise
/// acceptance/revocation belongs strictly to the checked claim layer in R61).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct AssumptionProposal {
    pub format_version: u32,
    pub id: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub entry: Option<String>,
    pub statement: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub rationale: Option<String>,
    pub provenance: OverlayProvenance,
}

impl AssumptionProposal {
    pub fn validate(&self) -> Result<(), String> {
        let named = |s: &str| !s.trim().is_empty() && !s.chars().any(char::is_control);
        let canonical_pc = |key: &str| parse_pc(key).is_some_and(|pc| pc_key(pc).to_string() == key);
        if self.format_version != ASSUMPTIONS_VERSION {
            return Err(format!(
                "unsupported assumption format_version {}; expected {ASSUMPTIONS_VERSION}",
                self.format_version
            ));
        }
        if !named(&self.id) || !named(&self.statement) {
            return Err(format!("invalid assumption proposal {:?}", self.id));
        }
        if let Some(entry) = &self.entry
            && !canonical_pc(entry)
        {
            return Err(format!(
                "invalid entry {entry:?} on assumption {:?}; expected canonical PC/context format like 0x1000/ctx0",
                self.id
            ));
        }
        Ok(())
    }
}

pub fn read_hypotheses_optional(path: &Path) -> Result<Vec<HypothesisRecord>, String> {
    let mut records: Vec<HypothesisRecord> = read_jsonl_optional(path, "hypotheses")?;
    for record in &records {
        record.validate().map_err(|e| format!("{}: {e}", path.display()))?;
    }
    records.sort_by(|a, b| a.id.cmp(&b.id));
    if records.windows(2).any(|w| w[0].id == w[1].id) {
        return Err(format!("{}: duplicate hypothesis id", path.display()));
    }
    Ok(records)
}

pub fn read_assumptions_optional(path: &Path) -> Result<Vec<AssumptionProposal>, String> {
    let mut records: Vec<AssumptionProposal> = read_jsonl_optional(path, "assumptions")?;
    for record in &records {
        record.validate().map_err(|e| format!("{}: {e}", path.display()))?;
    }
    records.sort_by(|a, b| a.id.cmp(&b.id));
    if records.windows(2).any(|w| w[0].id == w[1].id) {
        return Err(format!("{}: duplicate assumption id", path.display()));
    }
    Ok(records)
}

pub fn write_hypotheses_atomic(path: &Path, records: &[HypothesisRecord]) -> Result<(), String> {
    let mut sorted = records.to_vec();
    for record in &sorted {
        record.validate().map_err(|e| format!("{}: {e}", path.display()))?;
    }
    sorted.sort_by(|a, b| a.id.cmp(&b.id));
    if sorted.windows(2).any(|w| w[0].id == w[1].id) {
        return Err(format!("{}: duplicate hypothesis id", path.display()));
    }
    write_jsonl_atomic(path, &sorted, "hypotheses")
}

pub fn write_assumptions_atomic(path: &Path, records: &[AssumptionProposal]) -> Result<(), String> {
    let mut sorted = records.to_vec();
    for record in &sorted {
        record.validate().map_err(|e| format!("{}: {e}", path.display()))?;
    }
    sorted.sort_by(|a, b| a.id.cmp(&b.id));
    if sorted.windows(2).any(|w| w[0].id == w[1].id) {
        return Err(format!("{}: duplicate assumption id", path.display()));
    }
    write_jsonl_atomic(path, &sorted, "assumptions")
}

pub fn encode_jsonl<T: Serialize>(records: &[T], label: &str) -> Result<Vec<u8>, String> {
    let mut out = Vec::new();
    let mut writer = Capped { out: &mut out, left: MAX_OVERLAY_BYTES };
    for record in records {
        serde_json::to_writer(&mut writer, record).map_err(|e| format!("{label}: {e}"))?;
        writer.write_all(b"\n").map_err(|e| format!("{label}: {e}"))?;
    }
    Ok(out)
}

/// Open an existing regular file without following symlinks or blocking on FIFOs
/// (uses `O_NOFOLLOW | O_NONBLOCK` on Linux x86/x86_64, plus `symlink_metadata`
/// and post-open `fstat` verification on all platforms).
pub fn open_regular_nofollow(path: &Path) -> io::Result<File> {
    match fs::symlink_metadata(path) {
        Ok(meta) if meta.file_type().is_symlink() => {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "refusing symlink path"));
        }
        Ok(meta) if !meta.file_type().is_file() => {
            return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a regular file"));
        }
        Ok(_) => {}
        Err(e) => return Err(e),
    }
    let mut opts = fs::OpenOptions::new();
    opts.read(true);
    #[cfg(all(target_os = "linux", any(target_arch = "x86_64", target_arch = "x86")))]
    {
        use std::os::unix::fs::OpenOptionsExt;
        // Linux x86/x86_64 ABI constants: O_NOFOLLOW = 0o400000, O_NONBLOCK = 0o4000.
        opts.custom_flags(0o400000 | 0o4000);
    }
    let file = opts.open(path)?;
    if !file.metadata()?.file_type().is_file() {
        return Err(io::Error::new(io::ErrorKind::InvalidInput, "expected a regular file"));
    }
    Ok(file)
}

fn read_jsonl_optional<T: for<'de> Deserialize<'de>>(path: &Path, label: &str) -> Result<Vec<T>, String> {
    let error = |message: &dyn fmt::Display| format!("{}: {message}", path.display());
    let file = match open_regular_nofollow(path) {
        Ok(f) => f,
        Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(Vec::new()),
        Err(e) => return Err(error(&e)),
    };
    let mut reader = BufReader::new(file.take(MAX_OVERLAY_BYTES as u64 + 1));
    let mut total = 0usize;
    let mut line = String::new();
    let mut records = Vec::new();
    loop {
        line.clear();
        let read = reader.read_line(&mut line).map_err(|e| error(&e))?;
        if read == 0 {
            break;
        }
        total = total.saturating_add(read);
        if total > MAX_OVERLAY_BYTES {
            return Err(error(&format!("{label} store exceeds 16 MiB")));
        }
        let trimmed = line.trim();
        if trimmed.is_empty() {
            continue;
        }
        let record: T = serde_json::from_str(trimmed).map_err(|e| error(&e))?;
        records.push(record);
    }
    Ok(records)
}

fn write_jsonl_atomic<T: Serialize>(path: &Path, records: &[T], label: &str) -> Result<(), String> {
    let bytes = encode_jsonl(records, label)?;
    let error = |message: &dyn fmt::Display| format!("{}: {message}", path.display());
    let parent = path
        .parent()
        .filter(|p| !p.as_os_str().is_empty())
        .unwrap_or_else(|| Path::new("."));
    let existed = path.exists();
    let mut temp = tempfile::NamedTempFile::new_in(parent).map_err(|e| error(&e))?;
    temp.write_all(&bytes).map_err(|e| error(&e))?;
    temp.as_file().sync_all().map_err(|e| error(&e))?;
    if existed {
        temp.persist(path).map_err(|e| error(&e))?;
    } else {
        temp.persist_noclobber(path).map_err(|e| error(&e))?;
    }
    sync_parent_dir(parent).map_err(|e| error(&e))?;
    Ok(())
}

pub fn sync_parent_dir(parent: &Path) -> io::Result<()> {
    let dir = File::open(parent)?;
    dir.sync_all()
}

// ---------- Deterministic, idempotent Overlay v1 -> v2 migration ----------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LegacyOverlayV1 {
    overlay_version: u32,
    image_sha1: String,
    #[serde(default)]
    image_base: Option<u64>,
    #[serde(default)]
    functions: BTreeMap<String, LegacyFunctionV1>,
    #[serde(default)]
    globals: BTreeMap<String, LegacyGlobalV1>,
    #[serde(default)]
    structs: BTreeMap<String, LegacyStructV1>,
    #[serde(default)]
    site_notes: BTreeMap<String, LegacySiteV1>,
    #[serde(default)]
    hypotheses: Vec<LegacyHypothesisV1>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LegacyFunctionV1 {
    #[serde(default)]
    name: Option<String>,
    #[serde(default)]
    comment: Option<String>,
    #[serde(default)]
    param_names: BTreeMap<String, String>,
    #[serde(default)]
    param_types: BTreeMap<String, String>,
    provenance: OverlayProvenance,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LegacyGlobalV1 {
    #[serde(default)]
    name: Option<String>,
    #[serde(default)]
    type_hint: Option<String>,
    #[serde(default)]
    comment: Option<String>,
    provenance: OverlayProvenance,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LegacyStructV1 {
    #[serde(default)]
    size: Option<u64>,
    fields: Vec<LegacyStructFieldV1>,
    provenance: OverlayProvenance,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LegacyStructFieldV1 {
    offset: i64,
    width: u16,
    name: String,
    #[serde(default)]
    type_hint: Option<String>,
    #[serde(default)]
    comment: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LegacySiteV1 {
    #[serde(default)]
    comment: Option<String>,
    #[serde(default)]
    decoded_string: Option<String>,
    #[serde(default)]
    decoded_utf16le: Option<String>,
    #[serde(default)]
    evaluated_bytes_hex: Option<String>,
    #[serde(default)]
    evaluated_provenance: Option<OverlayProvenance>,
    provenance: OverlayProvenance,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct LegacyHypothesisV1 {
    id: String,
    entry: String,
    #[serde(default)]
    entry_mode_unknown: bool,
    kind: String,
    claim: Value,
    status: HypothesisStatus,
    provenance: OverlayProvenance,
    #[serde(default)]
    notes: Option<String>,
}

/// Convert either an Overlay v1 or an already-migrated Overlay v2 document into
/// canonical `(Overlay v2, Vec<HypothesisRecord>)` deterministically.
/// Running this twice on its own output produces identical data (idempotent).
/// Wrapper that rejects duplicate keys at any JSON object depth before Value collapse.
struct StrictValue(Value);

impl<'de> Deserialize<'de> for StrictValue {
    fn deserialize<D: serde::Deserializer<'de>>(deserializer: D) -> Result<Self, D::Error> {
        struct StrictVisitor;
        impl<'de> serde::de::Visitor<'de> for StrictVisitor {
            type Value = Value;
            fn expecting(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
                f.write_str("a JSON value without duplicate object keys")
            }
            fn visit_bool<E>(self, v: bool) -> Result<Value, E> { Ok(Value::Bool(v)) }
            fn visit_i64<E>(self, v: i64) -> Result<Value, E> { Ok(Value::from(v)) }
            fn visit_u64<E>(self, v: u64) -> Result<Value, E> { Ok(Value::from(v)) }
            fn visit_f64<E: serde::de::Error>(self, v: f64) -> Result<Value, E> {
                serde_json::Number::from_f64(v).map(Value::Number).ok_or_else(|| serde::de::Error::custom("invalid JSON number"))
            }
            fn visit_str<E>(self, v: &str) -> Result<Value, E> { Ok(Value::String(v.to_owned())) }
            fn visit_string<E>(self, v: String) -> Result<Value, E> { Ok(Value::String(v)) }
            fn visit_none<E>(self) -> Result<Value, E> { Ok(Value::Null) }
            fn visit_unit<E>(self) -> Result<Value, E> { Ok(Value::Null) }
            fn visit_seq<A: serde::de::SeqAccess<'de>>(self, mut seq: A) -> Result<Value, A::Error> {
                let mut arr = Vec::new();
                while let Some(elem) = seq.next_element::<StrictValue>()? {
                    arr.push(elem.0);
                }
                Ok(Value::Array(arr))
            }
            fn visit_map<A: serde::de::MapAccess<'de>>(self, mut map: A) -> Result<Value, A::Error> {
                let mut obj = serde_json::Map::new();
                while let Some((k, v)) = map.next_entry::<String, StrictValue>()? {
                    if obj.insert(k.clone(), v.0).is_some() {
                        return Err(serde::de::Error::custom(format!("duplicate JSON key {k:?}")));
                    }
                }
                Ok(Value::Object(obj))
            }
        }
        deserializer.deserialize_any(StrictVisitor).map(Self)
    }
}

pub fn migrate_v1_to_v2(bytes: &[u8]) -> Result<(Overlay, Vec<HypothesisRecord>), String> {
    if bytes.len() > MAX_OVERLAY_BYTES {
        return Err("overlay exceeds 16 MiB".into());
    }
    let mut de = serde_json::Deserializer::from_slice(bytes);
    let probe: StrictValue = StrictValue::deserialize(&mut de).map_err(|e| e.to_string())?;
    de.end().map_err(|e| e.to_string())?;
    let probe = probe.0;
    let version = probe
        .get("overlay_version")
        .and_then(Value::as_u64)
        .ok_or("missing numeric overlay_version")?;
    if version == u64::from(super::OVERLAY_VERSION) {
        let mut overlay: Overlay = serde_json::from_value(probe).map_err(|e| e.to_string())?;
        overlay.canonicalize()?;
        return Ok((overlay, Vec::new()));
    }
    if version != 1 {
        return Err(format!("cannot migrate unsupported overlay_version {version}"));
    }
    let legacy: LegacyOverlayV1 = serde_json::from_value(probe).map_err(|e| e.to_string())?;
    if legacy.overlay_version != 1 {
        return Err("invalid legacy overlay_version".into());
    }
    let mut overlay = Overlay::new(&legacy.image_sha1)?;
    overlay.image_base = legacy.image_base;
    for (key, note) in legacy.functions {
        let prov = note.provenance;
        overlay.functions.insert(
            key,
            FunctionNote {
                name: note.name.map(|v| Stamped::new(v, prov)),
                comment: note.comment.map(|v| Stamped::new(v, prov)),
                return_hint: None,
                param_names: note
                    .param_names
                    .into_iter()
                    .map(|(k, v)| (k, Stamped::new(v, prov)))
                    .collect(),
                param_types: note
                    .param_types
                    .into_iter()
                    .map(|(k, v)| (k, Stamped::new(v, prov)))
                    .collect(),
                locals: Vec::new(),
            },
        );
    }
    for (key, note) in legacy.globals {
        let prov = note.provenance;
        overlay.globals.insert(
            key,
            GlobalNote {
                name: note.name.map(|v| Stamped::new(v, prov)),
                type_hint: note.type_hint.map(|v| Stamped::new(v, prov)),
                comment: note.comment.map(|v| Stamped::new(v, prov)),
            },
        );
    }
    for (name, def) in legacy.structs {
        let prov = def.provenance;
        overlay.structs.insert(
            name,
            StructDef {
                size: def.size.map(|v| Stamped::new(v, prov)),
                fields: def
                    .fields
                    .into_iter()
                    .map(|f| StructField {
                        offset: f.offset,
                        width: f.width,
                        name: f.name,
                        type_hint: f.type_hint,
                        enum_ref: None,
                        comment: f.comment,
                        provenance: prov,
                    })
                    .collect(),
            },
        );
    }
    overlay.enums = BTreeMap::<String, EnumDef>::new();
    for (key, note) in legacy.site_notes {
        let prov = note.provenance;
        overlay.site_notes.insert(
            key,
            SiteNote {
                comment: note.comment.map(|v| Stamped::new(v, prov)),
                decoded_string: note.decoded_string,
                decoded_utf16le: note.decoded_utf16le,
                evaluated_bytes_hex: note.evaluated_bytes_hex,
                evaluated_provenance: note.evaluated_provenance,
            },
        );
    }
    let mut hypotheses = Vec::with_capacity(legacy.hypotheses.len());
    for h in legacy.hypotheses {
        let record = HypothesisRecord {
            format_version: HYPOTHESES_VERSION,
            id: h.id,
            entry: h.entry,
            entry_mode_unknown: h.entry_mode_unknown,
            kind: h.kind,
            claim: h.claim,
            evidence_refs: vec![EvidenceRef {
                kind: "legacy-overlay-v1".into(),
                reference: format!("status:{}", status_name(h.status)),
                image_sha1: Some(overlay.image_sha1.clone()),
            }],
            legacy_status: Some(h.status),
            provenance: h.provenance,
            notes: h.notes,
        };
        record.validate()?;
        hypotheses.push(record);
    }
    hypotheses.sort_by(|a, b| a.id.cmp(&b.id));
    if hypotheses.windows(2).any(|w| w[0].id == w[1].id) {
        return Err("duplicate hypothesis id in legacy v1 overlay".into());
    }
    overlay.canonicalize()?;
    Ok((overlay, hypotheses))
}

fn status_name(status: HypothesisStatus) -> &'static str {
    match status {
        HypothesisStatus::Hypothesis => "hypothesis",
        HypothesisStatus::ProvedReceipt => "proved-receipt",
        HypothesisStatus::DeclaredContract => "declared-contract",
        HypothesisStatus::Refuted => "refuted",
    }
}
