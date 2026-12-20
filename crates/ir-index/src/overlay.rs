//! Image-bound presentation metadata. Hypotheses here are records, not inputs to analysis.
use std::{
    collections::BTreeMap,
    fmt::{self, Write as _},
    fs::{self, File},
    io::{self, Read, Write},
    path::Path,
};

use arch_common::StaticVa;
use ir_analysis::Pc;
use serde::{Deserialize, Serialize};

pub const OVERLAY_VERSION: u32 = 1;
pub const MAX_OVERLAY_BYTES: usize = 16 << 20;

/// Logical overlay coordinates. The v1 wire maps still use canonical strings.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum OverlayKey<'a> {
    Function(Pc),
    StructField { type_name: &'a str, offset: i64 },
    Global(StaticVa),
    ParamName { func: Pc, name: &'a str },
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Overlay {
    pub overlay_version: u32,
    pub image_sha1: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub image_base: Option<u64>,
    #[serde(default)]
    pub functions: BTreeMap<String, FunctionNote>,
    #[serde(default)]
    pub globals: BTreeMap<String, GlobalNote>,
    #[serde(default)]
    pub structs: BTreeMap<String, StructDef>,
    #[serde(default)]
    pub site_notes: BTreeMap<String, SiteNote>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub hypotheses: Vec<HypothesisEntry>,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum OverlayProvenance {
    #[default]
    Analyst,
    Agent,
    EvaluatedConstant,
    Rtti,
    DebugInfo,
    ObservedHypothesis,
}

impl fmt::Display for OverlayProvenance {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        out.write_str(match self {
            Self::Analyst => "analyst",
            Self::Agent => "agent",
            Self::EvaluatedConstant => "evaluated-constant",
            Self::Rtti => "rtti",
            Self::DebugInfo => "debug-info",
            Self::ObservedHypothesis => "observed-hypothesis",
        })
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct FunctionNote {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comment: Option<String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub param_names: BTreeMap<String, String>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub param_types: BTreeMap<String, String>,
    pub provenance: OverlayProvenance,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GlobalNote {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub type_hint: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comment: Option<String>,
    pub provenance: OverlayProvenance,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StructDef {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub size: Option<u64>,
    pub fields: Vec<StructField>,
    pub provenance: OverlayProvenance,
}

#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StructField {
    pub offset: i64,
    /// Storage width in bits; offsets and structure sizes are in bytes.
    pub width: u16,
    pub name: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub type_hint: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comment: Option<String>,
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SiteNote {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comment: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decoded_string: Option<String>,
    /// Alternate decoding when the same bytes also look like a different string.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decoded_utf16le: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evaluated_bytes_hex: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evaluated_provenance: Option<OverlayProvenance>,
    pub provenance: OverlayProvenance,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum HypothesisStatus { Hypothesis, ProvedReceipt, DeclaredContract, Refuted }

/// Even `proved-receipt` and `declared-contract` are labels here. A project
/// must independently admit its byte-bound receipts and declared contracts.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct HypothesisEntry {
    pub id: String,
    pub entry: String,
    /// Imported trace evidence omits execution context rather than asserting context zero.
    #[serde(default, skip_serializing_if = "std::ops::Not::not")]
    pub entry_mode_unknown: bool,
    pub kind: String,
    pub claim: serde_json::Value,
    pub status: HypothesisStatus,
    pub provenance: OverlayProvenance,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub notes: Option<String>,
}

/// Parsing does not choose an ISA, strip pointer tags, or assume context zero.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PcSelector {
    pub pc: u64,
    pub context: Option<u32>,
}

impl PcSelector {
    pub fn parse(value: &str) -> Option<Self> {
        let (address, context) = match value.split_once("/ctx") {
            Some((address, context)) if context.bytes().all(|b| b.is_ascii_digit()) => (address, Some(context.parse().ok()?)),
            Some(_) => return None,
            None => (value, None),
        };
        Some(Self { pc: parse_address(address)?, context })
    }

    /// An explicit coordinate after `@` wins over a literal symbol.
    /// Bare numeric suffixes can instead be part of a decorated name.
    pub fn explicit_coordinate(coord: &str) -> bool {
        coord.starts_with("0x") || coord.starts_with("0X") || coord.contains("/ctx")
    }

    /// Recognize the coordinate part of a name@PC or literal before any
    /// symbol lookup. Malformed coordinates must not become substring queries.
    pub fn function(value: &str) -> Result<Option<Self>, String> {
        let coord = value.rsplit_once('@').map_or(value, |(_, pc)| pc);
        let unsigned = coord.strip_prefix(['+', '-']).unwrap_or(coord);
        let shaped = Self::explicit_coordinate(unsigned)
            || (unsigned != coord || coord.starts_with(|c: char| c.is_ascii_digit()))
                && !unsigned.is_empty() && unsigned.bytes().all(|b| b.is_ascii_hexdigit());
        if !shaped { return Ok(None); }
        Self::parse(coord).map(Some).ok_or_else(|| format!("invalid function coordinate {value:?}; expected hex PC[/ctxN]"))
    }

    /// An explicit ARM instruction context never consumes a pointer tag.
    pub fn instruction(self, isa: &str) -> Result<Self, String> {
        if matches!(isa, "gba" | "arm") && let Some(ctx) = self.context
            && (self.pc & 1 != 0 || ctx != arch_common::registers::gba::ARM.0 && ctx != arch_common::registers::gba::THUMB.0) {
            return Err(format!("invalid or conflicting instruction context at {self}"));
        }
        self.normalize(isa)
    }

    pub fn resolve(self, default: u32) -> Pc { Pc(self.context.unwrap_or(default), self.pc) }

    /// Explicit contexts name instructions, not tagged pointers.
    pub fn arm(self) -> Self {
        if self.context.is_none() && self.pc & 1 != 0 {
            Self { pc: self.pc & !1, context: Some(arch_common::registers::gba::THUMB.0) }
        } else { self }
    }

    pub fn mips(self) -> Result<Self, String> {
        let pc = self.pc as i32 as i64 as u64;
        if u32::try_from(self.pc).is_err() && pc != self.pc {
            return Err(format!("non-canonical MIPS PC {:#x}", self.pc));
        }
        Ok(Self { pc, ..self })
    }

    pub fn normalize(self, isa: &str) -> Result<Self, String> {
        match isa { "gba" | "arm" => Ok(self.arm()), "mips" => self.mips(), _ => Ok(self) }
    }
}

impl fmt::Display for PcSelector {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{:#x}", self.pc)?;
        if let Some(ctx) = self.context { write!(out, "/ctx{ctx}")?; }
        Ok(())
    }
}

/// Overlay keys alone default to context zero and omit `/ctx0`.
pub fn parse_pc(value: &str) -> Option<Pc> {
    Some(PcSelector::parse(value)?.resolve(0))
}

pub fn parse_address(value: &str) -> Option<u64> {
    let digits = value.strip_prefix("0x").or_else(|| value.strip_prefix("0X")).unwrap_or(value);
    (!digits.is_empty() && digits.bytes().all(|b| b.is_ascii_hexdigit()))
        .then(|| u64::from_str_radix(digits, 16).ok()).flatten()
}

pub fn pc_key(pc: Pc) -> impl fmt::Display {
    fmt::from_fn(move |out| {
        write!(out, "{:#x}", pc.1)?;
        if pc.0 != 0 { write!(out, "/ctx{}", pc.0)?; }
        Ok(())
    })
}

pub fn site_key(entry: Pc, source: Pc) -> impl fmt::Display {
    fmt::from_fn(move |out| write!(out, "{}@{}", pc_key(entry), pc_key(source)))
}

/// Stack lookup keys avoid allocating strings at every rendered reference.
struct Key { bytes: [u8; 65], len: usize }

impl fmt::Write for Key {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let end = self.len + text.len();
        self.bytes.get_mut(self.len..end).ok_or(fmt::Error)?.copy_from_slice(text.as_bytes());
        self.len = end;
        Ok(())
    }
}

impl Key {
    fn lookup<T>(map: &BTreeMap<String, T>, value: impl fmt::Display) -> Option<&T> {
        if map.is_empty() { return None; }
        let mut key = Self { bytes: [0; 65], len: 0 };
        write!(key, "{value}").ok()?;
        map.get(std::str::from_utf8(&key.bytes[..key.len]).ok()?)
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum OverlayEntry<'a> {
    Function(&'a FunctionNote),
    StructField(&'a StructField),
    Global(&'a GlobalNote),
    Param(&'a str),
}

impl Overlay {
    pub fn new(image_sha1: &str) -> Result<Self, String> {
        if !crate::is_sha1(image_sha1) { return Err("overlay image_sha1 must be 40 hexadecimal digits".into()); }
        Ok(Self { overlay_version: OVERLAY_VERSION, image_sha1: image_sha1.to_ascii_lowercase(),
            image_base: None,
            functions: BTreeMap::new(), globals: BTreeMap::new(), structs: BTreeMap::new(),
            site_notes: BTreeMap::new(), hypotheses: Vec::new() })
    }

    pub fn check_image(&self, expected: &str, allow_mismatch: bool) -> Result<(), String> {
        if !allow_mismatch && !self.image_sha1.eq_ignore_ascii_case(expected) {
            return Err(format!("overlay image_sha1 mismatch: overlay {}, active image {expected}", self.image_sha1));
        }
        Ok(())
    }

    pub fn check_base(&self, active: Option<u64>) -> Result<(), String> {
        if let Some(expected) = self.image_base && active != Some(expected) {
            return Err(format!("overlay image_base mismatch: expected {expected:#x}, active {active:#x?}"));
        }
        Ok(())
    }

    pub fn lookup(&self, key: &OverlayKey<'_>) -> Option<OverlayEntry<'_>> {
        match key {
            OverlayKey::Function(pc) => Key::lookup(&self.functions, pc_key(*pc)).map(OverlayEntry::Function),
            OverlayKey::StructField { type_name, offset } => self
                .structs
                .get(*type_name)?
                .fields
                .iter()
                .find(|field| field.offset == *offset)
                .map(OverlayEntry::StructField),
            OverlayKey::Global(address) => {
                Key::lookup(&self.globals, format_args!("{:#x}", address.get())).map(OverlayEntry::Global)
            }
            OverlayKey::ParamName { func, name } => Key::lookup(&self.functions, pc_key(*func))?
                .param_names
                .get(*name)
                .map(String::as_str)
                .map(OverlayEntry::Param),
        }
    }

    pub fn function(&self, entry: Pc) -> Option<&FunctionNote> { self.function_note_for(entry) }

    pub fn global(&self, address: u64) -> Option<&GlobalNote> { self.global_note_for(StaticVa(address)) }

    pub fn function_note_for(&self, entry: Pc) -> Option<&FunctionNote> {
        match self.lookup(&OverlayKey::Function(entry))? {
            OverlayEntry::Function(note) => Some(note),
            OverlayEntry::StructField(_) | OverlayEntry::Global(_) | OverlayEntry::Param(_) => None,
        }
    }

    pub fn global_note_for(&self, address: StaticVa) -> Option<&GlobalNote> {
        match self.lookup(&OverlayKey::Global(address))? {
            OverlayEntry::Global(note) => Some(note),
            OverlayEntry::Function(_) | OverlayEntry::StructField(_) | OverlayEntry::Param(_) => None,
        }
    }

    /// The first field at this offset in canonical (offset, name) order.
    pub fn struct_field_for(&self, type_name: &str, offset: i64) -> Option<&StructField> {
        match self.lookup(&OverlayKey::StructField { type_name, offset })? {
            OverlayEntry::StructField(field) => Some(field),
            OverlayEntry::Function(_) | OverlayEntry::Global(_) | OverlayEntry::Param(_) => None,
        }
    }

    pub fn param_name_for(&self, func: Pc, name: &str) -> Option<&str> {
        match self.lookup(&OverlayKey::ParamName { func, name })? {
            OverlayEntry::Param(label) => Some(label),
            OverlayEntry::Function(_) | OverlayEntry::StructField(_) | OverlayEntry::Global(_) => None,
        }
    }

    pub fn site(&self, entry: Pc, source: Pc) -> Option<&SiteNote> { Key::lookup(&self.site_notes, site_key(entry, source)) }

    pub fn sites_for(&self, entry: Pc) -> impl Iterator<Item = (Pc, &SiteNote)> {
        let prefix = format!("{}@", pc_key(entry));
        self.site_notes.range::<str, _>((std::ops::Bound::Included(prefix.as_str()), std::ops::Bound::Unbounded))
            .map_while(move |(key, note)| Some((parse_pc(key.strip_prefix(&prefix)?)?, note)))
    }

    pub fn canonicalize(&mut self) -> Result<(), String> {
        if self.overlay_version != OVERLAY_VERSION {
            return Err(format!("unsupported overlay_version {}; expected {OVERLAY_VERSION}", self.overlay_version));
        }
        if !crate::is_sha1(&self.image_sha1) { return Err("overlay image_sha1 must be 40 hexadecimal digits".into()); }
        self.image_sha1.make_ascii_lowercase();
        let canonical_pc = |key: &str| parse_pc(key).is_some_and(|pc| pc_key(pc).to_string() == key);
        let named = |name: &str| !name.trim().is_empty() && !name.chars().any(char::is_control);
        for (key, note) in &self.functions {
            if !canonical_pc(key) || !note.name.as_deref().is_none_or(named)
                || note.param_names.iter().any(|(reg, name)| !named(reg) || !named(name))
                || note.param_types.iter().any(|(reg, hint)| !named(reg) || !named(hint))
            { return Err(format!("invalid overlay function {key:?}")); }
        }
        for (key, note) in &self.globals {
            if !parse_address(key).is_some_and(|addr| format!("{addr:#x}") == *key)
                || !note.name.as_deref().is_none_or(named) || !note.type_hint.as_deref().is_none_or(named)
            { return Err(format!("invalid overlay global {key:?}")); }
        }
        for (name, def) in &mut self.structs {
            if !named(name) || def.size == Some(0) { return Err(format!("invalid overlay struct {name:?}")); }
            for field in &def.fields {
                if !named(&field.name) || !field.type_hint.as_deref().is_none_or(named)
                    || field.width == 0 || !field.width.is_multiple_of(8)
                    || (field.offset >= 0 && def.size.is_some_and(|size| {
                        field.offset as u64 + u64::from(field.width / 8) > size
                    }))
                { return Err(format!("invalid overlay field {:?} in {name:?}", field.name)); }
            }
            def.fields.sort_by(|a, b| (a.offset, &a.name).cmp(&(b.offset, &b.name)));
        }
        for (key, note) in &mut self.site_notes {
            if !key.split_once('@').is_some_and(|(entry, source)| canonical_pc(entry) && canonical_pc(source)) {
                return Err(format!("invalid overlay site key {key:?}"));
            }
            if let Some(hex) = &mut note.evaluated_bytes_hex {
                if !hex.len().is_multiple_of(2) || !hex.bytes().all(|b| b.is_ascii_hexdigit()) {
                    return Err(format!("invalid overlay evaluated bytes at {key}"));
                }
                hex.make_ascii_lowercase();
            }
        }
        self.hypotheses.sort_by(|a, b| a.id.cmp(&b.id));
        if self.hypotheses.iter().any(|h| !named(&h.id) || !canonical_pc(&h.entry) || !named(&h.kind) || h.claim.is_null()
            || h.entry_mode_unknown && (h.entry.contains("/ctx") || h.provenance != OverlayProvenance::ObservedHypothesis))
            || self.hypotheses.windows(2).any(|h| h[0].id == h[1].id)
        { return Err("invalid or duplicate overlay hypothesis".into()); }
        Ok(())
    }

    pub fn read(path: &Path) -> Result<Self, String> {
        Self::read_optional(path)?.ok_or_else(|| format!("{}: overlay does not exist", path.display()))
    }

    pub fn read_optional(path: &Path) -> Result<Option<Self>, String> {
        let error = |message: &dyn fmt::Display| format!("{}: {message}", path.display());
        match fs::metadata(path) {
            Ok(meta) if meta.is_file() => {}
            Ok(_) => return Err(error(&"expected a regular overlay file")),
            Err(e) if e.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(e) => return Err(error(&e)),
        }
        let file = File::open(path).map_err(|e| error(&e))?;
        let mut bytes = Vec::new();
        file.take(MAX_OVERLAY_BYTES as u64 + 1).read_to_end(&mut bytes).map_err(|e| error(&e))?;
        if bytes.len() > MAX_OVERLAY_BYTES { return Err(error(&"overlay exceeds 16 MiB")); }
        let mut overlay: Self = serde_json::from_slice(&bytes).map_err(|e| error(&e))?;
        overlay.canonicalize().map_err(|e| error(&e))?;
        Ok(Some(overlay))
    }

    /// Publish a validated sidecar, never replacing an existing non-overlay file.
    pub fn write_atomic(&mut self, path: &Path) -> Result<(), String> {
        self.canonicalize()?;
        if path.extension().and_then(|ext| ext.to_str()).is_some_and(|ext| {
            ext.eq_ignore_ascii_case("index") || ext.eq_ignore_ascii_case("qidx")
        }) { return Err("overlay output cannot be an .index or .qidx path".into()); }
        let existing = Self::read_optional(path)?;
        if let Some(existing) = &existing { existing.check_image(&self.image_sha1, false)?; }
        if let Some(old) = &existing { old.check_base(self.image_base)?; }
        let error = |message: &dyn fmt::Display| format!("{}: {message}", path.display());
        let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
        let mut temp = tempfile::NamedTempFile::new_in(parent).map_err(|e| error(&e))?;
        let mut writer = Capped { out: temp.as_file_mut(), left: MAX_OVERLAY_BYTES };
        serde_json::to_writer_pretty(&mut writer, self).map_err(|e| error(&e))?;
        writer.write_all(b"\n").map_err(|e| error(&e))?;
        temp.as_file().sync_all().map_err(|e| error(&e))?;
        if existing.is_some() { temp.persist(path).map_err(|e| error(&e))?; }
        else { temp.persist_noclobber(path).map_err(|e| error(&e))?; }
        Ok(())
    }
}

struct Capped<W> { out: W, left: usize }

impl<W: Write> Write for Capped<W> {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if bytes.len() > self.left { return Err(io::Error::other("overlay exceeds 16 MiB")); }
        let n = self.out.write(bytes)?;
        self.left -= n;
        Ok(n)
    }

    fn flush(&mut self) -> io::Result<()> { self.out.flush() }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn canonical_atomic_round_trip_and_image_binding() {
        let dir = tempfile::tempdir().expect("test directory");
        let path = dir.path().join("overlay.json");
        let mut overlay = Overlay::new(&"A".repeat(40)).expect("image digest");
        overlay.functions.insert("0x20/ctx1".into(), FunctionNote { name: Some("second".into()), ..Default::default() });
        overlay.functions.insert("0x10".into(), FunctionNote { name: Some("first".into()), ..Default::default() });
        overlay.write_atomic(&path).expect("publish overlay");
        let bytes = fs::read(&path).expect("read overlay bytes");
        let text = std::str::from_utf8(&bytes).expect("overlay UTF-8");
        assert!(text.find("\"0x10\"").expect("first key") < text.find("\"0x20/ctx1\"").expect("second key"));
        let read = Overlay::read(&path).expect("read overlay");
        assert_eq!(read.function(Pc(1, 0x20)).expect("function").name.as_deref(), Some("second"));
        assert!(read.check_image(&"b".repeat(40), false).is_err());
        assert!(read.check_image(&"b".repeat(40), true).is_ok());
        overlay.functions.insert("0x010".into(), FunctionNote::default());
        assert!(overlay.write_atomic(&path).is_err());
        assert_eq!(fs::read(&path).expect("read retained overlay"), bytes);
        assert_eq!(fs::read_dir(dir.path()).expect("read test directory").count(), 1);
    }

    #[test]
    fn typed_lookups_use_v1_keys_and_preserve_context() -> Result<(), String> {
        let mut overlay: Overlay = serde_json::from_value(serde_json::json!({
            "overlay_version": 1,
            "image_sha1": "a".repeat(40),
            "functions": { "0x1000/ctx7": { "name": "handle", "param_names": { "r0": "self" }, "provenance": "analyst" } },
            "globals": { "0x2000000": { "name": "state", "provenance": "analyst" } },
            "structs": { "State": { "provenance": "analyst", "fields": [
                { "offset": -4, "width": 32, "name": "tag" },
                { "offset": -4, "width": 8, "name": "flags" }
            ] } },
        })).map_err(|error| error.to_string())?;
        let dir = tempfile::tempdir().map_err(|error| error.to_string())?;
        let path = dir.path().join("overlay.json");
        overlay.write_atomic(&path)?;
        let overlay = Overlay::read(&path)?;
        assert_eq!(overlay.function_note_for(Pc(7, 0x1000)).and_then(|note| note.name.as_deref()), Some("handle"));
        assert!(overlay.function_note_for(Pc(0, 0x1000)).is_none());
        assert_eq!(overlay.global_note_for(StaticVa(0x2000000)).and_then(|note| note.name.as_deref()), Some("state"));
        assert!(overlay.global_note_for(StaticVa(0x2000004)).is_none());
        assert_eq!(overlay.struct_field_for("State", -4).map(|field| field.name.as_str()), Some("flags"));
        assert!(overlay.struct_field_for("State", 0).is_none());
        assert!(overlay.struct_field_for("Other", -4).is_none());
        assert_eq!(overlay.param_name_for(Pc(7, 0x1000), "r0"), Some("self"));
        assert!(overlay.param_name_for(Pc(7, 0x1000), "r1").is_none());
        assert!(overlay.param_name_for(Pc(0, 0x1000), "r0").is_none());
        Ok(())
    }

    #[test]
    fn rejects_unknown_fields_and_versions() {
        let dir = tempfile::tempdir().expect("test directory");
        let path = dir.path().join("overlay.json");
        let mut overlay = Overlay::new(&"a".repeat(40)).expect("image digest");
        overlay.overlay_version = 2;
        fs::write(&path, serde_json::to_vec(&overlay).expect("overlay JSON")).expect("test overlay");
        assert!(Overlay::read(&path).expect_err("version error").contains("overlay_version"));
        let mut value = serde_json::to_value(overlay).expect("overlay JSON");
        value["unexpected"] = true.into();
        fs::write(&path, serde_json::to_vec(&value).expect("malformed overlay JSON")).expect("test overlay");
        assert!(Overlay::read(&path).expect_err("unknown field error").contains("unknown field"));
    }
}
