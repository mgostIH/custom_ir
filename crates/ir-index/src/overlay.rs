//! Image-bound presentation metadata (**Overlay v2**).
//! Hypotheses live in the separate `hypotheses.jsonl` store and proposals in
//! `assumptions.jsonl`; no writable representation here can construct checked
//! proof or declaration authority.
//!
//! Display precedence: `Overlay v2` > project `facts/annotations.jsonl`
//! (read-only compatibility baseline) > stored archive annotations > loader names.
pub mod anchors;
pub mod stores;

pub use anchors::{
    AbiParamAnchor, AnchorResolution, AnchoredLocal, FrameSlotAnchor, FunctionAnchor, LocalAnchor,
    MachineOriginAnchor, OrphanReason, ReturnLaneHint, SiteCandidate, resolve_local_anchor,
};
pub use stores::{
    ASSUMPTIONS_VERSION, AssumptionProposal, EvidenceRef, HYPOTHESES_VERSION, HypothesisRecord,
    HypothesisStatus, migrate_v1_to_v2, read_assumptions_optional, read_hypotheses_optional,
    sync_parent_dir, write_assumptions_atomic, write_hypotheses_atomic,
};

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

pub const OVERLAY_VERSION: u32 = 2;
pub const MAX_OVERLAY_BYTES: usize = 16 << 20;

/// Explicit display precedence order across presentation layers.
pub const DISPLAY_PRECEDENCE: &[&str] = &[
    "overlay-v2",
    "project-annotations",
    "stored-archive-annotations",
    "loader-names",
];

/// Durable value wrapper enforcing per-property provenance.
/// Editing one field (e.g. a comment) cannot clobber another field's provenance.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Stamped<T> {
    pub value: T,
    pub provenance: OverlayProvenance,
}

impl<T> Stamped<T> {
    pub fn new(value: T, provenance: OverlayProvenance) -> Self {
        Self { value, provenance }
    }
}

/// Logical overlay coordinates.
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
    /// Durable monotonic on-disk revision number (distinct from process-local `GenerationId`).
    #[serde(default)]
    pub revision: u64,
    pub image_sha1: String,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub image_base: Option<u64>,
    #[serde(default)]
    pub functions: BTreeMap<String, FunctionNote>,
    #[serde(default)]
    pub globals: BTreeMap<String, GlobalNote>,
    #[serde(default)]
    pub structs: BTreeMap<String, StructDef>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub enums: BTreeMap<String, EnumDef>,
    #[serde(default)]
    pub site_notes: BTreeMap<String, SiteNote>,
}

#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum OverlayProvenance {
    #[default]
    Analyst,
    Agent,
    Imported,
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
            Self::Imported => "imported",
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
    pub name: Option<Stamped<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comment: Option<Stamped<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub return_hint: Option<Stamped<ReturnLaneHint>>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub param_names: BTreeMap<String, Stamped<String>>,
    #[serde(default, skip_serializing_if = "BTreeMap::is_empty")]
    pub param_types: BTreeMap<String, Stamped<String>>,
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub locals: Vec<AnchoredLocal>,
}

impl FunctionNote {
    pub fn name_str(&self) -> Option<&str> {
        self.name.as_ref().map(|s| s.value.as_str())
    }
    pub fn comment_str(&self) -> Option<&str> {
        self.comment.as_ref().map(|s| s.value.as_str())
    }
    pub fn is_empty(&self) -> bool {
        self.name.is_none()
            && self.comment.is_none()
            && self.return_hint.is_none()
            && self.param_names.is_empty()
            && self.param_types.is_empty()
            && self.locals.is_empty()
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct GlobalNote {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub name: Option<Stamped<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub type_hint: Option<Stamped<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comment: Option<Stamped<String>>,
}

impl GlobalNote {
    pub fn name_str(&self) -> Option<&str> {
        self.name.as_ref().map(|s| s.value.as_str())
    }
    pub fn type_hint_str(&self) -> Option<&str> {
        self.type_hint.as_ref().map(|s| s.value.as_str())
    }
    pub fn comment_str(&self) -> Option<&str> {
        self.comment.as_ref().map(|s| s.value.as_str())
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct StructDef {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub size: Option<Stamped<u64>>,
    pub fields: Vec<StructField>,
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
    pub enum_ref: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comment: Option<String>,
    #[serde(default)]
    pub provenance: OverlayProvenance,
}

fn deserialize_u64_key_map<'de, D>(deserializer: D) -> Result<BTreeMap<u64, Stamped<String>>, D::Error>
where
    D: serde::Deserializer<'de>,
{
    struct U64KeyMapVisitor;
    impl<'de> serde::de::Visitor<'de> for U64KeyMapVisitor {
        type Value = BTreeMap<u64, Stamped<String>>;
        fn expecting(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
            f.write_str("a map from decimal u64 string keys to stamped enum labels")
        }
        fn visit_map<A>(self, mut map: A) -> Result<Self::Value, A::Error>
        where
            A: serde::de::MapAccess<'de>,
        {
            // Insert directly from MapAccess so duplicate raw keys (e.g. "0" and "0")
            // and numeric aliases (e.g. "0" and "00") are both rejected before overwrite.
            let mut out = BTreeMap::new();
            while let Some((k, v)) = map.next_entry::<String, Stamped<String>>()? {
                let parsed = k
                    .parse::<u64>()
                    .map_err(|e| serde::de::Error::custom(format!("invalid u64 enum member key {k:?}: {e}")))?;
                if out.insert(parsed, v).is_some() {
                    return Err(serde::de::Error::custom(format!("duplicate enum member key {parsed}")));
                }
            }
            Ok(out)
        }
    }
    deserializer.deserialize_map(U64KeyMapVisitor)
}

/// Exact-width enum or bitflag definition (display hints only).
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct EnumDef {
    /// Exact width in bits (8, 16, 32, or 64).
    pub width: u16,
    /// When true, format matching bits as `FLAG_A | FLAG_B | 0x80` preserving unknown bits numerically.
    #[serde(default)]
    pub bitflags: bool,
    #[serde(deserialize_with = "deserialize_u64_key_map")]
    pub members: BTreeMap<u64, Stamped<String>>,
}

impl EnumDef {
    /// Format a concrete integer value of exact bit width `access_bits`.
    /// Returns `None` on width mismatch so display hints never guess width.
    pub fn format_value(&self, value: u64, access_bits: u16) -> Option<String> {
        if self.width != access_bits || self.members.is_empty() {
            return None;
        }
        let mask = if self.width == 64 { u64::MAX } else { (1u64 << self.width) - 1 };
        let v = value & mask;
        if !self.bitflags {
            return self.members.get(&v).map(|s| s.value.clone());
        }
        if v == 0 {
            return self.members.get(&0).map(|s| s.value.clone());
        }
        let mut remaining = v;
        let mut parts = Vec::new();
        for (&bit, label) in &self.members {
            if bit != 0 && (bit & mask) == bit && (remaining & bit) == bit {
                parts.push(label.value.clone());
                remaining &= !bit;
            }
        }
        if parts.is_empty() {
            return None;
        }
        if remaining != 0 {
            parts.push(format!("{remaining:#x}"));
        }
        Some(parts.join(" | "))
    }
}

#[derive(Clone, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct SiteNote {
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub comment: Option<Stamped<String>>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decoded_string: Option<String>,
    /// Alternate decoding when the same bytes also look like a different string.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub decoded_utf16le: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evaluated_bytes_hex: Option<String>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub evaluated_provenance: Option<OverlayProvenance>,
}

impl SiteNote {
    pub fn comment_str(&self) -> Option<&str> {
        self.comment.as_ref().map(|s| s.value.as_str())
    }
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

    pub fn explicit_coordinate(coord: &str) -> bool {
        coord.starts_with("0x") || coord.starts_with("0X") || coord.contains("/ctx")
    }

    pub fn function(value: &str) -> Result<Option<Self>, String> {
        let coord = value.rsplit_once('@').map_or(value, |(_, pc)| pc);
        let unsigned = coord.strip_prefix(['+', '-']).unwrap_or(coord);
        let shaped = Self::explicit_coordinate(unsigned)
            || (unsigned != coord || coord.starts_with(|c: char| c.is_ascii_digit()))
                && !unsigned.is_empty() && unsigned.bytes().all(|b| b.is_ascii_hexdigit());
        if !shaped { return Ok(None); }
        Self::parse(coord).map(Some).ok_or_else(|| format!("invalid function coordinate {value:?}; expected hex PC[/ctxN]"))
    }

    fn target_profile(isa: &str) -> Option<arch_common::TargetProfile> {
        let isa: arch_common::Isa = isa.parse().ok()?;
        arch_common::TargetProfile::for_format(isa, arch_common::BinaryFormat::Raw)
    }

    pub fn instruction(self, isa: &str) -> Result<Self, String> {
        let Some(profile) = Self::target_profile(isa) else {
            return Ok(self);
        };
        if matches!(profile.isa(), arch_common::Isa::Gba)
            && let Some(ctx) = self.context
            && (self.pc & 1 != 0
                || (ctx != arch_common::registers::gba::ARM.0
                    && ctx != arch_common::registers::gba::THUMB.0))
        {
            return Err(format!("invalid or conflicting instruction context at {self}"));
        }
        self.normalize_for(profile)
    }

    pub fn resolve(self, default: u32) -> Pc { Pc(self.context.unwrap_or(default), self.pc) }

    /// Normalize an untagged abstract Thumb bit tag without enforcing machine-domain
    /// bounds. Checked machine decoding uses [`TargetProfile::decode_code_pointer`].
    pub fn arm(self) -> Self {
        if self.context.is_none() && self.pc & 1 != 0 {
            Self { pc: self.pc & !1, context: Some(arch_common::registers::gba::THUMB.0) }
        } else {
            self
        }
    }

    pub fn mips(self) -> Result<Self, String> {
        let pc = arch_common::TargetProfile::mips_o32_n64()
            .canonicalize_data(self.pc)
            .map_err(|_| format!("non-canonical MIPS PC {:#x}", self.pc))?;
        Ok(Self { pc, ..self })
    }

    fn normalize_for(self, profile: arch_common::TargetProfile) -> Result<Self, String> {
        match profile.isa() {
            arch_common::Isa::Gba => {
                if self.context.is_none() && self.pc & 1 != 0 {
                    let (ctx, pc) = profile
                        .decode_code_pointer(self.pc)
                        .map_err(|_| format!("invalid or conflicting instruction context at {self}"))?;
                    Ok(Self { pc, context: Some(ctx.0) })
                } else {
                    Ok(self)
                }
            }
            arch_common::Isa::MipsO32 => {
                let pc = profile
                    .canonicalize_data(self.pc)
                    .map_err(|_| format!("non-canonical MIPS PC {:#x}", self.pc))?;
                Ok(Self { pc, ..self })
            }
            arch_common::Isa::X86_64 => Ok(self),
        }
    }

    pub fn normalize(self, isa: &str) -> Result<Self, String> {
        match Self::target_profile(isa) {
            Some(profile) => self.normalize_for(profile),
            None => Ok(self),
        }
    }
}

impl fmt::Display for PcSelector {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(out, "{:#x}", self.pc)?;
        if let Some(ctx) = self.context { write!(out, "/ctx{ctx}")?; }
        Ok(())
    }
}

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
        Ok(Self {
            overlay_version: OVERLAY_VERSION,
            revision: 0,
            image_sha1: image_sha1.to_ascii_lowercase(),
            image_base: None,
            functions: BTreeMap::new(),
            globals: BTreeMap::new(),
            structs: BTreeMap::new(),
            enums: BTreeMap::new(),
            site_notes: BTreeMap::new(),
        })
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
                .map(|s| s.value.as_str())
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
        if self.overlay_version == 1 {
            return Err("overlay_version 1 requires explicit migration to Overlay v2 (`custom-ir overlay migrate`)".into());
        }
        if self.overlay_version != OVERLAY_VERSION {
            return Err(format!("unsupported overlay_version {}; expected {OVERLAY_VERSION}", self.overlay_version));
        }
        if !crate::is_sha1(&self.image_sha1) { return Err("overlay image_sha1 must be 40 hexadecimal digits".into()); }
        self.image_sha1.make_ascii_lowercase();
        let canonical_pc = |key: &str| parse_pc(key).is_some_and(|pc| pc_key(pc).to_string() == key);
        let named = |name: &str| !name.trim().is_empty() && !name.chars().any(char::is_control);
        for (key, note) in &self.functions {
            if !canonical_pc(key)
                || !note.name.as_ref().is_none_or(|s| named(&s.value))
                || note.param_names.iter().any(|(reg, name)| !named(reg) || !named(&name.value))
                || note.param_types.iter().any(|(reg, hint)| !named(reg) || !named(&hint.value))
            { return Err(format!("invalid overlay function {key:?}")); }
            if let Some(ret) = &note.return_hint {
                ret.value.validate(named).map_err(|e| format!("overlay function {key:?}: {e}"))?;
            }
            for local in &note.locals {
                local.validate(named).map_err(|e| format!("overlay function {key:?}: {e}"))?;
            }
        }
        for (key, note) in &self.globals {
            if !parse_address(key).is_some_and(|addr| format!("{addr:#x}") == *key)
                || !note.name.as_ref().is_none_or(|s| named(&s.value))
                || !note.type_hint.as_ref().is_none_or(|s| named(&s.value))
            { return Err(format!("invalid overlay global {key:?}")); }
        }
        for (name, def) in &mut self.structs {
            if !named(name) || def.size.as_ref().is_some_and(|s| s.value == 0) {
                return Err(format!("invalid overlay struct {name:?}"));
            }
            let size = def.size.as_ref().map(|s| s.value);
            for field in &def.fields {
                if !named(&field.name)
                    || !field.type_hint.as_deref().is_none_or(named)
                    || !field.enum_ref.as_deref().is_none_or(named)
                    || field.width == 0 || !field.width.is_multiple_of(8)
                    || (field.offset >= 0 && size.is_some_and(|size| {
                        field.offset as u64 + u64::from(field.width / 8) > size
                    }))
                { return Err(format!("invalid overlay field {:?} in {name:?}", field.name)); }
            }
            def.fields.sort_by(|a, b| (a.offset, &a.name).cmp(&(b.offset, &b.name)));
        }
        for (name, def) in &self.enums {
            if !named(name) || !matches!(def.width, 8 | 16 | 32 | 64) {
                return Err(format!("invalid overlay enum {name:?} (expected valid identifier and width 8, 16, 32, or 64)"));
            }
            let mask = if def.width == 64 { u64::MAX } else { (1u64 << def.width) - 1 };
            for (&val, label) in &def.members {
                if (val & mask) != val || !named(&label.value) {
                    return Err(format!("invalid member {val:#x} in overlay enum {name:?}"));
                }
            }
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
        let probe: serde_json::Value = serde_json::from_slice(&bytes).map_err(|e| error(&e))?;
        if probe.get("overlay_version").and_then(serde_json::Value::as_u64) == Some(1) {
            return Err(error(&"overlay_version 1 requires explicit migration to Overlay v2 (`custom-ir overlay migrate`)"));
        }
        let mut overlay: Self = serde_json::from_value(probe).map_err(|e| error(&e))?;
        overlay.canonicalize().map_err(|e| error(&e))?;
        Ok(Some(overlay))
    }

    /// Replace an existing file (including legacy v1 during explicit migration)
    /// atomically with a canonical Overlay v2 document and fsynced parent directory.
    pub fn write_replace_atomic(&mut self, path: &Path) -> Result<(), String> {
        self.canonicalize()?;
        if path.extension().and_then(|ext| ext.to_str()).is_some_and(|ext| {
            ext.eq_ignore_ascii_case("index") || ext.eq_ignore_ascii_case("qidx")
        }) { return Err("overlay output cannot be an .index or .qidx path".into()); }
        let error = |message: &dyn fmt::Display| format!("{}: {message}", path.display());
        let parent = path.parent().filter(|p| !p.as_os_str().is_empty()).unwrap_or_else(|| Path::new("."));
        let existed = path.exists();
        let mut temp = tempfile::NamedTempFile::new_in(parent).map_err(|e| error(&e))?;
        let mut writer = Capped { out: temp.as_file_mut(), left: MAX_OVERLAY_BYTES };
        serde_json::to_writer_pretty(&mut writer, self).map_err(|e| error(&e))?;
        writer.write_all(b"\n").map_err(|e| error(&e))?;
        temp.as_file().sync_all().map_err(|e| error(&e))?;
        if existed { temp.persist(path).map_err(|e| error(&e))?; }
        else { temp.persist_noclobber(path).map_err(|e| error(&e))?; }
        sync_parent_dir(parent).map_err(|e| error(&e))?;
        Ok(())
    }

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
        sync_parent_dir(parent).map_err(|e| error(&e))?;
        Ok(())
    }
}

pub(crate) struct Capped<W> { pub(crate) out: W, pub(crate) left: usize }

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
    fn canonical_v2_round_trip_and_image_binding() {
        let dir = tempfile::tempdir().expect("test directory");
        let path = dir.path().join("overlay.json");
        let mut overlay = Overlay::new(&"A".repeat(40)).expect("image digest");
        overlay.functions.insert("0x20/ctx1".into(), FunctionNote {
            name: Some(Stamped::new("second".into(), OverlayProvenance::Analyst)),
            ..Default::default()
        });
        overlay.functions.insert("0x10".into(), FunctionNote {
            name: Some(Stamped::new("first".into(), OverlayProvenance::Agent)),
            ..Default::default()
        });
        overlay.write_atomic(&path).expect("publish overlay");
        let bytes = fs::read(&path).expect("read overlay bytes");
        let text = std::str::from_utf8(&bytes).expect("overlay UTF-8");
        assert!(text.find("\"0x10\"").expect("first key") < text.find("\"0x20/ctx1\"").expect("second key"));
        let read = Overlay::read(&path).expect("read overlay");
        assert_eq!(read.function(Pc(1, 0x20)).and_then(FunctionNote::name_str), Some("second"));
        assert_eq!(read.function(Pc(0, 0x10)).and_then(|f| f.name.as_ref()).map(|s| s.provenance), Some(OverlayProvenance::Agent));
        assert!(read.check_image(&"b".repeat(40), false).is_err());
        assert!(read.check_image(&"b".repeat(40), true).is_ok());
        overlay.functions.insert("0x010".into(), FunctionNote::default());
        assert!(overlay.write_atomic(&path).is_err());
        assert_eq!(fs::read(&path).expect("read retained overlay"), bytes);
    }

    #[test]
    fn rejects_v1_on_direct_load_and_migrates_idempotently() -> Result<(), String> {
        let dir = tempfile::tempdir().map_err(|e| e.to_string())?;
        let path = dir.path().join("legacy.json");
        let v1 = serde_json::json!({
            "overlay_version": 1,
            "image_sha1": "a".repeat(40),
            "functions": { "0x100": { "name": "f", "param_names": { "rdi": "p" }, "provenance": "analyst" } },
            "structs": { "S": { "size": 8, "provenance": "debug-info", "fields": [{ "offset": 0, "width": 32, "name": "x" }] } },
            "hypotheses": [{
                "id": "h1", "entry": "0x100", "kind": "non-null", "claim": {"reg": "rdi"},
                "status": "proved-receipt", "provenance": "observed-hypothesis"
            }]
        });
        let raw = serde_json::to_vec(&v1).map_err(|e| e.to_string())?;
        fs::write(&path, &raw).map_err(|e| e.to_string())?;
        assert!(Overlay::read(&path).expect_err("v1 rejected").contains("migration"));

        let (v2, hyps) = migrate_v1_to_v2(&raw)?;
        assert_eq!(v2.overlay_version, OVERLAY_VERSION);
        assert_eq!(hyps.len(), 1);
        assert_eq!(hyps[0].legacy_status, Some(HypothesisStatus::ProvedReceipt));
        assert_eq!(v2.function(Pc(0, 0x100)).and_then(FunctionNote::name_str), Some("f"));

        let v2_bytes = serde_json::to_vec(&v2).map_err(|e| e.to_string())?;
        let (v2_again, hyps_again) = migrate_v1_to_v2(&v2_bytes)?;
        assert_eq!(v2_again, v2);
        assert!(hyps_again.is_empty());
        Ok(())
    }

    #[test]
    fn enum_bitflags_preserve_unknown_bits_and_check_width() {
        let mut members = BTreeMap::new();
        members.insert(0x01, Stamped::new("FLAG_A".into(), OverlayProvenance::Analyst));
        members.insert(0x04, Stamped::new("FLAG_B".into(), OverlayProvenance::Analyst));
        let def = EnumDef { width: 8, bitflags: true, members };
        assert_eq!(def.format_value(0x85, 8).as_deref(), Some("FLAG_A | FLAG_B | 0x80"));
        assert_eq!(def.format_value(0x05, 32), None);
        assert_eq!(def.format_value(0x80, 8), None);
    }

    #[test]
    fn anchor_resolution_prefers_exact_body_and_orphans_on_ambiguity() {
        let anchor = AnchoredLocal {
            body_id: Some("a1b2".into()),
            anchor: LocalAnchor::Frame(FrameSlotAnchor { entry_sp_offset: -16, width_bits: 32, scope_end_offset: None }),
            name: Stamped::new("counter".into(), OverlayProvenance::Analyst),
            type_hint: None, enum_ref: None, comment: None,
        };
        let frame = Some(FrameSlotAnchor { entry_sp_offset: -16, width_bits: 32, scope_end_offset: None });
        let exact = [SiteCandidate { body_id: "a1b2", origin: None, frame, abi_reg: None,
            synthetic: false, overlapping_lifetime: false, ambiguous_derived: false, unsupported_realignment: false }];
        assert_eq!(resolve_local_anchor(&anchor, Some("a1b2"), &exact), (AnchorResolution::ExactBody, Some(0)));
        // Active body c3d4 must NEVER remap into a candidate belonging to unrelated body a1b2.
        assert_eq!(resolve_local_anchor(&anchor, Some("c3d4"), &exact), (AnchorResolution::Orphaned(OrphanReason::NotFound), None));
        let same_body_remap = [SiteCandidate { body_id: "c3d4", ..exact[0] }];
        assert_eq!(resolve_local_anchor(&anchor, Some("c3d4"), &same_body_remap), (AnchorResolution::UniqueDisplayRemap, Some(0)));
        let ambig = [same_body_remap[0], same_body_remap[0]];
        assert_eq!(resolve_local_anchor(&anchor, Some("c3d4"), &ambig), (AnchorResolution::Orphaned(OrphanReason::AmbiguousDerived), None));
        let overlap = [SiteCandidate { overlapping_lifetime: true, ..exact[0] }];
        assert_eq!(resolve_local_anchor(&anchor, Some("a1b2"), &overlap), (AnchorResolution::Orphaned(OrphanReason::OverlappingLifetime), None));
    }
}
