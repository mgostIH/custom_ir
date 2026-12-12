//! Overlay transactions can only publish to the path chosen at server startup.
use std::{collections::BTreeMap, path::PathBuf};

use ir_analysis::Pc;
use ir_index::{WorkspaceSession, overlay::{
    FunctionNote, GlobalNote, Overlay, OverlayProvenance, SiteNote, StructDef, StructField, parse_address, parse_pc, pc_key, site_key,
}};
use serde::Deserialize;
use serde_json::{Value, json};

use super::{InvalidParams, invalid, parse};
use crate::image_bytes::Image;

pub(super) struct State {
    pub value: Option<Overlay>,
    output: Option<PathBuf>,
}

impl State {
    pub fn open(path: Option<PathBuf>, writable: bool, image: Option<&Image>, index: Option<&WorkspaceSession>) -> Result<Self, String> {
        let Some(path) = path else {
            if writable { return Err("--writable-overlay requires --overlay PATH".into()); }
            return Ok(Self { value: None, output: None });
        };
        let digest = image.map(Image::digest).or_else(|| index.map(|i| i.header().semantic_contract.sha1.as_str()));
        let value = if writable {
            let digest = digest.ok_or("--writable-overlay requires a startup image or index")?;
            if let Some(overlay) = Overlay::read_optional(&path)? {
                overlay
            } else {
                let mut overlay = Overlay::new(digest)?;
                overlay.image_base = image.map(Image::load_base)
                    .or_else(|| index.and_then(|index| crate::overlay::index_base(index.header())));
                overlay
            }
        } else { Overlay::read(&path)? };
        if let Some(image) = image {
            value.check_image(image.digest(), false)?;
            value.check_base(Some(image.load_base()))?;
        }
        if let Some(index) = index {
            value.check_image(&index.header().semantic_contract.sha1, false)?;
            value.check_base(crate::overlay::index_base(index.header()))?;
        }
        Ok(Self { value: Some(value), output: writable.then_some(path) })
    }

    pub fn writable(&self) -> bool { self.output.is_some() }

    pub fn check_index(&self, index: &WorkspaceSession) -> Result<(), String> {
        if let Some(overlay) = &self.value {
            overlay.check_image(&index.header().semantic_contract.sha1, false)?;
            overlay.check_base(crate::overlay::index_base(index.header()))?;
        }
        Ok(())
    }

    pub fn write(&mut self, tool: &str, arguments: Value, index: Option<&mut WorkspaceSession>, image: Option<&Image>) -> Result<(), InvalidParams> {
        let mips = matches!(image, Some(Image::N64 { .. }))
            || index.as_ref().is_some_and(|index| (index.header().semantic_contract.isa.as_str(), index.header().semantic_contract.abi.as_str()) == ("mips", "o32"));
        let path = self.output.as_deref().ok_or_else(|| invalid("unknown tool"))?;
        let overlay = self.value.as_mut().expect("writable overlay loaded at startup");
        if let Some(index) = &index { overlay.check_image(&index.header().semantic_contract.sha1, false).map_err(invalid)?; }
        if let Some(image) = image { overlay.check_image(image.digest(), false).map_err(invalid)?; }
        // Requests may omit optional fields, but null is never accepted,
        // including inside field geometry and parameter-name maps.
        if contains_null(&arguments) { return Err(invalid("overlay arguments do not accept null")); }
        let change = match tool {
            "annotate_symbol" => {
                let Annotate { kind, target, name, comment, param_names, param_types, provenance } = parse(arguments)?;
                if name.is_none() && comment.is_none() && param_names.is_none() && param_types.is_none() {
                    return Err(invalid("annotate_symbol needs a name, comment, or parameter metadata"));
                }
                match kind {
                    SymbolKind::Function => {
                        let entry = function(overlay, index, image, &target, mips)?;
                        let mut note = overlay.function(entry).cloned().unwrap_or_else(|| FunctionNote {
                            provenance: OverlayProvenance::Agent, ..Default::default()
                        });
                        if name.is_some() { note.name = name; }
                        if comment.is_some() { note.comment = comment; }
                        if let Some(params) = param_names { note.param_names.extend(params); }
                        if let Some(types) = param_types { note.param_types.extend(types); }
                        if let Some(provenance) = provenance { note.provenance = provenance; }
                        Change::Function(pc_key(entry).to_string(), Some(note))
                    }
                    SymbolKind::Global => {
                        if param_names.is_some() || param_types.is_some() { return Err(invalid("parameter metadata is only valid for functions")); }
                        let addr = parse_address(&target).ok_or_else(|| invalid("expected a hexadecimal global address"))?;
                        let mut note = overlay.global(addr).cloned().unwrap_or_else(|| GlobalNote {
                            provenance: OverlayProvenance::Agent, ..Default::default()
                        });
                        if name.is_some() { note.name = name; }
                        if comment.is_some() { note.comment = comment; }
                        if let Some(provenance) = provenance { note.provenance = provenance; }
                        Change::Global(format!("{addr:#x}"), Some(note))
                    }
                }
            }
            "define_struct" => {
                let Define { name, size, fields, provenance } = parse(arguments)?;
                Change::Struct(name, Some(StructDef { size, fields, provenance: provenance.unwrap_or(OverlayProvenance::Agent) }))
            }
            "add_site_note" => {
                let Note { function: owner, pc, comment, decoded_string, evaluated_bytes_hex, provenance } = parse(arguments)?;
                if comment.is_none() && decoded_string.is_none() && evaluated_bytes_hex.is_none() {
                    return Err(invalid("add_site_note needs a comment, decoded string, or evaluated bytes"));
                }
                let entry = function(overlay, index, image, &owner, mips)?;
                let mut source = parse_pc(&pc).ok_or_else(|| invalid("expected a hexadecimal site PC with optional context"))?;
                if !pc.contains("/ctx") { source.0 = entry.0; }
                if mips { source = canonical_mips(source); }
                let mut note = overlay.site(entry, source).cloned().unwrap_or_else(|| SiteNote {
                    provenance: OverlayProvenance::Agent, ..Default::default()
                });
                if comment.is_some() {
                    note.comment = comment;
                    if let Some(provenance) = provenance { note.provenance = provenance; }
                }
                if decoded_string.is_some() || evaluated_bytes_hex.is_some() {
                    note.evaluated_provenance = Some(provenance.unwrap_or(OverlayProvenance::Agent));
                }
                if decoded_string.is_some() { note.decoded_string = decoded_string; }
                if evaluated_bytes_hex.is_some() { note.evaluated_bytes_hex = evaluated_bytes_hex; }
                Change::Site(site_key(entry, source).to_string(), Some(note))
            }
            _ => return Err(invalid("unknown tool")),
        };
        let undo = change.apply(overlay);
        if let Err(error) = overlay.write_atomic(path) {
            undo.apply(overlay);
            return Err(invalid(error));
        }
        Ok(())
    }
}

fn contains_null(value: &Value) -> bool {
    match value {
        Value::Null => true,
        Value::Array(values) => values.iter().any(contains_null),
        Value::Object(values) => values.values().any(contains_null),
        Value::Bool(_) | Value::Number(_) | Value::String(_) => false,
    }
}

fn function(overlay: &Overlay, index: Option<&mut WorkspaceSession>, image: Option<&Image>, target: &str, mips: bool) -> Result<Pc, InvalidParams> {
    if target.trim().is_empty() || target.len() > 1024 || !target.chars().all(crate::image_bytes::printable) {
        return Err(invalid("expected a printable nonempty function selector up to 1024 bytes"));
    }
    if let Some(index) = index {
        match index.select_entry(target, Some(overlay)) {
            Ok(entry) => return Ok(if mips { canonical_mips(entry) } else { entry }),
            Err(error) if !error.starts_with("no indexed function or target matching") => return Err(invalid(error)),
            Err(_) => {}
        }
    }
    let mut found = overlay.functions.iter().filter_map(|(key, note)| {
        (note.name.as_deref() == Some(target)).then(|| parse_pc(key)).flatten()
    });
    if let Some(first) = found.next() {
        if found.next().is_some() { return Err(invalid("ambiguous overlay function; use PC/context")); }
        return Ok(if mips { canonical_mips(first) } else { first });
    }
    let pc = parse_pc(target).ok_or_else(|| invalid("unknown function name or PC"))?;
    if mips { return Ok(canonical_mips(pc)); }
    if target.contains("/ctx") { return Ok(pc); }
    let abi = match image {
        Some(Image::Pe(_)) => &arch_x86::WIN64,
        Some(Image::Elf(_)) => &arch_x86::SYSV,
        Some(Image::Real { .. }) => &arch_gba::AAPCS,
        Some(Image::N64 { .. }) => &arch_mips::O32,
        None => return Ok(pc),
    };
    (abi.code_pointer)(pc.1).map(Pc::from).ok_or_else(|| invalid("invalid guest function pointer"))
}

fn canonical_mips(Pc(context, address): Pc) -> Pc {
    Pc(context, u32::try_from(address).map_or(address, |raw| i64::from(raw as i32) as u64))
}

enum Change {
    Function(String, Option<FunctionNote>), Global(String, Option<GlobalNote>),
    Struct(String, Option<StructDef>), Site(String, Option<SiteNote>),
}

impl Change {
    fn apply(self, overlay: &mut Overlay) -> Self {
        fn replace<T>(map: &mut BTreeMap<String, T>, key: String, value: Option<T>) -> (String, Option<T>) {
            let old = match value {
                Some(value) => map.insert(key.clone(), value),
                None => map.remove(&key),
            };
            (key, old)
        }
        match self {
            Self::Function(k, v) => { let (k, old) = replace(&mut overlay.functions, k, v); Self::Function(k, old) }
            Self::Global(k, v) => { let (k, old) = replace(&mut overlay.globals, k, v); Self::Global(k, old) }
            Self::Struct(k, v) => { let (k, old) = replace(&mut overlay.structs, k, v); Self::Struct(k, old) }
            Self::Site(k, v) => { let (k, old) = replace(&mut overlay.site_notes, k, v); Self::Site(k, old) }
        }
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "lowercase")]
enum SymbolKind { Function, Global }

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Annotate {
    kind: SymbolKind,
    target: String,
    name: Option<String>,
    comment: Option<String>,
    param_names: Option<BTreeMap<String, String>>,
    param_types: Option<BTreeMap<String, String>>,
    provenance: Option<OverlayProvenance>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Define {
    name: String,
    size: Option<u64>,
    fields: Vec<StructField>,
    provenance: Option<OverlayProvenance>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct Note {
    function: String,
    pc: String,
    comment: Option<String>,
    decoded_string: Option<String>,
    evaluated_bytes_hex: Option<String>,
    provenance: Option<OverlayProvenance>,
}

pub(super) fn tools() -> [Value; 3] {
    let tool = super::tool;
    let string = json!({"type": "string"});
    let provenance = json!({"type": "string", "enum": ["analyst", "agent", "evaluated-constant", "rtti", "debug-info"]});
    [
        tool("annotate_symbol", "Record a presentation-only function or global label in the startup-bound overlay.",
            json!({"kind": {"type": "string", "enum": ["function", "global"]}, "target": string,
                "name": string, "comment": string, "param_names": {"type": "object", "additionalProperties": string},
                "param_types": {"type": "object", "additionalProperties": string},
                "provenance": provenance}), &["kind", "target"]),
        tool("define_struct", "Record presentation-only structure fields; offsets and sizes are in bytes, widths in bits.",
            json!({"name": string, "size": {"type": "integer", "minimum": 1}, "fields": {"type": "array", "items": {
                "type": "object", "additionalProperties": false, "required": ["offset", "width", "name"],
                "properties": {"offset": {"type": "integer"}, "width": {"type": "integer", "minimum": 8, "maximum": 65528, "multipleOf": 8},
                    "name": string, "type_hint": string, "comment": string}
            }}, "provenance": provenance}), &["name", "fields"]),
        tool("add_site_note", "Record an observation at an instruction in the startup-bound overlay.",
            json!({"function": string, "pc": string, "comment": string, "decoded_string": string,
                "evaluated_bytes_hex": string, "provenance": provenance}), &["function", "pc"]),
    ]
}
