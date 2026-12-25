//! Image-bound project declarations and non-proof annotations.
//!
//! A project may restrict code and immutable data, never grant permission to
//! decode bytes or treat a memory location as constant on its own. Load and
//! validate the project, check the exact image identity, then clip independent
//! image admission before using the facts. Only under its
//! `declared-callee-contracts` contract does a project say what code does:
//! the bodies of [`contracts`], which whatever is analyzed against them marks.
//! An optional package reference identifies untrusted v3 inputs. Only the
//! receipt checker can issue evidence after rechecking against the image.
pub mod contracts;
pub use contracts::{Allocation, CalleeContract};

pub(crate) fn is_backed_by(image: &[u8], body: &[u8]) -> bool {
    let image = image.as_ptr_range();
    let body = body.as_ptr_range();
    !body.is_empty() && image.start.addr() <= body.start.addr() && body.end.addr() <= image.end.addr()
}

use crate::{discover::{self, Discovery, IndirectResolver, Limits}, frame::FrameContract, Pc};
use arch_common::{Abi, Isa, Lifted, ProjectPolicy};
use ir_core::{ast::ContextId, memory::MemoryContract, provenance::Address};
use ir_passes::saturate::RulePacks;
use serde::{Deserialize, Serialize, de::DeserializeOwned};
use std::{
    collections::{BTreeMap, BTreeSet}, fs, io::{self, BufRead, BufReader, Read}, path::{Path, PathBuf},
};

const MAX_PROJECT_TEXT_BYTES: usize = 16 * 1024 * 1024;
const MAX_FACT_FILE_BYTES: usize = 128 * 1024 * 1024;

#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct Manifest {
    pub version: u32,
    pub sha1: String,
    pub isa: String,
    pub abi: String,
    /// Required for x86 callee declarations, including absolute import PCs.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub load_base: Option<u64>,
    #[serde(default)]
    pub contracts: Vec<String>,
    #[serde(default)]
    pub rule_packs: Vec<String>,
    #[serde(default)]
    pub code: Vec<CodeRange>,
    #[serde(default)]
    pub memory: Vec<MemoryRange>,
    /// Library indexes whose export tables calls of the image bind to, as
    /// with `--link NAME=INDEX`.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    pub linked_libraries: Vec<LinkedLibrarySpec>,
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub receipt_package: Option<ReceiptPackage>,
}

/// Project-relative directory, not an assertion about the referenced proofs.
#[derive(Clone, Debug, Deserialize, Serialize)]
#[serde(deny_unknown_fields, tag = "format")]
pub enum ReceiptPackage {
    #[serde(rename = "custom-ir-receipts-v5")]
    V5 { path: String },
}

/// A library a project links: its name (a PE DLL name) and its index, by a
/// project-relative path.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct LinkedLibrarySpec {
    pub name: String,
    pub index: String,
}

/// One mode-specific half-open range; the caller must still check its byte mapping.
#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(deny_unknown_fields)]
pub struct CodeRange {
    pub context: u32,
    pub start: u64,
    pub end: u64,
}

impl CodeRange {
    pub fn contains(self, address: Address, len: u64) -> bool {
        len != 0 && self.context == address.context.0 && self.start <= address.pc
            && address.pc.checked_add(len).is_some_and(|end| end <= self.end)
    }
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum MemoryKind { Immutable, Mutable, Mmio }

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct MemoryRange {
    pub start: u64,
    pub end: u64,
    pub kind: MemoryKind,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum TargetOrigin { Human, Observed }

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ByteRange { pub start: u64, pub end: u64 }

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RelativeRange {
    pub register: u16,
    /// Half-open byte offsets relative to the entry value of an ABI parameter.
    pub start: i64,
    pub end: i64,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum TargetKind { Branch, Call, Entry }

#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct TargetHint {
    pub source: Address,
    pub target: Address,
    /// `Observed` is an externally reported sample, not a witness verified by this loader.
    pub origin: TargetOrigin,
    pub kind: TargetKind,
    pub evidence: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct TargetRecord {
    source: Pc,
    target: Pc,
    origin: TargetOrigin,
    kind: TargetKind,
    evidence: Option<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct EntryRecord { address: Pc, name: String }

#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(default, deny_unknown_fields)]
pub struct Annotations {
    pub functions: Vec<FunctionAnnotation>,
    pub objects: Vec<ObjectAnnotation>,
    pub structs: Vec<StructAnnotation>,
    pub fields: Vec<FieldAnnotation>,
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct FunctionAnnotation { pub address: Pc, pub name: String }

#[derive(Clone, Copy, Debug, Deserialize, Eq, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum ObjectKind { Global, Cell }

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ObjectAnnotation { pub base: u64, pub kind: ObjectKind, pub name: String }

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct StructAnnotation { pub base: u64, pub kind: ObjectKind, pub name: String }

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum FieldDirection { Read, Write, ReadWrite }

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct FieldAnnotation {
    pub base: u64,
    pub kind: ObjectKind,
    pub offset: i64,
    pub name: String,
    /// Access width in bits, not an allocation extent or a type constraint.
    pub width: Option<u16>,
    pub direction: Option<FieldDirection>,
}

impl FieldAnnotation {
    /// Check only a witnessed operation at this field offset. Missing evidence is not a conflict.
    pub fn conflicts(&self, observed_width_bits: u16, write: bool) -> bool {
        self.width.is_some_and(|width| width != observed_width_bits)
            || matches!((self.direction, write), (Some(FieldDirection::Read), true) | (Some(FieldDirection::Write), false))
    }
}

#[derive(Deserialize)]
#[serde(tag = "type", rename_all = "snake_case")]
enum AnnotationRecord {
    Fn(FunctionAnnotation),
    Global(GlobalAnnotation),
    Cell(GlobalAnnotation),
    Struct(StructAnnotation),
    Field(FieldAnnotation),
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct GlobalAnnotation { base: u64, name: String }

impl Annotations {
    pub fn validate(&self) -> Result<(), String> {
        unique(self.functions.iter().map(|ann| (ann.address, ann.name.as_str())), "function annotation")?;
        unique(self.objects.iter().map(|ann| ((ann.base, ann.kind), ann.name.as_str())), "object annotation")?;
        unique(self.structs.iter().map(|ann| ((ann.base, ann.kind), ann.name.as_str())), "struct annotation")?;
        unique(self.fields.iter().map(|ann| ((ann.base, ann.kind, ann.offset), ann.name.as_str())), "field annotation")?;
        for ann in &self.fields {
            if ann.width == Some(0) {
                return Err(format!("zero width for field {:?}", ann.name));
            }
            if ann.kind == ObjectKind::Global {
                let bytes = u64::from(ann.width.unwrap_or(1)).div_ceil(8);
                if ann.base.checked_add_signed(ann.offset).and_then(|start| start.checked_add(bytes - 1)).is_none() {
                    return Err(format!("address overflow for field {:?}", ann.name));
                }
            }
        }
        Ok(())
    }

    pub fn function_name(&self, address: Address) -> Option<&str> {
        self.function_entry_name(address.into())
    }

    pub fn function_entry_name(&self, address: Pc) -> Option<&str> {
        self.functions.iter().find(|ann| ann.address == address).map(|ann| ann.name.as_str())
    }

    pub fn object_name(&self, base: u64, kind: ObjectKind) -> Option<&str> {
        self.objects.iter().find(|ann| (ann.base, ann.kind) == (base, kind)).map(|ann| ann.name.as_str())
    }

    pub fn struct_name(&self, base: u64, kind: ObjectKind) -> Option<&str> {
        self.structs.iter().find(|ann| (ann.base, ann.kind) == (base, kind)).map(|ann| ann.name.as_str())
    }

    pub fn fields_at(&self, base: u64, kind: ObjectKind) -> impl Iterator<Item = &FieldAnnotation> {
        self.fields.iter().filter(move |ann| (ann.base, ann.kind) == (base, kind))
    }
}

#[derive(Clone, Debug)]
pub struct Project {
    pub manifest: Manifest,
    pub entries: BTreeMap<Address, String>,
    pub targets: Vec<TargetHint>,
    pub annotations: Annotations,
    /// Resolved under the same no-links policy as other project files.
    pub receipt_package: Option<PathBuf>,
    /// Declared function bodies, by address; empty unless the manifest
    /// declares [`contracts::DECLARED_CALLEE_CONTRACTS`].
    pub contracts: BTreeMap<Address, CalleeContract>,
    /// The manifest's linked libraries: names and the paths of their indexes.
    pub linked_libraries: Vec<(String, PathBuf)>,
}

/// Whether to open the referenced package manifest. Ignoring it leaves the
/// reference in `Manifest` but supplies no resolved package path.
#[derive(Clone, Copy, PartialEq, Eq)]
pub enum ReceiptAccess { Ignore, Resolve }

impl Project {
    /// Static-only projection stripping any resolved receipt package reference
    /// so V32 indexing can consume non-proof project inputs while `ir-index`
    /// keeps its fail-closed guard on raw `Project` values.
    pub fn static_only(&self) -> Self {
        let mut copy = self.clone();
        copy.receipt_package = None;
        copy
    }

    pub fn load(dir: &Path) -> Result<Self, String> {
        Self::load_with(dir, |_| Ok(ReceiptAccess::Resolve))
    }

    /// Check the same manifest that will govern fact resolution, before
    /// opening any address-bearing fact, library, or package file.
    pub fn load_with(dir: &Path, admit: impl FnOnce(&Manifest) -> Result<ReceiptAccess, String>) -> Result<Self, String> {
        let root = if cfg!(target_os = "linux") && dir.starts_with("/proc/self/fd") {
            dir.to_path_buf()
        } else {
            dir.canonicalize().map_err(|error| format!("{}: {error}", dir.display()))?
        };
        if !root.is_dir() { return Err(format!("{}: expected project directory", root.display())); }
        let path = project_file(&root, "manifest.json", false)?.expect("required project file");
        let mut manifest: Manifest = serde_json::from_slice(&read(&path, MAX_PROJECT_TEXT_BYTES)?)
            .map_err(|error| format!("{}: {error}", path.display()))?;
        manifest.validate().map_err(|error| format!("manifest.json: {error}"))?;
        let receipts = admit(&manifest)?;

        let mut entries = BTreeMap::new();
        jsonl(&root, "facts/entries.jsonl", |entry: EntryRecord| {
            let addr = manifest.address(entry.address)?;
            label(&entry.name)?;
            if entries.insert(addr, entry.name).is_some() { return Err("duplicate entry address".into()); }
            Ok(())
        })?;

        let mut targets = Vec::new();
        let mut target_keys = BTreeSet::new();
        jsonl(&root, "facts/targets.jsonl", |record: TargetRecord| {
            let source = manifest.address(record.source)?;
            let target = manifest.address(record.target)?;
            if let Some(evidence) = &record.evidence { label(evidence)?; }
            if record.origin == TargetOrigin::Observed && record.evidence.is_none() {
                return Err("reported observation needs an evidence label".into());
            }
            if !target_keys.insert((source, target, record.origin, record.kind)) {
                return Err("duplicate target hint".into());
            }
            targets.push(TargetHint { source, target, origin: record.origin, kind: record.kind, evidence: record.evidence });
            Ok(())
        })?;
        targets.sort_unstable();

        let mut annotations = Annotations::default();
        jsonl(&root, "facts/annotations.jsonl", |record: AnnotationRecord| {
            match record {
                AnnotationRecord::Fn(ann) => { manifest.address(ann.address)?; annotations.functions.push(ann); }
                AnnotationRecord::Global(ann) => annotations.objects.push(ObjectAnnotation { base: ann.base, kind: ObjectKind::Global, name: ann.name }),
                AnnotationRecord::Cell(ann) => annotations.objects.push(ObjectAnnotation { base: ann.base, kind: ObjectKind::Cell, name: ann.name }),
                AnnotationRecord::Struct(ann) => annotations.structs.push(ann),
                AnnotationRecord::Field(ann) => annotations.fields.push(ann),
            }
            Ok(())
        })?;
        annotations.validate().map_err(|error| format!("facts/annotations.jsonl: {error}"))?;
        for address in annotations.objects.iter().map(|a| a.base)
            .chain(annotations.structs.iter().map(|a| a.base)).chain(annotations.fields.iter().map(|a| a.base))
        {
            manifest.memory_address(address)?;
        }
        for field in annotations.fields.iter().filter(|a| a.kind == ObjectKind::Global) {
            let bytes = u64::from(field.width.unwrap_or(1)).div_ceil(8);
            let last = field.base.checked_add_signed(field.offset).and_then(|start| start.checked_add(bytes - 1))
                .expect("validated global field coordinate");
            manifest.memory_address(last)?;
        }
        annotations.functions.sort_unstable_by_key(|ann| ann.address);
        annotations.objects.sort_unstable_by_key(|ann| (ann.base, ann.kind));
        annotations.structs.sort_unstable_by_key(|ann| (ann.base, ann.kind));
        annotations.fields.sort_unstable_by_key(|ann| (ann.base, ann.kind, ann.offset));

        if project_file(&root, "facts/summaries.jsonl", true)?.is_some() {
            return Err("legacy summary receipts are not supported; publish a v5 proof package".into());
        }
        let receipt_package = if receipts == ReceiptAccess::Resolve
            && let Some(ReceiptPackage::V5 { path }) = &manifest.receipt_package {
            use crate::receipt::wire;
            let file = project_file(&root, &format!("{path}/manifest.json"), false)?.expect("required package manifest");
            let package: wire::Manifest = wire::decode(&read(&file, wire::MAX_RECORD)?)?;
            if package.format != wire::PACKAGE || package.encoding != wire::ENCODING {
                return Err("unsupported receipt package format or encoding".into());
            }
            Some(root.join(path))
        } else { None };
        let mut declared = BTreeMap::new();
        let policy = manifest.project_policy()?;
        jsonl(&root, "facts/contracts.jsonl", |contract: CalleeContract| {
            // An unannounced file would otherwise be an assumption nothing reports.
            if !policy.allow_declared_contracts {
                return Err(format!("declared bodies need the {:?} contract in manifest.json", contracts::DECLARED_CALLEE_CONTRACTS));
            }
            contract.validate_for(&manifest)?;
            let address = manifest.address(contract.address)?;
            if declared.insert(address, contract).is_some() { return Err("duplicate declared contract address".into()); }
            if declared.len() > contracts::MAX_DECLARED_CONTRACTS {
                return Err(format!("more than {} declared contracts", contracts::MAX_DECLARED_CONTRACTS));
            }
            Ok(())
        })?;
        if policy.architecture.requires_load_base_for_declared_contracts() && !declared.is_empty() && manifest.load_base.is_none() {
            return Err("x86 callee declarations require load_base in manifest.json; regenerate the project for this loader placement".into());
        }
        let linked_libraries = manifest.linked_libraries.iter().map(|library| {
            let index = project_file(&root, &library.index, false)?.expect("required project file");
            Ok((library.name.clone(), index))
        }).collect::<Result<_, String>>()?;
        Ok(Self { manifest, entries, targets, annotations, receipt_package, contracts: declared, linked_libraries })
    }

    /// The body each declared function is analyzed as under `abi`, on a
    /// machine whose registers `width` describes: see [`CalleeContract::model_for_abi`].
    pub fn declared_bodies(
        &self, abi: &arch_common::Abi<'_>, width: &dyn Fn(ir_core::ast::RegId) -> Option<ir_core::ast::Width>,
    ) -> Result<BTreeMap<Address, ir_core::ast::Function>, String> {
        self.contracts.iter().map(|(&address, contract)| Ok((address, contract.model_for_abi(abi, width)?))).collect()
    }

    /// Function annotations override names on declared roots; neither establishes a proof.
    pub fn function_name(&self, address: Address) -> Option<&str> {
        self.annotations.function_name(address).or_else(|| self.entries.get(&address).map(String::as_str))
    }

    pub fn check_image(&self, sha1: &str, isa: &str, abi: &str) -> Result<(), String> {
        self.manifest.check_image(sha1, isa, abi)
    }

    pub fn check_placement(&self, load_base: u64) -> Result<(), String> {
        self.manifest.check_placement(load_base)
    }

    /// Check for explicit range approval, including the complete decode window.
    /// Raw input must require this; existing image-derived admission is still independent.
    pub fn admits_code(&self, address: Address, len: u64) -> bool {
        let end = self.manifest.code.partition_point(|range| (range.context, range.start) <= (address.context.0, address.pc));
        end != 0 && self.manifest.code[end - 1].contains(address, len)
    }

    /// Restrict independently admitted half-open code ranges (or preserve them if no restriction is listed).
    pub fn intersect_code(&self, admitted: &[CodeRange]) -> Vec<CodeRange> {
        if self.manifest.code.is_empty() { return admitted.to_vec(); }
        let mut out = Vec::new();
        for range in admitted {
            let first = self.manifest.code.partition_point(|r| (r.context, r.end) <= (range.context, range.start));
            for approved in self.manifest.code[first..].iter().take_while(|r| r.context == range.context && r.start < range.end) {
                let (start, end) = (range.start.max(approved.start), range.end.min(approved.end));
                if start < end { out.push(CodeRange { context: range.context, start, end }); }
            }
        }
        out.sort_unstable();
        out
    }

    /// Slice a genuinely immutable backing image. An immutable declaration can
    /// select backing bytes, but cannot introduce them. Mutable and MMIO
    /// declarations remove bytes even if no immutable allowlist was given.
    pub fn readonly<'a>(&self, admitted: &[(u64, &'a [u8])]) -> Vec<(u64, &'a [u8])> {
        let memory = &self.manifest.memory;
        if memory.is_empty() { return admitted.to_vec(); }
        let allowlist = memory.iter().any(|r| r.kind == MemoryKind::Immutable);
        let mut out = Vec::new();
        for &(start, bytes) in admitted {
            let mut cursor = u128::from(start);
            let end = cursor + bytes.len() as u128;
            let mut emit = |lo: u128, hi: u128| {
                if lo < hi { out.push((lo as u64, &bytes[(lo - u128::from(start)) as usize..(hi - u128::from(start)) as usize])); }
            };
            let first = memory.partition_point(|range| range.end <= start);
            for range in memory[first..].iter().take_while(|range| u128::from(range.start) < end) {
                let lo = u128::from(range.start).max(cursor);
                let hi = u128::from(range.end).min(end);
                if allowlist {
                    if range.kind == MemoryKind::Immutable { emit(lo, hi); }
                } else {
                    emit(cursor, lo);
                }
                cursor = hi;
            }
            if !allowlist { emit(cursor, end); }
        }
        out
    }

    /// Apply project target hints within the caller's independent code and immutable-data admission.
    ///
    /// Code/immutable ranges and the SHA-1 must be checked before invoking this method.
    /// Fetch still has to be bounded by the decoder; admission below checks the
    /// complete returned lift against the overlay as a second restriction.
    /// Alignment and stack promotion are never enabled by a project declaration alone.
    pub fn discover(
        &self, entries: &[Address], abi: &Abi<'_>, readonly: &[(u64, &[u8])], limits: Limits,
        mut decode: impl FnMut(Address) -> Result<Option<Lifted>, String>, resolver: Option<&mut dyn IndirectResolver>,
    ) -> Result<Discovery, String> {
        self.discover_admitted(entries, abi, readonly, limits, |_, address| decode(address), resolver, None, discover::Tails::REFUSED, &ir_passes::CANONICAL)
    }

    /// Project admission with a decoder bounded by each analysis or leaf-probe
    /// entry. A call to an entry the project declares a body for is never
    /// expanded into its caller. `tails` names the image's function entries
    /// and the frame contract (see [`discover::discover_scoped`]).
    #[allow(clippy::too_many_arguments)]
    pub fn discover_scoped(
        &self, entries: &[Address], abi: &Abi<'_>, readonly: &[(u64, &[u8])], limits: Limits,
        decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>, resolver: Option<&mut dyn IndirectResolver>,
        tails: discover::Tails<'_>,
    ) -> Result<Discovery, String> {
        self.discover_admitted(entries, abi, readonly, limits, decode, resolver, None, tails, &ir_passes::CANONICAL)
    }

    /// [`Self::discover_scoped`], admitting each of `bodies` (the project's
    /// declared bodies, see [`Self::declared_bodies`]) in place of what the
    /// image holds at its entry, as the whole-image index does: such an entry
    /// is never lifted, and has no provenance.
    #[allow(clippy::too_many_arguments)]
    pub fn discover_with_declared(
        &self, entries: &[Address], abi: &Abi<'_>, readonly: &[(u64, &[u8])], limits: Limits,
        decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>, resolver: Option<&mut dyn IndirectResolver>,
        bodies: &BTreeMap<Address, ir_core::ast::Function>,
        tails: discover::Tails<'_>,
    ) -> Result<Discovery, String> {
        self.discover_admitted(entries, abi, readonly, limits, decode, resolver, Some(bodies), tails, &ir_passes::CANONICAL)
    }

    /// Like [`Self::discover_with_declared`], using the caller’s observation contract.
    #[allow(clippy::too_many_arguments)]
    pub fn discover_with_declared_observed(
        &self, entries: &[Address], abi: &Abi<'_>, readonly: &[(u64, &[u8])], limits: Limits,
        decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>, resolver: Option<&mut dyn IndirectResolver>,
        bodies: &BTreeMap<Address, ir_core::ast::Function>, tails: discover::Tails<'_>,
    observation: &ir_core::observation::ObservationContract,
    ) -> Result<Discovery, String> {
        self.discover_admitted(entries, abi, readonly, limits, decode, resolver, Some(bodies), tails, observation)
    }

    #[allow(clippy::too_many_arguments)]
    fn discover_admitted(
        &self, entries: &[Address], abi: &Abi<'_>, readonly: &[(u64, &[u8])], limits: Limits,
        mut decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>, resolver: Option<&mut dyn IndirectResolver>,
        bodies: Option<&BTreeMap<Address, ir_core::ast::Function>>,
        tails: discover::Tails<'_>,
        observation: &ir_core::observation::ObservationContract,
    ) -> Result<Discovery, String> {
        discover::discover_with_hints(entries, abi, readonly, limits, |scope, address| {
            let restricted = !self.manifest.code.is_empty();
            if restricted && !self.admits_code(address, 1) { return Ok(None); }
            let unit = decode(scope, address)?;
            if restricted && unit.as_ref().is_some_and(|unit| {
                u64::try_from(unit.len).ok().is_some_and(|len| len != 0 && !self.admits_code(address, len))
            }) {
                return Ok(None);
            }
            Ok(unit)
        }, resolver, &self.targets, discover::Declared {
            entry: &|entry| self.contracts.contains_key(&entry) || bodies.is_some_and(|bodies| bodies.contains_key(&entry)),
            bodies,
        }, tails, observation)
    }
}

impl Manifest {
    pub fn check_image(&self, sha1: &str, isa: &str, abi: &str) -> Result<(), String> {
        if !self.sha1.eq_ignore_ascii_case(sha1) {
            return Err(format!("project SHA-1 mismatch: expected {}, got {sha1}", self.sha1));
        }
        if (self.isa.as_str(), self.abi.as_str()) != (isa, abi) {
            return Err(format!("project ISA/ABI mismatch: expected {}/{}, got {isa}/{abi}", self.isa, self.abi));
        }
        Ok(())
    }

    pub fn check_placement(&self, load_base: u64) -> Result<(), String> {
        if let Some(expected) = self.load_base && expected != load_base {
            return Err(format!("project loader placement mismatch: expected {expected:#x}, got {load_base:#x}"));
        }
        Ok(())
    }

    pub fn architecture_policy(&self) -> Result<Isa, String> {
        self.isa.parse::<Isa>()
            .map_err(|error| format!("{error} {:?}", self.isa))
    }

    pub fn project_policy(&self) -> Result<ProjectPolicy, String> {
        Ok(ProjectPolicy {
            architecture: self.architecture_policy()?,
            allow_declared_contracts: self.contracts.iter().any(|contract| contract == contracts::DECLARED_CALLEE_CONTRACTS),
        })
    }

    pub fn frame_contract(&self) -> Option<FrameContract> {
        self.contracts.iter().find_map(|contract| match contract.as_str() {
            "abi-private-locals" => Some(FrameContract::AbiPrivateLocals),
            "strict-flat-memory" => Some(FrameContract::StrictFlatMemory),
            _ => None,
        })
    }

    pub fn memory_contract(&self) -> Option<MemoryContract> {
        self.contracts.iter().find_map(|contract| match contract.as_str() {
            "normal" => Some(MemoryContract::Normal),
            "precise-faults" => Some(MemoryContract::PreciseFaults),
            _ => None,
        })
    }

    pub fn selected_rule_packs(&self) -> Option<RulePacks> {
        (!self.rule_packs.is_empty()).then(|| self.rule_packs.iter().fold(RulePacks::CORE, |packs, name| {
            packs.union(match name.as_str() {
                "idioms" => RulePacks::IDIOMS,
                "arch_arm" => RulePacks::ARCH_ARM,
                "arch_mips" => RulePacks::ARCH_MIPS,
                "arch_x86" => RulePacks::ARCH_X86,
                _ => RulePacks::CORE,
            })
        }))
    }

    fn validate(&mut self) -> Result<(), String> {
        if self.version != 1 { return Err(format!("unsupported project version {}", self.version)); }
        digest(&mut self.sha1)?;
        let unsupported = || format!("unsupported ISA/ABI {}/{}", self.isa, self.abi);
        let architecture = self.architecture_policy().map_err(|_| unsupported())?;
        let arch_pack = match (architecture, self.abi.as_str()) {
            (Isa::Gba, "aapcs") => "arch_arm",
            (Isa::MipsO32, "o32") => "arch_mips",
            (Isa::X86_64, "sysv" | "win64") => "arch_x86",
            _ => return Err(unsupported()),
        };
        unique(self.contracts.iter().map(|name| (name, name.as_str())), "contract")?;
        let has = |name| self.contracts.iter().any(|contract| contract == name);
        for contract in &self.contracts {
            match contract.as_str() {
                "abi-private-locals" | "strict-flat-memory" | "normal" | "precise-faults" | "private-stack-mem2reg"
                | contracts::DECLARED_CALLEE_CONTRACTS => {}
                "assume-aligned-loads" if architecture == Isa::Gba => {}
                "immutable-boot-ranges" if architecture == Isa::MipsO32 => {}
                _ => return Err(format!("unknown or incompatible contract {contract:?}")),
            }
        }
        if (has("abi-private-locals") && has("strict-flat-memory")) || (has("normal") && has("precise-faults")) {
            return Err("mutually exclusive contracts".into());
        }
        unique(self.rule_packs.iter().map(|name| (name, name.as_str())), "rule pack")?;
        for pack in &self.rule_packs {
            if !["core", "idioms", arch_pack].contains(&pack.as_str()) { return Err(format!("unknown or incompatible rule pack {pack:?}")); }
        }
        self.code.sort_unstable();
        let mut prev_code: Option<CodeRange> = None;
        for &range in &self.code {
            if range.start >= range.end { return Err(format!("invalid code range {range:?}")); }
            self.address(Pc(range.context, range.start))?;
            let alignment = self.alignment(range.context)?;
            if !range.end.is_multiple_of(alignment) { return Err(format!("unaligned code range end: {range:?}")); }
            self.memory_address(range.end - 1)?;
            if prev_code.is_some_and(|prev| prev.context == range.context && prev.end > range.start) {
                return Err(format!("overlapping code ranges: {range:?}"));
            }
            prev_code = Some(range);
        }
        self.memory.sort_unstable_by_key(|range| (range.start, range.end));
        self.validate_memory(self.memory.iter().map(|r| (r.start, r.end)))
    }

    fn alignment(&self, context: u32) -> Result<u64, String> {
        match (self.isa.as_str(), context) {
            ("gba", 0) | ("mips", 0 | 1) => Ok(4),
            ("gba", 1) => Ok(2),
            ("x86", 0) => Ok(1),
            _ => Err(format!("invalid decode context {context} for {}", self.isa)),
        }
    }

    fn address(&self, Pc(context, pc): Pc) -> Result<Address, String> {
        self.memory_address(pc)?;
        if !pc.is_multiple_of(self.alignment(context)?) { return Err(format!("unaligned code address {pc:#x}/{context}")); }
        Ok(Address { context: ContextId(context), pc })
    }

    fn memory_address(&self, address: u64) -> Result<(), String> {
        if self.isa == "gba" && u32::try_from(address).is_err() {
            return Err(format!("address {address:#x} exceeds the GBA address space"));
        }
        Ok(())
    }

    fn validate_memory(&self, ranges: impl IntoIterator<Item = (u64, u64)>) -> Result<(), String> {
        let mut previous = 0;
        for (start, end) in ranges {
            if start >= end || previous > start { return Err(format!("invalid or overlapping memory range [{start:#x}, {end:#x})")); }
            self.memory_address(end - 1)?;
            previous = end;
        }
        Ok(())
    }
}


fn unique<'a, K: Ord>(pairs: impl IntoIterator<Item = (K, &'a str)>, description: &str) -> Result<(), String> {
    let mut keys = BTreeSet::new();
    for (key, name) in pairs {
        label(name)?;
        if !keys.insert(key) { return Err(format!("duplicate {description}: {name:?}")); }
    }
    Ok(())
}

fn digest(text: &mut str) -> Result<(), String> {
    if text.len() != 40 || !text.bytes().all(|b| b.is_ascii_hexdigit()) {
        return Err(format!("expected 40 hexadecimal digits for SHA-1, got {text:?}"));
    }
    text.make_ascii_lowercase();
    Ok(())
}

fn label(text: &str) -> Result<(), String> {
    if text.is_empty() || text.trim() != text || text.chars().any(char::is_control) {
        return Err(format!("invalid label {text:?}"));
    }
    Ok(())
}

fn project_file(root: &Path, relative: &str, optional: bool) -> Result<Option<PathBuf>, String> {
    if relative.contains(['\\', ':']) || relative.split('/').any(|part| matches!(part, "" | "." | "..")) {
        return Err(format!("invalid project-relative path {relative:?}"));
    }
    let path = root.join(relative);
    // Reject links (including directory components) rather than silently borrowing declarations
    // from a different directory or accepting a dangling optional overlay.
    let mut candidate = root.to_path_buf();
    for component in relative.split('/') {
        candidate.push(component);
        match fs::symlink_metadata(&candidate) {
            Ok(meta) if meta.file_type().is_symlink() => return Err(format!("project path contains a symbolic link: {relative:?}")),
            Err(error) if optional && error.kind() == io::ErrorKind::NotFound => return Ok(None),
            Err(error) => return Err(format!("{}: checking {}: {error}", path.display(), candidate.display())),
            Ok(_) => {}
        }
    }
    if !path.is_file() { return Err(format!("{}: expected regular file", path.display())); }
    Ok(Some(path))
}

fn read(path: &Path, limit: usize) -> Result<Vec<u8>, String> {
    ir_core::io::read_file(path, limit).map_err(|error| format!("{}: {error}", path.display()))
}

fn jsonl<T: DeserializeOwned>(root: &Path, name: &str, mut load: impl FnMut(T) -> Result<(), String>) -> Result<(), String> {
    let Some(path) = project_file(root, name, true)? else { return Ok(()); };
    let file = fs::File::open(&path).map_err(|error| format!("{}: {error}", path.display()))?;
    let mut input = BufReader::new(file);
    let mut line = Vec::new();
    let mut remaining = MAX_FACT_FILE_BYTES;
    for index in 1.. {
        let error = |message: String| format!("{name}:{index}: {message}");
        line.clear();
        let limit = remaining.min(MAX_PROJECT_TEXT_BYTES);
        let count = (&mut input).take(limit as u64).read_until(b'\n', &mut line)
            .map_err(|err| error(err.to_string()))?;
        // A final row need not end in a newline. At the limit, look for more
        // bytes without allocating space for an oversized line.
        if count == limit && !line.ends_with(b"\n")
            && !input.fill_buf().map_err(|err| error(err.to_string()))?.is_empty() {
            return Err(error(if remaining < MAX_PROJECT_TEXT_BYTES {
                format!("fact file exceeds {MAX_FACT_FILE_BYTES}-byte limit")
            } else {
                format!("JSONL line exceeds {MAX_PROJECT_TEXT_BYTES}-byte limit")
            }));
        }
        if count == 0 { break; }
        remaining -= count;
        let line = std::str::from_utf8(&line).map_err(|err| error(format!("invalid UTF-8: {err}")))?;
        if line.trim().is_empty() { continue; }
        let record = serde_json::from_str(line).map_err(|err| error(err.to_string()))?;
        load(record).map_err(error)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn manifest_resolves_typed_policy_without_changing_json() {
        for (isa, abi, architecture) in [
            ("x86", "sysv", Isa::X86_64),
            ("gba", "aapcs", Isa::Gba),
            ("mips", "o32", Isa::MipsO32),
        ] {
            let json = serde_json::json!({
                "version": 1, "sha1": "0000000000000000000000000000000000000000", "isa": isa, "abi": abi,
                "contracts": [contracts::DECLARED_CALLEE_CONTRACTS], "rule_packs": [], "code": [], "memory": [],
            });
            let mut manifest: Manifest = serde_json::from_value(json.clone()).expect("manifest");
            assert_eq!(manifest.architecture_policy(), Ok(architecture));
            assert_eq!(manifest.project_policy(), Ok(ProjectPolicy { architecture, allow_declared_contracts: true }));
            assert_eq!(serde_json::to_value(&manifest).expect("serialized manifest"), json);
            manifest.contracts.clear();
            assert_eq!(manifest.project_policy(), Ok(ProjectPolicy { architecture, allow_declared_contracts: false }));
        }

        let manifest: Manifest = serde_json::from_value(serde_json::json!({
            "version": 1, "sha1": "0000000000000000000000000000000000000000", "isa": "unknown", "abi": "sysv",
        })).expect("legacy string can be deserialized before policy validation");
        assert_eq!(manifest.architecture_policy(), Err("unsupported ISA \"unknown\"".into()));
        assert_eq!(manifest.project_policy(), Err("unsupported ISA \"unknown\"".into()));
    }
}
