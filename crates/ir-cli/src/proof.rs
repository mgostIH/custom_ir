//! Shared typed workbench core for `custom-ir proof` and MCP `proof_*` tools.
//! Every CLI flag and MCP tool delegates here so both surfaces share one schema,
//! one verifier, and identical epistemic boundaries (`Closed` vs `Conditional`
//! vs `AbstractCountermodel` vs `UntrustedProposal`).
use std::{
    collections::{BTreeMap, BTreeSet},
    io::Write,
    num::NonZeroU64,
    path::Path,
    sync::Arc,
};

use ir_analysis::receipt::{
    AdditionalAxiom, Axiom, ByteFootprint, ByteSpan, ChannelId, Coupling, DispatchRestriction,
    EntropySource, EntropyStatus, PureSymbol, SymbolId,
};
use ir_core::{
    ast::{Bits, BlockId, RegId, Width},
    provenance::Address,
};
use ir_sat::{
    receipt::{self, PremiseId, environment, frame::PreservationRefusal, wire},
    theorem::{Lemma, ProvedLemma, TheoremExpr, TheoremFailure, TheoremSubject, prove_lemma},
};
use serde::{Deserialize, Serialize};
use serde_json::{Value, json};

pub(super) const USAGE: &str = "\
Usage: custom-ir proof <lemma|frame|propose> --input FILE.json [--format text|json]
       custom-ir proof compare [compare options]

Subcommands:
  lemma    Prove universal equations over typed Axiom/EntropySource premises
           via ir_sat::theorem::prove_lemma (preserves Conditional trust and
           exact premise_ids; surfaces AbstractCountermodel on failure).
  frame    Run a transient ByteFrame crossing check against an immutable PE32+
           image and an admitted v3 receipt package (never mutates persisted indexes).
  propose  Convert untrusted learn output or trace observations into editable
           candidate spec / contract / Conditional dispatch axiom JSON
           (always stamped UntrustedProposal; never promotes to Closed).
  compare  Alias for `custom-ir compare` (same typed core and JSON output).";

const LEMMA_FORMAT: &str = "custom-ir-proof-lemma-v1";
const FRAME_FORMAT: &str = "custom-ir-proof-frame-v1";
const PROPOSE_FORMAT: &str = "custom-ir-proof-propose-v1";

fn parse_u64(text: &str, what: &str) -> Result<u64, String> {
    let (radix, digits) = if let Some(hex) = text.strip_prefix("0x").or_else(|| text.strip_prefix("0X")) {
        (16, hex)
    } else {
        (10, text)
    };
    u64::from_str_radix(digits, radix).map_err(|e| format!("invalid {what} {text:?}: {e}"))
}

fn parse_width(bits: u16) -> Result<Width, String> {
    match bits {
        1 => Ok(Width::B1),
        8 => Ok(Width::B8),
        16 => Ok(Width::B16),
        32 => Ok(Width::B32),
        64 => Ok(Width::B64),
        other => Width::try_from(other).map_err(|_| format!("invalid bit width {other}")),
    }
}

fn hex(bytes: &[u8]) -> String {
    use std::fmt::Write as _;
    let mut out = String::with_capacity(bytes.len() * 2);
    for b in bytes {
        write!(out, "{b:02x}").expect("writing hex");
    }
    out
}

#[derive(Deserialize)]
#[serde(untagged)]
pub(crate) enum NumberOrHex {
    Num(u64),
    Text(String),
}

impl NumberOrHex {
    fn get(&self, what: &str) -> Result<u64, String> {
        match self {
            Self::Num(n) => Ok(*n),
            Self::Text(s) => parse_u64(s, what),
        }
    }
}

// ---------------------------------------------------------------------------
// 1. Typed Environmental Axioms & Universal Lemmas (`theorem::prove_lemma`)
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum CouplingSpec {
    Independent,
    SharedChannel { channel: u32 },
}

impl From<CouplingSpec> for Coupling {
    fn from(c: CouplingSpec) -> Self {
        match c {
            CouplingSpec::Independent => Coupling::Independent,
            CouplingSpec::SharedChannel { channel } => Coupling::SharedChannel(ChannelId(channel)),
        }
    }
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case")]
pub(crate) enum EntropyStatusSpec {
    AlwaysValue,
    SuccessAndValue,
}

impl From<EntropyStatusSpec> for EntropyStatus {
    fn from(s: EntropyStatusSpec) -> Self {
        match s {
            EntropyStatusSpec::AlwaysValue => EntropyStatus::AlwaysValue,
            EntropyStatusSpec::SuccessAndValue => EntropyStatus::SuccessAndValue,
        }
    }
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum AxiomSpec {
    Pure {
        label: String,
        domain: u64,
        id: u64,
        args: Vec<u16>,
        results: Vec<u16>,
    },
    Entropy {
        label: String,
        domain: u64,
        id: u64,
        width: u16,
        coupling: CouplingSpec,
        #[serde(default = "default_always_value")]
        status: EntropyStatusSpec,
    },
    External {
        label: String,
        domain: u64,
        id: u64,
        args: Vec<u16>,
        #[serde(default)]
        preserved: Vec<u16>,
        coupling: CouplingSpec,
    },
    /// Explicit Conditional dispatch restriction premise: restricts an open or
    /// corroborated indirect call site to a witnessed target set. Always yields
    /// `Conditional` trust and keeps `site` + `targets` visible in reports.
    ConditionalDispatch {
        label: String,
        domain: u64,
        id: u64,
        site: NumberOrHex,
        targets: Vec<NumberOrHex>,
    },
}

fn default_always_value() -> EntropyStatusSpec {
    EntropyStatusSpec::AlwaysValue
}

impl AxiomSpec {
    fn label(&self) -> &str {
        match self {
            Self::Pure { label, .. }
            | Self::Entropy { label, .. }
            | Self::External { label, .. }
            | Self::ConditionalDispatch { label, .. } => label,
        }
    }

    fn build(&self) -> Result<(Axiom, Value), String> {
        self.build_in_context(ir_core::ast::ContextId(0))
    }

    fn build_in_context(&self, context: ir_core::ast::ContextId) -> Result<(Axiom, Value), String> {
        match self {
            Self::Pure { label, domain, id, args, results } => {
                let args: Box<[Width]> = args.iter().map(|&w| parse_width(w)).collect::<Result<_, _>>()?;
                let results: Box<[Width]> = results.iter().map(|&w| parse_width(w)).collect::<Result<_, _>>()?;
                let ax = Axiom::Pure(PureSymbol {
                    id: SymbolId::new(*domain, *id),
                    arguments: args,
                    results,
                });
                let desc = json!({"label": label, "kind": "pure", "domain": domain, "id": id, "args": args_json(ax_pure_args(&ax)), "results": args_json(ax_pure_results(&ax))});
                Ok((ax, desc))
            }
            Self::Entropy { label, domain, id, width, coupling, status } => {
                let w = parse_width(*width)?;
                let c: Coupling = match coupling {
                    CouplingSpec::Independent => Coupling::Independent,
                    CouplingSpec::SharedChannel { channel } => Coupling::SharedChannel(ChannelId(*channel)),
                };
                let s: EntropyStatus = match status {
                    EntropyStatusSpec::AlwaysValue => EntropyStatus::AlwaysValue,
                    EntropyStatusSpec::SuccessAndValue => EntropyStatus::SuccessAndValue,
                };
                let ax = Axiom::Entropy(EntropySource {
                    id: SymbolId::new(*domain, *id),
                    width: w,
                    coupling: c,
                    status: s,
                });
                let desc = json!({"label": label, "kind": "entropy", "domain": domain, "id": id, "width": width, "coupling": c, "status": s});
                Ok((ax, desc))
            }
            Self::External { label, domain, id, args, preserved, coupling } => {
                let c: Coupling = match coupling {
                    CouplingSpec::Independent => Coupling::Independent,
                    CouplingSpec::SharedChannel { channel } => Coupling::SharedChannel(ChannelId(*channel)),
                };
                let ext = environment::external(
                    SymbolId::new(*domain, *id),
                    args.iter().copied().map(RegId),
                    preserved.iter().copied().map(RegId),
                    c,
                );
                let ax = Axiom::External(ext);
                let desc = json!({"label": label, "kind": "external", "domain": domain, "id": id, "args": args, "preserved": preserved, "coupling": c});
                Ok((ax, desc))
            }
            Self::ConditionalDispatch { label, domain, id, site, targets } => {
                let site_pc = site.get("conditional_dispatch.site")?;
                let mut target_pcs: Vec<u64> = targets
                    .iter()
                    .map(|t| t.get("conditional_dispatch.target"))
                    .collect::<Result<_, _>>()?;
                if target_pcs.is_empty() {
                    return Err(format!("conditional_dispatch {label:?} must declare at least one witnessed target"));
                }
                target_pcs.sort_unstable();
                target_pcs.dedup();
                let site_addr = Address { context, pc: site_pc };
                let target_addrs: Box<[Address]> = target_pcs
                    .iter()
                    .map(|&pc| Address { context, pc })
                    .collect();
                let ax = Axiom::ConditionalDispatch(DispatchRestriction {
                    id: SymbolId::new(*domain, *id),
                    site: site_addr,
                    targets: target_addrs,
                });
                let desc = json!({
                    "label": label,
                    "kind": "conditional_dispatch",
                    "domain": domain,
                    "id": id,
                    "site": format!("{site_pc:#x}"),
                    "targets": target_pcs.iter().map(|t| format!("{t:#x}")).collect::<Vec<_>>(),
                    "epistemic_note": "Restricts indirect dispatch to the listed dynamically witnessed targets; proof is strictly Conditional."
                });
                Ok((ax, desc))
            }
        }
    }
}

fn ax_pure_args(ax: &Axiom) -> &[Width] {
    match ax {
        Axiom::Pure(p) => &p.arguments,
        Axiom::Entropy(_) | Axiom::External(_) | Axiom::ConditionalDispatch(_) => &[],
    }
}
fn ax_pure_results(ax: &Axiom) -> &[Width] {
    match ax {
        Axiom::Pure(p) => &p.results,
        Axiom::Entropy(_) | Axiom::External(_) | Axiom::ConditionalDispatch(_) => &[],
    }
}
fn args_json(widths: &[Width]) -> Vec<u16> {
    widths.iter().map(|w| w.bits()).collect()
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum AdditionalSpec {
    Injective { domain: u64, id: u64 },
}

#[derive(Deserialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub(crate) enum ExprSpec {
    Var { name: String, width: u16 },
    Const { value: NumberOrHex, width: u16 },
    ApplyPure { domain: u64, id: u64, args: Vec<ExprSpec> },
    SampleEntropy { domain: u64, id: u64 },
    Then { first: Box<ExprSpec>, second: Box<ExprSpec> },
    Eq { left: Box<ExprSpec>, right: Box<ExprSpec> },
}

impl ExprSpec {
    fn build(&self) -> Result<TheoremExpr, String> {
        Ok(match self {
            Self::Var { name, width } => TheoremExpr::Var(name.clone(), parse_width(*width)?),
            Self::Const { value, width } => {
                let w = parse_width(*width)?;
                let v = value.get("const.value")?;
                TheoremExpr::Const(Bits::from_u64(w, v))
            }
            Self::ApplyPure { domain, id, args } => TheoremExpr::ApplyPure {
                function: SymbolId::new(*domain, *id),
                args: args.iter().map(Self::build).collect::<Result<_, _>>()?,
            },
            Self::SampleEntropy { domain, id } => {
                TheoremExpr::SampleEntropy(SymbolId::new(*domain, *id))
            }
            Self::Then { first, second } => {
                TheoremExpr::Then(Box::new(first.build()?), Box::new(second.build()?))
            }
            Self::Eq { left, right } => {
                TheoremExpr::Eq(Box::new(left.build()?), Box::new(right.build()?))
            }
        })
    }
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct LemmaSpec {
    pub name: String,
    pub lhs: ExprSpec,
    pub rhs: ExprSpec,
    #[serde(default)]
    pub assumptions: Vec<String>,
    #[serde(default)]
    pub additional: Vec<AdditionalSpec>,
    #[serde(default)]
    pub dependencies: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct LemmaRequest {
    #[serde(default)]
    pub axioms: Vec<AxiomSpec>,
    pub lemmas: Vec<LemmaSpec>,
}

pub(crate) fn run_lemma(request: LemmaRequest) -> Result<Value, String> {
    if request.lemmas.is_empty() {
        return Err("proof lemma requires at least one lemma".into());
    }
    let mut axioms = BTreeMap::<String, (Axiom, receipt::PremiseId, Value)>::new();
    for spec in &request.axioms {
        let (ax, desc) = spec.build()?;
        let pid = receipt::PremiseId::declaration(&ax);
        if axioms.insert(spec.label().to_owned(), (ax, pid, desc)).is_some() {
            return Err(format!("duplicate axiom label {:?}", spec.label()));
        }
    }
    let mut by_id = BTreeMap::<String, Value>::new();
    for (_, pid, desc) in axioms.values() {
        by_id.insert(hex(pid.key().bytes()), desc.clone());
    }
    let mut proved = BTreeMap::<String, ProvedLemma>::new();
    let mut reports = Vec::new();
    let mut any_failure = false;
    let mut overall_conditional = false;
    for spec in &request.lemmas {
        if proved.contains_key(&spec.name) {
            return Err(format!("duplicate lemma name {:?}", spec.name));
        }
        let mut assumptions = Vec::new();
        for label in &spec.assumptions {
            let (ax, _, _) = axioms
                .get(label)
                .ok_or_else(|| format!("lemma {:?} references unknown axiom {label:?}", spec.name))?;
            assumptions.push(ax.clone());
        }
        let mut additional = BTreeSet::new();
        for add in &spec.additional {
            match add {
                AdditionalSpec::Injective { domain, id } => {
                    let sym = SymbolId::new(*domain, *id);
                    let extra = AdditionalAxiom::Injective(sym);
                    by_id.entry(hex(extra.key().bytes())).or_insert_with(|| {
                        json!({"kind": "injective", "domain": domain, "id": id})
                    });
                    additional.insert(extra);
                }
            }
        }
        let mut deps = Vec::new();
        for dep in &spec.dependencies {
            let child = proved
                .get(dep)
                .ok_or_else(|| format!("lemma {:?} references unproved or later dependency {dep:?}", spec.name))?;
            deps.push(child.clone());
        }
        let lemma = Lemma {
            name: spec.name.clone(),
            statement: TheoremSubject {
                name: spec.name.clone(),
                lhs: spec.lhs.build()?,
                rhs: spec.rhs.build()?,
                assumptions,
                additional,
            },
            dependencies: deps,
        };
        match prove_lemma(&lemma) {
            Ok(done) => {
                let premise_ids: Vec<String> = done
                    .assumptions()
                    .iter()
                    .map(|p| hex(p.key().bytes()))
                    .collect();
                let premises: Vec<Value> = premise_ids
                    .iter()
                    .map(|k| by_id.get(k).cloned().unwrap_or_else(|| json!({"premise_id": k})))
                    .collect();
                let trust = if premise_ids.is_empty() { "Closed" } else { "Conditional" };
                if !premise_ids.is_empty() {
                    overall_conditional = true;
                }
                let cert = match done.certificate() {
                    ir_sat::Certificate::SmtUnsat => json!({"kind": "ExactSmtUnsat"}),
                    ir_sat::Certificate::Exhaustive { cases } => {
                        json!({"kind": "ExactExhaustive", "cases": cases})
                    }
                    other @ (ir_sat::Certificate::Drat(_) | ir_sat::Certificate::Inductive) => {
                        json!({"kind": format!("{other:?}")})
                    }
                };
                reports.push(json!({
                    "name": spec.name,
                    "verdict": "proved",
                    "trust": trust,
                    "certificate": cert,
                    "premise_ids": premise_ids,
                    "premises": premises,
                    "dependencies": spec.dependencies,
                }));
                proved.insert(spec.name.clone(), done);
            }
            Err(TheoremFailure::Abstract(model)) => {
                any_failure = true;
                let reasons: Vec<String> = model.reasons.iter().map(|r| format!("{r:?}")).collect();
                let assignments: BTreeMap<String, String> = model
                    .assignments
                    .iter()
                    .map(|(k, v)| (format!("v{k}"), v.to_string()))
                    .collect();
                reports.push(json!({
                    "name": spec.name,
                    "verdict": "countermodel",
                    "failure_kind": "AbstractCountermodel",
                    "witness_provenance": "Abstract",
                    "claim": hex(model.claim.bytes()),
                    "reasons": reasons,
                    "assignments": assignments,
                    "dependencies": spec.dependencies,
                }));
            }
            Err(TheoremFailure::Inconclusive(reason)) => {
                any_failure = true;
                reports.push(json!({
                    "name": spec.name,
                    "verdict": "inconclusive",
                    "failure_kind": "Inconclusive",
                    "witness_provenance": "Abstract",
                    "reason": format!("{reason:?}"),
                    "dependencies": spec.dependencies,
                }));
            }
        }
    }
    let verdict = if any_failure { "not_proved" } else { "proved" };
    let trust = if any_failure {
        "Unproved"
    } else if overall_conditional {
        "Conditional"
    } else {
        "Closed"
    };
    Ok(json!({
        "format": LEMMA_FORMAT,
        "verdict": verdict,
        "trust": trust,
        "lemmas": reports,
    }))
}

// ---------------------------------------------------------------------------
// 2. Transient ByteFrame Crossing (`resolve_frames`)
// ---------------------------------------------------------------------------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct FrameBoundSpec {
    pub entry: NumberOrHex,
    pub base_reg: u16,
    #[serde(default)]
    pub displacement: i64,
    pub len: u64,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct FrameRequest {
    /// Win64 PE32+ image path (mutually exclusive with `elf`).
    #[serde(default)]
    pub pe: Option<String>,
    /// x86-64 SysV ELF64 image path (mutually exclusive with `pe`).
    #[serde(default)]
    pub elf: Option<String>,
    /// Optional load bias for PIE ELF64 images.
    #[serde(default)]
    pub base: Option<NumberOrHex>,
    /// Directory containing an admitted v3 receipt package.
    pub receipts_dir: String,
    /// Executable entry PCs to relift from the immutable image.
    pub entries: Vec<NumberOrHex>,
    /// Bounded-writer `ByteFrame` claims to verify against the admitted receipts.
    pub bounds: Vec<FrameBoundSpec>,
}

/// Transient, single-image static resolution for x86-64 SysV ELF64 frames.
/// Rebinds every program against the immutable ELF64 bytes via `elf_basis`
/// and never mutates any persisted index.
pub fn resolve_elf_frames(
    file: &[u8],
    base: Option<u64>,
    frames: &ir_sat::receipt::frame::CheckedFrames,
) -> Result<Vec<ir_index::whole::FrameResolution>, String> {
    use ir_index::whole::{FrameDestination, resolve_frames};
    let image = ir_image::elf::Executable::load(file, base)?;
    let basis = frames.elf_basis(file).map_err(|e| e.to_string())?;
    resolve_frames(
        &basis,
        ir_image::LoadedExecutable::Elf(&image).static_dispatch().spans(),
        None,
        &BTreeSet::new(),
        FrameDestination::Transient,
    )
}

/// Transient, single-image static resolution. Rebind every instruction
/// to the loaded executable mapping before supplying loader data and
/// DIR64-backed table words. Never import edges into the PE index.
pub fn resolve_pe_frames(file:&[u8], frames:&ir_sat::receipt::frame::CheckedFrames)
    -> Result<Vec<ir_index::whole::FrameResolution>,String> {
    use ir_index::whole::{FrameDestination, LeafVtables, resolve_frames};
    let image = ir_image::pe::Executable::load(file,None)?;
    let basis = frames.pe_basis(file).map_err(|e| e.to_string())?;
    if basis.writable() != image.initial_data_spans() {
        return Err("frame storage differs from the loaded section inventory".into());
    }
    let loader = LeafVtables {word:&|pc| image.table_word(pc),leaf_end:&|_| None};
    resolve_frames(&basis,ir_image::LoadedExecutable::Pe(&image).static_dispatch().spans(),
        Some(loader),&BTreeSet::new(),FrameDestination::Transient)
}

pub(crate) fn run_frame(request: FrameRequest) -> Result<Value, String> {
    if request.entries.is_empty() {
        return Err("proof frame requires at least one entry".into());
    }
    if request.bounds.is_empty() {
        return Err("proof frame requires at least one ByteFrame bound".into());
    }
    let (is_elf, image_path) = match (&request.pe, &request.elf) {
        (Some(pe), None) => {
            if request.base.is_some() {
                return Err("proof frame `base` applies only to ELF64 images".into());
            }
            (false, pe.as_str())
        }
        (None, Some(elf)) => (true, elf.as_str()),
        (Some(_), Some(_)) => return Err("proof frame accepts either `pe` or `elf`, not both".into()),
        (None, None) => return Err("proof frame requires either `pe` or `elf`".into()),
    };
    let elf_base = request.base.as_ref().map(|b| b.get("frame.base")).transpose()?;
    let raw = ir_core::io::read_file(Path::new(image_path), 64 * 1024 * 1024)
        .map_err(|e| format!("{image_path}: {e}"))?;
    let mut programs = BTreeMap::<Address, receipt::Program>::new();
    let mut bounds = Vec::with_capacity(request.bounds.len());
    for spec in &request.bounds {
        let pc = spec.entry.get("frame.bound.entry")?;
        let at = Address { context: arch_common::registers::x86::LONG, pc };
        let len = NonZeroU64::new(spec.len)
            .ok_or_else(|| format!("ByteFrame bound len for {pc:#x} must be non-zero"))?;
        let span = ByteSpan {
            base: ir_analysis::receipt::Base::EntryReg(RegId(spec.base_reg)),
            displacement: spec.displacement,
            len,
        };
        bounds.push((at, ByteFootprint::Bounded(Box::new([span]))));
    }
    let rows = if is_elf {
        let image = ir_image::elf::Executable::load(&raw, elf_base)?;
        let lifter = ir_image::elf::analysis_lifter(false);
        let lift_elf = |at: Address| -> Result<receipt::Program, receipt::Refusal> {
            let len = image
                .extent(at)
                .ok_or_else(|| receipt::Refusal::Invalid(format!("ELF entry {:#x} has no executable function extent", at.pc)))?;
            let bytes = crate::inspect::executable::elf_body_bytes(&image, &raw, &image.mappings(), at, len)
                .map_err(receipt::Refusal::Invalid)?;
            let windows = crate::verify::windows(at, 4096, Width::B64, |addr| {
                crate::inspect::executable::admitted_elf_decode(&image, at, addr, &lifter)
            })
            .map_err(receipt::Refusal::Invalid)?;
            Ok(receipt::Program::mapped(
                receipt::MachineKind::X86SysVElf64,
                &arch_common::abi::SYSV,
                &lifter,
                at.pc,
                (&raw, image.base, bytes),
                at,
                &windows,
            )?)
        };
        for entry_spec in &request.entries {
            let pc = entry_spec.get("frame.entry")?;
            let at = Address { context: arch_common::registers::x86::LONG, pc };
            programs.insert(at, lift_elf(at).map_err(|e| e.to_string())?);
        }
        let plan = receipt::session(Path::new(&request.receipts_dir), |entry| {
            if let Some(p) = programs.get(&entry) {
                return Ok(p.clone());
            }
            lift_elf(entry)
        })
        .map_err(|e| e.to_string())?;
        let frames = plan
            .checked_frames(programs.values().cloned(), bounds)
            .map_err(|e| e.to_string())?;
        resolve_elf_frames(&raw, elf_base, &frames)?
    } else {
        let image = ir_image::pe::Executable::load(&raw, None)?;
        let lifter = ir_image::pe::analysis_lifter(false);
        let lift_pe = |at: Address| -> Result<receipt::Program, receipt::Refusal> {
            let len = image
                .extent(at)
                .ok_or_else(|| receipt::Refusal::Invalid(format!("PE entry {:#x} has no executable function extent", at.pc)))?;
            let bytes = crate::inspect::executable::pe_body_bytes(&image, &raw, &image.mappings(), at, len)
                .map_err(receipt::Refusal::Invalid)?;
            let windows = crate::verify::windows(at, 4096, Width::B64, |addr| {
                image.decode_scoped(at, addr, &lifter)
            })
            .map_err(receipt::Refusal::Invalid)?;
            Ok(receipt::Program::mapped(
                receipt::MachineKind::X86Win64Pe32Plus,
                &arch_common::abi::WIN64,
                &lifter,
                at.pc,
                (&raw, image.base, bytes),
                at,
                &windows,
            )?)
        };
        for entry_spec in &request.entries {
            let pc = entry_spec.get("frame.entry")?;
            let at = Address { context: arch_common::registers::x86::LONG, pc };
            programs.insert(at, lift_pe(at).map_err(|e| e.to_string())?);
        }
        // Relift any valid package node independently of the caller's transient catalog.
        let plan = receipt::session(Path::new(&request.receipts_dir), |entry| {
            if let Some(p) = programs.get(&entry) {
                return Ok(p.clone());
            }
            lift_pe(entry)
        })
        .map_err(|e| e.to_string())?;
        let frames = plan
            .checked_frames(programs.values().cloned(), bounds)
            .map_err(|e| e.to_string())?;
        resolve_pe_frames(&raw, &frames)?
    };
    let sites: Vec<Value> = rows
        .iter()
        .map(|r| {
            let rejected: BTreeMap<String, usize> = r
                .metrics
                .rejected
                .iter()
                .map(|(k, &v)| (rejection_name(*k).to_owned(), v))
                .collect();
            let proofs: Vec<Value> = r
                .proofs
                .iter()
                .map(|p| {
                    let protected: Vec<Value> = p
                        .protected()
                        .iter()
                        .map(|s| {
                            json!({
                                "base": format!("{:?}", s.base),
                                "displacement": s.displacement,
                                "len": s.len.get(),
                            })
                        })
                        .collect();
                    let crossing = p.crossing().map(|c| {
                        json!({
                            "source": format!("{:#x}", c.source.pc),
                            "entry": format!("{:#x}", c.key.entry.pc),
                            "resume": format!("{:#x}", c.resume.pc),
                            "writes": c.writes.iter().map(|w| json!([format!("{:#x}", w.start), format!("{:#x}", w.end)])).collect::<Vec<_>>(),
                            "proof": hex(c.proof.bytes()),
                            "dependencies": c.dependencies.len(),
                        })
                    });
                    json!({"protected": protected, "crossing": crossing})
                })
                .collect();
            json!({
                "site": r.site.map(|s| format!("{s}")),
                "initial_blocker": format!("{:?}", r.initial.blocker),
                "remaining_blocker": r.remaining.as_ref().map(|b| format!("{:?}", b.blocker)),
                "completeness": format!("{:?}", r.completeness),
                "examined": r.metrics.examined,
                "discharged": r.metrics.discharged,
                "unlocked": r.metrics.unlocked,
                "rejected": rejected,
                "targets": r.targets.iter().map(|t| format!("{t}")).collect::<Vec<_>>(),
                "observed_vptr_stability": r.provider.as_ref().map(|p| p.conditions.observed_vptr_stability),
                "proofs": proofs,
            })
        })
        .collect();
    Ok(json!({
        "format": FRAME_FORMAT,
        "verdict": "checked",
        "destination": "Transient",
        "index_mutated": false,
        "sites": sites,
    }))
}

fn rejection_name(r: PreservationRefusal) -> &'static str {
    match r {
        PreservationRefusal::UnavailableProof => "UnavailableProof",
        PreservationRefusal::Subject => "Subject",
        PreservationRefusal::Control => "Control",
        PreservationRefusal::Guard => "Guard",
        PreservationRefusal::UnknownGeneration => "UnknownGeneration",
        PreservationRefusal::UnknownActual => "UnknownActual",
        PreservationRefusal::Extent => "Extent",
        PreservationRefusal::Arithmetic => "Arithmetic",
        PreservationRefusal::Overlap => "Overlap",
        PreservationRefusal::Stack => "Stack",
        PreservationRefusal::Retirement => "Retirement",
        PreservationRefusal::Capture => "Capture",
        PreservationRefusal::Register => "Register",
        PreservationRefusal::Observation => "Observation",
        PreservationRefusal::Budget => "Budget",
    }
}

// ---------------------------------------------------------------------------
// 3. Untrusted Proposer Bridge (`learn` / dynamic traces -> candidate JSON)
// ---------------------------------------------------------------------------

#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ObservedSite {
    pub site: String,
    pub targets: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct ProposeRequest {
    /// Optional synthesized IR candidate (e.g. from `custom-ir learn`).
    #[serde(default)]
    pub candidate_spec_ir: Option<String>,
    /// Optional witnessed indirect dispatch targets from dynamic execution.
    #[serde(default)]
    pub observed_targets: Vec<ObservedSite>,
    /// Optional concrete entry snapshot from dynamic execution (for replay/seeding).
    #[serde(default)]
    pub entry_snapshot: Option<Value>,
    /// Optional label for the proposal.
    #[serde(default)]
    pub label: Option<String>,
    /// Explicitly rejected if a caller attempts to claim Closed trust.
    #[serde(default)]
    pub trust: Option<String>,
    /// Explicitly rejected if true.
    #[serde(default)]
    pub claim_closed: Option<bool>,
}

pub(crate) fn run_propose(request: ProposeRequest) -> Result<Value, String> {
    if request.claim_closed == Some(true)
        || request
            .trust
            .as_deref()
            .is_some_and(|t| t.eq_ignore_ascii_case("closed"))
    {
        return Err("refused: learned models and dynamic observations cannot be promoted to Closed trust".into());
    }
    let mut validated_spec = false;
    if let Some(ir) = &request.candidate_spec_ir {
        // Parse/verify syntax only — never issues a proof or receipt.
        let parsed = ir_core::text::parse(ir).map_err(|e| format!("candidate_spec_ir: {e}"))?;
        ir_core::verified::OwnedVerifiedFunction::verify(parsed)
            .map_err(|e| format!("candidate_spec_ir: {e}"))?;
        validated_spec = true;
    }
    let mut grouped = BTreeMap::<u64, BTreeSet<u64>>::new();
    for (idx, obs) in request.observed_targets.iter().enumerate() {
        let site = parse_u64(&obs.site, "observed_targets.site")?;
        if obs.targets.is_empty() {
            return Err(format!("observed_targets[{idx}] for {site:#x} has no targets"));
        }
        let set = grouped.entry(site).or_default();
        for t in &obs.targets {
            set.insert(parse_u64(t, "observed_targets.target")?);
        }
    }
    let axioms: Vec<Value> = grouped
        .into_iter()
        .enumerate()
        .map(|(idx, (site, target_set))| {
            let targets: Vec<String> = target_set.into_iter().map(|t| format!("{t:#x}")).collect();
            json!({
                "kind": "conditional_dispatch",
                "label": format!("observed_dispatch_{site:x}"),
                "domain": 1000,
                "id": (idx as u64) + 1,
                "site": format!("{site:#x}"),
                "targets": targets,
            })
        })
        .collect();
    Ok(json!({
        "format": PROPOSE_FORMAT,
        "untrusted_proposal": true,
        "epistemic_status": "UntrustedProposal",
        "can_claim_closed": false,
        "label": request.label,
        "candidate_spec_ir_verified_syntax": validated_spec,
        "candidate_spec_ir": request.candidate_spec_ir,
        "conditional_dispatch_axioms": axioms,
        "replay_seed": request.entry_snapshot,
        "next_step": "Feed candidate_spec_ir into `custom-ir verify` or conditional_dispatch_axioms into `custom-ir proof lemma`; only the Track Y kernel issues Closed/Conditional receipts.",
    }))
}

// ---------------------------------------------------------------------------
// 4. CLI Dispatch
// ---------------------------------------------------------------------------

pub(super) fn run_to<T: AsRef<str>>(args: &[T], out: &mut impl Write) -> Result<u8, String> {
    let mut iter = args.iter().map(AsRef::as_ref);
    let Some(sub) = iter.next() else {
        writeln!(out, "{USAGE}").map_err(|e| e.to_string())?;
        return Ok(0);
    };
    if matches!(sub, "--help" | "-h") {
        writeln!(out, "{USAGE}").map_err(|e| e.to_string())?;
        return Ok(0);
    }
    if sub == "compare" {
        let rest: Vec<String> = iter.map(str::to_owned).collect();
        return crate::compare::run_to(&rest, out);
    }
    let mut input: Option<&str> = None;
    let mut json_mode = false;
    while let Some(flag) = iter.next() {
        match flag {
            "--help" | "-h" => {
                writeln!(out, "{USAGE}").map_err(|e| e.to_string())?;
                return Ok(0);
            }
            "--input" => {
                input = Some(iter.next().ok_or("--input requires a JSON file path")?);
            }
            "--format" => match iter.next().ok_or("--format requires text or json")? {
                "json" => json_mode = true,
                "text" => json_mode = false,
                other => return Err(format!("--format expects text or json, got {other:?}")),
            },
            other => return Err(format!("unknown option {other:?}; try `custom-ir proof --help`")),
        }
    }
    let path = input.ok_or("--input FILE.json is required")?;
    let bytes = ir_core::io::read_file(Path::new(path), 4 * 1024 * 1024)
        .map_err(|e| format!("{path}: {e}"))?;
    let value = match sub {
        "lemma" => run_lemma(serde_json::from_slice(&bytes).map_err(|e| format!("{path}: {e}"))?)?,
        "frame" => run_frame(serde_json::from_slice(&bytes).map_err(|e| format!("{path}: {e}"))?)?,
        "propose" => run_propose(serde_json::from_slice(&bytes).map_err(|e| format!("{path}: {e}"))?)?,
        other => return Err(format!("unknown proof subcommand {other:?}; expected lemma, frame, propose, or compare")),
    };
    let code = match value["verdict"].as_str() {
        Some("proved" | "checked") => 0,
        None if value["untrusted_proposal"] == true => 0,
        _ => 1,
    };
    if json_mode {
        serde_json::to_writer_pretty(&mut *out, &value).map_err(|e| e.to_string())?;
        writeln!(out).map_err(|e| e.to_string())?;
    } else {
        write_text(sub, &value, out)?;
    }
    Ok(code)
}

fn write_text(sub: &str, v: &Value, out: &mut impl Write) -> Result<(), String> {
    let line = |out: &mut dyn Write, s: &str| writeln!(out, "{s}").map_err(|e| e.to_string());
    match sub {
        "lemma" => {
            line(out, &format!("proof lemma: verdict={} trust={}", v["verdict"], v["trust"]))?;
            if let Some(items) = v["lemmas"].as_array() {
                for l in items {
                    line(out, &format!("  {} -> verdict={} trust={} failure={}", l["name"], l["verdict"], l["trust"], l["failure_kind"]))?;
                    if let Some(ids) = l["premise_ids"].as_array() && !ids.is_empty() {
                        line(out, &format!("    premises ({}): {ids:?}", ids.len()))?;
                    }
                    if let Some(assign) = l.get("assignments") {
                        line(out, &format!("    AbstractCountermodel assignments: {assign}"))?;
                    }
                }
            }
        }
        "frame" => {
            line(out, &format!("proof frame: verdict={} destination={} index_mutated={}", v["verdict"], v["destination"], v["index_mutated"]))?;
            if let Some(sites) = v["sites"].as_array() {
                for s in sites {
                    line(out, &format!("  site {}: {} -> {} (examined={} discharged={} unlocked={} rejected={})",
                        s["site"], s["initial_blocker"], s["completeness"], s["examined"], s["discharged"], s["unlocked"], s["rejected"]))?;
                }
            }
        }
        "propose" => {
            line(out, &format!("proof propose: epistemic_status={} can_claim_closed={}", v["epistemic_status"], v["can_claim_closed"]))?;
            if let Some(axioms) = v["conditional_dispatch_axioms"].as_array() && !axioms.is_empty() {
                line(out, &format!("  conditional_dispatch_axioms: {}", axioms.len()))?;
            }
            line(out, &format!("  next_step: {}", v["next_step"]))?;
        }
        _ => {
            let _ = wire::PACKAGE;
            line(out, &v.to_string())?;
        }
    }
    Ok(())
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct SiteBindingSpec {
    /// Machine PC of the call instruction (`call` or `target`, not both).
    #[serde(default)]
    pub call: Option<NumberOrHex>,
    /// Direct callee entry PC (binds every direct call targeting this PC).
    #[serde(default)]
    pub target: Option<NumberOrHex>,
    /// Label of an entry declared in `axioms`.
    pub axiom: String,
    /// Optional explicit argument register IDs (defaults to ABI args).
    #[serde(default)]
    pub arg_regs: Vec<u16>,
    /// Optional explicit result register IDs (defaults to ABI results).
    #[serde(default)]
    pub result_regs: Vec<u16>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct AxiomFile {
    #[serde(default)]
    pub axioms: Vec<AxiomSpec>,
    #[serde(default)]
    pub sites: Vec<SiteBindingSpec>,
}

/// Parse an `AxiomFile` (reusing `AxiomSpec`) and bind its declarations to the
/// call sites of `program`. Returns `(plan, descriptors)`.
pub(crate) fn load_site_axioms(
    path: &Path,
    program: &receipt::Program,
    lift_target: impl Fn(Address) -> Result<receipt::Program, receipt::Refusal>,
) -> Result<(Arc<ir_sat::spec::SiteAxiomPlan>, Vec<Value>), String> {
    use ir_sat::spec::{SiteAxiom, SiteAxiomPlan};
    let raw_text = ir_core::io::read_file(path, 4 * 1024 * 1024)
        .map_err(|e| format!("{}: {e}", path.display()))?;
    let text = String::from_utf8(raw_text)
        .map_err(|e| format!("{}: invalid UTF-8: {e}", path.display()))?;
    let file: AxiomFile = serde_json::from_str(&text)
        .map_err(|e| format!("{}: invalid axiom binding file: {e}", path.display()))?;
    if file.sites.is_empty() {
        return Err(format!("{}: axiom binding file must declare at least one site binding", path.display()));
    }
    let machine = program
        .machine_body()
        .ok_or("binary call-site axiom binding requires machine provenance")?;
    let abi = program
        .stack_abi()
        .ok_or("binary call-site axiom binding requires a known ABI")?;
    let (sp, adjust) = (Some(machine.sp), i64::from(abi.call_return_stack_adjust));
    let mut by_label = BTreeMap::<String, (Axiom, Value)>::new();
    let entry_context = program.entry().context;
    for spec in &file.axioms {
        let label = spec.label().to_owned();
        let (ax, desc) = spec.build_in_context(entry_context)?;
        if let Axiom::Entropy(e) = &ax
            && e.status != EntropyStatus::AlwaysValue
        {
            return Err(format!("entropy axiom {label:?}: status-bearing entropy is not supported on binary call sites"));
        }
        if by_label.insert(label.clone(), (ax, desc)).is_some() {
            return Err(format!("duplicate axiom label {label:?}"));
        }
    }
    // Index every `Term::Call` block in `program` by its instruction PC and direct target PC.
    let f = program.original().function();
    let mut call_blocks = Vec::<(BlockId, Address, Option<u64>)>::new();
    for (n, block) in f.blocks.iter().enumerate() {
        let ir_core::ast::Term::Call { target, .. } = &block.term else {
            continue;
        };
        let id = BlockId(n as u32);
        let site_addr = machine
            .provenance
            .get(&ir_core::provenance::Site::Term(id))
            .and_then(|s| s.first())
            .map(|s| s.address)
            .unwrap_or_else(|| program.entry());
        let direct_pc = match target {
            ir_core::ast::Operand::Imm(bits) => Some(bits.low_u64()),
            ir_core::ast::Operand::Value(_) => None,
        };
        call_blocks.push((id, site_addr, direct_pc));
    }
    let mut plan = SiteAxiomPlan::default();
    let mut descriptors = Vec::new();
    let mut lifted_cache = BTreeMap::<u64, Arc<ir_core::ast::Function>>::new();
    for binding in &file.sites {
        let (ax, desc) = by_label
            .get(&binding.axiom)
            .ok_or_else(|| format!("site binding references unknown axiom {:?}", binding.axiom))?;
        let premise = PremiseId::declaration(ax);
        let matched: Vec<(BlockId, Address)> = match (&binding.call, &binding.target) {
            (Some(call_spec), None) => {
                let pc = call_spec.get("site.call")?;
                call_blocks
                    .iter()
                    .filter(|(_, addr, _)| addr.pc == pc)
                    .map(|&(id, addr, _)| (id, addr))
                    .collect()
            }
            (None, Some(target_spec)) => {
                let pc = target_spec.get("site.target")?;
                call_blocks
                    .iter()
                    .filter(|(_, _, direct)| *direct == Some(pc))
                    .map(|&(id, addr, _)| (id, addr))
                    .collect()
            }
            (Some(_), Some(_)) => return Err("site binding accepts either `call` or `target`, not both".into()),
            (None, None) => return Err("site binding requires `call` or `target`".into()),
        };
        if matched.is_empty() {
            return Err(format!(
                "axiom binding {:?} matched no call site in {:#x}",
                binding.axiom,
                program.entry().pc
            ));
        }
        plan.premises.entry(premise).or_insert_with(|| ax.clone());
        let mut enriched = desc.clone();
        enriched["premise_id"] = json!(hex(premise.key().bytes()));
        descriptors.push(enriched);
        for (block_id, site_addr) in matched {
            if let Some(call_meta) = machine.calls.get(&block_id) {
                plan.call_resumes.insert((None, block_id), call_meta.resume());
            }
            let site_axiom = match ax {
                Axiom::Pure(symbol) => {
                    if let Some((_, _, Some(direct_pc))) = call_blocks.iter().find(|(id, _, _)| *id == block_id) {
                        let target_addr = Address { context: entry_context, pc: *direct_pc };
                        if let std::collections::btree_map::Entry::Vacant(slot) = plan.callee_bodies.entry(target_addr) {
                            let maybe_body = if let Some(cached) = lifted_cache.get(direct_pc) {
                                Some(Arc::clone(cached))
                            } else if let Ok(lifted) = lift_target(target_addr) {
                                let body = Arc::new(lifted.original().function().clone());
                                lifted_cache.insert(*direct_pc, Arc::clone(&body));
                                Some(body)
                            } else {
                                // External or unliftable target: leave absent so
                                // concrete replay honestly stays AbstractCountermodel.
                                None
                            };
                            if let Some(body) = maybe_body {
                                slot.insert(body);
                            }
                        }
                    }
                    let arg_regs: Box<[RegId]> = if binding.arg_regs.is_empty() {
                        abi.args.iter().copied().take(symbol.arguments.len()).collect()
                    } else {
                        binding.arg_regs.iter().copied().map(RegId).collect()
                    };
                    if arg_regs.len() != symbol.arguments.len() {
                        return Err(format!(
                            "pure axiom {:?} expects {} argument register(s), got {}",
                            binding.axiom,
                            symbol.arguments.len(),
                            arg_regs.len()
                        ));
                    }
                    let result_regs: Box<[RegId]> = if binding.result_regs.is_empty() {
                        abi.results.iter().copied().take(symbol.results.len()).collect()
                    } else {
                        binding.result_regs.iter().copied().map(RegId).collect()
                    };
                    if result_regs.len() != symbol.results.len() {
                        return Err(format!(
                            "pure axiom {:?} expects {} result register(s), got {}",
                            binding.axiom,
                            symbol.results.len(),
                            result_regs.len()
                        ));
                    }
                    let preserved: Box<[RegId]> = abi.callee_saved.iter().copied().collect();
                    SiteAxiom::Pure {
                        premise,
                        site: site_addr,
                        symbol: symbol.clone(),
                        arg_regs,
                        result_regs,
                        preserved,
                        stack_pointer: sp,
                        stack_adjust: adjust,
                    }
                }
                Axiom::ConditionalDispatch(decl) => {
                    if site_addr != decl.site {
                        return Err(format!(
                            "conditional_dispatch {:?} declares site {:#x}, cannot bind to call site {:#x}",
                            binding.axiom, decl.site.pc, site_addr.pc
                        ));
                    }
                    let resume = machine
                        .calls
                        .get(&block_id)
                        .map(|c| c.resume())
                        .ok_or_else(|| format!("missing call continuation metadata at {:#x}", site_addr.pc))?;
                    let mut targets = Vec::with_capacity(decl.targets.len());
                    for &addr in decl.targets.iter() {
                        let body = if let Some(cached) = lifted_cache.get(&addr.pc) {
                            Arc::clone(cached)
                        } else {
                            let lifted = lift_target(addr).map_err(|e| e.to_string())?;
                            let body = Arc::new(lifted.original().function().clone());
                            lifted_cache.insert(addr.pc, Arc::clone(&body));
                            body
                        };
                        targets.push((addr, Arc::clone(&body)));
                        plan.callee_bodies.entry(addr).or_insert(body);
                    }
                    SiteAxiom::ConditionalDispatch {
                        premise,
                        site: site_addr,
                        resume,
                        targets: targets.into_boxed_slice(),
                        stack_pointer: sp,
                        stack_adjust: adjust,
                    }
                }
                Axiom::Entropy(source) => {
                    let result_reg = binding
                        .result_regs
                        .first()
                        .copied()
                        .map(RegId)
                        .or_else(|| abi.results.first().copied())
                        .ok_or("entropy axiom requires a result register")?;
                    SiteAxiom::Entropy {
                        premise,
                        site: site_addr,
                        source: source.clone(),
                        result_reg,
                        preserved: abi.callee_saved.iter().copied().collect(),
                        stack_pointer: sp,
                        stack_adjust: adjust,
                    }
                }
                Axiom::External(_) => {
                    return Err("ExternalTransition site binding is not yet supported on binary call sites".into());
                }
            };
            plan.sites.insert((None, block_id), site_axiom);
        }
    }
    Ok((Arc::new(plan), descriptors))
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn lemma_closed_conditional_and_abstract_countermodel() -> Result<(), String> {
        // Pure congruence with an opaque hash axiom => Conditional trust with premise_id.
        let req: LemmaRequest = serde_json::from_value(json!({
            "axioms": [{"kind": "pure", "label": "hash64", "domain": 7, "id": 1, "args": [64], "results": [64]}],
            "lemmas": [{
                "name": "congruence",
                "lhs": {"apply_pure": {"domain": 7, "id": 1, "args": [{"var": {"name": "x", "width": 64}}]}},
                "rhs": {"apply_pure": {"domain": 7, "id": 1, "args": [{"var": {"name": "x", "width": 64}}]}},
                "assumptions": ["hash64"]
            }]
        }))
        .map_err(|e| e.to_string())?;
        let out = run_lemma(req)?;
        assert_eq!(out["verdict"], "proved");
        assert_eq!(out["trust"], "Conditional");
        assert_eq!(out["lemmas"][0]["premise_ids"].as_array().expect("premise_ids array").len(), 1);

        // Two independent draws of entropy are NOT equal => AbstractCountermodel.
        let bad: LemmaRequest = serde_json::from_value(json!({
            "axioms": [{"kind": "entropy", "label": "rng", "domain": 9, "id": 2, "width": 32, "coupling": {"kind": "independent"}}],
            "lemmas": [{
                "name": "same_draw",
                "lhs": {"sample_entropy": {"domain": 9, "id": 2}},
                "rhs": {"sample_entropy": {"domain": 9, "id": 2}},
                "assumptions": ["rng"]
            }]
        }))
        .map_err(|e| e.to_string())?;
        let out = run_lemma(bad)?;
        assert_eq!(out["verdict"], "not_proved");
        assert_eq!(out["lemmas"][0]["failure_kind"], "AbstractCountermodel");
        assert_eq!(out["lemmas"][0]["witness_provenance"], "Abstract");
        Ok(())
    }

    #[test]
    fn propose_refuses_closed_promotion_and_stamps_untrusted() -> Result<(), String> {
        let refused: ProposeRequest = serde_json::from_value(json!({
            "observed_targets": [{"site": "0x401020", "targets": ["0x401100"]}],
            "trust": "Closed"
        }))
        .map_err(|e| e.to_string())?;
        assert!(run_propose(refused).is_err());

        let refused2: ProposeRequest = serde_json::from_value(json!({
            "claim_closed": true
        }))
        .map_err(|e| e.to_string())?;
        assert!(run_propose(refused2).is_err());

        let ok: ProposeRequest = serde_json::from_value(json!({
            "observed_targets": [
                {"site": "0x401020", "targets": ["0x4011a0", "0x401100", "0x401100"]},
                {"site": "0x401020", "targets": ["0x401200"]}
            ],
            "candidate_spec_ir": "fn @id(%x: bv32) -> bv32 { entry:\n ret %x }"
        }))
        .map_err(|e| e.to_string())?;
        let out = run_propose(ok)?;
        assert_eq!(out["untrusted_proposal"], true);
        assert_eq!(out["epistemic_status"], "UntrustedProposal");
        assert_eq!(out["can_claim_closed"], false);
        assert_eq!(out["candidate_spec_ir_verified_syntax"], true);
        assert_eq!(out["conditional_dispatch_axioms"].as_array().expect("axioms array").len(), 1);
        assert_eq!(out["conditional_dispatch_axioms"][0]["targets"], json!(["0x401100", "0x4011a0", "0x401200"]));
        Ok(())
    }

    #[test]
    fn conditional_dispatch_has_distinct_premise_ids_and_is_rejected_by_lemma() -> Result<(), String> {
        let req: LemmaRequest = serde_json::from_value(json!({
            "axioms": [{"kind": "conditional_dispatch", "label": "disp", "domain": 42, "id": 1, "site": "0x401020", "targets": ["0x401100", "0x401120"]}],
            "lemmas": [{
                "name": "refl",
                "lhs": {"var": {"name": "x", "width": 32}},
                "rhs": {"var": {"name": "x", "width": 32}},
                "assumptions": ["disp"]
            }]
        }))
        .map_err(|e| e.to_string())?;
        // Typed Axiom::ConditionalDispatch is no longer disguised as Axiom::Pure,
        // so the pure equation checker rejects it cleanly.
        let out = run_lemma(req)?;
        assert_eq!(out["verdict"], "not_proved");
        // Two conditional_dispatch declarations sharing (domain, id) with different
        // sites or targets MUST get distinct PremiseIds and serialize canonically.
        let ctx = ir_core::ast::ContextId(0);
        let d1 = Axiom::ConditionalDispatch(DispatchRestriction {
            id: SymbolId::new(42, 1),
            site: Address { context: ctx, pc: 0x401020 },
            targets: Box::new([Address { context: ctx, pc: 0x401100 }]),
        });
        let d2 = Axiom::ConditionalDispatch(DispatchRestriction {
            id: SymbolId::new(42, 1),
            site: Address { context: ctx, pc: 0x401020 },
            targets: Box::new([Address { context: ctx, pc: 0x401200 }]),
        });
        let d3 = Axiom::ConditionalDispatch(DispatchRestriction {
            id: SymbolId::new(42, 1),
            site: Address { context: ctx, pc: 0x401024 },
            targets: Box::new([Address { context: ctx, pc: 0x401100 }]),
        });
        let p1 = PremiseId::declaration(&d1);
        let p2 = PremiseId::declaration(&d2);
        let p3 = PremiseId::declaration(&d3);
        assert_ne!(p1, p2);
        assert_ne!(p1, p3);
        assert_ne!(p2, p3);
        let rec = wire::Declaration::from(&d1);
        assert!(Axiom::try_from(&rec).is_ok());
        let mut bad_rec = rec.clone();
        if let wire::Signature::ConditionalDispatch { ref mut targets, .. } = bad_rec.signature {
            targets.push(targets[0]);
        }
        assert!(Axiom::try_from(&bad_rec).is_err());
        Ok(())
    }
}
