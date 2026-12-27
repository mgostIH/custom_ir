//! Challenge a single observed fact at its unique pre-effect instruction site.
//! Observations select what to check, never assumptions for proving it.
use crate::claim::{
    self, Outcome,
    parse::{self as check, Operand2},
};
use arch_common::{Abi, Lifter};
use ir_core::{
    ast::{BlockId, Function, Op},
    provenance::{Address, Provenance, Site},
};
use ir_image::{AdmittedImage, ImageBytes};
use ir_index::{
    GuestSite,
    overlay::{HypothesisRecord, Overlay, OverlayProvenance, PcSelector},
    trace::{self, Trace},
};
use ir_sat::check::{BigInt, Cmp, RegisterAtom};
use ir_sat::path::{Limits, SolverBudget};
use serde::Deserialize;
use serde_json::{Value, json};
use std::collections::BTreeMap;
pub const MAX_PC_BYTES: usize = 32;
pub const MAX_CLAIM_BYTES: usize = 4096;
pub const MAX_VALUE_BYTES: usize = 128;
pub const MAX_SOURCE_BYTES: usize = 1024;
const MAX_ATOMS: usize = 64;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub struct Request {
    pub observation: Observation,
    #[serde(default)]
    pub require_reachable: bool,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Observation {
    Inline {
        pc: String,
        claim: String,
        observed_value: Option<String>,
        source: Option<String>,
    },
    Trace {
        record: Option<usize>,
        pc: Option<String>,
    },
    Overlay {
        record: Option<usize>,
        id: Option<String>,
        pc: Option<String>,
    },
}

#[derive(Default)]
pub struct Evidence<'a> {
    pub trace: Option<&'a Trace>,
    pub overlay: Option<&'a Overlay>,
    pub hypotheses: &'a [HypothesisRecord],
}

impl Request {
    pub fn validate(&self) -> Result<(), String> {
        match &self.observation {
            Observation::Inline {
                pc,
                claim,
                observed_value,
                source,
            } => {
                parse_pc(pc)?;
                for atom in inline_claim(claim)? {
                    atom?;
                }
                if let Some(text) = observed_value {
                    bounded(text, "observed value", MAX_VALUE_BYTES)?;
                    check::integer(text)?;
                }
                if let Some(text) = source {
                    bounded(text, "observation source", MAX_SOURCE_BYTES)?;
                }
            }
            Observation::Trace { record, pc } => {
                if record.is_some() == pc.is_some() {
                    return Err("select exactly one observation record or PC".into());
                }
                if let Some(text) = pc {
                    parse_pc(text)?;
                }
            }
            Observation::Overlay { record, id, pc } => {
                let count = usize::from(record.is_some())
                    + usize::from(id.is_some())
                    + usize::from(pc.is_some());
                if count != 1 {
                    return Err("select exactly one observation id, record, or PC".into());
                }
                if let Some(text) = id {
                    bounded(text, "hypothesis id", MAX_SOURCE_BYTES)?;
                }
                if let Some(text) = pc {
                    parse_pc(text)?;
                }
            }
        }
        Ok(())
    }
}

fn bounded(text: &str, name: &str, max: usize) -> Result<(), String> {
    if text.len() > max || text.trim().is_empty() {
        Err(format!("{name} must be nonempty and at most {max} bytes"))
    } else {
        Ok(())
    }
}

fn parse_pc(text: &str) -> Result<PcSelector, String> {
    bounded(text, "PC", MAX_PC_BYTES)?;
    PcSelector::parse(text)
        .ok_or_else(|| format!("invalid PC {text:?}; expected hexadecimal PC[/ctxN]"))
}

fn overlay_entry(row: &HypothesisRecord, abi: &Abi<'_>) -> Result<GuestSite, String> {
    let mut at = parse_pc(&row.entry)?;
    if !row.entry_mode_unknown {
        at.context.get_or_insert(0);
    }
    GuestSite::resolve(abi, at)
}

fn compatible(left: GuestSite, right: GuestSite) -> bool {
    let (a, b) = (left.selector(), right.selector());
    a.pc == b.pc && (a.context.is_none() || b.context.is_none() || a.context == b.context)
}

type Claim<'a> = (&'a str, Cmp, BigInt);

fn inline_claim(text: &str) -> Result<impl Iterator<Item = Result<Claim<'_>, String>>, String> {
    bounded(text, "claim", MAX_CLAIM_BYTES)?;
    Ok(text.split("&&").enumerate().map(|(i, part)| {
        if i >= MAX_ATOMS {
            return Err(format!("at most {MAX_ATOMS} comparisons per inline claim"));
        }
        let (reg, cmp, rhs) = check::assertion_atom(part)?;
        if reg.starts_with('%') {
            return Err("challenge claims must name an architecture register".into());
        }
        let Operand2::Constant(rhs) = rhs else {
            return Err("challenge claims must compare a register against an integer".into());
        };
        Ok((reg, cmp, rhs))
    }))
}

struct Selected<'a> {
    payload: Value,
    pc: Option<GuestSite>,
    claims: Result<Vec<Claim<'a>>, String>,
}

fn select_record<T>(
    rows: impl Iterator<Item = (usize, T)>,
    record: Option<usize>,
    mut matches_pc: impl FnMut(&T) -> bool,
) -> Result<(usize, T), String> {
    let mut matching =
        rows.filter(|(i, row)| record.map_or_else(|| matches_pc(row), |record| *i == record));
    let selected = matching
        .next()
        .ok_or("no observation matches the selected record or PC")?;
    if matching.next().is_some() {
        return Err(
            "multiple observations at this PC; select one by zero-based record index instead"
                .into(),
        );
    }
    Ok(selected)
}

fn trace_claims<'a>(
    row: &'a trace::Observation,
    entry: Address,
    abi: &Abi<'_>,
) -> Result<Vec<Claim<'a>>, String> {
    if !GuestSite::resolve(
        abi,
        PcSelector {
            pc: row.entry,
            context: None,
        },
    )?
    .matches(entry)
    {
        return Err(format!(
            "trace observation belongs to {:#x}, not the selected function",
            row.entry
        ));
    }
    let mut claims = Vec::with_capacity(row.non_null_regs.len() + 2 * row.reg_ranges.len());
    for (reg, [lo, hi]) in &row.reg_ranges {
        if lo == hi {
            claims.push((reg.as_str(), Cmp::Eq, (*lo).into()));
        } else {
            claims.push((reg.as_str(), Cmp::Uge, (*lo).into()));
            claims.push((reg.as_str(), Cmp::Ule, (*hi).into()));
        }
    }
    for reg in &row.non_null_regs {
        claims.push((reg.as_str(), Cmp::Ne, 0u8.into()));
    }
    if claims.is_empty() {
        return Err("trace observation has no register claims".into());
    }
    Ok(claims)
}

fn overlay_pc(row: &HypothesisRecord, abi: &Abi<'_>) -> Result<GuestSite, String> {
    let selector = match row.claim.get("site") {
        None | Some(Value::Null) => return overlay_entry(row, abi),
        Some(Value::String(text)) => parse_pc(text)?,
        Some(Value::Number(pc)) => PcSelector {
            pc: pc.as_u64().ok_or("invalid overlay observation site")?,
            context: None,
        },
        Some(_) => return Err("invalid overlay observation site".into()),
    };
    GuestSite::resolve(abi, selector)
}

fn overlay_claims<'a>(
    row: &'a HypothesisRecord,
    entry: Address,
    abi: &Abi<'_>,
) -> Result<Vec<Claim<'a>>, String> {
    if row.provenance != OverlayProvenance::ObservedHypothesis {
        return Err("overlay record is not an observed-hypothesis".into());
    }
    if !overlay_entry(row, abi)?.matches(entry) {
        return Err(format!(
            "overlay observation belongs to {}, not the selected function",
            row.entry
        ));
    }
    let integer = |key| -> Result<BigInt, String> {
        let value = row
            .claim
            .get(key)
            .ok_or_else(|| format!("overlay claim lacks {key}"))?;
        match value {
            Value::String(text) => {
                bounded(text, "overlay claim integer", MAX_VALUE_BYTES)?;
                check::integer(text)
            }
            Value::Number(value) => check::integer(&value.to_string()),
            Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => {
                Err(format!("overlay claim {key} must be an integer"))
            }
        }
    };
    let reg = row.claim["reg"]
        .as_str()
        .ok_or("overlay claim does not name a register")?;
    match row.kind.as_str() {
        "non-null" => Ok(vec![(reg, Cmp::Ne, 0u8.into())]),
        "reg-equals" => Ok(vec![(reg, Cmp::Eq, integer("value")?)]),
        "reg-range" => {
            let (lo, hi) = (integer("min")?, integer("max")?);
            if lo > hi {
                return Err("overlay observation range has min > max".into());
            }
            if lo == hi {
                Ok(vec![(reg, Cmp::Eq, lo)])
            } else {
                Ok(vec![(reg, Cmp::Uge, lo), (reg, Cmp::Ule, hi)])
            }
        }
        kind => Err(format!(
            "unsupported observed-hypothesis kind {kind:?}; choose non-null, reg-equals or reg-range"
        )),
    }
}

fn select<'a>(
    obs: &'a Observation,
    evidence: Evidence<'a>,
    entry: Address,
    abi: &Abi<'_>,
) -> Result<Selected<'a>, String> {
    let parse = |text: &str| GuestSite::resolve(abi, parse_pc(text)?);
    let site = |pc| GuestSite::resolve(abi, PcSelector { pc, context: None });
    let selected = match obs {
        Observation::Inline {
            pc,
            claim,
            observed_value,
            source,
        } => Selected {
            pc: Some(parse(pc)?),
            claims: inline_claim(claim)?.collect(),
            payload: json!({"kind":"inline", "provenance":"observed", "payload": {
                "pc":pc, "claim":claim, "observed_value":observed_value, "source":source,
            }}),
        },
        Observation::Trace { record, pc } => {
            let trace = evidence
                .trace
                .ok_or("no bound trace; supply --trace at startup")?;
            let pc = pc.as_deref().map(parse).transpose()?;
            let (i, row) = select_record(
                trace.observations.iter().map(|(&i, row)| (i, row)),
                *record,
                |row| {
                    site(row.entry).is_ok_and(|at| at.matches(entry))
                        && pc.is_some_and(|pc| {
                            site(row.site.unwrap_or(row.entry)).is_ok_and(|at| compatible(pc, at))
                        })
                },
            )?;
            let resolved_pc = match pc {
                Some(pc) => pc,
                None => site(row.site.unwrap_or(row.entry))?,
            };
            Selected {
                pc: Some(resolved_pc),
                claims: trace_claims(row, entry, abi),
                payload: json!({
                    "kind":"trace", "provenance":"observed", "record":i, "payload":row.payload()?,
                    "image_sha1":trace.image_sha1, "image_base":trace.image_base, "module_base":trace.module_base,
                    "truncated":trace.truncated,
                }),
            }
        }
        Observation::Overlay { record, id, pc } => {
            let overlay = evidence
                .overlay
                .ok_or("no bound overlay; supply --overlay at startup")?;
            let pc = pc.as_deref().map(parse).transpose()?;
            let (i, row) = if let Some(want_id) = id.as_deref() {
                evidence
                    .hypotheses
                    .iter()
                    .enumerate()
                    .find(|(_, row)| row.id == want_id)
                    .ok_or_else(|| format!("no hypothesis with id {want_id:?}"))?
            } else {
                select_record(evidence.hypotheses.iter().enumerate(), *record, |row| {
                    row.provenance == OverlayProvenance::ObservedHypothesis
                        && overlay_entry(row, abi).is_ok_and(|at| at.matches(entry))
                        && pc.is_some_and(|pc| {
                            overlay_pc(row, abi).is_ok_and(|at| compatible(pc, at))
                        })
                })?
            };
            let (resolved_pc, claims) = match overlay_pc(row, abi) {
                Ok(at) => (
                    Some(if at.selector().context.is_some() {
                        at
                    } else {
                        pc.unwrap_or(at)
                    }),
                    overlay_claims(row, entry, abi),
                ),
                Err(error) => (None, Err(error)),
            };
            Selected {
                pc: resolved_pc,
                claims,
                payload: json!({
                    "kind":"overlay", "id":row.id, "provenance":row.provenance, "record":i, "payload":row,
                    "image_sha1":overlay.image_sha1, "image_base":overlay.image_base,
                }),
            }
        }
    };
    Ok(selected)
}

fn block(site: Site) -> BlockId {
    match site {
        Site::Inst(block, _) | Site::Term(block) => block,
    }
}

fn position(f: &Function, site: Site) -> usize {
    match site {
        Site::Inst(_, i) => i,
        Site::Term(block) => f.blocks[block.0 as usize].insts.len(),
    }
}

fn exact_phase(
    f: &Function,
    facts: &ir_analysis::value::ValueAnalysis,
    provenance: &Provenance,
    pc: GuestSite,
    mips: bool,
) -> Result<(Site, Address), String> {
    let mut sites = provenance
        .iter()
        .filter(|(_, bundle)| bundle.iter().any(|source| pc.matches(source.address)));
    if mips
        && let Some(previous) = pc.code().address().pc.checked_sub(4)
        && provenance
            .values()
            .flat_map(|bundle| bundle.iter())
            .any(|source| {
                source.address.pc == previous
                    && arch_mips::Vr4300::delay_slot(source.address, &source.bytes) == Some(true)
            })
    {
        return Err(format!(
            "PC {} occupies a branch-likely delay slot that may be annulled or folded",
            pc.selector()
        ));
    }
    let Some((&first, origin)) = sites.next() else {
        return Err(format!(
            "no instruction phase retained for PC {} in this function",
            pc.selector()
        ));
    };
    let ambiguous = || {
        format!(
            "PC {} has ambiguous instruction phases (multiple sites, modes, or source instances)",
            pc.selector()
        )
    };
    if origin.len() != 1 {
        return Err(format!(
            "PC {} is in a fused instruction bundle with no separate pre-effect phase",
            pc.selector()
        ));
    }
    let source = &origin[0];
    let mut spans = BTreeMap::from([(block(first), (first, first))]);
    let phase = provenance.phase(first).ok_or_else(ambiguous)?;
    for (&site, _) in sites {
        if provenance.phase(site) != Some(phase) {
            return Err(ambiguous());
        }
        spans
            .entry(block(site))
            .and_modify(|span| span.1 = site)
            .or_insert((site, site));
    }
    let (&root, &(start, _)) = spans
        .iter()
        .find(|&(id, _)| {
            spans
                .keys()
                .all(|other| facts.dominates(id.0 as usize, other.0 as usize))
        })
        .ok_or_else(ambiguous)?;
    if mips && arch_mips::Vr4300::delay_slot(source.address, &source.bytes).is_some() {
        let slot_pc = source.address.pc.wrapping_add(4);
        let mut has_slot = false;
        // A delayed control transfer can resume its own bundle after the slot.
        // Its first matching site is safe only when independently retained before it.
        for (&site, bundle) in provenance {
            if !bundle.iter().any(|inst| {
                inst.address.pc == slot_pc && inst.address.context == source.address.context
            }) {
                continue;
            }
            has_slot = true;
            let precedes = if block(site) == root {
                position(f, start) < position(f, site)
            } else {
                facts.dominates(root.0 as usize, block(site).0 as usize)
            };
            if !precedes {
                return Err(ambiguous());
            }
        }
        if !has_slot {
            return Err(format!(
                "PC {} has no independently retained phase before its folded delay slot",
                pc.selector()
            ));
        }
        return Ok((start, source.address));
    }
    for (&at, &(first, last)) in &spans {
        let body = &f.blocks[at.0 as usize];
        let first = position(f, first);
        let lo = if at == root { first } else { 0 };
        let hi = position(f, last);
        if body.insts[lo..hi].iter().enumerate().any(|(i, inst)| {
            !inst.op.is_total_pure() && provenance.phase(Site::Inst(at, lo + i)) != Some(phase)
        }) {
            return Err(ambiguous());
        }
    }
    // Dominance alone cannot collapse two occurrences. Every internal phase arm
    // must be entered directly from a terminator of the same machine instruction.
    if spans.len() > 1 {
        for (i, body) in f.blocks.iter().enumerate() {
            let from = BlockId(i as u32);
            if body
                .term
                .edges()
                .any(|edge| edge.block != root && spans.contains_key(&edge.block))
                && !spans
                    .get(&from)
                    .is_some_and(|&(_, end)| end == Site::Term(from))
            {
                return Err(ambiguous());
            }
        }
    }
    Ok((start, source.address))
}

fn resolve(
    f: &Function,
    arch: &dyn Lifter,
    gba: bool,
    claims: Vec<Claim<'_>>,
) -> Result<Vec<RegisterAtom>, String> {
    claims.into_iter().map(|(name, cmp, constant)| {
        let register = check::register(name, Some(arch))?;
        if gba && register == arch_common::registers::gba::T {
            return Err("the ARM/Thumb mode register t is not modeled as a live register at the observation site".into());
        }
        let desc = arch.register(register).ok_or_else(|| format!("unknown register {name:?}"))?;
        // These are lifter-internal fetch/transfer bookkeeping, not a sampled guest PC.
        if matches!(desc.name, "pc" | "$pc" | "rip") || !f.blocks.iter().flat_map(|b| &b.insts).any(|inst| {
            matches!(inst.op, Op::ReadReg(reg, width) | Op::WriteReg(reg, width) if (reg, width) == (register, desc.width))
        }) {
            return Err(format!("register {name:?} is not observable in this lifted subject"));
        }
        cmp.validate_constant(desc.width, &constant)?;
        Ok(RegisterAtom { register, width: desc.width, cmp, constant })
    }).collect()
}

pub struct Report {
    data: Value,
    conclusion: Option<claim::CheckedConclusion>,
    outcome: Outcome,
}
impl Report {
    /// No conclusion is available when an observation has no unique pre-effect site.
    pub fn conclusion(&self) -> Option<&claim::CheckedConclusion> {
        self.conclusion.as_ref()
    }
    pub fn outcome(&self) -> Outcome {
        self.outcome
    }
    pub fn record(&self) -> &Value {
        &self.data
    }
}
#[derive(Default)]
pub struct Options<'a> {
    pub project: Option<&'a ir_analysis::project::Project>,
    pub limits: Limits,
    pub replay_steps: Option<usize>,
    pub private_stack: bool,
    pub ordinary_ram: bool,
    pub assume_aligned_loads: bool,
    pub assume_default_mxcsr: bool,
    pub include_exceptions: bool,
    pub inline_depth: usize,
}

pub fn challenge(
    image: &AdmittedImage,
    entry: Address,
    request: &Request,
    evidence: Evidence<'_>,
    settings: Options<'_>,
) -> Result<Report, String> {
    request.validate()?;
    if let Some(trace) = evidence
        .trace
        .filter(|_| matches!(request.observation, Observation::Trace { .. }))
    {
        trace.check_image(image.digest())?;
        if trace.image_base
            != (if matches!(image.bytes(), ImageBytes::Gba { .. }) {
                gba_image::ROM
            } else {
                image.load_base()
            })
        {
            return Err("trace is bound to a different image base".into());
        }
    }
    if let Some(overlay) = evidence
        .overlay
        .filter(|_| matches!(request.observation, Observation::Overlay { .. }))
    {
        overlay.check_image(image.digest(), false)?;
        overlay.check_base(Some(image.load_base()))?;
    }
    let (limits, replay_steps) = (settings.limits, settings.replay_steps);
    let required = request.require_reachable;
    let flat = !settings.private_stack;
    let memory = claim::MachineMemory::new(image, settings.project)?;
    let budget = SolverBudget::new(limits.max_calls, limits.max_ticks);
    let mut req = claim::MachinePreparation::new(&memory, entry);
    req.private_stack = settings.private_stack;
    req.ordinary_ram = settings.ordinary_ram;
    req.aligned = settings.assume_aligned_loads;
    req.mxcsr = settings.assume_default_mxcsr;
    req.include_exceptions = settings.include_exceptions;
    req.inline_depth = settings.inline_depth;
    req.observe = ir_core::observation::CommitPoint::Instruction;
    req.solver = Some((limits, &budget));
    let subject = &claim::prepare_machine(image, req).map_err(|e| e.to_string())?;
    let arch = subject.arch();
    let mips = matches!(image.bytes(), ImageBytes::N64(_));
    let gba = matches!(image.bytes(), ImageBytes::Gba { .. });
    let entry = subject
        .entry
        .ok_or("challenge requires a machine function entry")?;
    let Selected {
        payload,
        pc,
        claims,
    } = select(&request.observation, evidence, entry, image.abi())?;
    let mut data = json!({"schema":"custom-ir-challenge-v1", "target":subject.label, "entry":entry,
            "image_sha1":image.digest(), "observation":payload, "pc":pc.map(|s| s.selector().to_string()),
            "site_reachability":"undetermined"});
    if required {
        data["reachability_requirement"] = "undetermined".into();
    }
    let f = subject.prepared.function();
    let mapped = (|| {
        let claims = claims?;
        let pc = pc.ok_or("observation has no instruction PC")?;
        let (at, address) =
            exact_phase(f, subject.prepared.facts(), &subject.provenance, pc, mips)?;
        Ok::<_, String>((at, address, resolve(f, arch, gba, claims)?))
    })();
    let (site, address, atoms) = match mapped {
        Ok(at) => at,
        Err(reason) => {
            data["verdict"] = "unmappable".into();
            data["reason"] = reason.into();
            return Ok(Report {
                data,
                conclusion: None,
                outcome: Outcome::Unknown,
            });
        }
    };
    data["site"] = json!(site);
    data["address"] = json!(address);
    data["phase"] = "pre_effect".into();
    let result = claim::check_registers(
        subject,
        site,
        &atoms,
        claim::QueryLimits {
            limits,
            budget: Some(&budget),
            replay_steps,
            require_reachable: required,
            ..Default::default()
        },
    )
    .map_err(|e| e.to_string())?;
    let conclusion = Some(result.conclusion());
    let outcome = result.outcome();
    let issue = result.decision().issue();
    let Value::Object(fields) = result.into_record() else {
        unreachable!("check record")
    };
    data.as_object_mut()
        .expect("challenge report")
        .extend(fields);
    if let Some(open) = issue {
        data["open_cfg_at"] = json!(open.source.map(ir_analysis::Pc::from));
        data["open_cfg_target"] = json!(
            open.call
                .map(|call| ir_analysis::Pc::from(call.original_target))
        );
        if flat
            && open.source == Some(address)
            && let Some(block) = open.block
            && matches!(
                f.blocks[block.0 as usize].term,
                ir_core::ast::Term::IndirectJump { .. }
            )
            && let Some([inst]) = subject
                .provenance
                .get(&Site::Term(block))
                .map(AsRef::as_ref)
            && ir_index::display::ReturnEncoding::is_native(image.abi(), inst)
        {
            data["reason"] =
                format!("{open}; a machine return may need private stack semantics").into();
        }
    }
    Ok(Report {
        data,
        conclusion,
        outcome,
    })
}
