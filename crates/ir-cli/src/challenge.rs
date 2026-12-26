//! Challenge observed register claims without making the observation a premise.
use ir_image::ImageBytes;
use std::{collections::BTreeMap, io::Write, path::Path};

use arch_common::{Abi, Lifter};
use ir_core::{ast::{BlockId, Function, Op}, provenance::{Address, Provenance, Site}};
use ir_index::{GuestSite, overlay::{HypothesisRecord, Overlay, OverlayProvenance, PcSelector}, trace::{self, Trace}};
use ir_sat::check::{BigInt, Cmp, RegisterAtom};
use ir_workbench::claim;
use serde::Deserialize;
use serde_json::{Value, json};

use crate::{check::{self, BoundImage, BoundOptions, Operand2, Outcome}, format::TextFormat, guest, image_bytes::value};

pub(super) const USAGE: &str = "\
Test whether a register claim holds on every run reaching an instruction, before its effects.
Usage: custom-ir challenge IMAGE (--symbol NAME | --entry 0xPC) OBSERVATION [OPTIONS]
Example: custom-ir challenge --elf app.elf --entry 0x401150 --pc 0x401155 --claim 'rax == 7' --require-reachable

IMAGE: --elf FILE | --pe FILE | --real [DIR] | --n64 PATH
  --real uses a matched GBA ELF/ROM directory (default: configured checkout;
  also --real --checkout DIR). For N64 use --entry or a project symbol.
  Add /ctxN to a hexadecimal entry or observation PC to specify instruction mode.

OBSERVATION (choose one; evidence never becomes a premise):
  --pc 0xPC --claim 'REG OP INTEGER' [--observed-value INTEGER] [--source TEXT]
      Use an observable register and decimal or 0x hex integer. OP: == != < <= > >=
      (unsigned; also <u <=u >u >=u followed by a space) or s< s<= s> s>= (signed).
      Join up to 64 comparisons with && (4096 bytes total). Optional sample value
      (128 bytes) and source (1024 bytes) are recorded, not checked as constraints.
  --trace FILE (--record N | --pc 0xPC)
      Check register ranges and non-null claims. N counts records from 0 after the header.
  --overlay FILE (--id ID | --record N | --pc 0xPC)
      Select an observed non-null, reg-equals or reg-range hypothesis by ID, zero-based
      index in ID order, or PC. A PC must match one observation in the function.
      Trace and overlay must match the image and load base.

Options:
  --require-reachable  Also require a replayed run reaching the site. Without this,
                       an unreachable instruction can have a proved claim.
  --base HEX           Set the ELF/PE load address.
  --project DIR        Use a matching project, not a proof package.
  --ram                Model ordinary byte RAM rather than possible device replies.
  --private-stack      Assume private ABI stack locals.
  --assume-default-mxcsr  ELF/PE: mask SSE exceptions, clear DAZ, FTZ and reserved
                       bits. Rounding and flags can vary.
  --assume-aligned-loads  N64: assume naturally aligned dynamic loads.
  --format text|json   Default text. JSON includes the selected observation.

Positive decimal limits (defaults shown):
  --max-blocks 64       Projection blocks.   --max-ops 512  Slice operations/work.
  --max-gates 100000    Bit-blasted gates.   --max-table-bytes 65536  Immutable bytes.
  --max-calls 512       Solver calls.        --max-ticks 200000000  Solver work.

Exit 0: proved; 1: refuted or required site unreachable; 2: unmappable, unknown or invalid.";

pub(super) const MAX_PC_BYTES: usize = 32;
pub(super) const MAX_CLAIM_BYTES: usize = 4096;
pub(super) const MAX_VALUE_BYTES: usize = 128;
pub(super) const MAX_SOURCE_BYTES: usize = 1024;
const MAX_ATOMS: usize = 64;

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(super) struct Request {
    pub observation: Observation,
    #[serde(default)]
    pub require_reachable: bool,
}

#[derive(Deserialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub(super) enum Observation {
    Inline { pc: String, claim: String, observed_value: Option<String>, source: Option<String> },
    Trace { record: Option<usize>, pc: Option<String> },
    Overlay { record: Option<usize>, id: Option<String>, pc: Option<String> },
}

#[derive(Default)]
pub(super) struct Evidence<'a> {
    pub trace: Option<&'a Trace>,
    pub overlay: Option<&'a Overlay>,
    pub hypotheses: &'a [HypothesisRecord],
}

impl Request {
    pub(super) fn validate(&self) -> Result<(), String> {
        match &self.observation {
            Observation::Inline { pc, claim, observed_value, source } => {
                parse_pc(pc)?;
                for atom in inline_claim(claim)? { atom?; }
                if let Some(text) = observed_value {
                    bounded(text, "observed value", MAX_VALUE_BYTES)?;
                    check::integer(text)?;
                }
                if let Some(text) = source { bounded(text, "observation source", MAX_SOURCE_BYTES)?; }
            }
            Observation::Trace { record, pc } => {
                if record.is_some() == pc.is_some() { return Err("select exactly one observation record or PC".into()); }
                if let Some(text) = pc { parse_pc(text)?; }
            }
            Observation::Overlay { record, id, pc } => {
                let count = usize::from(record.is_some()) + usize::from(id.is_some()) + usize::from(pc.is_some());
                if count != 1 { return Err("select exactly one observation id, record, or PC".into()); }
                if let Some(text) = id { bounded(text, "hypothesis id", MAX_SOURCE_BYTES)?; }
                if let Some(text) = pc { parse_pc(text)?; }
            }
        }
        Ok(())
    }
}

fn bounded(text: &str, name: &str, max: usize) -> Result<(), String> {
    if text.len() > max || text.trim().is_empty() {
        Err(format!("{name} must be nonempty and at most {max} bytes"))
    } else { Ok(()) }
}

fn parse_pc(text: &str) -> Result<PcSelector, String> {
    bounded(text, "PC", MAX_PC_BYTES)?;
    PcSelector::parse(text).ok_or_else(|| format!("invalid PC {text:?}; expected hexadecimal PC[/ctxN]"))
}

fn overlay_entry(row: &HypothesisRecord, abi: &Abi<'_>) -> Result<GuestSite, String> {
    let mut at = parse_pc(&row.entry)?;
    if !row.entry_mode_unknown { at.context.get_or_insert(0); }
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
        if i >= MAX_ATOMS { return Err(format!("at most {MAX_ATOMS} comparisons per inline claim")); }
        let (reg, cmp, rhs) = check::assertion_atom(part)?;
        if reg.starts_with('%') { return Err("challenge claims must name an architecture register".into()); }
        let Operand2::Constant(rhs) = rhs else { return Err("challenge claims must compare a register against an integer".into()); };
        Ok((reg, cmp, rhs))
    }))
}

struct Selected<'a> {
    payload: Value,
    pc: Option<GuestSite>,
    claims: Result<Vec<Claim<'a>>, String>,
}

fn select_record<T>(rows: impl Iterator<Item = (usize, T)>, record: Option<usize>, mut matches_pc: impl FnMut(&T) -> bool)
    -> Result<(usize, T), String> {
    let mut matching = rows.filter(|(i, row)| record.map_or_else(|| matches_pc(row), |record| *i == record));
    let selected = matching.next().ok_or("no observation matches the selected record or PC")?;
    if matching.next().is_some() { return Err("multiple observations at this PC; select one by zero-based record index instead".into()); }
    Ok(selected)
}

fn trace_claims<'a>(row: &'a trace::Observation, entry: Address, abi: &Abi<'_>) -> Result<Vec<Claim<'a>>, String> {
    if !GuestSite::resolve(abi, PcSelector { pc: row.entry, context: None })?.matches(entry) {
        return Err(format!("trace observation belongs to {:#x}, not the selected function", row.entry));
    }
    let mut claims = Vec::with_capacity(row.non_null_regs.len() + 2 * row.reg_ranges.len());
    for (reg, [lo, hi]) in &row.reg_ranges {
        if lo == hi { claims.push((reg.as_str(), Cmp::Eq, (*lo).into())); }
        else {
            claims.push((reg.as_str(), Cmp::Uge, (*lo).into()));
            claims.push((reg.as_str(), Cmp::Ule, (*hi).into()));
        }
    }
    for reg in &row.non_null_regs { claims.push((reg.as_str(), Cmp::Ne, 0u8.into())); }
    if claims.is_empty() { return Err("trace observation has no register claims".into()); }
    Ok(claims)
}

fn overlay_pc(row: &HypothesisRecord, abi: &Abi<'_>) -> Result<GuestSite, String> {
    let selector = match row.claim.get("site") {
        None | Some(Value::Null) => return overlay_entry(row, abi),
        Some(Value::String(text)) => parse_pc(text)?,
        Some(Value::Number(pc)) => PcSelector { pc: pc.as_u64().ok_or("invalid overlay observation site")?, context: None },
        Some(_) => return Err("invalid overlay observation site".into()),
    };
    GuestSite::resolve(abi, selector)
}

fn overlay_claims<'a>(row: &'a HypothesisRecord, entry: Address, abi: &Abi<'_>) -> Result<Vec<Claim<'a>>, String> {
    if row.provenance != OverlayProvenance::ObservedHypothesis { return Err("overlay record is not an observed-hypothesis".into()); }
    if !overlay_entry(row, abi)?.matches(entry) {
        return Err(format!("overlay observation belongs to {}, not the selected function", row.entry));
    }
    let integer = |key| -> Result<BigInt, String> {
        let value = row.claim.get(key).ok_or_else(|| format!("overlay claim lacks {key}"))?;
        match value {
            Value::String(text) => {
                bounded(text, "overlay claim integer", MAX_VALUE_BYTES)?;
                check::integer(text)
            }
            Value::Number(value) => check::integer(&value.to_string()),
            Value::Null | Value::Bool(_) | Value::Array(_) | Value::Object(_) => Err(format!("overlay claim {key} must be an integer")),
        }
    };
    let reg = row.claim["reg"].as_str().ok_or("overlay claim does not name a register")?;
    match row.kind.as_str() {
        "non-null" => Ok(vec![(reg, Cmp::Ne, 0u8.into())]),
        "reg-equals" => Ok(vec![(reg, Cmp::Eq, integer("value")?)]),
        "reg-range" => {
            let (lo, hi) = (integer("min")?, integer("max")?);
            if lo > hi { return Err("overlay observation range has min > max".into()); }
            if lo == hi { Ok(vec![(reg, Cmp::Eq, lo)]) }
            else { Ok(vec![(reg, Cmp::Uge, lo), (reg, Cmp::Ule, hi)]) }
        }
        kind => Err(format!("unsupported observed-hypothesis kind {kind:?}; choose non-null, reg-equals or reg-range")),
    }
}

fn select<'a>(obs: &'a Observation, evidence: Evidence<'a>, entry: Address, abi: &Abi<'_>) -> Result<Selected<'a>, String> {
    let parse = |text: &str| GuestSite::resolve(abi, parse_pc(text)?);
    let site = |pc| GuestSite::resolve(abi, PcSelector { pc, context: None });
    let selected = match obs {
        Observation::Inline { pc, claim, observed_value, source } => Selected {
            pc: Some(parse(pc)?), claims: inline_claim(claim)?.collect(),
            payload: json!({"kind":"inline", "provenance":"observed", "payload": {
                "pc":pc, "claim":claim, "observed_value":observed_value, "source":source,
            }}),
        },
        Observation::Trace { record, pc } => {
            let trace = evidence.trace.ok_or("no bound trace; supply --trace at startup")?;
            let pc = pc.as_deref().map(parse).transpose()?;
            let (i, row) = select_record(trace.observations.iter().map(|(&i, row)| (i, row)), *record, |row| {
                site(row.entry).is_ok_and(|at| at.matches(entry))
                    && pc.is_some_and(|pc| site(row.site.unwrap_or(row.entry)).is_ok_and(|at| compatible(pc, at)))
            })?;
            let resolved_pc = match pc { Some(pc) => pc, None => site(row.site.unwrap_or(row.entry))? };
            Selected { pc: Some(resolved_pc), claims: trace_claims(row, entry, abi), payload: json!({
                "kind":"trace", "provenance":"observed", "record":i, "payload":row.payload()?,
                "image_sha1":trace.image_sha1, "image_base":trace.image_base, "module_base":trace.module_base,
                "truncated":trace.truncated,
            }) }
        }
        Observation::Overlay { record, id, pc } => {
            let overlay = evidence.overlay.ok_or("no bound overlay; supply --overlay at startup")?;
            let pc = pc.as_deref().map(parse).transpose()?;
            let (i, row) = if let Some(want_id) = id.as_deref() {
                evidence.hypotheses.iter().enumerate()
                    .find(|(_, row)| row.id == want_id)
                    .ok_or_else(|| format!("no hypothesis with id {want_id:?}"))?
            } else {
                select_record(evidence.hypotheses.iter().enumerate(), *record, |row| {
                    row.provenance == OverlayProvenance::ObservedHypothesis
                        && overlay_entry(row, abi).is_ok_and(|at| at.matches(entry))
                        && pc.is_some_and(|pc| overlay_pc(row, abi).is_ok_and(|at| compatible(pc, at)))
                })?
            };
            let (resolved_pc, claims) = match overlay_pc(row, abi) {
                Ok(at) => (Some(if at.selector().context.is_some() { at } else { pc.unwrap_or(at) }),
                    overlay_claims(row, entry, abi)),
                Err(error) => (None, Err(error)),
            };
            Selected { pc: resolved_pc, claims, payload: json!({
                "kind":"overlay", "id":row.id, "provenance":row.provenance, "record":i, "payload":row,
                "image_sha1":overlay.image_sha1, "image_base":overlay.image_base,
            }) }
        }
    };
    Ok(selected)
}

fn block(site: Site) -> BlockId {
    match site { Site::Inst(block, _) | Site::Term(block) => block }
}

fn position(f: &Function, site: Site) -> usize {
    match site { Site::Inst(_, i) => i, Site::Term(block) => f.blocks[block.0 as usize].insts.len() }
}

fn exact_phase(f: &Function, facts: &ir_analysis::value::ValueAnalysis, provenance: &Provenance, pc: GuestSite, mips: bool)
    -> Result<(Site, Address), String> {
    let mut sites = provenance.iter().filter(|(_, bundle)| bundle.iter().any(|source| pc.matches(source.address)));
    if mips && let Some(previous) = pc.code().address().pc.checked_sub(4)
        && provenance.values().flat_map(|bundle| bundle.iter()).any(|source| source.address.pc == previous
            && arch_mips::Vr4300::delay_slot(source.address, &source.bytes) == Some(true)) {
        return Err(format!("PC {} occupies a branch-likely delay slot that may be annulled or folded", pc.selector()));
    }
    let Some((&first, origin)) = sites.next() else {
        return Err(format!("no instruction phase retained for PC {} in this function", pc.selector()));
    };
    let ambiguous = || format!("PC {} has ambiguous instruction phases (multiple sites, modes, or source instances)", pc.selector());
    if origin.len() != 1 { return Err(format!("PC {} is in a fused instruction bundle with no separate pre-effect phase", pc.selector())); }
    let source = &origin[0];
    let mut spans = BTreeMap::from([(block(first), (first, first))]);
    let phase = provenance.phase(first).ok_or_else(ambiguous)?;
    for (&site, _) in sites {
        if provenance.phase(site) != Some(phase) {
            return Err(ambiguous());
        }
        spans.entry(block(site)).and_modify(|span| span.1 = site).or_insert((site, site));
    }
    let (&root, &(start, _)) = spans.iter().find(|&(id, _)| {
        spans.keys().all(|other| facts.dominates(id.0 as usize, other.0 as usize))
    }).ok_or_else(ambiguous)?;
    if mips && arch_mips::Vr4300::delay_slot(source.address, &source.bytes).is_some() {
        let slot_pc = source.address.pc.wrapping_add(4);
        let mut has_slot = false;
        // A delayed control transfer can resume its own bundle after the slot.
        // Its first matching site is safe only when independently retained before it.
        for (&site, bundle) in provenance {
            if !bundle.iter().any(|inst| inst.address.pc == slot_pc && inst.address.context == source.address.context) {
                continue;
            }
            has_slot = true;
            let precedes = if block(site) == root { position(f, start) < position(f, site) }
                else { facts.dominates(root.0 as usize, block(site).0 as usize) };
            if !precedes { return Err(ambiguous()); }
        }
        if !has_slot {
            return Err(format!("PC {} has no independently retained phase before its folded delay slot", pc.selector()));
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
            if body.term.edges().any(|edge| edge.block != root && spans.contains_key(&edge.block))
                && !spans.get(&from).is_some_and(|&(_, end)| end == Site::Term(from)) {
                return Err(ambiguous());
            }
        }
    }
    Ok((start, source.address))
}

fn resolve(f: &Function, arch: &dyn Lifter, gba: bool, claims: Vec<Claim<'_>>) -> Result<Vec<RegisterAtom>, String> {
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

pub(super) struct Report {
    data: Value,
    outcome: Outcome,
}

impl Report {
    pub(super) fn write(&self, out: &mut impl Write, json: bool) -> Result<(), String> {
        let io = |error: std::io::Error| error.to_string();
        if json {
            serde_json::to_writer(&mut *out, &self.data).map_err(|error| error.to_string())?;
            return writeln!(out).map_err(io);
        }
        let data = &self.data;
        let text = |key: &str| data[key].as_str().unwrap_or("unknown");
        writeln!(out, "Challenge: {}", text("target")).map_err(io)?;
        writeln!(out, "Observed: {}", data["observation"]).map_err(io)?;
        if !data["site"].is_null() { writeln!(out, "Pre-effect site: {} {}", text("pc"), data["site"]).map_err(io)?; }
        let verdict = match text("verdict") { "proved" => "Proved", "refuted" => "Refuted", "unmappable" => "Unmappable", _ => "Unknown" };
        write!(out, "{verdict}; site reachability: {}", text("site_reachability")).map_err(io)?;
        if let Some(requirement) = data["reachability_requirement"].as_str() { write!(out, " (required: {requirement})").map_err(io)?; }
        writeln!(out).map_err(io)?;
        for (field, label) in [("reason", "Reason"), ("reachability_reason", "Reachability reason")] {
            if let Some(reason) = data[field].as_str() { writeln!(out, "{label}: {reason}").map_err(io)?; }
        }
        for (field, label) in [("counterexample", "Replayed counterexample"), ("reachability_witness", "Replayed reaching witness")] {
            if !data[field].is_null() { writeln!(out, "{label}: {}", data[field]).map_err(io)?; }
        }
        Ok(())
    }
}

pub(super) fn bound(image: &BoundImage<'_, '_>, target: crate::check::BoundRoot<'_>, request: Request, evidence: Evidence<'_>, settings: BoundOptions)
    -> Result<Report, String> {
    if let Some(trace) = evidence.trace.filter(|_| matches!(request.observation, Observation::Trace { .. })) {
        trace.check_image(image.image.digest())?;
        if trace.image_base != crate::trace_audit::image_base(image.image) { return Err("trace is bound to a different image base".into()); }
    }
    if let Some(overlay) = evidence.overlay.filter(|_| matches!(request.observation, Observation::Overlay { .. })) {
        overlay.check_image(image.image.digest(), false)?;
        overlay.check_base(Some(image.image.load_base()))?;
    }
    let (limits, replay_steps) = (settings.limits, settings.replay_steps);
    let required = request.require_reachable || settings.require_reachable;
    let flat = !settings.private_stack;
    image.with_subject(target, settings, ir_core::observation::CommitPoint::Instruction, |subject, arch, budget| {
        let mips = matches!(image.image.bytes(), ImageBytes::N64(_));
        let gba = matches!(image.image.bytes(), ImageBytes::Gba { .. });
        let entry = subject.entry.ok_or("challenge requires a machine function entry")?;
        let Selected { payload, pc, claims } = select(&request.observation, evidence, entry, image.abi())?;
        let mut data = json!({"schema":"custom-ir-challenge-v1", "target":subject.label, "entry":entry,
            "image_sha1":image.image.digest(), "observation":payload, "pc":pc.map(|s| s.selector().to_string()),
            "site_reachability":"undetermined"});
        if required { data["reachability_requirement"] = "undetermined".into(); }
        let f = subject.prepared.function();
        let mapped = (|| {
            let claims = claims?;
            let pc = pc.ok_or("observation has no instruction PC")?;
            let (at, address) = exact_phase(f, subject.prepared.facts(), &subject.provenance, pc, mips)?;
            Ok::<_, String>((at, address, resolve(f, arch, gba, claims)?))
        })();
        let (site, address, atoms) = match mapped {
            Ok(at) => at,
            Err(reason) => {
                data["verdict"] = "unmappable".into();
                data["reason"] = reason.into();
                return Ok(Report { data, outcome: Outcome::Unknown });
            }
        };
        data["site"] = json!(site);
        data["address"] = json!(address);
        data["phase"] = "pre_effect".into();
        let result = ir_sdk::verify::challenge_registers(subject, site, &atoms, claim::QueryLimits {
            limits, budget:Some(budget),replay_steps:Some(replay_steps),require_reachable:required,..Default::default()
        }).map_err(|e| e.to_string())?;
        let outcome = result.outcome();
        let issue = result.decision().issue();
        let Value::Object(fields) = result.into_record() else { unreachable!("check record") };
        data.as_object_mut().expect("challenge report").extend(fields);
        if let Some(open) = issue {
            data["open_cfg_at"] = json!(open.source.map(ir_analysis::Pc::from));
            data["open_cfg_target"] = json!(open.call.map(|call| ir_analysis::Pc::from(call.original_target)));
            if flat && open.source == Some(address) && let Some(block) = open.block
                && matches!(f.blocks[block.0 as usize].term, ir_core::ast::Term::IndirectJump { .. })
                && let Some([inst]) = subject.provenance.get(&Site::Term(block)).map(AsRef::as_ref)
                && ir_index::display::ReturnEncoding::is_native(image.abi(), inst) {
                data["reason"] = format!("{open}; a machine return may need --private-stack").into();
            }
        }
        Ok(Report { data, outcome })
    })
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<Outcome, String> {
    let mut args = args.into_iter().peekable();
    let mut input = guest::Input::default();
    let (mut pc, mut claim, mut observed_value, mut source, mut trace_path, mut overlay_path, mut record, mut hyp_id) = Default::default();
    let mut require_reachable = false;
    let mut limits = ir_sat::path::Limits::default();
    while let Some(flag) = args.next() {
        let slot: &mut Option<String> = match flag.as_str() {
            "--help" | "-h" => { writeln!(out, "{USAGE}").map_err(|error| error.to_string())?; return Ok(Outcome::Holds); }
            "--require-reachable" => { require_reachable = true; continue; }
            "--pc" => &mut pc,
            "--claim" => &mut claim,
            "--observed-value" => &mut observed_value,
            "--source" => &mut source,
            "--trace" => &mut trace_path,
            "--overlay" => &mut overlay_path,
            "--record" => &mut record,
            "--id" => &mut hyp_id,
            "--max-ticks" => { limits.max_ticks = positive(&value(&flag, &mut args)?, &flag)?; continue; }
            "--max-blocks" | "--max-ops" | "--max-gates" | "--max-calls" | "--max-table-bytes" => {
                let limit = usize::try_from(positive(&value(&flag, &mut args)?, &flag)?).map_err(|_| format!("{flag} exceeds the host size"))?;
                match flag.as_str() {
                    "--max-blocks" => limits.max_blocks = limit,
                    "--max-ops" => limits.max_ops = limit,
                    "--max-gates" => limits.max_gates = limit,
                    "--max-calls" => limits.max_calls = limit,
                    _ => limits.max_table_cells = limit,
                }
                continue;
            }
            _ if input.take(&flag, &mut args)? => continue,
            _ => return Err(format!("unexpected challenge argument {flag:?}")),
        };
        if slot.replace(value(&flag, &mut args)?).is_some() { return Err(format!("repeated {flag}")); }
    }
    let record = record.as_deref().map(|text| text.parse::<usize>().map_err(|_| "--record expects a zero-based integer")).transpose()?;
    let observation = match (trace_path.is_some(), overlay_path.is_some()) {
        (true, true) => return Err("--trace and --overlay are mutually exclusive".into()),
        (true, false) | (false, true) if claim.is_some() || observed_value.is_some() || source.is_some() => {
            return Err("--claim, --observed-value and --source are for explicit observations only".into());
        }
        (true, false) => {
            if hyp_id.is_some() { return Err("--id applies only to --overlay hypotheses".into()); }
            Observation::Trace { record, pc }
        }
        (false, true) => Observation::Overlay { record, id: hyp_id, pc },
        (false, false) => {
            if record.is_some() || hyp_id.is_some() { return Err("--record requires --trace or --overlay; --id requires --overlay".into()); }
            Observation::Inline { pc: pc.ok_or("provide --pc for an explicit observation")?,
                claim: claim.ok_or("provide --claim for an explicit observation")?, observed_value, source }
        }
    };
    let request = Request { observation, require_reachable };
    request.validate()?;
    input.run(|bound_image, target, mut settings, format| {
        let target = target.ok_or("provide a function with --symbol NAME or --entry HEX")?;
        settings.limits = limits;
        let trace = trace_path.as_deref().map(|path| crate::trace_audit::load_bound(path, Some(bound_image.image), None)).transpose()?;
        let (overlay, hypotheses) = match overlay_path.as_deref() {
            Some(path) => {
                let (ov, hyps) = ir_workbench::workspace::tx::read_overlay_and_hypotheses(Path::new(path))?;
                (Some(ov), hyps)
            }
            None => (None, Vec::new()),
        };
        let report = bound(bound_image, target.root, request, Evidence { trace: trace.as_ref(), overlay: overlay.as_ref(), hypotheses: &hypotheses }, settings)?;
        report.write(out, format == TextFormat::Json)?;
        Ok(report.outcome)
    })
}

fn positive(text: &str, flag: &str) -> Result<u64, String> {
    text.parse().ok().filter(|&value| value != 0).ok_or_else(|| format!("{flag} requires a positive integer"))
}
