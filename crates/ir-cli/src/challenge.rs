//! Challenge observed register claims without making the observation a premise.
use std::{collections::BTreeMap, io::Write, path::Path, sync::Arc};

use arch_common::Lifter;
use ir_core::{ast::{BlockId, ContextId, Function, Op}, provenance::{Address, Provenance, Site}};
use ir_index::{overlay::{self, HypothesisEntry, Overlay, OverlayProvenance}, trace::{self, Trace}};
use ir_sat::check::{self as sat, BigInt, CheckOptions, Cmp, RegisterAtom, Scope, SiteReachability, Verdict};
use serde::Deserialize;
use serde_json::{Value, json};

use crate::{check::{self, BoundImage, BoundOptions, Operand2, Outcome}, format::TextFormat, guest, image_bytes::{Image, value}};

pub(super) const USAGE: &str = "Usage: custom-ir challenge (--elf FILE | --pe FILE | --real [DIR] | --n64 PATH)\n\
  (--symbol NAME | --entry HEX) (--pc HEX --claim 'REG OP INTEGER' [--observed-value VALUE] [--source TEXT]\n\
  | (--trace FILE | --overlay FILE) (--record N | --pc HEX)) [OPTIONS]\n\
Test a universal register claim immediately before the specified instruction. Separate comparisons\n\
with && for bounds. Unsigned comparisons accept <u, <=u, >u, >=u as aliases.\n\
PC may include /ctxN to specify the instruction mode. Trace indexes are zero-based record\n\
positions (excluding the header); overlay indexes are zero-based in id order.\n\
Observations are preserved as evidence, not used as premises.\n\
Options: --base HEX --project DIR --ram --private-stack --assume-default-mxcsr\n\
         --assume-aligned-loads --require-reachable --format text|json\n\
         --max-blocks N --max-ops N --max-gates N --max-calls N --max-ticks N --max-table-bytes N\n\
Exit status: 0 proved; 1 refuted or a required site is unreachable; 2 unmappable, unknown or invalid.";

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
    Overlay { record: Option<usize>, pc: Option<String> },
}

#[derive(Default)]
pub(super) struct Evidence<'a> {
    pub trace: Option<&'a Trace>,
    pub overlay: Option<&'a Overlay>,
}

impl Request {
    pub(super) fn validate(&self) -> Result<(), String> {
        match &self.observation {
            Observation::Inline { pc, claim, observed_value, source } => {
                Pc::parse(pc)?;
                for atom in inline_claim(claim)? { atom?; }
                if let Some(text) = observed_value {
                    bounded(text, "observed value", MAX_VALUE_BYTES)?;
                    check::integer(text)?;
                }
                if let Some(text) = source { bounded(text, "observation source", MAX_SOURCE_BYTES)?; }
            }
            Observation::Trace { record, pc } | Observation::Overlay { record, pc } => {
                if record.is_some() == pc.is_some() { return Err("select exactly one observation record or PC".into()); }
                if let Some(text) = pc { Pc::parse(text)?; }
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

#[derive(Clone, Copy)]
struct Pc {
    pc: u64,
    context: Option<ContextId>,
}

impl Pc {
    fn parse(text: &str) -> Result<Self, String> {
        bounded(text, "PC", MAX_PC_BYTES)?;
        let selector = overlay::PcSelector::parse(text).ok_or_else(|| format!("invalid PC {text:?}; expected hexadecimal PC[/ctxN]"))?;
        Ok(Self { pc: selector.pc, context: selector.context.map(ContextId) })
    }

    fn address(pc: u64) -> Self { Self { pc, context: None } }

    fn canonical(mut self, mips: bool) -> Self {
        if mips && let Ok(word) = u32::try_from(self.pc) { self.pc = i64::from(word as i32) as u64; }
        self
    }

    fn matches(self, address: Address) -> bool {
        self.pc == address.pc && self.context.is_none_or(|context| context == address.context)
    }

    fn compatible(self, other: Self) -> bool {
        self.pc == other.pc && (self.context.is_none() || other.context.is_none() || self.context == other.context)
    }

    fn shown(self) -> String {
        if let Some(context) = self.context { format!("{:#x}/ctx{}", self.pc, context.0) }
        else { format!("{:#x}", self.pc) }
    }
}

fn overlay_entry(row: &HypothesisEntry, mips: bool) -> Result<Pc, String> {
    let at = Pc::parse(&row.entry)?.canonical(mips);
    Ok(if row.entry_mode_unknown { at } else { Pc { context: Some(at.context.unwrap_or(ContextId(0))), ..at } })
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
    pc: Option<Pc>,
    claims: Result<Vec<Claim<'a>>, String>,
}

fn select_record<T>(rows: impl Iterator<Item = (usize, T)>, record: Option<usize>, mut matches_pc: impl FnMut(&T) -> bool)
    -> Result<(usize, T), String> {
    let mut matching = rows.filter(|(i, row)| record.map_or_else(|| matches_pc(row), |record| *i == record));
    let selected = matching.next().ok_or("no observation matches the selected record or PC")?;
    if matching.next().is_some() { return Err("multiple observations at this PC; select a record by index".into()); }
    Ok(selected)
}

fn trace_claims(row: &trace::Observation, entry: Address, mips: bool) -> Result<Vec<Claim<'_>>, String> {
    if !Pc::address(row.entry).canonical(mips).matches(entry) {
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

fn overlay_pc(row: &HypothesisEntry, mips: bool) -> Result<Pc, String> {
    match row.claim.get("site") {
        None | Some(Value::Null) => overlay_entry(row, mips),
        Some(Value::String(text)) => Pc::parse(text),
        Some(Value::Number(pc)) => pc.as_u64().map(Pc::address).ok_or_else(|| "invalid overlay observation site".into()),
        Some(_) => Err("invalid overlay observation site".into()),
    }
}

fn overlay_claims(row: &HypothesisEntry, entry: Address, mips: bool) -> Result<Vec<Claim<'_>>, String> {
    if row.provenance != OverlayProvenance::ObservedHypothesis { return Err("overlay record is not an observed-hypothesis".into()); }
    if !overlay_entry(row, mips)?.matches(entry) {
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
        kind => Err(format!("unsupported observed-hypothesis kind {kind:?}")),
    }
}

fn select<'a>(obs: &'a Observation, evidence: Evidence<'a>, entry: Address, mips: bool) -> Result<Selected<'a>, String> {
    let parse = |text: &str| Pc::parse(text).map(|pc| pc.canonical(mips));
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
                Pc::address(row.entry).canonical(mips).matches(entry)
                    && pc.is_some_and(|pc| pc.compatible(Pc::address(row.site.unwrap_or(row.entry)).canonical(mips)))
            })?;
            let resolved_pc = pc.unwrap_or_else(|| Pc::address(row.site.unwrap_or(row.entry)).canonical(mips));
            Selected { pc: Some(resolved_pc), claims: trace_claims(row, entry, mips), payload: json!({
                "kind":"trace", "provenance":"observed", "record":i, "payload":row.payload()?,
                "image_sha1":trace.image_sha1, "image_base":trace.image_base, "module_base":trace.module_base,
                "truncated":trace.truncated,
            }) }
        }
        Observation::Overlay { record, pc } => {
            let overlay = evidence.overlay.ok_or("no bound overlay; supply --overlay at startup")?;
            let pc = pc.as_deref().map(parse).transpose()?;
            let (i, row) = select_record(overlay.hypotheses.iter().enumerate(), *record, |row| {
                row.provenance == OverlayProvenance::ObservedHypothesis
                    && overlay_entry(row, mips).is_ok_and(|at| at.matches(entry))
                    && pc.is_some_and(|pc| overlay_pc(row, mips).is_ok_and(|at| pc.compatible(at.canonical(mips))))
            })?;
            let (resolved_pc, claims) = match overlay_pc(row, mips) {
                Ok(at) => (Some(Pc { context: at.context.or(pc.and_then(|pc| pc.context)), ..at.canonical(mips) }),
                    overlay_claims(row, entry, mips)),
                Err(error) => (None, Err(error)),
            };
            Selected { pc: resolved_pc, claims, payload: json!({
                "kind":"overlay", "provenance":row.provenance, "record":i, "payload":row,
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

fn exact_phase(f: &Function, facts: &ir_analysis::value::ValueAnalysis, provenance: &Provenance, pc: Pc, mips: bool)
    -> Result<(Site, Address), String> {
    let mut sites = provenance.iter().filter(|(_, bundle)| bundle.iter().any(|source| pc.matches(source.address)));
    if mips && let Some(previous) = pc.pc.checked_sub(4) {
        let previous = Pc { pc: previous, ..pc };
        if provenance.values().flat_map(|bundle| bundle.iter()).any(|source| previous.matches(source.address)
            && arch_mips::Vr4300::delay_slot(source.address, &source.bytes) == Some(true)) {
            return Err(format!("PC {} occupies a branch-likely delay slot that may be annulled or folded", pc.shown()));
        }
    }
    let Some((&first, origin)) = sites.next() else {
        return Err(format!("no instruction phase retained for PC {} in this function", pc.shown()));
    };
    let ambiguous = || format!("PC {} has ambiguous instruction phases (multiple sites, modes, or source instances)", pc.shown());
    if origin.len() != 1 { return Err(format!("PC {} is in a fused instruction bundle with no separate pre-effect phase", pc.shown())); }
    let source = &origin[0];
    let mut spans = BTreeMap::from([(block(first), (first, first))]);
    for (&site, bundle) in sites {
        // Discovery may make a distinct copy of a computed terminator's source
        // bundle. The connecting machine phase still needs to be demonstrated.
        if !Arc::ptr_eq(bundle, origin) && !(matches!(site, Site::Term(_)) && bundle == origin) {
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
            return Err(format!("PC {} has no independently retained phase before its folded delay slot", pc.shown()));
        }
        return Ok((start, source.address));
    }
    for (&at, &(first, last)) in &spans {
        let body = &f.blocks[at.0 as usize];
        let first = position(f, first);
        let lo = if at == root { first } else { 0 };
        let hi = position(f, last);
        if body.insts[lo..hi].iter().enumerate().any(|(i, inst)| {
            !inst.op.is_total_pure() && !provenance.get(&Site::Inst(at, lo + i)).is_some_and(|b| Arc::ptr_eq(b, origin))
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
        if gba && register == arch_gba::T {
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

pub(super) fn bound(image: &BoundImage<'_, '_>, target: &str, request: Request, evidence: Evidence<'_>, settings: BoundOptions)
    -> Result<Report, String> {
    if let Some(trace) = evidence.trace.filter(|_| matches!(request.observation, Observation::Trace { .. })) {
        trace.check_image(image.image.digest())?;
        if trace.image_base != crate::trace_audit::image_base(image.image) { return Err("trace is bound to a different image base".into()); }
    }
    if let Some(overlay) = evidence.overlay.filter(|_| matches!(request.observation, Observation::Overlay { .. })) {
        overlay.check_image(image.image.digest(), false)?;
        overlay.check_base(Some(image.image.load_base()))?;
    }
    let (limits, replay_steps, aligned) = (settings.limits, settings.replay_steps, settings.aligned);
    let required = request.require_reachable || settings.require_reachable;
    let flat = !settings.private_stack;
    image.with_subject(target.into(), settings, true, |subject, arch, budget| {
        let mips = matches!(image.image, Image::N64 { .. });
        let gba = matches!(image.image, Image::Real { .. });
        let entry = subject.entry.ok_or("challenge requires a machine function entry")?;
        let Selected { payload, pc, claims } = select(&request.observation, evidence, entry, mips)?;
        let mut data = json!({"schema":"custom-ir-challenge-v1", "target":subject.label, "entry":entry,
            "image_sha1":image.image.digest(), "observation":payload, "pc":pc.map(Pc::shown),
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
        let scope = Scope::new(&subject.prepared, limits).with_replay_steps(replay_steps).with_solver_budget(budget);
        if aligned && let Err(reason) = check::check_alignment_at(&scope, [site]) {
            data["verdict"] = "unknown".into();
            data["reason"] = reason.into();
            return Ok(Report { data, outcome: Outcome::Unknown });
        }
        let result = sat::assert_registers_before(&scope, site, &atoms, CheckOptions { require_reachable: required })?;
        // The modeled paths can witness a run. Their absence cannot establish
        // a machine-wide claim if a transfer could lead to unmodeled paths.
        let closure_issue = if matches!(&result.verdict, Verdict::Proved) || result.site_reachability == SiteReachability::Unreachable {
            match check::open_transfer(subject, image.abi()) {
                Ok(None) => None,
                Ok(Some(open)) => {
                    data["open_cfg_at"] = json!(open.source.map(ir_analysis::Pc::from));
                    data["open_cfg_target"] = json!(open.call.map(|call| ir_analysis::Pc::from(call.original_target)));
                    let mut reason = open.to_string();
                    if flat && open.source == Some(address) && let Some(block) = open.block
                        && matches!(f.blocks[block.0 as usize].term, ir_core::ast::Term::IndirectJump { .. })
                        && let Some([inst]) = subject.provenance.get(&Site::Term(block)).map(AsRef::as_ref)
                        && ir_index::display::ReturnEncoding::is_native(image.abi(), inst) {
                        reason.push_str("; a machine return may need --private-stack");
                    }
                    Some(reason)
                }
                Err(reason) => Some(format!("could not establish machine CFG closure: {reason}")),
            }
        } else { None };
        let reachability = result.site_reachability;
        if let Some(why) = result.reachability_unknown { data["reachability_reason"] = why.to_string().into(); }
        let reachability = if reachability == SiteReachability::Unreachable && let Some(reason) = &closure_issue {
            data["reachability_reason"] = json!(reason);
            SiteReachability::Undetermined
        } else { reachability };
        data["site_reachability"] = reachability.as_str().into();
        if let Some(witness) = &result.reachability_witness { data["reachability_witness"] = check::witness_json(witness); }
        let (verdict, mut outcome) = match result.verdict {
            Verdict::Proved if closure_issue.is_some() => {
                data["reason"] = json!(closure_issue);
                ("unknown", Outcome::Unknown)
            }
            Verdict::Proved => ("proved", Outcome::Holds),
            Verdict::Witnessed(witness) => {
                data["counterexample"] = check::witness_json(&witness);
                let mut registers = Vec::new();
                for atom in &atoms { if !registers.contains(&atom.register.0) { registers.push(atom.register.0); } }
                data["counterexample"]["value_registers"] = json!(registers);
                ("refuted", Outcome::Refuted)
            }
            Verdict::Unknown(why) => {
                data["reason"] = why.to_string().into();
                ("unknown", Outcome::Unknown)
            }
        };
        data["verdict"] = verdict.into();
        if required {
            let status = match reachability {
                SiteReachability::Witnessed => "met",
                SiteReachability::Unreachable => { outcome = outcome.max(Outcome::Refuted); "not_met" }
                SiteReachability::Undetermined => { outcome = Outcome::Unknown; "undetermined" }
            };
            data["reachability_requirement"] = status.into();
        }
        Ok(Report { data, outcome })
    })
}

pub(super) fn run(args: Vec<String>, out: &mut impl Write) -> Result<Outcome, String> {
    let mut args = args.into_iter().peekable();
    let mut input = guest::Input::default();
    let (mut pc, mut claim, mut observed_value, mut source, mut trace_path, mut overlay_path, mut record) = Default::default();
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
        (true, false) => Observation::Trace { record, pc },
        (false, true) => Observation::Overlay { record, pc },
        (false, false) => {
            if record.is_some() { return Err("--record requires --trace or --overlay".into()); }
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
        let overlay = overlay_path.as_deref().map(Path::new).map(Overlay::read).transpose()?;
        let report = bound(bound_image, target, request, Evidence { trace: trace.as_ref(), overlay: overlay.as_ref() }, settings)?;
        report.write(out, format == TextFormat::Json)?;
        Ok(report.outcome)
    })
}

fn positive(text: &str, flag: &str) -> Result<u64, String> {
    text.parse().ok().filter(|&value| value != 0).ok_or_else(|| format!("{flag} requires a positive integer"))
}
