//! Read-only explanations over the same binary-backed subjects as `check`.
use std::{borrow::Cow, io::Write};

use arch_common::{Abi, Lifter};
use ir_analysis::{Pc, extract::destination, frame::FrameContract, l3::{self, Projection}, project::{BoundSummaries, VerifiedSummary}, value::AbsVal};
use ir_core::{ast::{BlockId, RegId, Term}, provenance::{Address, Provenance, Site}};
use ir_index::WorkspaceSession;
use ir_sat::{check::{self as sat_check, Scope, SiteReachability, Verdict}, prune, symabs::{self, Status}};
use serde_json::{Value, json};

use crate::{check::{self, BoundImage, BoundOptions, Subject}, format::TextFormat, guest, image_bytes::{Image, value}};

pub(crate) const USAGE: &str = "Usage: custom-ir why --kind guarded-return|l3-projection|smt-proof (--real [DIR] | --n64 [FILE] | --elf FILE | --pe FILE) \
(--symbol NAME | --entry ADDR) [--project DIR] [--index FILE] [--site bbN|0xPC|return] [--value %N|REG] [--format text|json]\n\
Aliases: --guarded-return, --l3-projection, --smt-prune, --bounds SITE:VALUE. Without a value, smt-proof explains pruning.";

#[derive(Clone, Copy)]
pub(crate) enum Kind { GuardedReturn, L3, Smt }

impl Kind {
    pub(crate) fn parse(text: &str) -> Result<Self, String> {
        match text {
            "guarded-return" | "guarded_return" => Ok(Self::GuardedReturn),
            "l3-projection" | "l3_projection" => Ok(Self::L3),
            "smt-proof" | "smt_proof" | "smt-prune" => Ok(Self::Smt),
            _ => Err(format!("unknown why kind {text:?}; expected guarded-return, l3-projection or smt-proof")),
        }
    }

    const fn name(self) -> &'static str {
        match self { Self::GuardedReturn => "guarded-return", Self::L3 => "l3-projection", Self::Smt => "smt-proof" }
    }
}

pub(crate) struct Request<'a> {
    pub kind: Kind,
    pub site: Option<&'a str>,
    pub value: Option<&'a str>,
}

pub(crate) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let (mut input, mut kind, mut site, mut operand, mut index) = (guest::Input::default(), None, None, None, None);
    let mut args = args.into_iter().peekable();
    while let Some(flag) = args.next() {
        let next = match flag.as_str() {
            "--help" | "-h" => return writeln!(out, "{USAGE}").map_err(|e| e.to_string()),
            "--kind" => Kind::parse(&value(&flag, &mut args)?)?,
            "--guarded-return" | "--l3-projection" | "--smt-prune" => Kind::parse(&flag[2..])?,
            "--site" | "--at" | "--value" | "--index" => {
                let slot = match flag.as_str() { "--value" => &mut operand, "--index" => &mut index, _ => &mut site };
                if slot.replace(value(&flag, &mut args)?).is_some() { return Err(format!("repeated {flag}")); }
                continue;
            }
            "--bounds" => {
                let query = value(&flag, &mut args)?;
                let (at, reg) = query.split_once(':').ok_or("--bounds requires SITE:VALUE")?;
                if site.replace(at.to_owned()).is_some() || operand.replace(reg.to_owned()).is_some() {
                    return Err("repeated why bounds selector".into());
                }
                Kind::Smt
            }
            _ => {
                if input.take(&flag, &mut args)? { continue; }
                return Err(format!("unknown why option {flag}"));
            }
        };
        if kind.replace(next).is_some() { return Err("select just one why kind".into()); }
    }
    let request = Request { kind: kind.ok_or("why requires --kind (or a kind alias)")?, site: site.as_deref(), value: operand.as_deref() };
    let mut session = index.map(WorkspaceSession::open).transpose()?;
    input.run(|image, target, settings, format| {
        write(out, &bound(image, session.as_mut(), target, request, settings)?, format)
    })
}

pub(crate) fn bound(
    image: &BoundImage<'_, '_>, session: Option<&mut WorkspaceSession>, target: &str,
    request: Request<'_>, settings: BoundOptions,
) -> Result<Value, String> {
    if request.value.is_some() && (!matches!(request.kind, Kind::Smt) || request.site.is_none()) {
        return Err("--value requires the smt kind and a site".into());
    }
    let selected_target = if let Some(session) = session {
        image.image.check_index(session.header())?;
        indexed_target(image.image, session, target)
    } else { Cow::Borrowed(target) };
    let baseline = BoundImage { receipts: None, ..*image };
    let selected_image = if matches!(request.kind, Kind::L3) || matches!(request.kind, Kind::Smt) && request.value.is_none() {
        &baseline
    } else { image };
    let (isa, abi_name, abi) = abi(image.image);
    let (limits, replay, ordinary_ram, aligned, mxcsr) = (settings.limits, settings.replay_steps, settings.ordinary_ram, settings.aligned, settings.mxcsr);
    selected_image.with_subject(&selected_target, settings, false, |subject, arch, budget| {
        let at = request.site.map(|site| subject.resolve_query_block(site, abi)).transpose()?;
        let scope = Scope::new(&subject.prepared, limits).with_solver_budget(budget);
        let scope = if replay == 0 { scope } else { scope.with_replay_steps(replay) };
        let scope = if ordinary_ram { scope } else { scope.without_ram_values() };
        let scope = if let Some(calls) = &subject.guarded_calls { scope.with_guarded_calls(calls)? } else { scope };
        let scope = if subject.summarized.is_empty() { scope } else { scope.with_receipt_projection() };
        let empty = BoundSummaries::default();
        let receipts = image.bound_summaries.unwrap_or(&empty);
        let (observations, note) = match request.kind {
            Kind::GuardedReturn => (guarded(subject, arch, image, receipts, at)?, "Postconditions constrain normal returns only; they do not supply call or result witnesses."),
            Kind::L3 => (l3_calls(subject, image, abi, receipts, at)?, "Eligibility is checked before CFG cleanup. A guarded application retains the original call on guard failure."),
            Kind::Smt => match (at, request.value) {
                (Some(at), Some(value)) => {
                    if aligned { check::check_alignment(&scope, [at])?; }
                    (vec![bounds(subject, arch, &scope, at, value)?], "Bounds and site execution are distinct verdicts.")
                }
                _ => {
                    if aligned { check::check_alignment(&scope, (0..scope.function().blocks.len()).map(|n| BlockId(n as u32)))?; }
                    (pruning(subject, &scope, abi, at)?, "Only edges with a feasible exact projection and an UNSAT alternative are reported. This does not prove that the target block is unreachable by other edges. Project receipts are not composed into pruning.")
                }
            },
        };
        let frame = subject.prepared.frame().map_or(FrameContract::StrictFlatMemory, |frame| frame.contract());
        Ok(json!({"schema":"custom-ir-why-v1", "kind":request.kind.name(), "target":target,
            "function":subject.label, "entry":subject.entry.map(Pc::from), "image_sha1":image.image.digest(),
            "contract":{"isa":isa, "abi":abi_name, "frame":format!("{frame:?}"),
                "ordinary_ram":ordinary_ram, "immutable_image_reads":!subject.prepared.readonly().is_empty(),
                "assume_aligned_loads":aligned, "assume_default_mxcsr":mxcsr,
                "guarded_receipt_relations":subject.guarded_calls.is_some(), "scalar_receipt_projection":!subject.summarized.is_empty()},
            "observations":observations, "note":note}))
    })
}

fn abi(image: &Image) -> (&'static str, &'static str, &'static Abi<'static>) {
    match image {
        Image::Real { .. } => ("gba", "aapcs", &arch_gba::AAPCS),
        Image::N64 { .. } => ("mips", "o32", &arch_mips::O32),
        Image::Elf(_) => ("x86", "sysv", &arch_x86::SYSV),
        Image::Pe(_) => ("x86", "win64", &arch_x86::WIN64),
    }
}

fn indexed_target<'a>(image: &Image, session: &mut WorkspaceSession, target: &'a str) -> Cow<'a, str> {
    if target.starts_with("0x") { return Cow::Borrowed(target); }
    let Ok(entry) = session.select_entry(target, None) else { return Cow::Borrowed(target); };
    let at: Address = entry.into();
    let thumb = u64::from(matches!(image, Image::Real { .. }) && at.context == arch_gba::THUMB);
    Cow::Owned(format!("{:#x}", at.pc | thumb))
}

fn pc(source: &Provenance, at: BlockId) -> Option<String> {
    source.get(&Site::Term(at)).and_then(|bundle| bundle.last()).map(|inst| format!("{:#x}", inst.address.pc))
}

fn site_block(site: Site) -> BlockId {
    match site { Site::Inst(at, _) | Site::Term(at) => at }
}

fn facts(facts: AbsVal) -> Value {
    json!({"width":facts.width().bits(), "unsigned":facts.unsigned(), "signed":facts.signed(), "known_bits_zero_one":facts.known_bits()})
}

fn identity(record: &VerifiedSummary) -> Value {
    json!({"entry":record.entry,"image_sha1":record.image_sha1,"body_sha1":record.body_sha1,
        "spec_sha1":record.spec_sha1,"receipt_sha1":record.receipt_sha1,"verification":record.verification,
        "proof_replayed":false})
}

fn register(arch: &dyn Lifter, reg: RegId) -> String {
    arch.register(reg).map_or_else(|| format!("reg{}", reg.0), |desc| desc.name.to_owned())
}

fn guarded(subject: &Subject<'_, '_>, arch: &dyn Lifter, image: &BoundImage<'_, '_>, receipts: &BoundSummaries,
    at: Option<BlockId>,
) -> Result<Vec<Value>, String> {
    if receipts.is_empty() { return Ok(Vec::new()); }
    let prepared = &subject.prepared;
    // The synthetic divisor operand is for the solver. Ordinary SSA value analysis
    // does not resolve a physical ReadReg from earlier writes of that register.
    let caller = ir_analysis::value::analyze_call_registers(prepared.function(), prepared.readonly(), &|_, _| false)?;
    let admitted = subject.guarded_calls.as_ref().map(|calls| calls.calls());
    let catalog = image.cartridge.map(|cartridge| cartridge.function_catalog());
    Ok(prepared.function().blocks.iter().enumerate().filter_map(|(n, block)| {
        let id = BlockId(n as u32);
        if at.is_some_and(|at| at != id) { return None; }
        let callee = destination(&block.term)?;
        let record = &receipts.get(&callee)?.record;
        let claim = record.guarded_return?;
        let name = catalog.as_ref().and_then(|catalog| catalog.get(&callee)).map_or_else(|| format!("{:#x}", callee.pc), |(name, _)| name.clone());
        let call = admitted.and_then(|calls| calls.get(&id));
        let divisor = register(arch, RegId(claim.divisor));
        let result = register(arch, RegId(claim.result));
        let caller_facts = caller.register(id, RegId(claim.divisor))
            .or_else(|| arch.register(RegId(claim.divisor)).map(|reg| AbsVal::top(reg.width)));
        let unsigned = caller_facts.and_then(AbsVal::unsigned);
        let zero = match (unsigned, caller_facts.and_then(AbsVal::known_bits)) {
            (Some((0, 0)), _) => "always_zero",
            (Some((1.., _)), _) | (_, Some((_, 1..))) => "excluded",
            (Some((0, _)), _) => "may_be_zero",
            _ => "not_ruled_out",
        };
        let discharge = if call.is_none() { "receipt_not_admitted_at_site" }
            else if !subject.prepared.facts().reachable(id) { "statically_unreachable" }
            else if unsigned.is_some_and(|(lo, _)| lo >= claim.min) { "discharged" }
            else if unsigned.is_some_and(|(_, hi)| hi < claim.min) { "guard_false" }
            else { "not_discharged" };
        let outer = if discharge == "discharged" { unsigned.map(|(_, hi)| [0, hi - 1]) } else { None };
        Some(json!({"block":id.0, "pc":pc(&subject.provenance,id), "callee":name, "callee_entry":Pc::from(callee),
            "receipt":identity(record), "receipt_admitted":call.is_some(), "proof_class":"exact_guarded_receipt",
            "divisor_register":divisor, "result_register":result, "entry_divisor_min":claim.min,
            "required_guards":record.contract.preconditions, "stack_contract":record.contract.stack,
            "postcondition":format!("on normal return, {result} <u entry {divisor} when entry {divisor} >=u {}", claim.min),
            "caller_divisor_facts":caller_facts.map(facts), "zero_divisor":zero, "discharge":discharge,
            "guarded_result_outer_unsigned":outer, "site_reachability":"undetermined"}))
    }).collect())
}

fn l3_calls(subject: &Subject<'_, '_>, image: &BoundImage<'_, '_>, abi: &Abi<'_>, receipts: &BoundSummaries, at: Option<BlockId>) -> Result<Vec<Value>, String> {
    let mut rows = Vec::new();
    let catalog = image.cartridge.map(|cartridge| cartridge.function_catalog());
    for (name, projection) in [("no_private_stack", Projection::NoPrivateStack), ("abi_private", Projection::AbiPrivate)] {
        let (eligible, retained) = l3::explain_calls(subject.prepared.function(), &subject.provenance, abi, receipts, projection, &l3::CalleeInputs::default())?;
        let calls = eligible.into_iter().map(|call| (call.site, call.pc, Some(call.callee),
            if call.guarded { "eligible_with_fallback" } else { "eligible" }, call.reason, None))
            .chain(retained.into_iter().map(|call| (call.site, call.pc, call.callee, "refused", call.reason, call.continuation)));
        for (site, source, callee, decision, reason, continuation) in calls {
            let block = site_block(site);
            if at.is_some_and(|at| at != block) { continue; }
            let symbol = callee.and_then(|at| match image.image {
                Image::Elf(image) => image.functions.get(&at),
                Image::Pe(image) => image.functions.get(&at),
                Image::Real { .. } | Image::N64 { .. } => catalog.as_ref()?.get(&at),
            }).map(|(name, _)| name.as_str());
            let record = callee.and_then(|at| receipts.get(&at)).map(|summary| &summary.record);
            let observation = continuation.map(|continuation| json!({"block":continuation.block.0,
                "register_ids":continuation.registers.iter().map(|reg| reg.0).collect::<Vec<_>>(),
                "host_observations":continuation.host_observations}));
            rows.push(json!({"block":block.0,"pc":source.map(|at|format!("{:#x}",at.pc)), "callee":symbol,"callee_entry":callee.map(Pc::from),
                "projection":name,"projection_contract":projection.contract(), "decision":decision,"reason":reason,
                "receipt":record.map(identity), "register_stack_bus_contract":record.map(|record| &record.contract),
                "continuation_observation":observation,
                "footprint":record.map(|record| &record.footprint)}));
        }
    }
    Ok(rows)
}

fn reachability(scope: &Scope<'_, '_>, at: BlockId) -> Result<Value, String> {
    let report = sat_check::reach_site_report(scope, Site::Term(at))?;
    let reason = if let Verdict::Unknown(why) = &report.verdict { Some(why.to_string()) } else { None };
    Ok(json!({"status":report.site_reachability.as_str(), "reason":reason,
        "proof_class":match report.verdict { Verdict::Witnessed(_) => "replayed_witness", Verdict::Proved if report.loop_proof.is_some() => "inductive_proof", Verdict::Proved => "bounded_proof", Verdict::Unknown(_) => "inconclusive" }}))
}

fn bounds(subject: &Subject<'_, '_>, arch: &dyn Lifter, scope: &Scope<'_, '_>, at: BlockId, selector: &str) -> Result<Value, String> {
    let (operand, shown) = check::resolve_operand(None, Some(arch), scope.function(), at, selector)?;
    let report = symabs::tighten(scope, at, &operand)?;
    let reach = if report.status == Status::Unreachable {
        json!({"status":SiteReachability::Unreachable.as_str(),"proof_class":
            if scope.facts().reachable(at) { "bounded_path_unsat" } else { "value_analysis_unreachable" }})
    } else if report.witnesses.is_empty() { reachability(scope, at)? }
    else { json!({"status":SiteReachability::Witnessed.as_str(),"proof_class":"replayed_witness"}) };
    let (decision, proof) = match report.status {
        Status::Complete => ("complete_bounds", if report.calls == 0 { "value_analysis_interval" } else { "bounded_path_unsat" }),
        Status::OuterOnly => ("sound_outer_bounds", "cutpoint_induction"),
        Status::Partial => ("sound_outer_bounds", if report.calls == 0 { "value_analysis_interval" } else { "bounded_outer_projection" }),
        Status::Unreachable => ("unreachable", if scope.facts().reachable(at) { "bounded_path_unsat" } else { "value_analysis_unreachable" }),
        Status::NotProjected => ("not_projected", "value_analysis_interval"),
    };
    Ok(json!({"block":at.0,"pc":pc(&subject.provenance,at),"value":shown,"decision":decision,"proof_class":proof,
        "outer":report.outer.map(facts),"projection_exact":report.projection_exact,"site_reachability":reach,
        "witnessed_values":report.witnesses,"solver_calls":report.calls,"stopped":report.stopped.map(|why| why.to_string())}))
}

fn pruning(subject: &Subject<'_, '_>, scope: &Scope<'_, '_>, abi: &Abi<'_>, at: Option<BlockId>) -> Result<Vec<Value>, String> {
    let context = subject.entry.map(|at| at.context);
    let plan = if let Some(at) = at {
        prune::plan_branch(scope, &subject.provenance, abi, context, at)?
    } else {
        prune::plan(scope, &subject.provenance, abi, prune::Budget::default().sites, context)?
    };
    let mut rows = Vec::new();
    for (block, live_yes) in plan.branch_decisions().filter(|(block, _)| at.is_none_or(|at| at == *block)) {
        let Term::BranchIf { yes, no, .. } = &scope.function().blocks[block.0 as usize].term else { unreachable!("pruning emits branches only"); };
        let rejected = if live_yes { no.block } else { yes.block };
        rows.push(json!({"block":block.0,"pc":pc(&subject.provenance,block),"decision":"pruned_edge",
            "surviving_condition":live_yes,"rejected_target":rejected.0,"rejected_target_pc":first_pc(&subject.provenance,rejected),
            "proof_class":"exact_projection_unsat_alternative","site_reachability":reachability(scope,block)?}));
    }
    if rows.is_empty() && let Some(at) = at {
        rows.push(json!({"block":at.0,"pc":pc(&subject.provenance,at),"decision":"no_pruning_proof", "proof_class":"inconclusive",
            "site_reachability":reachability(scope,at)?}));
    }
    Ok(rows)
}

fn first_pc(source: &Provenance, at: BlockId) -> Option<String> {
    source.range(Site::Inst(at, 0)..=Site::Inst(at, usize::MAX)).find_map(|(_, bundle)| bundle.first())
        .or_else(|| source.get(&Site::Term(at)).and_then(|bundle| bundle.first()))
        .map(|inst| format!("{:#x}", inst.address.pc))
}

pub(crate) fn write(out: &mut impl Write, report: &Value, format: TextFormat) -> Result<(), String> {
    fn text(out: &mut impl Write, report: &Value) -> std::io::Result<()> {
        let str_at = |key| report[key].as_str().unwrap_or("unknown");
        writeln!(out, "Why {}: {}", str_at("kind"), str_at("function"))?;
        writeln!(out, "Contract: {}", report["contract"])?;
        if let Some(rows) = report["observations"].as_array() {
            if rows.is_empty() { writeln!(out, "  No matching evidence.")?; }
            for row in rows {
                write!(out, "  bb{}", row["block"])?;
                if let Some(pc) = row["pc"].as_str() { write!(out, " @ {pc}")?; }
                match str_at("kind") {
                    "guarded-return" => {
                        writeln!(out, ": {}: {}", row["callee"].as_str().unwrap_or("indirect call"), row["postcondition"].as_str().unwrap_or("unknown"))?;
                        writeln!(out, "    Required: divisor >= {}; guards: {}; stack: {}",
                            row["entry_divisor_min"], row["required_guards"], row["stack_contract"])?;
                        let reg = row["divisor_register"].as_str().unwrap_or("register");
                        let interval = &row["caller_divisor_facts"]["unsigned"];
                        let known = match (interval[0].as_u64(), interval[1].as_u64()) {
                            (Some(lo), Some(hi)) if lo == hi => format!("{reg} = {lo}"),
                            (Some(lo), Some(hi)) => format!("{reg} in [{lo}, {hi}]"),
                            _ => format!("{reg} has no unsigned interval"),
                        };
                        let zero = row["zero_divisor"].as_str().unwrap_or("unknown");
                        let decision = row["discharge"].as_str().unwrap_or("unknown").replace('_', " ");
                        if zero == "may_be_zero" || zero == "not_ruled_out" {
                            writeln!(out, "    Known: divisor may be zero ({known}); {decision}")?;
                        } else {
                            writeln!(out, "    Known: {known}; {decision}")?;
                        }
                        if !row["guarded_result_outer_unsigned"].is_null() {
                            writeln!(out, "    guarded normal-return result: {}", row["guarded_result_outer_unsigned"])?;
                        }
                    }
                    "l3-projection" => {
                        writeln!(out, ": {} {}: {}", row["projection"], row["decision"], row["reason"].as_str().unwrap_or("unknown"))?;
                        writeln!(out, "    projection: {}", row["projection_contract"].as_str().unwrap_or("unknown"))?;
                        if !row["register_stack_bus_contract"].is_null() { writeln!(out, "    register/stack/bus: {}", row["register_stack_bus_contract"])?; }
                        if !row["continuation_observation"].is_null() { writeln!(out, "    continuation observation: {}", row["continuation_observation"])?; }
                        if !row["footprint"].is_null() { writeln!(out, "    footprint: {}", row["footprint"])?; }
                    }
                    _ => {
                        writeln!(out, ": {} ({})", row["decision"], row["proof_class"])?;
                        if !row["outer"].is_null() { writeln!(out, "    {}: {}", row["value"], row["outer"])?; }
                        if !row["rejected_target"].is_null() { writeln!(out, "    rejected edge to bb{} (PC {})", row["rejected_target"], row["rejected_target_pc"])?; }
                        writeln!(out, "    site reachability: {}", row["site_reachability"])?;
                        if !row["stopped"].is_null() { writeln!(out, "    stopped: {}", row["stopped"])?; }
                    }
                }
                if !row["receipt"].is_null() { writeln!(out, "    receipt: {}", row["receipt"])?; }
            }
        }
        writeln!(out, "{}", str_at("note"))
    }
    let result = match format {
        TextFormat::Text => text(out, report),
        TextFormat::Json => serde_json::to_writer(&mut *out, report).map_err(std::io::Error::other).and_then(|_| writeln!(out)),
    };
    result.map_err(|e| e.to_string())
}
