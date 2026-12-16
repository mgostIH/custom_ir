//! Read-only explanations over the same binary-backed subjects as `check`.
use std::{borrow::Cow, io::Write};

use arch_common::{Abi, Lifter};
use ir_analysis::{Pc, extract::destination, frame::FrameContract, l3::Projection, project::{BoundSummaries, VerifiedSummary}, value::AbsVal};
use ir_core::{ast::{BlockId, ContextId, Function, RegId, Term}, provenance::{Provenance, Site}};
use ir_index::{WorkspaceSession, trace::Code};
use ir_sat::{check::{self as sat_check, Scope, SiteReachability, Verdict}, prune, symabs::{self, ProjectionOrigin, Status, Unreachability}};
use serde_json::{Value, json};

use crate::{check::{self, BoundImage, BoundOptions, OpenCfg, Subject}, format::TextFormat, guest, image_bytes::{Image, value}};

pub(crate) mod indirect;
mod text;

pub(crate) const USAGE: &str = "Usage: custom-ir why --kind guarded-return|l3-projection|smt-proof (--real [DIR] | --n64 PATH | --elf FILE | --pe FILE) \
(--function TARGET | --symbol NAME | --entry 0xPC[/ctxN]) [--project DIR] [--index FILE] [--site bbN|0xPC[/ctxN]|return] [--value %N|REG] [--format text|json]\n\
Or: custom-ir why --indirect-site --index FILE [--function TARGET | --symbol NAME | --entry 0xPC[/ctxN]] --site bbN|0xPC[/ctxN] [--trace FILE [--verify]] [--format text|json]\n\
Or: custom-ir why INDEX [--function TARGET | --symbol NAME | --entry 0xPC[/ctxN]] --site bbN|0xPC[/ctxN] [--format text|json]\n\
Aliases: --guarded-return, --l3-projection, --smt-prune, --bounds SITE:VALUE [--synthesize]. Without a value, smt-proof explains pruning.\n\
For L3, bbN refers to the ABI-private view and selects the corresponding machine call in both projections.";

#[derive(Clone, Copy)]
pub(crate) enum Kind { GuardedReturn, L3, Smt, IndirectSite }

impl Kind {
    pub(crate) fn parse(text: &str) -> Result<Self, String> {
        match text {
            "guarded-return" | "guarded_return" => Ok(Self::GuardedReturn),
            "l3-projection" | "l3_projection" => Ok(Self::L3),
            "smt-proof" | "smt_proof" | "smt-prune" => Ok(Self::Smt),
            "indirect-site" | "indirect_site" => Ok(Self::IndirectSite),
            _ => Err(format!("unknown why kind {text:?}; expected guarded-return, l3-projection, smt-proof or indirect-site")),
        }
    }

    const fn name(self) -> &'static str {
        match self { Self::GuardedReturn => "guarded-return", Self::L3 => "l3-projection", Self::Smt => "smt-proof",
            Self::IndirectSite => "indirect-site" }
    }
}

pub(crate) struct Request<'a> {
    pub kind: Kind,
    pub site: Option<&'a str>,
    pub value: Option<&'a str>,
    pub verify: bool,
}

impl Request<'_> {
    pub(crate) fn validate(&self) -> Result<(), String> {
        if self.verify && !matches!(self.kind, Kind::IndirectSite) { return Err("--verify requires --indirect-site".into()); }
        if matches!(self.kind, Kind::IndirectSite) && self.site.is_none() {
            return Err("indirect-site requires --site bbN or 0xPC[/ctxN]".into());
        }
        if self.value.is_some() && (!matches!(self.kind, Kind::Smt) || self.site.is_none()) {
            return Err("--value requires the smt-proof kind and a site".into());
        }
        if let Some(site) = self.site {
            let valid = if site == "return" {
                self.value.is_some()
            } else {
                block_selector(site).is_some() || pc_selector(site).is_some()
            };
            if !valid { return Err(format!("invalid why site {site:?}; use bbN or 0xPC[/ctxN] (return is only for bounds)")); }
        }
        if let Some(value) = self.value {
            let value = value.trim();
            let valid = if let Some(n) = value.strip_prefix('%') {
                n.parse::<u32>().is_ok() && n.bytes().all(|b| b.is_ascii_digit())
            } else {
                let name = value.strip_prefix('$').unwrap_or(value);
                !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            };
            if !valid { return Err(format!("invalid why value {value:?}; expected %N or a register")); }
        }
        Ok(())
    }
}

fn block_selector(text: &str) -> Option<BlockId> {
    let digits = text.strip_prefix("bb")?;
    digits.bytes().all(|b| b.is_ascii_digit()).then(|| digits.parse().ok()).flatten().map(BlockId)
}

fn coordinate(text: &str) -> Option<Code> {
    let (address, context) = match text.split_once("/ctx") {
        Some((address, ctx)) if ctx.bytes().all(|b| b.is_ascii_digit()) => (address, Some(ctx.parse().ok()?)),
        Some(_) => return None,
        None => (text, None),
    };
    Some(Code(ir_index::overlay::parse_address(address)?, context))
}

pub(super) fn pc_selector(text: &str) -> Option<Code> {
    text.strip_prefix("0x").or_else(|| text.strip_prefix("0X"))?;
    coordinate(text)
}

pub(super) fn validate_target(target: &str) -> Result<(), String> {
    let coordinate = target.rsplit_once('@').map_or(target, |(_, pc)| pc);
    let address = coordinate.split_once("/ctx").map_or(coordinate, |(pc, _)| pc);
    // Downstream integer parsers accept a leading `+`; identify the coordinate
    // before applying the stricter, unsigned PC grammar used by all why aliases.
    let unsigned = address.strip_prefix(['+', '-']).unwrap_or(address);
    let prefixed = unsigned.starts_with("0x") || unsigned.starts_with("0X");
    let qualified_hex = unsigned != coordinate && !unsigned.is_empty() && unsigned.bytes().all(|b| b.is_ascii_hexdigit());
    if (prefixed || qualified_hex) && pc_selector(coordinate).is_none() {
        return Err(format!("invalid why function coordinate {target:?}; use 0xPC[/ctxN]"));
    }
    Ok(())
}

fn site_pc(isa: &str, text: &str) -> Result<Option<Code>, String> {
    pc_selector(text).map(|code| match code {
        // Explicit contexts describe instructions, not tagged pointers.
        Code(_, Some(_)) if isa != "mips" => Ok(code),
        Code(raw, ctx) => Code::selector(isa, raw).map(|Code(pc, inferred)| Code(pc, ctx.or(inferred))),
    }).transpose()
}

#[derive(Clone, Copy)]
enum Operation { Call, Branch }

fn operation_site(isa: &str, f: &Function, source: &Provenance, text: &str, operation: Operation) -> Result<BlockId, String> {
    if let Some(at) = block_selector(text) {
        return f.blocks.get(at.0 as usize).map(|_| at).ok_or_else(|| format!("block {} does not exist", at.0));
    }
    let pc = site_pc(isa, text)?.ok_or("expected bbN or 0xPC[/ctxN]")?;
    let name = match operation { Operation::Call => "call", Operation::Branch => "conditional branch" };
    let mut matching = source.iter().filter_map(|(&site, bundle)| {
        let Site::Term(at) = site else { return None };
        let term = &f.blocks.get(at.0 as usize)?.term;
        (matches!((operation, term), (Operation::Call, Term::Call { .. }) | (Operation::Branch, Term::BranchIf { .. }))
            && bundle.iter().any(|inst| pc.matches(inst.address.into()))).then_some(at)
    });
    let at = matching.next().ok_or_else(|| format!("no retained {name} terminator has PC {text}"))?;
    if matching.next().is_some() {
        return Err(format!("ambiguous {name} terminator at PC {text}; select a bbN"));
    }
    Ok(at)
}

pub(crate) fn run(args: Vec<String>, out: &mut impl Write) -> Result<(), String> {
    let (mut input, mut kind, mut site, mut operand, mut index) = (guest::Input::default(), None, None, None, None);
    let mut synthesize = false;
    let mut verify = false;
    let mut trace = None;
    let mut trace_base = None;
    let mut args = args.into_iter().peekable();
    if args.peek().is_some_and(|arg| !arg.starts_with('-')) {
        index = args.next();
        kind = Some(Kind::IndirectSite);
    }
    while let Some(flag) = args.next() {
        let next = match flag.as_str() {
            "--help" | "-h" => return writeln!(out, "{USAGE}").map_err(|e| e.to_string()),
            "--synthesize" => { synthesize = true; continue; }
            "--verify" if !verify => { verify = true; continue; }
            "--symbol" | "--function" => {
                let target = value(&flag, &mut args)?;
                validate_target(&target)?;
                input.set_target(target)?;
                continue;
            }
            "--entry" => {
                let addr = value(&flag, &mut args)?;
                let parsed = if addr.contains("/ctx") { pc_selector(&addr) } else { coordinate(&addr) };
                let Code(pc, ctx) = parsed.ok_or_else(|| format!("invalid entry address {addr:?}"))?;
                input.set_target(match ctx {
                    Some(ctx) => Pc(ctx, pc).to_string(),
                    None => format!("{pc:#x}"),
                })?;
                continue;
            }
            "--kind" => Kind::parse(&value(&flag, &mut args)?)?,
            "--guarded-return" | "--l3-projection" | "--smt-prune" | "--indirect-site" => Kind::parse(&flag[2..])?,
            "--site" | "--at" | "--value" | "--index" | "--trace" | "--trace-base" => {
                let slot = match flag.as_str() { "--value" => &mut operand, "--index" => &mut index,
                    "--trace" => &mut trace, "--trace-base" => &mut trace_base, _ => &mut site };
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
    let request = Request { kind: kind.ok_or("why requires --kind (or a kind alias)")?, site: site.as_deref(), value: operand.as_deref(), verify };
    if verify && trace.is_none() { return Err("--verify requires --trace".into()); }
    if synthesize && request.value.is_none() { return Err("synthesis requires SMT bounds".into()); }
    request.validate()?;
    let mut session = index.map(WorkspaceSession::open).transpose()?;
    let trace_base = crate::trace_audit::trace_base(trace_base.as_deref(), trace.is_some())?;
    let trace = trace.map(|path| {
        if !matches!(request.kind, Kind::IndirectSite) { return Err("--trace requires --indirect-site".into()); }
        crate::trace_audit::load_at(&path, session.as_ref().ok_or("--trace requires --index")?.header(), trace_base)
    }).transpose()?;
    if matches!(request.kind, Kind::IndirectSite) && let Some((target, format)) = input.index_only() {
        let session = session.as_mut().ok_or("indirect-site requires --index")?;
        let report = indirect::report(session, target, request.site.expect("validated site"), trace.as_ref(), verify)?;
        return write(out, report, format, Some(session));
    }
    input.run(|image, target, mut settings, format| {
        settings.synthesize = synthesize;
        let report = bound(image, session.as_mut(), target, request, settings, trace.as_ref())?;
        write(out, report, format, session.as_ref())
    })
}

/// Rendering facts are not part of the v1 JSON document.
#[derive(Default)]
pub(crate) struct Report {
    body: Value,
    encoding: Option<ir_index::display::ReturnEncoding>,
    linked_targets: std::collections::BTreeSet<Pc>,
    shape_offsets: bool,
}

impl Report {
    fn live(body: Value) -> Self { Self { body, ..Self::default() } }
}

pub(crate) fn bound(
    image: &BoundImage<'_, '_>, session: Option<&mut WorkspaceSession>, target: Option<&str>,
    request: Request<'_>, settings: BoundOptions, trace: Option<&ir_index::trace::Trace>,
) -> Result<Report, String> {
    request.validate()?;
    if let Some(session) = session.as_ref() {
        image.image.check_index(session.header())?;
    }
    if matches!(request.kind, Kind::IndirectSite) {
        return indirect::report(session.ok_or("indirect-site requires --index")?, target, request.site.expect("validated site"), trace, request.verify);
    }
    let target = target.ok_or("why requires a function selector")?;
    let explicit = pc_selector(target).and_then(|Code(pc, context)| context.map(|ctx| Pc(ctx, pc)));
    if let Some(Pc(ctx, pc)) = explicit {
        let valid = match image.image {
            Image::Real { .. } => pc & 1 == 0 && matches!(ContextId(ctx), arch_gba::ARM | arch_gba::THUMB),
            Image::N64 { .. } => ContextId(ctx) == arch_mips::MIPS,
            Image::Pe(_) | Image::Elf(_) => ctx == 0,
        };
        if !valid { return Err(format!("invalid guest entry {target:?}")); }
    }
    if matches!(request.kind, Kind::L3) {
        return l3_report(image, session, target, request.site, &settings).map(Report::live);
    }
    let selected_target = if let Some(entry) = explicit {
        guest_pointer(image.image, entry)
    } else {
        session.map_or_else(|| Cow::Borrowed(target), |session| indexed_target(image.image, session, target))
    };
    let baseline = BoundImage { receipts: None, ..*image };
    let pruning_only = matches!(request.kind, Kind::Smt) && request.value.is_none();
    let selected_image = if pruning_only { &baseline } else { image };
    let (isa, abi_name) = abi_name(image.image);
    let abi = image.abi();
    let (limits, replay, ordinary_ram, aligned, mxcsr) = (settings.limits, settings.replay_steps, settings.ordinary_ram, settings.aligned, settings.mxcsr);
    let synthesize = settings.synthesize;
    selected_image.with_subject(selected_target.as_ref().into(), settings, false, |subject, arch, budget| {
        if let Some(entry) = explicit && subject.entry.is_none_or(|at| at.context.0 != entry.0) {
            return Err(format!("entry {target:?} disagrees with the executable mapping"));
        }
        let at = request.site.map(|site| match request.kind {
            Kind::GuardedReturn => operation_site(isa, subject.prepared.function(), &subject.provenance, site, Operation::Call),
            Kind::Smt if pruning_only => operation_site(isa, subject.prepared.function(), &subject.provenance, site, Operation::Branch),
            Kind::Smt => match site_pc(isa, site)? {
                Some(pc) => check::pc_site(&subject.provenance, subject.prepared.facts(), pc).map(|(block, _)| block),
                None => subject.resolve_query_block(site, abi),
            },
            Kind::L3 | Kind::IndirectSite => unreachable!("not a check subject"),
        }).transpose()?;
        let open = check::open_transfer(subject, abi)?;
        let scope = Scope::new(&subject.prepared, limits).with_solver_budget(budget);
        let scope = if replay == 0 { scope } else { scope.with_replay_steps(replay) };
        let scope = if ordinary_ram { scope } else { scope.without_ram_values() };
        let scope = if let Some(calls) = &subject.guarded_calls { scope.with_guarded_calls(calls)? } else { scope };
        let scope = if subject.summarized.is_empty() { scope } else { scope.with_receipt_projection() };
        let empty = BoundSummaries::default();
        let receipts = image.bound_summaries.unwrap_or(&empty);
        let (observations, note) = match request.kind {
            Kind::GuardedReturn => (guarded(subject, arch, image, receipts, at, open)?, "Postconditions constrain normal returns only; they do not supply call or result witnesses."),
            Kind::L3 | Kind::IndirectSite => unreachable!("not a check subject"),
            Kind::Smt => match (at, request.value) {
                (Some(at), Some(value)) => {
                    if aligned { check::check_alignment_at(&scope, [Site::Term(at)])?; }
                    let trace = sat_check::Synthesis::default();
                    let scope = if synthesize { scope.with_synthesis(&trace) } else { scope };
                    // Accept the shell-friendly ABI spelling as well as `$name` in why.
                    let value = value.trim();
                    let value = if isa == "mips" && !value.starts_with(['$', '%']) {
                        (0..=u16::MAX).map_while(|id| arch.register(RegId(id)))
                            .find(|r| r.name.strip_prefix('$') == Some(value)).map_or(value, |r| r.name)
                    } else { value };
                    let mut row = bounds(subject, arch, &scope, at, value, open)?;
                    if synthesize { row["tactics"] = Value::Array(check::tactic_steps(&trace, open.is_some())); }
                    (vec![row], "Bounds and site execution are distinct verdicts. An open CFG permits replayed witnesses, not universal bounds or unreachability.")
                }
                _ => {
                    if aligned { check::check_alignment_at(&scope,
                        at.into_iter().chain((0..scope.function().blocks.len()).filter(|_| at.is_none()).map(|n| BlockId(n as u32))).map(Site::Term))?; }
                    (pruning(subject, &scope, abi, at, open)?, "Independent check-subject pruning is not the presentation rewrite. Only edges with a feasible exact projection and an UNSAT alternative are reported. This does not prove that the target block is unreachable by other edges.")
                }
            },
        };
        let frame = subject.prepared.frame().map_or(FrameContract::StrictFlatMemory, |frame| frame.contract());
        Ok(json!({"schema":"custom-ir-why-v1", "kind":request.kind.name(), "target":target,
            "function":subject.label, "entry":subject.entry.map(Pc::from), "image_sha1":image.image.digest(),
            "contract":{"isa":isa, "abi":abi_name, "frame":format!("{frame:?}"),
                "ordinary_ram":ordinary_ram, "immutable_image_reads":!subject.prepared.readonly().is_empty(),
                "assume_aligned_loads":aligned, "assume_default_mxcsr":mxcsr,
                "guarded_receipt_relations":subject.guarded_calls.is_some(), "scalar_receipt_projection":!subject.summarized.is_empty(),
                "open_cfg_at":open.and_then(|cause| cause.source).map(Pc::from), "open_cfg_reason":open.map(|cause| cause.reason),
                "open_cfg_target":open.and_then(|cause| cause.call).map(|call| Pc::from(call.original_target)),
                "open_cfg_linked_target":open.and_then(|cause| cause.call).filter(|call| call.original_target != call.linked_target)
                    .map(|call| Pc::from(call.linked_target))},
            "pruning_policy": pruning_only.then(|| pruning_policy(limits, replay, at)),
            "observations":observations, "note":note}))
    }).map(Report::live)
}

fn abi_name(image: &Image) -> (&'static str, &'static str) {
    match image {
        Image::Real { .. } => ("gba", "aapcs"),
        Image::N64 { .. } => ("mips", "o32"),
        Image::Elf(_) => ("x86", "sysv"),
        Image::Pe(_) => ("x86", "win64"),
    }
}

fn indexed_target<'a>(image: &Image, session: &mut WorkspaceSession, target: &'a str) -> Cow<'a, str> {
    if target.starts_with("0x") { return Cow::Borrowed(target); }
    let Ok(entry) = session.select_entry(target, None) else { return Cow::Borrowed(target); };
    guest_pointer(image, entry)
}

fn guest_pointer(image: &Image, entry: Pc) -> Cow<'static, str> {
    let thumb = u64::from(matches!(image, Image::Real { .. }) && entry.0 == arch_gba::THUMB.0);
    Cow::Owned(format!("{:#x}", entry.1 | thumb))
}

fn pc(source: &Provenance, at: BlockId) -> Option<Pc> {
    source.get(&Site::Term(at)).and_then(|bundle| bundle.last()).map(|inst| inst.address.into())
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
    at: Option<BlockId>, open: Option<OpenCfg>,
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
        let discharge = if open.is_some() && discharge == "discharged" { "discharged_in_lifted_cfg" } else { discharge };
        Some(json!({"block":id.0, "pc":pc(&subject.provenance,id), "callee":name, "callee_entry":Pc::from(callee),
            "receipt":identity(record), "receipt_admitted":call.is_some(), "proof_class":"exact_guarded_receipt",
            "divisor_register":divisor, "result_register":result, "entry_divisor_min":claim.min,
            "required_guards":record.contract.preconditions, "stack_contract":record.contract.stack,
            "postcondition":format!("on normal return, {result} <u entry {divisor} when entry {divisor} >=u {}", claim.min),
            "caller_divisor_facts":caller_facts.map(facts), "zero_divisor":zero, "discharge":discharge,
            "guarded_result_outer_unsigned":outer.filter(|_| open.is_none()),
            "lifted_cfg_guarded_result_outer_unsigned":outer.filter(|_| open.is_some()),
            "guard_scope":if open.is_some() { "lifted_cfg_only" } else { "admitted_subject" },
            "site_reachability":"undetermined"}))
    }).collect())
}

fn l3_report(image: &BoundImage<'_, '_>, session: Option<&mut WorkspaceSession>, target: &str,
    selector: Option<&str>, settings: &BoundOptions,
) -> Result<Value, String> {
    use crate::inspect::{l3_audit::{Audit, Explanation}, bound::{Resources, render_with_audit}, options::Options};

    if let (Some(project), Some(cartridge)) = (image.project_data, image.cartridge) {
        crate::inspect::check_cartridge_executable_map(project, cartridge)?;
    }

    let (isa, abi_name) = abi_name(image.image);
    let (mut summaries, mut immutable) = (Vec::new(), false);
    let empty = BoundSummaries::default();
    let receipts = image.bound_summaries.unwrap_or(&empty);
    let resources = Resources { index: None, project: image.project_data, proved: None, overlay: None, trace: None };
    let mut rows = Vec::new();
    let catalog = image.cartridge.map(|cartridge| cartridge.function_catalog());
    let mut output = None;
    let limits = settings.limits;
    let solver = ir_sat::path::SolverBudget::new(limits.max_calls, limits.max_ticks);
    let options = Options::bound(crate::format::Format::Json, settings.mxcsr, settings.aligned);
    render_with_audit(&mut std::io::sink(), image.image, session, target, options, resources,
        Some(Audit { bound: receipts, solver: &solver, output: &mut output }))?;
    let [strict, private] = output.ok_or("presentation did not produce both L3 projections")?;
    let selected = selector.map(|text| l3_selector(isa, &private, text)).transpose()?;
    let function = private.function.name.clone();
    let entry = Pc::from(private.entry);
    for (name, projection, frame, explanation) in [
        ("no_private_stack", Projection::NoPrivateStack, FrameContract::StrictFlatMemory, strict),
        ("abi_private", Projection::AbiPrivate, FrameContract::AbiPrivateLocals, private),
    ] {
        let Explanation { function: body, source, eligible, retained, support, immutable_image_reads, discovery_limited, .. } = explanation;
        let mut matches = body.blocks.iter().enumerate().filter_map(|(n, block)| {
            let at = BlockId(n as u32);
            let (pc, context) = selected?;
            (matches!(block.term, Term::Call { .. }) && source.get(&Site::Term(at)).is_some_and(|bundle|
                bundle.iter().any(|inst| inst.address.pc == pc && context.is_none_or(|ctx| inst.address.context == ctx)))).then_some(at)
        });
        let at = matches.next();
        let site_status = if selected.is_none() { "all" }
            else if matches.next().is_some() { "ambiguous" }
            else if at.is_some() { "matched" }
            else if discovery_limited { "undetermined" }
            else { "absent" };
        immutable |= immutable_image_reads;
        summaries.push(json!({"projection":name, "frame":format!("{frame:?}"),
            "discovery_limited":discovery_limited, "site_status":site_status,
            "site_block":at.filter(|_| site_status == "matched").map(|at| at.0),
            "support":{"scanned":support.scanned,"direct":support.direct.iter().map(|(at, regs)|
                json!({"entry":Pc::from(*at),"register_ids":regs})).collect::<Vec<_>>(),
                "limits":support.limits.map(|limits| json!({"max_functions":limits.max_functions,
                    "max_blocks_per_function":limits.max_blocks_per_function,"max_indirect_targets":limits.max_indirect_targets})),
                "diagnostic":support.diagnostic}}));
        let calls = eligible.into_iter().map(|call| (call.site, call.pc, Some(call.callee),
            if call.guarded { "eligible_with_fallback" } else { "eligible" }, call.reason, None))
            .chain(retained.into_iter().map(|call| (call.site, call.pc, call.callee, "refused", call.reason, call.continuation)));
        for (site, source, callee, decision, reason, continuation) in calls {
            let block = site_block(site);
            if selected.is_some() && (site_status != "matched" || at != Some(block)) { continue; }
            let symbol = callee.and_then(|at| match image.image {
                Image::Elf(image) => image.functions.get(&at),
                Image::Pe(image) => image.functions.get(&at),
                Image::Real { .. } | Image::N64 { .. } => catalog.as_ref()?.get(&at),
            }).map(|(name, _)| name.as_str());
            let record = callee.and_then(|at| receipts.get(&at)).map(|summary| &summary.record);
            let observation = continuation.map(|continuation| json!({"block":continuation.block.0,
                "register_ids":continuation.registers.iter().map(|reg| reg.0).collect::<Vec<_>>(),
                "host_observations":continuation.host_observations}));
            rows.push(json!({"block":block.0,"pc":source.map(Pc::from), "callee":symbol,"callee_entry":callee.map(Pc::from),
                "projection":name,"projection_contract":projection.contract(), "decision":decision,"reason":reason,
                "receipt":record.map(identity), "register_stack_bus_contract":record.map(|record| &record.contract),
                "continuation_observation":observation,
                "footprint":record.map(|record| &record.footprint)}));
        }
    }
    let (calls, ticks) = solver.work();
    let (calls_left, ticks_left) = solver.remaining();
    Ok(json!({"schema":"custom-ir-why-v1","kind":Kind::L3.name(),"target":target,
        "function":function,"entry":entry,"image_sha1":image.image.digest(),
        "contract":{"isa":isa,"abi":abi_name,"frame":"per_projection",
            "view":"canonical_discovery_l1","ordinary_ram":false,"immutable_image_reads":immutable,
            "assume_aligned_loads":settings.aligned,"assume_default_mxcsr":settings.mxcsr,
            "guarded_receipt_relations":false,"scalar_receipt_projection":false},
        "selected_source":selected.map(|(pc, context)| json!({"pc":format!("{pc:#x}"),"context":context.map(|ctx| ctx.0)})),
        "discovery_solver":{"calls":calls,"ticks":ticks,"max_calls":limits.max_calls,"max_ticks":limits.max_ticks,
            "budget_exhausted":calls_left == 0 || ticks_left == 0},
        "projections":summaries,"observations":rows,
        "note":"Eligibility uses the canonical presentation and its projection-specific support inputs, before CFG cleanup. A guarded application retains the original call unless cleanup removes the guard-failure path."}))
}

fn l3_selector(isa: &str, private: &crate::inspect::l3_audit::Explanation, text: &str) -> Result<(u64, Option<ContextId>), String> {
    if let Some(Code(pc, ctx)) = site_pc(isa, text)? { return Ok((pc, ctx.map(ContextId))); }
    let block = block_selector(text).ok_or("expected bbN or 0xPC[/ctxN]")?;
    let term = &private.function.blocks.get(block.0 as usize).ok_or_else(|| format!("block {} does not exist in the ABI-private view", block.0))?.term;
    if !matches!(term, Term::Call { .. }) { return Err(format!("bb{} is not a call in the ABI-private view", block.0)); }
    let at = private.source.get(&Site::Term(block)).and_then(|bundle| bundle.last()).ok_or("call has no machine source identity")?.address;
    Ok((at.pc, Some(at.context)))
}

fn reachability(scope: &Scope<'_, '_>, at: BlockId, open: Option<OpenCfg>) -> Result<Value, String> {
    let report = sat_check::reach_site_report(scope, Site::Term(at))?;
    if let Some(open) = open && !matches!(report.verdict, Verdict::Witnessed(_)) {
        return Ok(open_reachability(open));
    }
    let reason = if let Verdict::Unknown(why) = &report.verdict { Some(why.to_string()) } else { None };
    Ok(json!({"status":report.site_reachability.as_str(), "reason":reason,
        "proof_class":match report.verdict { Verdict::Witnessed(_) => "replayed_witness", Verdict::Proved if report.loop_proof.is_some() => "inductive_proof", Verdict::Proved => "bounded_proof", Verdict::Unknown(_) => "inconclusive" }}))
}

fn open_reachability(open: OpenCfg) -> Value {
    json!({"status":SiteReachability::Undetermined.as_str(),"reason":open.to_string(),
        "proof_class":"inconclusive_open_cfg"})
}

fn bounds(subject: &Subject<'_, '_>, arch: &dyn Lifter, scope: &Scope<'_, '_>, at: BlockId, selector: &str,
    open: Option<OpenCfg>,
) -> Result<Value, String> {
    let (operand, shown) = check::resolve_operand(None, Some(arch), scope.function(), at, selector)?;
    let report = symabs::tighten(scope, at, &operand)?;
    let origin = match report.projection_origin {
        ProjectionOrigin::None => "none",
        ProjectionOrigin::BoundedPath if report.projection_exact => "exact_bounded_path",
        ProjectionOrigin::BoundedPath => "inexact_bounded_path",
        ProjectionOrigin::CutpointInduction => "cutpoint_induction",
    };
    let unreachable_proof = match (report.projection_origin, report.unreachability) {
        (_, Some(Unreachability::ValueAnalysis)) => Some("value_analysis_unreachable"),
        (ProjectionOrigin::CutpointInduction, Some(_)) => Some("cutpoint_induction_unreachable"),
        (_, Some(Unreachability::StructuralContradiction)) => Some("bounded_path_structural_contradiction"),
        (_, Some(Unreachability::Unsat)) => Some("bounded_path_unsat"),
        (_, None) => None,
    };
    let reach = if let Some(proof) = unreachable_proof {
        open.map_or_else(|| json!({"status":SiteReachability::Unreachable.as_str(),"proof_class":proof}), open_reachability)
    } else if report.witnesses.is_empty() { reachability(scope, at, open)? }
    else { json!({"status":SiteReachability::Witnessed.as_str(),"proof_class":"replayed_witness"}) };
    let (decision, proof) = if open.is_some() {
        ("open_cfg", "inconclusive_open_cfg")
    } else {
        let decision = match report.status {
            Status::Complete if report.projection_exact => "complete_bounds",
            Status::Complete | Status::OuterOnly | Status::Partial => "sound_outer_bounds",
            Status::Unreachable => "unreachable",
            Status::NotProjected => "not_projected",
        };
        let proof = unreachable_proof.unwrap_or_else(|| {
            if report.projection_origin == ProjectionOrigin::CutpointInduction { "cutpoint_induction" }
            else if report.unsat_refinement { "bounded_path_unsat" }
            else if report.structural_refinement { "bounded_path_structural_refinement" }
            else { "value_analysis_interval" }
        });
        (decision, proof)
    };
    Ok(json!({"block":at.0,"pc":pc(&subject.provenance,at),"value":shown,"decision":decision,"proof_class":proof,
        "outer":report.outer.filter(|_| open.is_none()).map(facts),
        "lifted_cfg_outer":report.outer.filter(|_| open.is_some()).map(facts),
        "proof_scope": if open.is_some() { "lifted_cfg_only" } else { "admitted_subject" },
        "projection_exact":report.projection_exact && open.is_none(),"projection_origin":origin,
        "structural_refinement":report.structural_refinement,"unsat_refinement":report.unsat_refinement,
        "unreachability_evidence":report.unreachability.map(|cause| match cause {
            Unreachability::ValueAnalysis => "value_analysis", Unreachability::StructuralContradiction => "structural_contradiction",
            Unreachability::Unsat => "unsat",
        }),
        "site_reachability":reach,"witnessed_values":report.witnesses,"solver_calls":report.calls,
        "stopped":report.stopped.map(|why| why.to_string())}))
}

fn pruning_policy(limits: ir_sat::path::Limits, replay: usize, at: Option<BlockId>) -> Value {
    json!({"mode":"independent_check_subject","presentation_rewrite":false,"composes_project_receipts":false,
        "selection":if at.is_some() { "selected_branch" } else { "branches_then_constant_definitions" },
        "max_candidate_sites": if at.is_some() { 1 } else { prune::Budget::default().sites },
        "limits":{"max_blocks":limits.max_blocks,"max_ops":limits.max_ops,"max_calls":limits.max_calls,
            "max_ticks":limits.max_ticks,"max_gates":limits.max_gates,"max_table_cells":limits.max_table_cells,
            "max_replay_steps":(replay != 0).then_some(replay)},
        "call_and_tick_budget_shared_with_subject_preparation":true})
}

fn pruning(subject: &Subject<'_, '_>, scope: &Scope<'_, '_>, abi: &Abi<'_>, at: Option<BlockId>, open: Option<OpenCfg>) -> Result<Vec<Value>, String> {
    if let Some(open) = open {
        return Ok(match at {
            Some(at) => vec![json!({"block":at.0,"pc":pc(&subject.provenance,at),
                "decision":"no_pruning_proof","proof_class":"inconclusive_open_cfg",
                "site_reachability":reachability(scope,at,Some(open))?})],
            None => Vec::new(),
        });
    }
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
            "proof_class":"exact_projection_unsat_alternative","site_reachability":reachability(scope,block,None)?}));
    }
    if rows.is_empty() && let Some(at) = at {
        rows.push(json!({"block":at.0,"pc":pc(&subject.provenance,at),"decision":"no_pruning_proof", "proof_class":"inconclusive",
            "site_reachability":reachability(scope,at,None)?}));
    }
    Ok(rows)
}

fn first_pc(source: &Provenance, at: BlockId) -> Option<String> {
    source.range(Site::Inst(at, 0)..=Site::Inst(at, usize::MAX)).find_map(|(_, bundle)| bundle.first())
        .or_else(|| source.get(&Site::Term(at)).and_then(|bundle| bundle.first()))
        .map(|inst| format!("{:#x}", inst.address.pc))
}

pub(crate) fn write(out: &mut impl Write, mut report: Report, format: TextFormat, session: Option<&WorkspaceSession>) -> Result<(), String> {
    fn text(out: &mut impl Write, explanation: &Report, contract: Option<&ir_index::SemanticContract>) -> std::io::Result<()> {
        let report = &explanation.body;
        let context = text::Context {
            contract: contract.filter(|_| !explanation.linked_targets.is_empty()),
            linked_targets: Some(&explanation.linked_targets), shape_offsets: explanation.shape_offsets,
        };
        let detail = |value| text::Detail(context, "", value);
        let str_at = |key| report[key].as_str().unwrap_or("unknown");
        writeln!(out, "Why {}: {}", str_at("kind"), str_at("function"))?;
        writeln!(out, "Contract: {}", detail(&report["contract"]))?;
        if !report["pruning_policy"].is_null() { writeln!(out, "Pruning policy: {}", report["pruning_policy"])?; }
        if !report["discovery_solver"].is_null() { writeln!(out, "Discovery solver: {}", report["discovery_solver"])?; }
        if !report["projections"].is_null() { writeln!(out, "Projections: {}", detail(&report["projections"]))?; }
        if let Some(rows) = report["observations"].as_array() {
            if rows.is_empty() { writeln!(out, "  No matching evidence.")?; }
            for row in rows {
                if row["block"].is_null() { write!(out, "  folded")?; }
                else { write!(out, "  bb{}", row["block"])?; }
                if !row["site"]["source"].is_null() {
                    write!(out, " @ {}", text::Detail(text::Context::default(), "source", &row["site"]["source"]))?;
                } else if !row["pc"].is_null() { write!(out, " @ {}", text::Detail(context, "pc", &row["pc"]))?; }
                match str_at("kind") {
                    "indirect-site" => {
                        let site = &row["site"];
                        let rejections = || row["first_rejections"].as_array().into_iter().flatten().filter_map(Value::as_str);
                        write!(out, ": {}", detail(&site["completeness"]))?;
                        if let Some(encoding) = explanation.encoding { write!(out, " {}", encoding.label())?; }
                        if let Some(reason) = site["reason"].as_str() { write!(out, " ({reason})")?; }
                        writeln!(out)?;
                        write!(out, "    Evidence: ")?;
                        if site["evidence"].is_null() { write!(out, "none")?; }
                        else { write!(out, "{}", detail(&site["evidence"]))?; }
                        write!(out, "; targets: ")?;
                        if site["targets"].is_null() { writeln!(out, "[]")?; }
                        else { writeln!(out, "{}", text::Detail(context, "targets", &site["targets"]))?; }
                        if !row["freshness"].is_null() { writeln!(out, "    Freshness: {}", detail(&row["freshness"]))?; }
                        if !row["installed_return"].is_null() {
                            let producer = &row["installed_return"];
                            writeln!(out,"    Installed return: {}; final stores: {}",detail(&producer["origin"]),detail(&producer["stamps"]))?;
                        }
                        if let Some(premise) = row["stability_premise"].as_str() { writeln!(out,"    Required: {premise}")?; }
                        for key in ["writer_accounting", "fat_pointer"] {
                            if !row[key].is_null() { writeln!(out, "    {key}: {}", detail(&row[key]))?; }
                        }
                        if !row["linked_table"].is_null() { writeln!(out, "    Linked table: {}", detail(&row["linked_table"]))?; }
                        for (key, label) in [("linked_exports", "Linked export"), ("object_layouts", "Observed layout"),
                            ("function_stack_extents", "Function stack extent")] {
                            for evidence in row[key].as_array().into_iter().flatten() {
                                writeln!(out, "    {label}: {}", detail(evidence))?;
                            }
                        }
                        if let Some(scope) = row["registration_assumption"].as_str() { writeln!(out, "    {scope}")?; }
                        if !row["frontier"].is_null() {
                            let key = explanation.encoding.map_or("frontier", |encoding| encoding.label());
                            let frontier = text::Context { contract, ..Default::default() };
                            writeln!(out, "    Frontier: {}", text::Detail(frontier, key, &row["frontier"]))?;
                        }
                        if let Some(missing) = row["missing_premise"].as_str() {
                            writeln!(out, "    Required: {missing}")?;
                        }
                        for reason in rejections() {
                            writeln!(out, "    First rejection: {reason}")?;
                        }
                        if let Some(status) = row["trace_consistency"].as_str() {
                            writeln!(out, "    {}: {status}; trace_truncated: {}; targets: {}; calls: {}; vptrs: {}",
                                ir_index::trace::PROVENANCE, row["trace_truncated"], text::Detail(context, "observed_targets", &row["observed_targets"]),
                                detail(&row["call_samples"]), detail(&row["vptr_samples"]))?;
                            if let Some(verification) = row["verification"].as_object() {
                                writeln!(out, "    Static verification: {}", detail(&row["verification"]["chain"]))?;
                                for verdict in verification["verdicts"].as_array().into_iter().flatten() {
                                    writeln!(out, "    observed-runtime: {}", detail(verdict))?;
                                }
                            }
                            for issue in row["discrepancies"].as_array().into_iter().flatten() {
                                writeln!(out, "    DISCREPANCY: {}", detail(issue))?;
                            }
                        }
                    }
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
                        } else if !row["lifted_cfg_guarded_result_outer_unsigned"].is_null() {
                            writeln!(out, "    guarded normal-return result in the lifted CFG only: {}", row["lifted_cfg_guarded_result_outer_unsigned"])?;
                        } else if row["guard_scope"] == "lifted_cfg_only" {
                            writeln!(out, "    call-site facts describe the lifted CFG only")?;
                        }
                    }
                    "l3-projection" => {
                        writeln!(out, ": {} {}: {}", row["projection"], row["decision"], row["reason"].as_str().unwrap_or("unknown"))?;
                        writeln!(out, "    projection: {}", row["projection_contract"].as_str().unwrap_or("unknown"))?;
                        if !row["register_stack_bus_contract"].is_null() { writeln!(out, "    register/stack/bus: {}", row["register_stack_bus_contract"])?; }
                        if !row["continuation_observation"].is_null() { writeln!(out, "    continuation observation: {}", row["continuation_observation"])?; }
                        if !row["footprint"].is_null() { writeln!(out, "    footprint: {}", detail(&row["footprint"]))?; }
                    }
                    _ => {
                        writeln!(out, ": {} ({})", row["decision"], row["proof_class"])?;
                        if !row["outer"].is_null() { writeln!(out, "    {}: {}", row["value"], row["outer"])?; }
                        if let Some(origin) = row["projection_origin"].as_str() {
                            writeln!(out, "    projection: {origin} ({})", row["proof_scope"])?;
                            writeln!(out, "    structural refinement: {}; UNSAT refinement: {}",
                                row["structural_refinement"], row["unsat_refinement"])?;
                        }
                        if let Some(steps) = row["tactics"].as_array() {
                            writeln!(out, "    Synthesis ({}):{}", row["proof_scope"], check::explain_steps(steps))?;
                        }
                        if !row["witnessed_values"].is_null() { writeln!(out, "    replayed values: {}", row["witnessed_values"])?; }
                        if !row["rejected_target"].is_null() { writeln!(out, "    rejected edge to bb{} (PC {})", row["rejected_target"], row["rejected_target_pc"])?; }
                        writeln!(out, "    site reachability: {}", row["site_reachability"])?;
                        if !row["stopped"].is_null() { writeln!(out, "    stopped: {}", row["stopped"])?; }
                    }
                }
                if !row["receipt"].is_null() { writeln!(out, "    receipt: {}", detail(&row["receipt"]))?; }
            }
        }
        writeln!(out, "{}", str_at("note"))
    }
    let result = match format {
        TextFormat::Text => text(out, &report, session.map(|s| &s.header().semantic_contract)),
        TextFormat::Json => {
            // v1's observation PC is an address-only hex string, even on interworking ISAs.
            for row in report.body["observations"].as_array_mut().expect("observation array") {
                if let Some(address) = row["pc"][1].as_u64() { row["pc"] = format!("{address:#x}").into(); }
            }
            ir_index::display::write_address_json(out, &report.body).map_err(std::io::Error::other).and_then(|_| writeln!(out))
        }
    };
    result.map_err(|e| e.to_string())
}
