//! Explanations use canonical machine identities, not block numbers borrowed
//! from a different projection. Diagnostic reports do not grant proof authority.
use ir_image::ImageBytes;
use std::io::Write;

use ir_analysis::{Pc, frame::FrameContract};
use ir_core::{
    ast::{BlockId, ContextId, Function, RegId, Term},
    provenance::{Provenance, Site},
};
use ir_index::{GuestSite, WorkspaceSession, overlay::PcSelector};
use ir_sat::prune;
use ir_workbench::claim::{self, receipts as bindings};
use serde_json::{Value, json};

use crate::{options::ReportFormat as TextFormat, program::Base, target::Target, view::FuncRef};
use ir_core::provenance::Address;
use ir_image::AdmittedImage;
mod indirect;
mod l3;
mod text;
#[derive(Clone, Copy)]
pub enum Kind {
    GuardedReturn,
    L3,
    Smt,
    IndirectSite,
}

impl Kind {
    const fn name(self) -> &'static str {
        match self {
            Self::GuardedReturn => "guarded-return",
            Self::L3 => "l3-projection",
            Self::Smt => "smt-proof",
            Self::IndirectSite => "indirect-site",
        }
    }
}

pub struct Request<'a> {
    pub kind: Kind,
    pub site: Option<&'a str>,
    pub value: Option<&'a str>,
    pub verify: bool,
}

impl Request<'_> {
    pub fn validate(&self) -> Result<(), String> {
        if self.verify && !matches!(self.kind, Kind::IndirectSite) {
            return Err("--verify requires --indirect-site".into());
        }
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
            if !valid {
                return Err(format!(
                    "invalid why site {site:?}; use bbN or 0xPC[/ctxN] (return is only for bounds)"
                ));
            }
        }
        if let Some(value) = self.value {
            let value = value.trim();
            let valid = if let Some(n) = value.strip_prefix('%') {
                n.parse::<u32>().is_ok() && n.bytes().all(|b| b.is_ascii_digit())
            } else {
                let name = value.strip_prefix('$').unwrap_or(value);
                !name.is_empty() && name.bytes().all(|b| b.is_ascii_alphanumeric() || b == b'_')
            };
            if !valid {
                return Err(format!(
                    "invalid why value {value:?}; expected %N or a register"
                ));
            }
        }
        Ok(())
    }
}

fn block_selector(text: &str) -> Option<BlockId> {
    let digits = text.strip_prefix("bb")?;
    digits
        .bytes()
        .all(|b| b.is_ascii_digit())
        .then(|| digits.parse().ok())
        .flatten()
        .map(BlockId)
}

pub(super) fn pc_selector(text: &str) -> Option<PcSelector> {
    text.strip_prefix("0x")
        .or_else(|| text.strip_prefix("0X"))?;
    PcSelector::parse(text)
}

fn site_pc(abi: &arch_common::Abi<'_>, text: &str) -> Result<Option<GuestSite>, String> {
    pc_selector(text)
        .map(|s| GuestSite::resolve(abi, s))
        .transpose()
}

#[derive(Clone, Copy)]
enum Operation {
    Call,
    Branch,
}

fn operation_site(
    abi: &arch_common::Abi<'_>,
    f: &Function,
    source: &Provenance,
    text: &str,
    operation: Operation,
) -> Result<BlockId, String> {
    if let Some(at) = block_selector(text) {
        return f
            .blocks
            .get(at.0 as usize)
            .map(|_| at)
            .ok_or_else(|| format!("block {} does not exist", at.0));
    }
    let pc = site_pc(abi, text)?.ok_or("expected bbN or 0xPC[/ctxN]")?;
    let name = match operation {
        Operation::Call => "call",
        Operation::Branch => "conditional branch",
    };
    let mut matching = source.iter().filter_map(|(&site, bundle)| {
        let Site::Term(at) = site else { return None };
        let term = &f.blocks.get(at.0 as usize)?.term;
        (matches!(
            (operation, term),
            (Operation::Call, Term::Call { .. }) | (Operation::Branch, Term::BranchIf { .. })
        ) && bundle.iter().any(|inst| pc.matches(inst.address)))
        .then_some(at)
    });
    let at = matching
        .next()
        .ok_or_else(|| format!("no retained {name} terminator has PC {text}"))?;
    if matching.next().is_some() {
        return Err(format!(
            "ambiguous {name} terminator at PC {text}; select a bbN"
        ));
    }
    Ok(at)
}

/// Rendering facts are not part of the v1 JSON document.
#[derive(Default)]
pub struct Report {
    body: Value,
    encoding: Option<ir_index::display::ReturnEncoding>,
    linked_targets: std::collections::BTreeSet<Pc>,
    shape_offsets: bool,
    tactics: Option<(&'static str, Vec<claim::TacticStep>)>,
}

impl Report {
    fn live(body: Value) -> Self {
        Self {
            body,
            ..Self::default()
        }
    }
}

impl Report {
    /// Address-aware serialization is available through [write()].
    pub fn observations(&self) -> &Value {
        &self.body
    }
}

pub fn indexed(
    session: &mut WorkspaceSession,
    target: Option<&str>,
    site: &str,
    trace: Option<&ir_index::trace::Trace>,
    level: TraceDetail,
) -> Result<Report, String> {
    let verify = level == TraceDetail::Verify;
    Request {
        kind: Kind::IndirectSite,
        site: Some(site),
        value: None,
        verify,
    }
    .validate()?;
    if let Some(target) = target {
        validate_target(target)?;
    }
    indirect::report(session, target, site, trace, verify)
}
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TraceDetail {
    Observations,
    Verify,
}
pub(super) fn validate_target(target: &str) -> Result<(), String> {
    let coordinate = target.rsplit_once('@').map_or(target, |(_, pc)| pc);
    let address = coordinate
        .split_once("/ctx")
        .map_or(coordinate, |(pc, _)| pc);
    // Downstream integer parsers accept a leading `+`; identify the coordinate
    // before applying the stricter, unsigned PC grammar used by all why aliases.
    let unsigned = address.strip_prefix(['+', '-']).unwrap_or(address);
    let prefixed = unsigned.starts_with("0x") || unsigned.starts_with("0X");
    let qualified_hex = unsigned != coordinate
        && !unsigned.is_empty()
        && unsigned.bytes().all(|b| b.is_ascii_hexdigit());
    if (prefixed || qualified_hex) && pc_selector(coordinate).is_none() {
        return Err(format!(
            "invalid why function coordinate {target:?}; use 0xPC[/ctxN]"
        ));
    }
    Ok(())
}

#[derive(Default)]
pub struct Settings<'a> {
    pub limits: ir_sat::path::Limits,
    pub replay_steps: usize,
    pub aligned: bool,
    pub mxcsr: bool,
    pub ordinary_ram: bool,
    pub private_stack: bool,
    pub synthesize: bool,
    pub project: Option<&'a ir_analysis::project::Project>,
    pub receipts: Option<&'a claim::receipts::Session<'a>>,
}

fn with_subject<R>(
    image: &AdmittedImage,
    entry: Address,
    settings: &Settings<'_>,
    observe: ir_core::observation::CommitPoint,
    budget: &ir_sat::path::SolverBudget,
    f: impl FnOnce(&claim::MachineSubject<'_>) -> Result<R, String>,
) -> Result<R, String> {
    let project = settings.project.or_else(|| {
        settings
            .receipts
            .and_then(claim::receipts::Session::project)
    });
    let memory = claim::MachineMemory::new(image, project)?;
    let mut prep = claim::MachinePreparation::new(&memory, entry);
    prep.ordinary_ram = settings.ordinary_ram || settings.receipts.is_some();
    prep.private_stack = settings.private_stack || settings.receipts.is_some();
    prep.mxcsr = settings.mxcsr;
    prep.aligned = settings.aligned;
    prep.observe = observe;
    prep.receipts = settings.receipts;
    prep.solver = Some((settings.limits, budget));
    let subject = claim::prepare_machine(image, prep).map_err(|e| e.to_string())?;
    f(&subject)
}

pub fn machine<T: Target>(
    function: FuncRef<'_, T, Base>,
    request: Request<'_>,
    settings: &Settings<'_>,
) -> Result<Report, String> {
    request.validate()?;
    if matches!(request.kind, Kind::IndirectSite) {
        return Err("indirect-site explanations require an indexed session".into());
    }
    let image = function.code().image();
    let entry = function.address();
    let label = Pc::from(entry).to_string();
    let target = function.symbol_name().unwrap_or(&label);
    let (isa, abi_name) = image.target().identity();
    if settings.mxcsr && isa != "x86" {
        return Err("MXCSR requires x86".into());
    }
    if settings.aligned && isa == "x86" {
        return Err("aligned loads require GBA or N64".into());
    }
    if matches!(request.kind, Kind::L3) {
        return l3_report(image, entry, target, request.site, settings).map(Report::live);
    }
    let pruning_only = matches!(request.kind, Kind::Smt) && request.value.is_none();

    let abi = image.abi();
    let (limits, replay, ordinary_ram, aligned, mxcsr) = (
        settings.limits,
        settings.replay_steps,
        settings.ordinary_ram || settings.receipts.is_some(),
        settings.aligned,
        settings.mxcsr,
    );
    let synthesize = settings.synthesize;
    let observe = if request
        .value
        .is_some_and(|value| !value.trim().starts_with('%'))
    {
        ir_core::observation::CommitPoint::Terminator
    } else {
        ir_core::observation::CommitPoint::Exit
    };

    let budget = &ir_sat::path::SolverBudget::new(limits.max_calls, limits.max_ticks);
    with_subject(image,entry,settings,observe,budget,|subject| {
        let arch=subject.arch();
        let at = request.site.map(|site| match request.kind {
            Kind::GuardedReturn => operation_site(abi, subject.prepared.function(), &subject.provenance, site, Operation::Call),
            Kind::L3 => unreachable!("dual recovery above"),
            Kind::Smt if pruning_only => operation_site(abi, subject.prepared.function(), &subject.provenance, site, Operation::Branch),
            Kind::Smt => match site_pc(abi, site)? {
                Some(pc) => claim::pc_site(&subject.provenance, subject.prepared.facts(), pc).map(|(block, _)| block),
                None => subject.resolve_query_block(site),
            },
            Kind::IndirectSite => unreachable!("not a check subject"),
        }).transpose()?;
        let open = subject.control_issue();
        let query = claim::QueryLimits {limits, budget:Some(budget), replay_steps:(replay!=0).then_some(replay), synthesize,..Default::default()};
        let mut tactics = None;
        let (observations, note) = match request.kind {
            Kind::L3 => unreachable!("dual recovery above"),
            Kind::GuardedReturn => {
                let mut rows = bindings::binding_report(subject, query, at)?;
                for (n, block) in subject.prepared.function().blocks.iter().enumerate() {
                    let id = BlockId(n as u32);
                    if matches!(block.term,Term::Call { .. }) && at.is_none_or(|b|b==id)
                        && subject.calls.as_ref().is_none_or(|calls| calls.site(id).is_none()) {
                        rows.push(json!({"block":n,"pc":call_pc(&subject.provenance,id),"decision":"refused",
                            "reason":"no checked binding for this original machine call","receipt":null}));
                    }
                }
                (rows, "Normal-return projections constrain the checked domain only. Residual paths keep original semantics; a model is not a replayed witness.")
            }
            Kind::IndirectSite => unreachable!("not a check subject"),
            Kind::Smt => match (at, request.value) {
                (Some(at), Some(value)) => {
                    // Accept the shell-friendly ABI spelling as well as `$name` in why.
                    let value = value.trim();
                    let value = if isa == "mips" && !value.starts_with(['$', '%']) {
                        (0..=u16::MAX).map_while(|id| arch.register(RegId(id)))
                            .find(|r| r.name.strip_prefix('$') == Some(value)).map_or(value, |r| r.name)
                    } else { value };
                    let explained = claim::explain_bounds(subject,at,value,query)?;
                    tactics = explained.tactics;
                    (vec![explained.row], "Bounds and site execution are distinct verdicts. An open CFG permits replayed witnesses, not universal bounds or unreachability.")
                }
                _ => {
                    (claim::explain_pruning(subject,at,query)?, "Independent check-subject pruning is not the presentation rewrite. Only edges with a feasible exact projection and an UNSAT alternative are reported. This does not prove that the target block is unreachable by other edges.")
                }
            },
        };
        let frame = subject.prepared.frame().map_or(FrameContract::StrictFlatMemory, |frame| frame.contract());
        Ok((json!({"schema":"custom-ir-why-v1", "kind":request.kind.name(), "target":target,
            "function":subject.label, "entry":subject.entry.map(Pc::from), "image_sha1":image.digest(),
            "contract":{"isa":isa, "abi":abi_name, "frame":format!("{frame:?}"),
                "ordinary_ram":ordinary_ram, "immutable_image_reads":!subject.prepared.readonly().is_empty(),
                "assume_aligned_loads":aligned, "assume_default_mxcsr":mxcsr,
                "checked_applications":subject.calls.is_some(),
                "open_cfg_at":open.and_then(|cause| cause.source).map(Pc::from), "open_cfg_reason":open.map(|cause| cause.reason()),
                "open_cfg_target":open.and_then(|cause| cause.call).map(|call| Pc::from(call.original_target)),
                "open_cfg_linked_target":open.and_then(|cause| cause.call).filter(|call| call.original_target != call.linked_target)
                    .map(|call| Pc::from(call.linked_target))},
            "pruning_policy": pruning_only.then(|| pruning_policy(limits, replay, at, subject.calls.is_some())), 
            "observations":observations, "note":note}), tactics))
    }).map(|(body, tactics)| Report { tactics, ..Report::live(body) })
}

fn call_pc(source: &Provenance, at: BlockId) -> Option<Pc> {
    source
        .get(&Site::Term(at))?
        .first()
        .map(|inst| inst.address.into())
}

fn l3_report(
    image: &AdmittedImage,
    entry: Address,
    target: &str,
    selector: Option<&str>,
    settings: &Settings<'_>,
) -> Result<Value, String> {
    use arch_common::Lifter;
    use ir_analysis::{
        discover::{Limits, Tails},
        view::IrView,
    };
    use l3::{Audit, Explanation, Source};
    let (isa, abi_name) = image.target().identity();
    let (mut summaries, mut immutable) = (Vec::new(), false);
    let mut rows = Vec::new();
    let mut output = None;
    let limits = settings.limits;
    let solver = ir_sat::path::SolverBudget::new(limits.max_calls, limits.max_ticks);
    let project = settings.project.or_else(|| {
        settings
            .receipts
            .and_then(claim::receipts::Session::project)
    });
    let identity = ir_workbench::workspace::Identity::image(image);
    let binding = identity.bind(project)?;
    let view = image.static_dispatch();
    let readonly = binding.readonly(view.spans());
    let lifter = ir_image::elf::analysis_lifter(settings.mxcsr);
    let arch: &dyn Lifter = match image.bytes() {
        ImageBytes::Elf(_) | ImageBytes::Pe(_) => &lifter,
        ImageBytes::Gba { .. } => &arch_gba::Gba,
        ImageBytes::N64(_) => &arch_mips::Vr4300,
    };
    let bodies = ir_index::driver::declared_bodies(
        project,
        image.abi(),
        &|reg| arch.register(reg).map(|r| r.width),
        &mut vec![],
    )?;
    let catalog = image.symbols();
    let starts = |at: Address| match image.bytes() {
        ImageBytes::Elf(elf) => crate::inspect::elf_start(elf, at),
        ImageBytes::Pe(pe) => pe.roots.contains(&at),
        ImageBytes::N64(_) | ImageBytes::Gba { .. } => catalog.functions().contains_key(&at),
    };
    let tails = Tails {
        starts: &starts,
        enabled: true,
        ..Tails::REFUSED
    };
    let spec = Source {
        entry,
        abi: image.abi(),
        view: IrView::Canonical,
        readonly: &readonly,
        project,
        bodies: &bodies,
        limits: Limits::default(),
        tails,
        resolve_indirect: true,
        restrict_support: true,
    };
    let audit = Audit {
        solver: &solver,
        output: &mut output,
    };
    audit.run(spec, |root, at| {
        if project.is_some_and(|p| !p.manifest.code.is_empty() && !p.admits_code(at, 1)) {
            return Ok(None);
        }
        let unit = match image.bytes() {
            ImageBytes::Elf(elf) => crate::inspect::admitted_elf_decode(elf, root, at, &lifter)?,
            ImageBytes::Pe(pe) => pe.decode_admitted(root, at, &lifter)?,
            ImageBytes::N64(rom) => {
                rom.decode_with_contract(at, Some(arch_common::StaticVa(rom.kernel_range().end)), settings.aligned.into())?
            }
            ImageBytes::Gba { .. } => image
                .decode(
                    image
                        .target()
                        .pc(at.context, at.pc)
                        .map_err(|e| e.to_string())?,
                )
                .map_err(|e| e.to_string())?,
        };
        Ok(unit.filter(|u| {
            project.is_none_or(|p| p.manifest.code.is_empty() || p.admits_code(at, u.len as u64))
        }))
    })?;
    let [strict, private] = output.ok_or("presentation did not produce both L3 projections")?;
    let selected = selector
        .map(|text| l3_selector(image.abi(), &private, text))
        .transpose()?;
    let function = private.function.name.clone();
    let entry = Pc::from(private.entry);
    let mut bindings = std::collections::BTreeMap::new();
    let mut binding_error = None;

    if settings.receipts.is_some() {
        match with_subject(
            image,
            private.entry,
            settings,
            ir_core::observation::CommitPoint::Exit,
            &solver,
            |subject| {
                bindings::binding_rows(
                    subject,
                    claim::QueryLimits {
                        limits,
                        budget: Some(&solver),
                        replay_steps: (settings.replay_steps != 0).then_some(settings.replay_steps),
                        ..Default::default()
                    },
                    None,
                )
            },
        ) {
            Ok(rows) => {
                for (source, target, row) in rows {
                    bindings
                        .entry((Pc::from(source), target))
                        .and_modify(|slot| *slot = None)
                        .or_insert(Some(row));
                }
            }
            Err(reason) => binding_error = Some(reason),
        }
    }
    let checked = !bindings.is_empty();
    for (name, frame, explanation) in [
        ("no_private_stack", FrameContract::StrictFlatMemory, strict),
        ("abi_private", FrameContract::AbiPrivateLocals, private),
    ] {
        let Explanation {
            function: body,
            source,
            continuations,
            support,
            immutable_image_reads,
            discovery_limited,
            ..
        } = explanation;
        let mut matches = body.blocks.iter().enumerate().filter_map(|(n, block)| {
            let at = BlockId(n as u32);
            let (pc, context) = selected?;
            (matches!(block.term, Term::Call { .. })
                && call_pc(&source, at)
                    .is_some_and(|at| at.1 == pc && context.is_none_or(|ctx| at.0 == ctx.0)))
            .then_some(at)
        });
        let at = matches.next();
        let site_status = if selected.is_none() {
            "all"
        } else if matches.next().is_some() {
            "ambiguous"
        } else if at.is_some() {
            "matched"
        } else if discovery_limited {
            "undetermined"
        } else {
            "absent"
        };
        immutable |= immutable_image_reads;
        summaries.push(json!({"projection":name, "frame":format!("{frame:?}"),
            "discovery_limited":discovery_limited, "site_status":site_status,
            "site_block":at.filter(|_| site_status == "matched").map(|at| at.0),
            "support":{"scanned":support.scanned,"direct":support.direct.iter().map(|(at, regs)|
                json!({"entry":Pc::from(*at),"register_ids":regs})).collect::<Vec<_>>(),
                "limits":support.limits.map(|limits| json!({"max_functions":limits.max_functions,
                    "max_blocks_per_function":limits.max_blocks_per_function,"max_indirect_targets":limits.max_indirect_targets})),
                "diagnostic":support.diagnostic}}));
        for (block, continuation) in continuations {
            let callee = ir_analysis::extract::destination(&body.blocks[block.0 as usize].term);
            if selected.is_some() && (site_status != "matched" || at != Some(block)) {
                continue;
            }

            let symbol =
                callee.and_then(|at| catalog.functions().get(&at).map(|(name, _)| name.as_str()));
            let observation = json!({"block":continuation.block.0,
                "register_ids":continuation.registers.iter().map(|reg| reg.0).collect::<Vec<_>>(),
                "host_observations":continuation.host_observations});
            let site = call_pc(&source, block);
            let key = site.zip(callee);
            let binding = key.and_then(|k| bindings.get(&k));
            let reason = if callee.is_none() {
                "call target or execution context is not direct"
            } else if settings.receipts.is_none() {
                "no checked receipt package for this call"
            } else if let Some(reason) = binding_error.as_deref() {
                reason
            } else if binding.is_none() {
                "no checked binding for this original machine call and target"
            } else if frame == FrameContract::StrictFlatMemory {
                "checked application requires the ABI-private frame contract"
            } else {
                "ambiguous original machine binding"
            };
            let mut row = json!({"block":block.0,"pc":site,"callee":symbol,"callee_entry":callee.map(Pc::from),
                "projection":name,"projection_contract":format!("original body, {frame:?}"), "decision":"refused","reason":reason,
                "receipt":Value::Null, "register_stack_bus_contract":Value::Null,
                "continuation_observation":observation,"footprint":Value::Null});
            if frame == FrameContract::AbiPrivateLocals
                && let Some(Some(Value::Object(mut fields))) = key.and_then(|k| bindings.remove(&k))
            {
                row["binding_block"] = fields.remove("block").expect("original binding block");
                row["decision"] = if fields["refusal"].is_null() {
                    fields["binding"].clone()
                } else {
                    "refused".into()
                };
                row["reason"] = fields["refusal"]
                    .get("detail")
                    .cloned()
                    .unwrap_or(Value::Null);
                row.as_object_mut().expect("projection").extend(fields);
            }
            rows.push(row);
        }
    }
    let (calls, ticks) = solver.work();
    let (calls_left, ticks_left) = solver.remaining();
    Ok(
        json!({"schema":"custom-ir-why-v1","kind":Kind::L3.name(),"target":target,
        "function":function,"entry":entry,"image_sha1":image.digest(),
        "contract":{"isa":isa,"abi":abi_name,"frame":"per_projection",
            "view":"canonical_discovery_l1","ordinary_ram":checked,"immutable_image_reads":immutable,
            "assume_aligned_loads":settings.aligned,"assume_default_mxcsr":settings.mxcsr,
            "checked_applications":checked,"binding_error":binding_error},
        "selected_source":selected.map(|(pc, context)| json!({"pc":format!("{pc:#x}"),"context":context.map(|ctx| ctx.0)})),
        "discovery_solver":{"calls":calls,"ticks":ticks,"max_calls":limits.max_calls,"max_ticks":limits.max_ticks,
            "budget_exhausted":calls_left == 0 || ticks_left == 0},
        "projections":summaries,"observations":rows,
        "note":"Original calls under each frame contract. Continuation liveness and callee inputs are analysis hints, not proof evidence."}),
    )
}

fn l3_selector(
    abi: &arch_common::Abi<'_>,
    private: &l3::Explanation,
    text: &str,
) -> Result<(u64, Option<ContextId>), String> {
    if let Some(site) = site_pc(abi, text)? {
        let selector = site.selector();
        return Ok((selector.pc, selector.context.map(ContextId)));
    }
    let block = block_selector(text).ok_or("expected bbN or 0xPC[/ctxN]")?;
    let term = &private
        .function
        .blocks
        .get(block.0 as usize)
        .ok_or_else(|| format!("block {} does not exist in the ABI-private view", block.0))?
        .term;
    if !matches!(term, Term::Call { .. }) {
        return Err(format!(
            "bb{} is not a call in the ABI-private view",
            block.0
        ));
    }
    let Pc(ctx, at) =
        call_pc(&private.source, block).ok_or("call has no machine source identity")?;
    Ok((at, Some(ContextId(ctx))))
}

fn pruning_policy(
    limits: ir_sat::path::Limits,
    replay: usize,
    at: Option<BlockId>,
    composes: bool,
) -> Value {
    json!({"mode":"independent_check_subject","presentation_rewrite":false,"composes_project_receipts":composes,
        "selection":if at.is_some() { "selected_branch" } else { "branches_then_constant_definitions" },
        "max_candidate_sites": if at.is_some() { 1 } else { prune::Budget::default().sites },
        "limits":{"max_blocks":limits.max_blocks,"max_ops":limits.max_ops,"max_calls":limits.max_calls,
            "max_ticks":limits.max_ticks,"max_gates":limits.max_gates,"max_table_cells":limits.max_table_cells,
            "max_replay_steps":(replay != 0).then_some(replay)},
        "call_and_tick_budget_shared_with_subject_preparation":true})
}

pub fn write(
    out: &mut impl Write,
    mut report: Report,
    format: TextFormat,
    session: Option<&WorkspaceSession>,
) -> Result<(), String> {
    fn text(
        out: &mut impl Write,
        explanation: &Report,
        contract: Option<&ir_index::SemanticContract>,
    ) -> std::io::Result<()> {
        let report = &explanation.body;
        let context = text::Context {
            contract: contract.filter(|_| !explanation.linked_targets.is_empty()),
            linked_targets: Some(&explanation.linked_targets),
            shape_offsets: explanation.shape_offsets,
        };
        let detail = |value| text::Detail(context, "", value);
        let str_at = |key| report[key].as_str().unwrap_or("unknown");
        writeln!(out, "Why {}: {}", str_at("kind"), str_at("function"))?;
        writeln!(out, "Contract: {}", detail(&report["contract"]))?;
        if !report["pruning_policy"].is_null() {
            writeln!(out, "Pruning policy: {}", report["pruning_policy"])?;
        }
        if !report["discovery_solver"].is_null() {
            writeln!(out, "Discovery solver: {}", report["discovery_solver"])?;
        }
        if !report["projections"].is_null() {
            writeln!(out, "Projections: {}", detail(&report["projections"]))?;
        }
        if let Some(rows) = report["observations"].as_array() {
            if rows.is_empty() {
                writeln!(out, "  No matching evidence.")?;
            }
            for row in rows {
                if row["block"].is_null() {
                    write!(out, "  folded")?;
                } else {
                    write!(out, "  bb{}", row["block"])?;
                }
                if !row["site"]["source"].is_null() {
                    write!(
                        out,
                        " @ {}",
                        text::Detail(text::Context::default(), "source", &row["site"]["source"])
                    )?;
                } else if !row["pc"].is_null() {
                    write!(out, " @ {}", text::Detail(context, "pc", &row["pc"]))?;
                }
                match str_at("kind") {
                    "indirect-site" => {
                        let site = &row["site"];
                        let rejections = || {
                            row["first_rejections"]
                                .as_array()
                                .into_iter()
                                .flatten()
                                .filter_map(Value::as_str)
                        };
                        write!(out, ": {}", detail(&site["completeness"]))?;
                        if let Some(encoding) = explanation.encoding {
                            write!(out, " {}", encoding.label())?;
                        }
                        if let Some(reason) = site["reason"].as_str() {
                            write!(out, " ({reason})")?;
                        }
                        writeln!(out)?;
                        write!(out, "    Evidence: ")?;
                        if site["evidence"].is_null() {
                            write!(out, "none")?;
                        } else {
                            write!(out, "{}", detail(&site["evidence"]))?;
                        }
                        write!(out, "; targets: ")?;
                        if site["targets"].is_null() {
                            writeln!(out, "[]")?;
                        } else {
                            writeln!(
                                out,
                                "{}",
                                text::Detail(context, "targets", &site["targets"])
                            )?;
                        }
                        if !row["freshness"].is_null() {
                            writeln!(out, "    Freshness: {}", detail(&row["freshness"]))?;
                        }
                        if !row["installed_return"].is_null() {
                            let producer = &row["installed_return"];
                            writeln!(
                                out,
                                "    Installed return: {}; final stores: {}",
                                detail(&producer["origin"]),
                                detail(&producer["stamps"])
                            )?;
                        }
                        if let Some(premise) = row["stability_premise"].as_str() {
                            writeln!(out, "    Required: {premise}")?;
                        }
                        for key in ["writer_accounting", "fat_pointer"] {
                            if !row[key].is_null() {
                                writeln!(out, "    {key}: {}", detail(&row[key]))?;
                            }
                        }
                        if !row["linked_table"].is_null() {
                            writeln!(out, "    Linked table: {}", detail(&row["linked_table"]))?;
                        }
                        for (key, label) in [
                            ("linked_exports", "Linked export"),
                            ("object_layouts", "Observed layout"),
                            ("function_stack_extents", "Function stack extent"),
                        ] {
                            for evidence in row[key].as_array().into_iter().flatten() {
                                writeln!(out, "    {label}: {}", detail(evidence))?;
                            }
                        }
                        if let Some(scope) = row["registration_assumption"].as_str() {
                            writeln!(out, "    {scope}")?;
                        }
                        if !row["frontier"].is_null() {
                            let key = explanation
                                .encoding
                                .map_or("frontier", |encoding| encoding.label());
                            let frontier = text::Context {
                                contract,
                                ..Default::default()
                            };
                            writeln!(
                                out,
                                "    Frontier: {}",
                                text::Detail(frontier, key, &row["frontier"])
                            )?;
                        }
                        if let Some(missing) = row["missing_premise"].as_str() {
                            writeln!(out, "    Required: {missing}")?;
                        }
                        for reason in rejections() {
                            writeln!(out, "    First rejection: {reason}")?;
                        }
                        if let Some(status) = row["trace_consistency"].as_str() {
                            writeln!(
                                out,
                                "    {}: {status}; trace_truncated: {}; targets: {}; calls: {}; vptrs: {}",
                                ir_index::trace::PROVENANCE,
                                row["trace_truncated"],
                                text::Detail(context, "observed_targets", &row["observed_targets"]),
                                detail(&row["call_samples"]),
                                detail(&row["vptr_samples"])
                            )?;
                            if let Some(verification) = row["verification"].as_object() {
                                writeln!(
                                    out,
                                    "    Static verification: {}",
                                    detail(&row["verification"]["chain"])
                                )?;
                                for verdict in
                                    verification["verdicts"].as_array().into_iter().flatten()
                                {
                                    writeln!(out, "    observed-runtime: {}", detail(verdict))?;
                                }
                            }
                            for issue in row["discrepancies"].as_array().into_iter().flatten() {
                                writeln!(out, "    DISCREPANCY: {}", detail(issue))?;
                            }
                        }
                    }
                    "guarded-return" | "l3-projection" if !row["binding"].is_null() => {
                        writeln!(out, ": {}", detail(row))?;
                    }
                    "l3-projection" => {
                        writeln!(
                            out,
                            ": {} {}: {}",
                            row["projection"],
                            row["decision"],
                            row["reason"].as_str().unwrap_or("unknown")
                        )?;
                        writeln!(
                            out,
                            "    projection: {}",
                            row["projection_contract"].as_str().unwrap_or("unknown")
                        )?;
                        if !row["register_stack_bus_contract"].is_null() {
                            writeln!(
                                out,
                                "    register/stack/bus: {}",
                                row["register_stack_bus_contract"]
                            )?;
                        }
                        if !row["continuation_observation"].is_null() {
                            writeln!(
                                out,
                                "    continuation observation: {}",
                                row["continuation_observation"]
                            )?;
                        }
                        if !row["footprint"].is_null() {
                            writeln!(out, "    footprint: {}", detail(&row["footprint"]))?;
                        }
                    }
                    _ => {
                        writeln!(out, ": {} ({})", row["decision"], row["proof_class"])?;
                        if !row["outer"].is_null() {
                            writeln!(out, "    {}: {}", row["value"], row["outer"])?;
                        }
                        let (projection, scope) = if !row["lifted_cfg"].is_null() {
                            (&row["lifted_cfg"]["property"], "lifted_cfg_only")
                        } else if !row["incomplete"].is_null() {
                            (&row["incomplete"]["facts"], "incomplete, lifted_cfg_only")
                        } else {
                            (row, row["scope"].as_str().unwrap_or("unknown"))
                        };
                        if let Some(origin) = projection["projection_origin"].as_str() {
                            writeln!(out, "    projection: {origin} ({scope})")?;
                            writeln!(
                                out,
                                "    structural refinement: {}; UNSAT refinement: {}",
                                projection["structural_refinement"], projection["unsat_refinement"]
                            )?;
                        }
                        if let Some((tactics_scope, steps)) = &explanation.tactics {
                            writeln!(
                                out,
                                "    Synthesis ({tactics_scope}):{}",
                                claim::explain_steps(steps)
                            )?;
                        }
                        if !row["witnessed_values"].is_null() {
                            writeln!(out, "    replayed values: {}", row["witnessed_values"])?;
                        }
                        if !row["rejected_target"].is_null() {
                            writeln!(
                                out,
                                "    rejected edge to bb{} (PC {})",
                                row["rejected_target"], row["rejected_target_pc"]
                            )?;
                        }
                        writeln!(out, "    site reachability: {}", row["site_reachability"])?;
                        if !row["stopped"].is_null() {
                            writeln!(out, "    stopped: {}", row["stopped"])?;
                        }
                    }
                }
                if !row["receipt"].is_null() {
                    writeln!(out, "    receipt: {}", detail(&row["receipt"]))?;
                }
            }
        }
        writeln!(out, "{}", str_at("note"))
    }
    let result = match format {
        TextFormat::Text => text(out, &report, session.map(|s| &s.header().semantic_contract)),
        TextFormat::Json => {
            // v1's observation PC is an address-only hex string, even on interworking ISAs.
            for row in report.body["observations"]
                .as_array_mut()
                .expect("observation array")
            {
                if let Some(address) = row["pc"][1].as_u64() {
                    row["pc"] = format!("{address:#x}").into();
                }
            }
            ir_index::display::write_address_json(out, &report.body)
                .map_err(std::io::Error::other)
                .and_then(|_| writeln!(out))
        }
    };
    result.map_err(|e| e.to_string())
}
