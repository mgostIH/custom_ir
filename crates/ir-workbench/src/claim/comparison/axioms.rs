use super::*;

type RoSpans = (Vec<(u64, Vec<u8>)>, Vec<(u64, u64)>);

fn collect_ro_spans(image: &AdmittedImage) -> RoSpans {
    let mut all_ro_ranges = Vec::new();
    let mut ro = Vec::new();
    for (base, bytes) in image.numeric().into_spans() {
        if bytes.is_empty() {
            continue;
        }
        let Some(end) = base.checked_add(bytes.len() as u64 - 1) else {
            continue;
        };
        all_ro_ranges.push((base, end));
        if bytes.len() <= 65536 {
            ro.push((base, bytes.to_vec()));
        }
    }
    (ro, all_ro_ranges)
}

/// Only a fresh lift from an admitted image can carry machine scope. Supplied
/// IR may use the SAT comparator directly, never this machine proof boundary.
/// ```compile_fail
/// use ir_workbench::claim::AxiomSubject;
/// fn forge(p: ir_sat::receipt::Program) -> AxiomSubject { p.into() }
/// ```
pub struct AxiomSubject {
    digest: String,
    placement: ir_image::Placement,
    pub(super) readonly: RoSpans,
    // Patched lifts retain decoded extents separately from receipt authority.
    pub(super) active_windows: Vec<(Address, u64)>,
    // Sole authority for re-lifting axiom callees. Never retained on an
    // active-revision snapshot, even if its root bytes match the base.
    originals: Option<Box<(AdmittedImage, Vec<u8>)>>,
    pub(super) program: Program,
    pub(super) mxcsr: bool,
}
impl AxiomSubject {
    pub fn elf(image: AdmittedImage, raw: Vec<u8>, entry: Address) -> Result<Self, String> {
        Self::elf_with_mxcsr(image, raw, entry, false)
    }
    pub fn elf_with_mxcsr(image: AdmittedImage, raw: Vec<u8>, entry: Address, mxcsr: bool) -> Result<Self, String> {
        if !matches!(image.bytes(), ImageBytes::Elf(_)) { return Err("expected ELF image".into()); }
        if image.is_patched() { return Err("axioms require an unmodified ELF image".into()); }
        let policy = if mxcsr { ir_index::MxcsrAssumption::DefaultControlsAtOpSites } else { ir_index::MxcsrAssumption::Checked };
        let mut subject = Self::pinned(&image, Some(&raw), entry, policy)?;
        subject.originals = Some(Box::new((image, raw)));
        Ok(subject)
    }

    /// Lift this exact active image for pinned comparison, without granting
    /// receipt or call-site authority. Only base images accept a source file.
    pub fn pinned(
        image: &AdmittedImage, raw: Option<&[u8]>, entry: Address, policy: ir_index::MxcsrAssumption,
    ) -> Result<Self, String> {
        let mxcsr = policy == ir_index::MxcsrAssumption::DefaultControlsAtOpSites;
        let target = image.target();
        target.pc(entry.context, entry.pc).map_err(|e| e.to_string())?;
        if mxcsr && !matches!(image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_)) {
            return Err("default MXCSR requires an ELF or PE image".into());
        }
        if image.is_patched() && raw.is_some() {
            return Err("patched subjects cannot claim base image bytes".into());
        }
        if matches!(image.bytes(), ImageBytes::N64(_)) && entry.context != arch_common::registers::mips::MIPS {
            return Err("N64 executable mappings admit FR0 only".into());
        }
        let source = receipts::VerifiedSource::verify(image, raw).map_err(|e| e.to_string())?;
        let mut active_windows = Vec::new();
        let program = if !image.is_patched() && !matches!(image.bytes(), ImageBytes::Gba { symbols: None, .. }) {
            // with_originals independently requires base-image authority.
            receipts::with_originals(source, None, policy, |lift| lift(entry)).map_err(|e| e.to_string())?
        } else {
            // Loader edits are not a file-backed receipt mapping. Lift the
            // active bytes without creating machine origins or return metadata.
            let (kind, width) = match image.bytes() {
                ImageBytes::Gba { .. } => (MachineKind::GbaAapcs, Width::B32),
                ImageBytes::N64(_) => (MachineKind::MipsO32N64, Width::B64),
                ImageBytes::Elf(_) => (MachineKind::X86SysVElf64, Width::B64),
                ImageBytes::Pe(_) => (MachineKind::X86Win64Pe32Plus, Width::B64),
            };
            if matches!(image.bytes(), ImageBytes::Gba { .. } | ImageBytes::N64(_)) {
                let decode = |at: Address| {
                    if let ImageBytes::N64(n64) = image.bytes() {
                        return match prepare::code_end(image.executable().ranges(), at) {
                            Some(end) => n64.decode(at, Some(end)),
                            None => Ok(None),
                        };
                    }
                    let pc = target.pc(at.context, at.pc).map_err(|e| e.to_string())?;
                    image.decode(pc).map_err(|e| e.to_string())
                };
                let sites = receipts::windows(entry, receipts::DEFAULT_LIFT_BUDGET, width, decode)?;
                if let ImageBytes::Gba { rom, .. } = image.bytes() && !image.is_patched() {
                    Program::linked(kind, &AAPCS, &Gba, gba_image::ROM, rom, entry, &sites)?
                } else {
                    let mut units = BTreeMap::new();
                    for at in sites {
                        let unit = decode(at)?.ok_or("missing admitted cartridge window")?;
                        let end = at.pc.checked_add(unit.len as u64).ok_or("cartridge window wraps")?;
                        active_windows.push((at, end - 1));
                        units.insert(at, unit);
                    }
                    let body = ir_analysis::view::link_calls(entry, units, image.abi())?;
                    Program::supplied(entry, kind, image.abi(), body)?
                }
            } else {
                let memory = MachineMemory::new(image, None)?;
                let mut request = MachinePreparation::new(&memory, entry);
                request.include_exceptions = true;
                request.mxcsr = mxcsr;
                let active = prepare_machine(image, request).map_err(|e| e.to_string())?;
                active_windows = active.control.windows;
                Program::supplied(entry, kind, image.abi(), active.body.prepared.into_function())?
            }
        };
        Ok(Self {
            digest: image.digest().to_owned(), placement: image.mapping().placement(),
            readonly: collect_ro_spans(image), active_windows, originals: None, program, mxcsr,
        })
    }

    pub(super) fn check_peer(&self, right: &Self, axioms: bool) -> Result<(), String> {
        if self.program.machine() != right.program.machine() || self.program.entry().context != right.program.entry().context {
            return Err("pinned comparison requires the same target, ABI and execution mode".into());
        }
        if self.mxcsr != right.mxcsr {
            return Err("left and right AxiomSubject MXCSR policies must match".into());
        }
        if axioms && (self.originals.is_none() || right.originals.is_none()) {
            return Err("call-site axioms require two authenticated base ELF images".into());
        }
        Ok(())
    }
    pub fn image_digest(&self) -> &str { &self.digest }
    pub fn image_placement(&self) -> ir_image::Placement { self.placement }
    pub fn program(&self) -> &Program { &self.program }
    pub fn assumes_default_mxcsr(&self) -> bool { self.mxcsr }
    pub(super) fn relift(&self, entry: Address) -> Result<Program, String> {
        let (image, raw) = self.originals.as_deref().ok_or("missing authenticated ELF source")?;
        let ImageBytes::Elf(elf) = image.bytes() else { return Err("expected ELF image".into()) };
        let policy = if self.mxcsr { ir_index::MxcsrAssumption::DefaultControlsAtOpSites } else { ir_index::MxcsrAssumption::Checked };
        receipts::x86_program(elf, raw, entry, policy, receipts::DEFAULT_LIFT_BUDGET).map_err(|why| why.to_string())
    }
}

pub(super) fn authenticate_plan(
    root: &Program,
    plan: &SiteAxiomPlan,
    mut relift: impl FnMut(Address) -> Result<Program, String>,
) -> Result<(), String> {
    let mut children = BTreeMap::new();
    for (&entry, supplied) in &plan.callee_bodies {
        let program = relift(entry)?;
        if entry != program.entry() || supplied.as_ref() != program.original().function() {
            return Err(format!("replay callee {entry:?} differs from admitted image"));
        }
        children.insert(entry, program);
    }
    let program = |owner| match owner {
        None => Ok(root),
        Some(entry) => children.get(&entry).ok_or("missing admitted callee owner"),
    };
    for (&(owner, block), &(resume, boundary)) in &plan.call_resumes {
        let caller = program(owner)?;
        if caller.boundary() != Some(boundary)
            || caller.machine_body().and_then(|b| b.calls.get(&block)).is_none_or(|call| call.resume() != resume)
        {
            return Err("replay return evidence differs from admitted call".into());
        }
    }
    for (&(owner, block), site) in &plan.sites {
        plan.check_machine_site(program(owner)?, owner, block)?;
        if let ir_sat::spec::SiteAxiom::ConditionalDispatch { targets, .. } = site {
            for (target, supplied) in targets {
                if plan.callee_bodies.get(target) != Some(supplied) {
                    return Err(format!("dispatch target {target:?} differs from authenticated replay body"));
                }
            }
        }
    }
    Ok(())
}

pub(super) fn describe_plan(plan: &SiteAxiomPlan, side: &str, out: &mut Vec<Value>) -> Result<(), String> {
    let coord = |a: Address| json!({"context": a.context.0, "addr": format!("{:#x}", a.pc)});
    for (&(owner, _), site) in &plan.sites {
        let premise = site.premise();
        let (id, mut desc) = match &plan.premises[&premise] {
            Axiom::Pure(p) => (p.id, json!({"kind":"pure",
                "args":p.arguments.iter().map(|w| w.bits()).collect::<Vec<_>>(),
                "results":p.results.iter().map(|w| w.bits()).collect::<Vec<_>>()})),
            Axiom::Entropy(e) => (e.id, json!({"kind":"entropy", "width":e.width.bits(),
                "coupling":e.coupling,"status":e.status})),
            Axiom::ConditionalDispatch(d) => (d.id, json!({"kind":"conditional_dispatch",
                "targets":d.targets.iter().copied().map(coord).collect::<Vec<_>>()})),
            Axiom::External(_) => return Err("unsupported external call".into()),
        };
        desc["symbol_id"] = json!(arch_common::hex_bytes(id.key().bytes()));
        desc["premise_id"] = json!(arch_common::hex_bytes(premise.key().bytes()));
        desc["side"] = json!(side);
        desc["owner"] = json!(owner.map(coord));
        desc["site"] = coord(site.site());
        out.push(desc);
    }
    Ok(())
}

pub fn compare_axioms(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
) -> Result<Comparison, String> {
    left.check_peer(right, true)?;
    if left.mxcsr || right.mxcsr {
        return Err("call-site axioms do not support default-MXCSR lifting".into());
    }
    let mut bound = std::collections::BTreeSet::new();
    let mut all_descs = Vec::new();
    for (side, subject, plan) in [("left", left, contract.site_axioms.as_deref()), ("right", right, r_plan.as_deref())] {
        let Some(plan) = plan else { continue };
        if plan.sites.is_empty() {
            return Err(format!("{side} SiteAxiomPlan must bind at least one call site"));
        }
        authenticate_plan(subject.program(), plan, |entry| subject.relift(entry))?;
        describe_plan(plan, side, &mut all_descs)?;
        bound.extend(plan.sites.values().map(|site| site.premise()));
    }
    if bound.is_empty() {
        return Ok(unknown_comparison("premises", "conditional comparison requires a bound call premise"));
    }
    match compare_with_axioms(
        left.program().original().function(),
        right.program().original().function(),
        contract,
        r_plan,
        limits,
    )? {
        AxiomVerdict::ProvedConditional { certificate, premises } => {
            if bound != premises {
                return Ok(unknown_comparison("premises", "proof premises differ from bound calls"));
            }
            let premise_ids: Vec<String> = premises
                .iter()
                .map(|p| arch_common::hex_bytes(p.key().bytes()))
                .collect();
            Ok(Comparison::new(
                CompareVerdict::Equivalent,
                json!({
                    "verdict": "Equivalent",
                    "trust": "Conditional", "status":"conditional", "scope":"machine",
                    "premises": "Conditional",
                    "premise_ids": premise_ids,
                    "axioms": all_descs,
                    "certificate": format!("{certificate:?}"),
                }),
            ))
        }
        AxiomVerdict::ReplayedCounterexample(cex) => Ok(Comparison::new(
            CompareVerdict::Divergent,
            json!({
                "verdict": "Divergent", "status":"witnessed", "scope":"original_body_replay",
                "witness_provenance": "ReplayedOriginalBodies",
                "failure_kind": "ReplayedCounterexample",
                "binary_outputs": format!("{:?}", cex.binary_outputs),
                "spec_outputs": format!("{:?}", cex.spec_outputs),
                "axioms": all_descs,
            }),
        )),
        AxiomVerdict::AbstractCountermodel {
            reasons,
            assignments,
            dispatched_target,
        } => Ok(Comparison::new(
            CompareVerdict::Unknown,
            json!({
                "verdict": "Unknown", "status":"unknown", "scope":"machine",
                "witness_provenance": "Abstract",
                "failure_kind": "AbstractCountermodel",
                "reasons": reasons.iter().map(|r| format!("{r:?}")).collect::<Vec<_>>(),
                "assignments": assignments.into_iter().map(|(k, v)| {
                    let text = match v.as_biguint() {
                        Some(u) => format!("0x{u:x}"),
                        None => format!("{:#x}", v.low_u64()),
                    };
                    (k, json!(text))
                }).collect::<serde_json::Map<_, _>>(),
                "dispatched_target": dispatched_target.map(|t| format!("{:#x}", t.pc)),
                "axioms": all_descs,
            }),
        )),
    }
}
