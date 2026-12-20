//! Re-lift every receipt root against the same admitted image and bind the
//! resulting plan to the exact prepared function before sealing the subject.
use super::*;
use arch_common::Lifted;
use ir_core::ast::Width;
use ir_image::{ImageMapping, elf, pe};
use ir_sat::receipt::{self, MachineKind, Plan, Program, Refusal};
use std::collections::BTreeSet;
pub fn elf_decode(
    image: &elf::Executable,
    root: Address,
    at: Address,
    lifter: &dyn Lifter,
) -> Result<Option<Lifted>, String> {
    let end = image.extent(root).map(|length| root.pc.saturating_add(length));
    if end.is_some() && at.pc < root.pc {
        return Ok(None);
    }
    image.decode(at, end, lifter)
}
fn file_body<'a>(
    raw: &'a [u8],
    mappings: &[ImageMapping],
    entry: Address,
    len: u64,
    loaded: &[u8],
) -> Result<&'a [u8], String> {
    let body = mappings
        .iter()
        .find_map(|mapping| {
            let offset = entry.pc.checked_sub(mapping.guest.pc)?;
            if entry.context != mapping.guest.context || offset.checked_add(len)? > mapping.len {
                return None;
            }
            let begin = usize::try_from(mapping.file_offset.checked_add(offset)?).ok()?;
            raw.get(begin..begin.checked_add(usize::try_from(len).ok()?)?)
        })
        .ok_or_else(|| format!("receipt extent is not file-backed executable code at {entry:?}"))?;
    if len == 0 || body != loaded {
        return Err(format!("receipt code does not match the loaded bytes at {entry:?}"));
    }
    Ok(body)
}

pub fn elf_body_bytes<'a>(
    image: &elf::Executable,
    raw: &'a [u8],
    mappings: &[ImageMapping],
    entry: Address,
    len: u64,
) -> Result<&'a [u8], String> {
    if image.extent(entry) != Some(len) {
        return Err(format!("receipt extent differs from the ELF function at {entry:?}"));
    }
    let actual = image
        .bytes(entry.pc)
        .and_then(|bytes| bytes.get(..usize::try_from(len).ok()?))
        .ok_or_else(|| format!("receipt extent is not mapped at {entry:?}"))?;
    file_body(raw, mappings, entry, len, actual)
}

pub fn pe_body_bytes<'a>(
    image: &pe::Executable,
    raw: &'a [u8],
    mappings: &[ImageMapping],
    entry: Address,
    len: u64,
) -> Result<&'a [u8], String> {
    if image.extent(entry) != Some(len) {
        return Err(format!("receipt extent differs from the PE function at {entry:?}"));
    }
    let actual = image
        .code_bytes(entry, len)
        .ok_or_else(|| format!("receipt extent is not executable at {entry:?}"))?;
    file_body(raw, mappings, entry, len, actual)
}
pub fn windows(
    entry: Address,
    budget: usize,
    width: Width,
    mut decode: impl FnMut(Address) -> Result<Option<arch_common::Lifted>, String>,
) -> Result<Vec<Address>, String> {
    let mut pending = VecDeque::from([entry]);
    let mut seen = BTreeSet::from([entry]);
    let mut windows = Vec::new();
    while let Some(at) = pending.pop_front() {
        let mut unit = decode(at)?.ok_or_else(|| format!("unmapped machine window {at:?}"))?;
        if windows.len() == budget {
            return Err(format!("lift window budget exhausted at {at:?}"));
        }
        ir_analysis::view::attach_call(&mut unit, width)?;
        for (_, next) in ir_passes::cfg::window_exits(at, &unit)?.1 {
            if seen.insert(next) {
                pending.push_back(next);
            }
        }
        windows.push(at);
    }
    Ok(windows)
}
/// Resolve a proof subject from the current paired ROM, preserving machine
/// calls and provenance for clients that bind cuts to ELF addresses.
pub fn gba_program(cart: &ExecutableRom<'_, '_>, at: Address, budget: usize) -> Result<Program, Refusal> {
    let code = ExecutableMap::new(cart.image_bytes(), cart.code_windows())?;
    let sites = windows(at, budget, Width::B32, |addr| code.decode(addr, &arch_gba::Gba))?;
    Ok(Program::linked(
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &arch_gba::Gba,
        gba_image::ROM,
        cart.image_bytes(),
        at,
        &sites,
    )?
    .restrict_code(cart.code_ranges())?)
}
/// Local discharge describes the guard on the lifted continuation. Only
/// closed control can rule out the complement on all machine executions.
pub fn guard_report(subject: &MachineSubject<'_>, limits: QueryLimits<'_>, block: BlockId) -> Result<Value, String> {
    let scope = limits.scope(subject)?;
    let guard = check::call_guard(&scope, block)?;
    let control = assess_control(subject);
    let stmt = BoundStatement::bind(
        Subject::Machine(subject), format!("call guard bb{}", block.0),
        vec![Site::Term(block)], Property::GuardComplement, limits.ranges,
    );
    let evidence = match guard.discharge {
        "proved" => Evidence::Universal(Property::GuardComplement),
        _ => Evidence::Incomplete(Failure::Unsupported(format!("call guard: {}",guard.discharge))),
    };
    let decision = decide(stmt,"guard_unsat_complement",json!({}),evidence,&control)?;
    let reach = ReachabilityResult::new(SiteReachability::Undetermined,false,None,&control);
    let mut row = record(&decision,&reach,true);
    row["discharge"] = guard.discharge.into();
    row["entry_values"] = guard.constants.into();
    row["zero_possible"] = guard.zero_possible.into();
    row["open_cfg_reason"] = json!(control.issue().map(|issue|issue.to_string()));
    row["proof_scope"] = if control.issue().is_some() {"lifted_cfg_only"} else {"closed_cfg"}.into();
    row["complement"] = if matches!(decision,Decision::Machine(_)) {"unreachable"} else {"original_body"}.into();
    Ok(row)
}

pub struct Session<'a> {
    image: &'a AdmittedImage,
    plan: Arc<Plan>,
    raw: Option<&'a [u8]>,
    project: Option<&'a Project>,
}
// A v1 reference may narrow, never enlarge, the original executable mapping.
fn admit_program(program: Program, project: Option<&Project>) -> Result<Program, Refusal> {
    if let Some(project) = project {
        let ir_analysis::receipt::Origin::Machine(body) = program.origin() else {
            return Err(Refusal::BodyMismatch);
        };
        if project.contracts.contains_key(&body.entry) {
            return Err(Refusal::Invalid("a declared body shadows this receipt subject".into()));
        }
        if !project.manifest.code.is_empty()
            && body
                .extents
                .iter()
                .any(|e| !project.admits_code(e.start, e.bytes.get()))
        {
            return Err(Refusal::MappingMismatch);
        }
    }
    Ok(program)
}

fn program(
    image: &AdmittedImage,
    cart: Option<&ExecutableRom<'_, '_>>,
    raw: Option<&[u8]>,
    entry: Address,
    mxcsr: bool,
) -> Result<Program, Refusal> {
    let raw = || raw.ok_or(Refusal::ImageMismatch);
    let budget = 4096;
    let result = match image.bytes() {
        ImageBytes::Gba { .. } => return gba_program(cart.ok_or(Refusal::MappingMismatch)?, entry, budget),
        ImageBytes::Elf(image) => {
            let raw = raw()?;
            let len = image.extent(entry).ok_or(Refusal::MappingMismatch)?;
            let bytes = elf_body_bytes(image, raw, &image.mappings(), entry, len)?;
            let lifter = ir_image::elf::analysis_lifter(mxcsr);
            let windows = windows(entry, budget, Width::B64, |at| elf_decode(image, entry, at, &lifter))?;
            Program::mapped(
                MachineKind::X86SysVElf64,
                &arch_common::abi::SYSV,
                &lifter,
                entry.pc,
                (raw, image.base, bytes),
                entry,
                &windows,
            )
        }
        ImageBytes::Pe(image) => {
            let raw = raw()?;
            let len = image.extent(entry).ok_or(Refusal::MappingMismatch)?;
            let bytes = pe_body_bytes(image, raw, &image.mappings(), entry, len)?;
            let lifter = ir_image::pe::analysis_lifter(mxcsr);
            let windows = windows(entry, budget, Width::B64, |at| image.decode_scoped(entry, at, &lifter))?;
            Program::mapped(
                MachineKind::X86Win64Pe32Plus,
                &arch_common::abi::WIN64,
                &lifter,
                entry.pc,
                (raw, image.base, bytes),
                entry,
                &windows,
            )
        }
        ImageBytes::N64(image) => {
            let span = image.kernel_range();
            let bytes = image.payload();
            let windows = windows(entry, budget, Width::B64, |at| image.decode(at, None))?;
            Program::mapped(
                MachineKind::MipsO32N64,
                &O32,
                &Vr4300,
                span.start,
                (&image.normalized, span.start, bytes),
                entry,
                &windows,
            )
        }
    };
    Ok(result?)
}

impl<'a> Session<'a> {
    pub fn load(
        dir: &Path,
        image: &'a AdmittedImage,
        raw: Option<&'a [u8]>,
        project: Option<&'a Project>,
    ) -> Result<Self, Refusal> {
        if project.is_some_and(|p| p.manifest.frame_contract() == Some(FrameContract::StrictFlatMemory)) {
            return Err(Refusal::Invalid(
                "checked guest applications require the ABI-private frame contract".into(),
            ));
        }
        let elf;
        let cart = if let ImageBytes::Gba {
            rom,
            symbols: Some(symbols),
        } = image.bytes()
        {
            elf = gba_image::parse_elf(symbols)?;
            Some(ExecutableRom::new(&elf, rom)?)
        } else {
            None
        };
        let plan = receipt::session(dir, |entry| {
            admit_program(program(image, cart.as_ref(), raw, entry, false)?, project)
        })?;
        Ok(Self {
            image,
            plan: Arc::new(plan),
            raw,
            project,
        })
    }
    pub fn plan(&self) -> &Plan {
        &self.plan
    }
    fn root(&self, image: &AdmittedImage, entry: Address, mxcsr: bool) -> Result<Program, Refusal> {
        if !std::ptr::eq(image, self.image) {
            return Err(Refusal::ImageMismatch);
        }
        let elf;
        let cart = if let ImageBytes::Gba {
            rom,
            symbols: Some(symbols),
        } = image.bytes()
        {
            elf = gba_image::parse_elf(symbols)?;
            Some(ExecutableRom::new(&elf, rom)?)
        } else {
            None
        };
        admit_program(program(image, cart.as_ref(), self.raw, entry, mxcsr)?, self.project)
    }
    pub fn ram(
        &self,
        image: &AdmittedImage,
        entry: Address,
        host: receipt::RamHost<'_>,
    ) -> Result<super::comparison::Originals, Refusal> {
        let root = self.root(image, entry, false)?;
        let calls = self.plan.ram_calls(&root, host)?;
        if calls.decisions().next().is_none() {
            return Err(Refusal::UnresolvedTarget);
        }
        calls.check_call_coverage()?;
        Ok(super::comparison::Originals(calls))
    }
    pub(super) fn bind(
        &self,
        image: &AdmittedImage,
        subject: &mut SubjectData<'_>,
        control: &mut ControlInventory,
        mxcsr: bool,
        aligned: bool,
    ) -> Result<(), Refusal> {
        let entry = subject.entry.ok_or(Refusal::BodyMismatch)?;
        let root = self.root(image, entry, mxcsr)?;
        let body = root.machine_body().ok_or(Refusal::BodyMismatch)?;
        let abi = match root.machine() {
            MachineKind::GbaAapcs => &AAPCS,
            MachineKind::X86SysVElf64 => &arch_common::abi::SYSV,
            MachineKind::X86Win64Pe32Plus => &arch_common::abi::WIN64,
            MachineKind::MipsO32N64 => &O32,
        };
        let (prepared, calls) = self.plan.path_subject(&root, subject.prepared.readonly(), abi)?;
        if calls.sites().next().is_none() {
            return Ok(());
        }
        if aligned {
            return Err(Refusal::Invalid(
                "checked applications do not discharge nested load alignment".into(),
            ));
        }
        let ir_analysis::receipt::Origin::Machine(mapped) = root.origin() else {
            return Err(Refusal::BodyMismatch);
        };
        control.windows.extend(
            mapped
                .extents
                .iter()
                .map(|e| (e.start, e.start.pc.saturating_add(e.bytes.get() - 1))),
        );
        subject.calls = Some(calls);
        subject.prepared = prepared;
        subject.provenance.clone_from(&body.provenance);
        subject.trampolines.clear();
        Ok(())
    }
}
