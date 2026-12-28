//! Re-lift every receipt root against the same admitted image and bind the
//! resulting plan to the exact prepared function before sealing the subject.
use super::*;
use arch_common::{Lifted, coord::{ByteSpan, FileOffset, StaticVa, static_to_file}};
use ir_core::ast::Width;
use ir_image::{ImageMapping, elf, pe};
pub use ir_index::MxcsrAssumption;
use ir_sat::receipt::{self, MachineKind, Plan, Program, Refusal};
use std::collections::BTreeSet;
pub const DEFAULT_LIFT_BUDGET: usize = 4096;

mod bindings;
pub use bindings::{DEFAULT_MXCSR, binding_report, binding_rows, hex, node, refusal};

fn fmt_addr(at: Address) -> String {
    format!("{:#x}/ctx{}", at.pc, at.context.0)
}

pub fn elf_decode(
    image: &elf::Executable,
    root: Address,
    at: Address,
    lifter: &dyn Lifter,
) -> Result<Option<Lifted>, String> {
    let end = image.decode_extent(root).map(|length| root.pc.saturating_add(length));
    if end.is_some() && at.pc < root.pc {
        return Ok(None);
    }
    image.decode(at, end, lifter)
}
fn file_slice<'a>(
    raw: &'a [u8],
    mappings: &[ImageMapping],
    entry: Address,
    len: u64,
) -> Result<&'a [u8], String> {
    mappings
        .iter()
        .find_map(|mapping| {
            let section = ByteSpan::new(StaticVa(mapping.guest.pc), mapping.len).ok()?;
            if entry.context != mapping.guest.context || entry.pc.checked_add(len)? > section.end_raw() {
                return None;
            }
            let start = static_to_file(section, FileOffset(mapping.file_offset), StaticVa(entry.pc))?;
            ByteSpan::new(start, len).ok()?.slice(raw)
        })
        .ok_or_else(|| format!("receipt extent is not file-backed executable code at {}", fmt_addr(entry)))
}

fn file_body<'a>(
    raw: &'a [u8],
    mappings: &[ImageMapping],
    entry: Address,
    len: u64,
    loaded: &[u8],
) -> Result<&'a [u8], String> {
    let body = file_slice(raw, mappings, entry, len)?;
    if len == 0 || body != loaded {
        return Err(format!("receipt code does not match the loaded bytes at {}", fmt_addr(entry)));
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
        let mut unit = decode(at)?.ok_or_else(|| format!("unmapped machine window {}", fmt_addr(at)))?;
        if windows.len() == budget {
            return Err(format!("lift window budget exhausted at {}", fmt_addr(at)));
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
/// Resolve an x86-64 SysV ELF64 proof subject from the immutable binary map.
pub fn x86_program(
    image: &elf::Executable,
    raw: &[u8],
    at: Address,
    mxcsr: MxcsrAssumption,
    budget: usize,
) -> Result<Program, Refusal> {
    let len = image.extent(at)
        .ok_or_else(|| Refusal::Invalid(format!("x86-64 entry {} has no executable function extent", fmt_addr(at))))?;
    let mappings = image.mappings();
    let mapping = mappings.iter().find(|m| {
        m.guest.context == at.context && at.pc >= m.guest.pc
            && at.pc.checked_add(len).zip(m.guest.pc.checked_add(m.len))
                .is_some_and(|(end, limit)| end <= limit)
    }).ok_or_else(|| Refusal::Invalid(format!("x86-64 entry {} is not inside a file-backed executable mapping", fmt_addr(at))))?;
    let map_start = mapping.guest.pc;
    let map_end = map_start.checked_add(mapping.len).ok_or(Refusal::MappingMismatch)?;
    let lifter = elf::proof_lifter(mxcsr == MxcsrAssumption::DefaultControlsAtOpSites);
    let mut allowed = vec![(at, at.pc + len)];
    let sites = windows(at, budget, Width::B64, |addr| {
        if addr.context != at.context { return Ok(None); }
        let root = if let Some(&(base, _)) = allowed.iter().find(|&&(base, end)| (base.pc..end).contains(&addr.pc)) {
            base
        } else if addr.pc >= map_start
            && let Some(end) = image.extent(addr).and_then(|n| addr.pc.checked_add(n))
            && end <= map_end
        {
            // Cold splits must have their own authenticated ELF extent in this mapping.
            allowed.push((addr, end));
            addr
        } else {
            return Ok(None);
        };
        ir_image::guard_instruction(
            |len| image.overlaps_unverified_bytes(addr.pc, len),
            || elf_decode(image, root, addr, &lifter),
            |_| Err("instruction overlaps unverified loader bytes".into()),
        )
    }).map_err(Refusal::Invalid)?;
    let (base, bytes) = if allowed.len() == 1 {
        (at.pc, elf_body_bytes(image, raw, &mappings, at, len)?)
    } else {
        let size = usize::try_from(mapping.len).map_err(|_| Refusal::MappingMismatch)?;
        let loaded = image.bytes(map_start).and_then(|b| b.get(..size)).ok_or(Refusal::MappingMismatch)?;
        (map_start, file_body(raw, &mappings, mapping.guest, mapping.len, loaded)?)
    };
    let program = Program::mapped(
        MachineKind::X86SysVElf64, &arch_common::abi::SYSV, &lifter,
        base, (raw, image.base, bytes), at, &sites,
    )?;
    if allowed.len() == 1 { Ok(program) } else { Ok(program.restrict_code(allowed)?) }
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
        check::GuardDischarge::Proved => Evidence::Universal(Property::GuardComplement),
        check::GuardDischarge::Original
        | check::GuardDischarge::ResidualRequired
        | check::GuardDischarge::Unknown => {
            Evidence::Incomplete(Failure::Unsupported(format!("call guard: {}", guard.discharge.as_str())))
        }
    };
    let decision = decide(stmt,"guard_unsat_complement",json!({}),evidence,&control)?;
    let reach = ReachabilityResult::new(SiteReachability::Undetermined,false,None,&control);
    let mut row = record(&decision, &reach);
    row["discharge"] = guard.discharge.as_str().into();
    if control.issue().is_some() && guard.discharge == check::GuardDischarge::Proved {
        row["lifted_cfg"]["discharge"] = guard.discharge.as_str().into();
    }
    row["entry_values"] = guard
        .constants
        .into_iter()
        .map(|v| match v {
            None => Value::Null,
            Some(bits) if bits.width().bits() <= 64 => json!(bits.low_u64()),
            Some(bits) => {
                let hex = bits.as_biguint().map_or_else(
                    || format!("{:x}", bits.low_u64()),
                    |u| u.to_str_radix(16),
                );
                json!(format!("0x{hex}"))
            }
        })
        .collect::<Vec<_>>()
        .into();
    row["zero_possible"] = guard.zero_possible.into();
    row["open_cfg_reason"] = json!(control.issue().map(|issue|issue.to_string()));
    row["proof_scope"] = if control.issue().is_some() {"lifted_cfg_only"} else {"closed_cfg"}.into();
    row["complement"] = if matches!(decision, Decision::Machine(_))
        || matches!(&decision, Decision::Conditional(cond) if cond.premises().all(|p| matches!(p, Premise::DefaultMxcsr)))
    {
        "unreachable"
    } else {
        "original_body"
    }.into();
    Ok(row)
}

fn require_base_image(image: &AdmittedImage) -> Result<(), Refusal> {
    if image.is_patched() {
        return Err(Refusal::Invalid(
            "receipt sessions require an unmodified base image (patched revision rejected)".into(),
        ));
    }
    Ok(())
}

/// A source is verified for exactly one admitted image. Keep the two borrows
/// together so neither can be substituted after the full-file digest check.
#[derive(Clone, Copy)]
pub(crate) struct VerifiedSource<'a> {
    image: &'a AdmittedImage,
    raw: Option<&'a [u8]>,
}

impl<'a> VerifiedSource<'a> {
    pub(super) fn for_receipt(image: &'a AdmittedImage, raw: Option<&'a [u8]>) -> Result<Self, Refusal> {
        require_base_image(image)?;
        Self::verify(image, raw)
    }

    pub(crate) fn verify(image: &'a AdmittedImage, raw: Option<&'a [u8]>) -> Result<Self, Refusal> {
        if let Some(bytes) = raw
            && ir_image::hex_digest(arch_common::image_sha1(bytes)) != image.digest()
        {
            return Err(Refusal::ImageMismatch);
        }
        Ok(Self { image, raw })
    }
}

pub struct Session<'a> {
    source: VerifiedSource<'a>,
    plan: Arc<Plan>,
    mxcsr: MxcsrAssumption,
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

/// Resolve a Win64 PE32+ proof subject from the immutable binary map, preserving
/// file-backed multi-span extents (chained `.pdata` or `.pdata`-less leaf scopes),
/// import-slot admission guards, provenance, ABI, and the selected lifter (`mxcsr` mode).
pub fn pe_program(
    image: &pe::Executable,
    raw: &[u8],
    entry: Address,
    mxcsr: MxcsrAssumption,
    budget: usize,
) -> Result<Program, Refusal> {
    let (map_start, section_bytes) = image
        .executable_backing_slice(entry)
        .ok_or_else(|| Refusal::Invalid(format!("PE32+ entry {} is not inside a file-backed executable mapping", fmt_addr(entry))))?;
    let map_end = map_start.checked_add(section_bytes.len() as u64).ok_or(Refusal::MappingMismatch)?;
    let map_addr = Address { context: entry.context, pc: map_start };
    let mappings = image.mappings();
    // Locate the raw-backed section slice without rejecting unrelated loader-patched
    // slots (e.g. eager IAT or DIR64 fixups) elsewhere in the section; every decoded
    // window is compared byte-for-byte against `raw` below.
    let section_raw = file_slice(raw, &mappings, map_addr, section_bytes.len() as u64)?;
    let owner = image.owner_of(entry);
    if let Some((frag_start, _, owner_va)) = image.range_of(entry) && owner_va != entry.pc {
        return Err(Refusal::Invalid(if owner_va == frag_start {
            format!(
                "PE32+ entry {} lies at an interior offset of .pdata owner {owner_va:#x}",
                fmt_addr(entry),
            )
        } else {
            format!(
                "PE32+ entry {} lies inside a chained .pdata fragment owned by {owner_va:#x}",
                fmt_addr(entry),
            )
        }));
    }
    let lifter = elf::proof_lifter(mxcsr == MxcsrAssumption::DefaultControlsAtOpSites);
    let mut allowed = BTreeSet::<(Address, u64)>::new();
    let sites = windows(entry, budget, Width::B64, |at| {
        if at.context != entry.context || !(map_start..map_end).contains(&at.pc) {
            if let Some((_, _, other_owner)) = image.range_of(at) {
                if owner == Some(other_owner) {
                    return Err(format!(
                        "chained .pdata fragment at {} lies outside the entry's executable section",
                        fmt_addr(at),
                    ));
                }
                return Err(format!(
                    "foreign tail transfer at {} enters .pdata owner {other_owner:#x}",
                    fmt_addr(at),
                ));
            }
            return Ok(None);
        }
        let check_window = |u: &Lifted| -> Result<u64, String> {
            let end = at.pc.checked_add(u.len as u64).ok_or("PE window overflow")?;
            if end > map_end {
                return Err(format!("PE window at {} extends past file-backed section", fmt_addr(at)));
            }
            let off = (at.pc - map_start) as usize;
            let loaded = section_bytes
                .get(off..off + u.len)
                .ok_or_else(|| format!("PE window at {} outside section bytes", fmt_addr(at)))?;
            file_body(raw, &mappings, at, u.len as u64, loaded)?;
            Ok(end)
        };
        if let Some((frag_start, frag_end, actual_owner)) = image.range_of(at) {
            if owner != Some(actual_owner) {
                return Err(format!(
                    "transfer at {} crosses into .pdata owner {actual_owner:#x}",
                    fmt_addr(at),
                ));
            }
            let unit = image.decode_admitted(entry, at, &lifter)?;
            if let Some(u) = &unit {
                let win_end = check_window(u)?;
                let end = frag_end.min(map_end);
                if frag_start >= map_start && frag_start < end && win_end <= end {
                    allowed.insert((Address { context: entry.context, pc: frag_start }, end));
                }
            }
            Ok(unit)
        } else {
            if owner.is_some() {
                return Err(format!(
                    "transfer at {} leaves .pdata owner {:#x}",
                    fmt_addr(at),
                    owner.unwrap_or(entry.pc),
                ));
            }
            let unit = image.decode_admitted(entry, at, &lifter)?;
            if let Some(u) = &unit {
                let end = check_window(u)?;
                if u.len > 0 {
                    allowed.insert((at, end));
                }
            }
            Ok(unit)
        }
    })
    .map_err(Refusal::Invalid)?;
    let single_pdata = owner
        .filter(|&o| o == entry.pc && allowed.len() == 1)
        .and_then(|_| image.extent(entry))
        .and_then(|len| {
            let &(start, end) = allowed.iter().next()?;
            let exact_end = entry.pc.checked_add(len)?;
            (start == entry && end == exact_end && exact_end <= map_end).then_some((entry.pc, exact_end))
        });
    let (base, bytes) = if let Some((start, end)) = single_pdata {
        let off = (start - map_start) as usize;
        let len = (end - start) as usize;
        (start, &section_raw[off..off + len])
    } else {
        (map_start, section_raw)
    };
    let program = Program::mapped(
        MachineKind::X86Win64Pe32Plus,
        &arch_common::abi::WIN64,
        &lifter,
        base,
        (raw, image.base(), bytes),
        entry,
        &sites,
    )?;
    if single_pdata.is_some() {
        Ok(program)
    } else {
        Ok(program.restrict_code(allowed)?)
    }
}

/// Resolve an N64 O32 proof subject from the normalized ROM payload, preserving
/// provenance, ABI, and the strict Vr4300 lifter.
pub fn n64_program(
    n64: &ir_image::n64::Image,
    entry: Address,
    mut code_end: impl FnMut(Address) -> Option<u64>,
    budget: usize,
) -> Result<Program, Refusal> {
    let span = n64.kernel_range();
    let bytes = n64.payload();
    let windows = windows(entry, budget, Width::B64, |at| match code_end(at) {
        Some(end) => n64.decode(at, Some(end)),
        None => Ok(None),
    })?;
    Ok(Program::mapped(
        MachineKind::MipsO32N64,
        &O32,
        &Vr4300,
        span.start,
        (&n64.normalized, span.start, bytes),
        entry,
        &windows,
    )?)
}

fn program(
    image: &AdmittedImage,
    cart: Option<&ExecutableRom<'_, '_>>,
    raw: Option<&[u8]>,
    entry: Address,
    mxcsr: MxcsrAssumption,
    project: Option<&Project>,
) -> Result<Program, Refusal> {
    let raw = || raw.ok_or(Refusal::ImageMismatch);
    let budget = DEFAULT_LIFT_BUDGET;
    match image.bytes() {
        ImageBytes::Gba { .. } => {
            let root = gba_program(cart.ok_or(Refusal::MappingMismatch)?, entry, budget)?;
            let scopes = image.executable().scopes();
            if scopes.binary_search_by_key(&entry.into(), |s| s.0).is_ok() {
                let ir_analysis::receipt::Origin::Machine(body) = root.origin() else {
                    return Err(Refusal::BodyMismatch);
                };
                if body.extents.iter().any(|e| {
                    let Some(past) = e.start.pc.checked_add(e.bytes.get()) else { return true };
                    // Each extent must lie within an authenticated symbol scope of the ELF.
                    !scopes.iter().any(|&(_, start, end)| e.start.pc >= start && past <= end)
                }) {
                    return Err(Refusal::MappingMismatch);
                }
            }
            Ok(root)
        }
        ImageBytes::Elf(image) => x86_program(image, raw()?, entry, mxcsr, budget),
        ImageBytes::Pe(image) => pe_program(image, raw()?, entry, mxcsr, budget),
        ImageBytes::N64(n64) => {
            let code = prepare::effective_code(image, project);
            n64_program(n64, entry, |at| prepare::code_end(&code, at), budget)
        }
    }
}

pub(super) fn with_originals<R>(
    source: VerifiedSource<'_>,
    project: Option<&Project>,
    mxcsr: MxcsrAssumption,
    apply: impl FnOnce(&mut dyn FnMut(Address) -> Result<Program, Refusal>) -> Result<R, Refusal>,
) -> Result<R, Refusal> {
    let VerifiedSource { image, raw } = source;
    // Workspace sources may also describe a patched, non-receipt generation.
    require_base_image(image)?;
    crate::workspace::Identity::image(image).bind(project)?;
    if mxcsr == MxcsrAssumption::DefaultControlsAtOpSites
        && !matches!(image.bytes(), ImageBytes::Elf(_) | ImageBytes::Pe(_))
    {
        return Err(Refusal::Invalid("default MXCSR requires an ELF or PE image".into()));
    }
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
    apply(&mut |entry| admit_program(program(image, cart.as_ref(), raw, entry, mxcsr, project)?, project))
}

impl<'a> Session<'a> {
    pub fn load(
        dir: &Path,
        image: &'a AdmittedImage,
        raw: Option<&'a [u8]>,
        project: Option<&'a Project>,
        mxcsr: MxcsrAssumption,
    ) -> Result<Self, Refusal> {
        Self::load_with_verified_source(dir, VerifiedSource::for_receipt(image, raw)?, project, mxcsr)
    }

    pub(crate) fn load_with_verified_source(
        dir: &Path,
        source: VerifiedSource<'a>,
        project: Option<&'a Project>,
        mxcsr: MxcsrAssumption,
    ) -> Result<Self, Refusal> {
        let plan = with_originals(source, project, mxcsr, |lift| receipt::session(dir, lift))?;
        Ok(Self { source, plan: Arc::new(plan), mxcsr, project })
    }
    pub fn plan(&self) -> &Plan {
        &self.plan
    }
    pub fn assumes_default_mxcsr(&self) -> bool {
        self.mxcsr == MxcsrAssumption::DefaultControlsAtOpSites
    }
    /// Borrow the project manifest that admitted this receipt session, if any.
    pub fn project(&self) -> Option<&'a Project> { self.project }

    /// Verify that `image`, `project`, `mxcsr`, and `frame` match the exact
    /// admitted subject and policy that loaded this receipt session.
    pub fn check_binding(
        &self,
        image: &AdmittedImage,
        project: Option<&Project>,
        mxcsr: MxcsrAssumption,
        frame: FrameContract,
    ) -> Result<(), Refusal> {
        require_base_image(image)?;
        if !std::ptr::eq(image, self.source.image) {
            return Err(Refusal::ImageMismatch);
        }
        if frame != FrameContract::AbiPrivateLocals
            || project.is_some_and(|p| {
                p.manifest.frame_contract() == Some(FrameContract::StrictFlatMemory)
            })
        {
            return Err(Refusal::Invalid(
                "checked guest applications require the ABI-private frame contract".into(),
            ));
        }
        if self.project.map(std::ptr::from_ref) != project.map(std::ptr::from_ref) {
            return Err(Refusal::MappingMismatch);
        }
        if mxcsr != self.mxcsr {
            return Err(Refusal::Invalid("receipt MXCSR policy mismatch".into()));
        }
        Ok(())
    }

    /// Project verified, site-keyed elimination notes for `entry` from this
    /// session's re-checked receipt proof run. Returns empty if `entry` has no
    /// verified receipt, if `telemetry` wasn't a single proved run, if
    /// `caller_fn` does not exactly match the receipt's original IR (e.g.
    /// after `--smt-prune` or under a different view), or if `body_id` mismatches.
    pub fn site_notes(
        &self,
        entry: Address,
        caller_body: &ir_analysis::body::CanonicalBody,
    ) -> Vec<EliminatedSiteNote> {
        use ir_sat::receipt::Admission;
        let Some(admission) = self.plan.receipt(entry) else { return Vec::new(); };
        let Some(program) = self.plan.program(entry) else { return Vec::new(); };
        let Some(telemetry) = self.plan.site_telemetry(entry) else { return Vec::new(); };
        let expected_ir_key = *ir_sat::receipt::ir_key(program.original().function()).bytes();
        let actual_ir_key = *ir_sat::receipt::ir_key(caller_body.function()).bytes();
        if actual_ir_key != expected_ir_key {
            return Vec::new();
        }
        let claim = match admission {
            Admission::Closed(_) => "receipt_closed",
            Admission::Conditional(_) => "receipt_conditional",
        };
        let mut notes = CheckedApplicationProjection::site_receipt_annotations_from_telemetry(
            telemetry,
            actual_ir_key,
            caller_body.id(),
            entry,
            claim,
            ConclusionScope::Machine,
            true,
        );
        Self::attach_premise_tags(admission, &mut notes);
        notes
    }

    /// Project verified elimination notes onto an unpruned canonical display
    /// body. Uses the exact IR-key match when identical; otherwise verifies that
    /// canonicalizing the receipt's admitted `machine_original()` under
    /// `CANONICAL` and this session's admitted readonly view (matched-cartridge
    /// spans for GBA, `image.numeric()` for ELF/PE, restricted by `project` if
    /// any) yields the exact `caller_body` IR key, and requires a strict 1-to-1
    /// bijection of every `(source_pc, direct_target)` call site before
    /// remapping `call_block`.
    pub fn site_notes_canonical(
        &self,
        entry: Address,
        caller_body: &ir_analysis::body::CanonicalBody,
        project: Option<&ir_analysis::project::Project>,
    ) -> Vec<EliminatedSiteNote> {
        use ir_core::{
            ast::{BlockId, Operand, Term},
            provenance::Site,
        };
        use ir_sat::receipt::Admission;
        use std::collections::BTreeMap;
        let Some(admission) = self.plan.receipt(entry) else { return Vec::new(); };
        let Some(program) = self.plan.program(entry) else { return Vec::new(); };
        let Some(telemetry) = self.plan.site_telemetry(entry) else { return Vec::new(); };
        let expected_ir_key = *ir_sat::receipt::ir_key(program.original().function()).bytes();
        let actual_ir_key = *ir_sat::receipt::ir_key(caller_body.function()).bytes();
        if actual_ir_key == expected_ir_key {
            return self.site_notes(entry, caller_body);
        }
        let Some(orig_body) = program.machine_original() else { return Vec::new(); };
        let numeric;
        let gba_elf;
        let gba_cart;
        let base_spans: &[(u64, &[u8])] = match self.source.image.bytes() {
            ImageBytes::Elf(_) | ImageBytes::Pe(_) => {
                numeric = self.source.image.numeric();
                numeric.spans()
            }
            ImageBytes::Gba { rom, symbols: Some(symbols) } => {
                let Ok(parsed) = gba_image::parse_elf(symbols) else { return Vec::new(); };
                gba_elf = parsed;
                let Ok(cart) = ExecutableRom::new(&gba_elf, rom) else { return Vec::new(); };
                gba_cart = cart;
                gba_cart.readonly()
            }
            ImageBytes::Gba { symbols: None, .. } | ImageBytes::N64(_) => {
                return Vec::new();
            }
        };
        let spans = match project {
            Some(project) => {
                let Ok(binding) = crate::workspace::Identity::image(self.source.image).bind(Some(project)) else {
                    return Vec::new();
                };
                binding.readonly(base_spans).into_owned()
            }
            None => base_spans.to_vec(),
        };
        let Ok(readonly) = ir_passes::ReadOnlyImage::new(&spans) else {
            return Vec::new();
        };
        let Ok(verified_orig) = ir_passes::VerifiedBody::canonical(
            orig_body.function().clone(),
            orig_body.provenance().clone(),
        ) else {
            return Vec::new();
        };
        let Ok(expected_canonical) = ir_passes::canonicalize(verified_orig, &readonly) else {
            return Vec::new();
        };
        if *ir_sat::receipt::ir_key(expected_canonical.transformed.body.function()).bytes() != actual_ir_key {
            return Vec::new();
        }
        type CallKey = (Address, Option<u64>);
        type CallMaps = (BTreeMap<BlockId, CallKey>, BTreeMap<CallKey, BlockId>);
        let call_map = |function: &ir_core::ast::Function, prov: &ir_core::provenance::Provenance| -> Option<CallMaps> {
            let mut by_block = BTreeMap::new();
            let mut by_key = BTreeMap::new();
            for (i, block) in function.blocks.iter().enumerate() {
                let Term::Call { target, .. } = &block.term else { continue };
                let id = BlockId(i as u32);
                let bundle = prov.get(&Site::Term(id))?;
                let first = bundle.first()?.address;
                if bundle.iter().any(|s| s.address != first) {
                    return None;
                }
                let direct = match target {
                    Operand::Imm(imm) if imm.width().bits() <= 64 => Some(imm.low_u64()),
                    Operand::Imm(_) | Operand::Value(_) => None,
                };
                let key = (first, direct);
                if by_key.insert(key, id).is_some() {
                    return None;
                }
                by_block.insert(id, key);
            }
            Some((by_block, by_key))
        };
        let Some((raw_by_block, raw_by_key)) = call_map(orig_body.function(), orig_body.provenance()) else { return Vec::new(); };
        let Some((_, disp_by_key)) = call_map(caller_body.function(), caller_body.provenance()) else { return Vec::new(); };
        if raw_by_key.len() != disp_by_key.len() || !raw_by_key.keys().all(|k| disp_by_key.contains_key(k)) {
            return Vec::new();
        }
        let claim = match admission {
            Admission::Closed(_) => "receipt_closed",
            Admission::Conditional(_) => "receipt_conditional",
        };
        let mut notes = CheckedApplicationProjection::site_receipt_annotations_from_telemetry(
            telemetry,
            expected_ir_key,
            caller_body.id(),
            entry,
            claim,
            ConclusionScope::Machine,
            true,
        );
        for note in &mut notes {
            let Some(key) = raw_by_block.get(&note.call_block) else { return Vec::new(); };
            let Some(&mapped) = disp_by_key.get(key) else { return Vec::new(); };
            note.call_block = mapped;
        }
        Self::attach_premise_tags(admission, &mut notes);
        notes
    }

    fn attach_premise_tags(admission: &ir_sat::receipt::Admission, notes: &mut [EliminatedSiteNote]) {
        use ir_sat::receipt::Admission;
        if let Admission::Conditional(cond) = admission {
            let premise_tags: Vec<String> = cond
                .evidence()
                .premises()
                .iter()
                .map(|p| {
                    let mut s = String::from("premise:");
                    for b in &p.key().bytes()[..6] {
                        use std::fmt::Write;
                        let _ = write!(s, "{b:02x}");
                    }
                    s
                })
                .collect();
            for note in notes {
                for tag in &premise_tags {
                    if !note.premises.contains(tag) {
                        note.premises.push(tag.clone());
                    }
                }
                note.premises.sort();
            }
        }
    }

    fn root(&self, image: &AdmittedImage, entry: Address) -> Result<Program, Refusal> {
        if !std::ptr::eq(image, self.source.image) {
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
        admit_program(program(image, cart.as_ref(), self.source.raw, entry, self.mxcsr, self.project)?, self.project)
    }
    pub fn ram(
        &self,
        image: &AdmittedImage,
        entry: Address,
        host: receipt::RamHost<'_>,
    ) -> Result<super::comparison::Originals, Refusal> {
        let root = self.root(image, entry)?;
        let calls = self.plan.ram_calls(&root, host)?;
        if calls.decisions().next().is_none() {
            return Err(Refusal::UnresolvedTarget);
        }
        calls.check_call_coverage()?;
        Ok(super::comparison::Originals::new(calls, self.assumes_default_mxcsr()))
    }
    pub(super) fn bind(
        &self,
        image: &AdmittedImage,
        project: Option<&Project>,
        subject: &mut SubjectData<'_>,
        control: &mut ControlInventory,
        mxcsr: MxcsrAssumption,
        aligned: bool,
    ) -> Result<(), Refusal> {
        // Every nested body was admitted at session load. A different project
        // could widen its code permissions even when the root bytes match.
        self.check_binding(image, project, mxcsr, FrameContract::AbiPrivateLocals)?;
        let entry = subject.entry.ok_or(Refusal::BodyMismatch)?;
        let root = self.root(image, entry)?;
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
        subject.provenance = body.provenance.clone();
        subject.trampolines.clear();
        Ok(())
    }
}
