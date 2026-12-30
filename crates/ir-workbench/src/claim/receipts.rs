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
    let Some(len) = image.extent(at) else {
        return stripped_x86_program(image, raw, at, mxcsr, budget);
    };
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

/// Fence the loader's structural ranges as well as the original file's
/// header aliases and page conflicts, even without ELF sections.
fn stripped_elf_barriers(raw: &[u8], image: &elf::Executable, map: &ImageMapping) -> Result<Vec<(u64, u64)>, Refusal> {
    use ir_analysis::{elf::{PN_XNUM, layout}, geometry::{PAGE_SIZE, u16_at, u32_at, u64_at}};

    let base = image.base;
    let layout = layout(raw, base)?;
    let start = map.guest.pc;
    let limit = start.checked_add(map.len).ok_or(Refusal::MappingMismatch)?;
    let mut barriers = Vec::new();
    let mut exclude = |lo: u64, hi: u64| {
        if lo < hi && lo < limit && start < hi {
            barriers.push((lo, hi));
        }
    };
    for (lo, hi) in image.structural_spans().ok_or(Refusal::MappingMismatch)? {
        exclude(lo, hi);
    }
    // Loads are sorted, nonempty and byte-disjoint. Only adjacent loads
    // can share a boundary page; even a non-X or BSS load can replace it.
    for pair in layout.loads.windows(2) {
        let page = pair[1].vaddr & !(PAGE_SIZE - 1);
        if pair[0].geometry.end_raw() > page {
            exclude(page, page.saturating_add(PAGE_SIZE));
        }
    }

    // layout validated the ELF64 header, 56-byte phdrs and any PN_XNUM count.
    let file_va = |off: u64| start + off.saturating_sub(map.file_offset).min(map.len);
    let phoff = u64_at(raw, 32);
    let shoff = u64_at(raw, 40);
    let phnum = match u16_at(raw, 56) {
        PN_XNUM => u64::from(u32_at(raw, shoff as usize + 44)),
        n => u64::from(n),
    };
    let phend = phoff + phnum * 56;
    exclude(start, file_va(u64::from(u16_at(raw, 52)).max(64)));
    exclude(file_va(phoff), file_va(phend));
    if shoff != 0 {
        let sh0 = raw.get(shoff as usize..).and_then(|b| b.get(..64)).ok_or(Refusal::MappingMismatch)?;
        let count = match u16_at(raw, 60) {
            0 => u64_at(sh0, 32),
            n => u64::from(n),
        };
        exclude(file_va(shoff), file_va(shoff.saturating_add(count.saturating_mul(64))));
    }
    for ph in raw[phoff as usize..phend as usize].as_chunks::<56>().0 {
        if matches!(u32_at(ph, 0), 3 | 0x6474_e550) { // PT_INTERP, PT_GNU_EH_FRAME
            let off = u64_at(ph, 8);
            exclude(file_va(off), file_va(off.saturating_add(u64_at(ph, 32))));
            let addr = base.checked_add(u64_at(ph, 16)).ok_or(Refusal::MappingMismatch)?;
            exclude(addr, addr.saturating_add(u64_at(ph, 40)));
        }
    }

    if let Some(span) = layout.dynamic {
        // Check original dynamic pointers independently of relocated bytes.
        // Zero size tags denote tables whose bounds the loader derives.
        const TABLES: &[(u64, u64)] = &[
            (7, 8), (23, 2), (36, 35), // RELA, JMPREL, RELR and their sizes
            (5, 10), (25, 27), (26, 28), (32, 33), // STRTAB, INIT/FINI/PREINIT_ARRAY
            (4, 0), (6, 0), (0x6fff_fef5, 0), // HASH, SYMTAB, GNU_HASH
        ];
        let table = layout.loads.iter()
            .find_map(|s| s.geometry.contains_backed_slice(span.start(), span.len()))
            .and_then(|off| ByteSpan::new(off, span.len()).ok()?.slice(raw))
            .ok_or(Refusal::MappingMismatch)?;
        let mut tags = std::collections::BTreeMap::new();
        for item in table.as_chunks::<16>().0 {
            let tag = u64_at(item, 0);
            if tag == 0 { break; }
            if TABLES.iter().any(|&(ptr, size)| tag == ptr || tag == size)
                && tags.insert(tag, u64_at(item, 8)).is_some()
            {
                return Err(Refusal::MappingMismatch);
            }
        }
        for &(ptr, size) in TABLES {
            let Some(&value) = tags.get(&ptr) else { continue };
            let addr = base.checked_add(value).ok_or(Refusal::MappingMismatch)?;
            if size == 0 {
                if !image.has_bounded_dynamic_table(ptr, addr) {
                    return Err(Refusal::MappingMismatch);
                }
                continue;
            }
            let end = match tags.get(&size) {
                Some(&len) => addr.checked_add(len).ok_or(Refusal::MappingMismatch)?,
                None => layout.loads.iter().find(|s| (s.vaddr..s.geometry.end_raw()).contains(&addr))
                    .ok_or(Refusal::MappingMismatch)?.geometry.end_raw(),
            };
            exclude(addr, end);
        }
    }
    // Many FDEs may share one CIE. Merge once for binary-search window checks.
    barriers.sort_unstable();
    barriers.dedup_by(|next, prev| {
        if next.0 > prev.1 { return false; }
        prev.1 = prev.1.max(next.1);
        true
    });
    Ok(barriers)
}

/// Without a symbol or FDE, only e_entry and direct callees reached from it
/// are authenticated roots. Rebuild the same reachable permission union for
/// every root; the selected body's extents never include its callees.
fn stripped_x86_program(
    image: &elf::Executable,
    raw: &[u8],
    requested: Address,
    mxcsr: MxcsrAssumption,
    budget: usize,
) -> Result<Program, Refusal> {
    use arch_common::registers::x86::LONG;
    use ir_core::ast::{Operand, Term};
    use std::collections::BTreeMap;

    if ir_image::hex_digest(arch_common::image_sha1(raw)) != image.digest {
        return Err(Refusal::ImageMismatch);
    }
    let entry = raw.get(24..32).and_then(|b| b.try_into().ok())
        .map(u64::from_le_bytes).and_then(|pc| image.base.checked_add(pc));
    if image.entry.context != LONG || entry != Some(image.entry.pc) || requested.context != LONG {
        return Err(Refusal::MappingMismatch);
    }
    let mappings = image.mappings();
    let mapping = mappings.iter().find(|m| {
        m.guest.context == LONG && image.entry.pc.checked_sub(m.guest.pc).is_some_and(|off| off < m.len)
    }).ok_or(Refusal::MappingMismatch)?;
    let start = mapping.guest.pc;
    let limit = start.checked_add(mapping.len).ok_or(Refusal::MappingMismatch)?;
    if !(start..limit).contains(&requested.pc) {
        return Err(Refusal::MappingMismatch);
    }
    let backing = file_slice(raw, &mappings, mapping.guest, mapping.len)?;
    let barriers = stripped_elf_barriers(raw, image, mapping)?;
    let lifter = elf::proof_lifter(mxcsr == MxcsrAssumption::DefaultControlsAtOpSites);
    let known = image.decode_scopes();
    let mut pending = VecDeque::from([image.entry]);
    let mut roots = BTreeSet::from([image.entry]);
    let mut admitted = BTreeMap::<Address, u64>::new();
    let mut selected = None;

    while let Some(root) = pending.pop_front() {
        let sites = windows(root, budget - admitted.len(), Width::B64, |at| {
            if at.context != LONG || !(start..limit).contains(&at.pc) {
                return Ok(None);
            }
            // The mapping bounds the fetch, not the function. Guard both the
            // first byte and the actual instruction, not the entire lookahead.
            let forbidden = |len: usize| {
                let Some(end) = at.pc.checked_add(len as u64) else { return true };
                let overlaps = |ranges: &[(u64, u64)]| {
                    ranges.get(ranges.partition_point(|&(_, hi)| hi <= at.pc))
                        .is_some_and(|&(lo, _)| lo < end)
                };
                end > limit || !image.immutable_bytes(at.pc, len)
                    || image.overlaps_unverified_bytes(at.pc, len)
                    || overlaps(image.relocation_spans()) || overlaps(image.data_ranges())
                    || overlaps(&barriers)
                    || (at.pc..end).any(|pc| image.linkage_stub(pc))
                    || known.iter().any(|&(_, lo, hi)| lo < end && at.pc < hi)
            };
            let Some(unit) = ir_image::guard_instruction(
                forbidden,
                || image.decode(at, Some(limit.min(at.pc.saturating_add(15))), &lifter),
                |_| Err(format!("unverified or foreign ELF window at {}", fmt_addr(at))),
            )? else { return Ok(None) };
            let end = at.pc.checked_add(unit.len as u64).ok_or("ELF window overflow")?;
            let past = Address { pc: end, ..at };
            // Reject overlapping instruction streams and shared ownership of
            // the same instruction (e.g. a call into its own continuation).
            if admitted.range(..past).next_back().is_some_and(|(_, &hi)| hi > at.pc)
                || image.functions.range(at..past).any(|(&owner, _)| owner != root)
                || image.unwind.range(at.pc..end).any(|(&owner, _)| owner != root.pc)
            {
                return Err(format!("conflicting ELF window ownership at {}", fmt_addr(at)));
            }
            let loaded = image.bytes(at.pc).and_then(|b| b.get(..unit.len)).ok_or("truncated ELF window")?;
            let bytes = file_body(raw, std::slice::from_ref(mapping), at, unit.len as u64, loaded)?;
            if unit.facts.traps.values().any(|t| *t != arch_common::TrapClass::Architectural) {
                return Err(format!("unsupported ELF instruction at {}", fmt_addr(at)));
            }
            // window_exits follows constant edges only. A computed jump must
            // not silently become a leaf; an actual ordinary RET is the one
            // permitted dynamic exit. Calls keep their original resume edge.
            if !lifter.is_ordinary_near_return(bytes) && unit.function.blocks.iter().any(|bb| {
                matches!(bb.term, Term::IndirectJump { target: Operand::Value(_), .. }
                    | Term::IndirectJump { context: Operand::Value(_), .. })
            }) {
                return Err(format!("unresolved ELF transfer at {}", fmt_addr(at)));
            }
            if unit.exits.call_site().is_some() {
                let call = unit.exits.direct_call().ok_or("unresolved ELF call")?;
                if roots.insert(call.target) {
                    pending.push_back(call.target);
                }
            }
            admitted.insert(at, end);
            Ok(Some(unit))
        })?;
        if root == requested {
            selected = Some(sites);
        }
    }

    let sites = selected.ok_or(Refusal::UnresolvedTarget)?;
    let program = Program::mapped(
        MachineKind::X86SysVElf64, &arch_common::abi::SYSV, &lifter,
        start, (raw, image.base, backing), requested, &sites,
    )?;
    Ok(program.restrict_code(admitted)?)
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

#[cfg(test)]
mod stripped_elf_tests {
    use super::*;
    use arch_common::registers::x86::LONG;
    use ir_analysis::receipt::Origin;
    use ir_core::ast::ContextId;

    const TEXT: u64 = 0x401000;
    const FILE: usize = 0x1000;

    fn at(offset: u64) -> Address {
        Address { context: LONG, pc: TEXT + offset }
    }

    fn put(raw: &mut [u8], offset: usize, value: u64) {
        raw[offset..offset + 8].copy_from_slice(&value.to_le_bytes());
    }

    // Sectionless ET_EXEC with one RX load and a non-file-backed tail.
    fn stripped(code: &[u8]) -> Vec<u8> {
        let mut raw = vec![0; FILE + code.len()];
        raw[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        raw[16..24].copy_from_slice(&[2, 0, 62, 0, 1, 0, 0, 0]);
        put(&mut raw, 24, TEXT);
        put(&mut raw, 32, 64);
        raw[52..60].copy_from_slice(&[64, 0, 56, 0, 1, 0, 64, 0]);
        raw[64] = 1;
        raw[68] = 5;
        put(&mut raw, 72, FILE as u64);
        put(&mut raw, 80, TEXT);
        put(&mut raw, 88, TEXT);
        put(&mut raw, 96, code.len() as u64);
        put(&mut raw, 104, code.len() as u64 + 64);
        put(&mut raw, 112, 0x1000);
        raw[FILE..].copy_from_slice(code);
        raw
    }

    fn second_header(raw: &mut [u8], kind: u32, flags: u8, offset: u64, address: u64, len: u64) {
        raw[56] = 2;
        raw[120..124].copy_from_slice(&kind.to_le_bytes());
        raw[124] = flags;
        put(raw, 128, offset);
        put(raw, 136, address);
        put(raw, 152, len);
        put(raw, 160, len);
        put(raw, 168, if kind == 1 { 0x1000 } else { 8 });
    }

    fn lift(image: &elf::Executable, raw: &[u8], entry: Address) -> Result<Program, Refusal> {
        x86_program(image, raw, entry, MxcsrAssumption::Checked, 32)
    }

    fn extents(program: &Program) -> Vec<(u64, u64)> {
        let Origin::Machine(body) = program.origin() else { panic!("expected machine subject") };
        assert_eq!(body.policy, arch_x86::AnalysisView::LOSSLESS.x86_policy());
        body.extents.iter().map(|e| (e.start.pc - TEXT, e.bytes.get())).collect()
    }

    #[test]
    fn stripped_leaf_keeps_only_reachable_instructions_and_original_backing() {
        // Jump over an unrelated RET and unsupported bytes into xor eax,eax; ret.
        let raw = stripped(&[0xeb, 4, 0xc3, 0x0f, 0x0b, 0x90, 0x31, 0xc0, 0xc3]);
        let image = elf::Executable::load(&raw, None).expect("ELF");
        assert_eq!(image.extent(at(0)), None);
        let program = lift(&image, &raw, at(0)).expect("reachable leaf");
        assert_eq!(extents(&program), [(0, 2), (6, 2), (8, 1)]);
        let body = program.machine_body().expect("machine");
        assert_eq!((body.mapped_start, body.file_offset, body.mapped_len), (TEXT, FILE as u64, 9));
        assert!(body.calls.is_empty());
        assert!(!body.ordinary_rets().is_empty());
        assert!(matches!(lift(&image, &raw, at(2)), Err(Refusal::UnresolvedTarget)));
        assert!(matches!(lift(&image, &raw, at(6)), Err(Refusal::UnresolvedTarget)));
    }

    #[test]
    fn stripped_call_and_resume_have_distinct_owners_and_shared_policy() {
        // call +3; ret; [gap]; mov eax,42; ret
        let raw = stripped(&[0xe8, 3, 0, 0, 0, 0xc3, 0x0f, 0x0b, 0xb8, 42, 0, 0, 0, 0xc3]);
        let image = elf::Executable::load(&raw, None).expect("ELF");
        let caller = lift(&image, &raw, at(0)).expect("caller");
        let callee = lift(&image, &raw, at(8)).expect("callee");
        assert_eq!(extents(&caller), [(0, 5), (5, 1)]);
        assert_eq!(extents(&callee), [(8, 5), (13, 1)]);
        let calls = &caller.machine_body().expect("machine").calls;
        assert_eq!(calls.len(), 1);
        let call = calls.values().next().expect("direct call");
        assert_eq!(call.source(), at(0));
        assert_eq!(call.direct_targets(), Some((at(8), None)));
        assert_eq!(call.resume(), at(5));
        assert!(callee.machine_body().expect("machine").calls.is_empty());
        assert!(caller.same_executable_policy(&callee));
        let unrestricted = Program::mapped(
            MachineKind::X86SysVElf64, &arch_common::abi::SYSV, &arch_x86::AnalysisView::LOSSLESS,
            TEXT, (&raw, 0, &raw[FILE..]), at(0), &[at(0), at(5)],
        ).expect("raw mapping");
        assert!(!caller.same_executable_policy(&unrestricted));
        let union = unrestricted.restrict_code([(at(0), TEXT + 6), (at(8), TEXT + 14)]).expect("union");
        assert!(caller.same_executable_policy(&union));
        assert!(x86_program(&image, &raw, at(0), MxcsrAssumption::Checked, 3).is_err());
    }

    #[test]
    fn stripped_rejects_bad_entries_and_substituted_bytes() {
        let mut raw = stripped(&[0xb8, 42, 0, 0, 0, 0xc3]);
        let mut image = elf::Executable::load(&raw, None).expect("ELF");
        for bad in [at(6), Address { context: ContextId(LONG.0 ^ 1), pc: TEXT }] {
            assert!(matches!(lift(&image, &raw, bad), Err(Refusal::MappingMismatch)));
        }
        image.entry = at(5);
        assert!(matches!(lift(&image, &raw, at(5)), Err(Refusal::MappingMismatch)));
        image.entry = at(0);
        raw[9] ^= 1; // Even a change outside the code invalidates the image.
        assert!(matches!(lift(&image, &raw, at(0)), Err(Refusal::ImageMismatch)));
        raw[9] ^= 1;
        raw[FILE + 1] ^= 1;
        // A matching digest alone must not bypass the independent loaded-byte comparison.
        image.digest = ir_image::hex_digest(arch_common::image_sha1(&raw));
        assert!(matches!(lift(&image, &raw, at(0)), Err(Refusal::Invalid(s)) if s.contains("loaded bytes")));
    }

    #[test]
    fn stripped_refuses_crossings_holes_and_unresolved_transfers() {
        for code in [
            &[0xb8, 1, 2, 3][..],                     // mov immediate crosses into zero fill
            &[0xeb, 1],                               // jump into zero fill
            &[0xff, 0xe0],                            // jmp rax
            &[0xff, 0xd0, 0xc3],                      // call rax
            &[0xe8, 1, 0, 0, 0, 0xc3, 0xff, 0xe0],    // unresolved callee
            &[0xe8, 0, 0, 0, 0, 0xc3],                // callee aliases caller resume
            &[0xe8, 8, 0, 0, 0, 0xc3],                // callee outside file mapping
            &[0x75, 1, 0xb8, 0xc3, 0, 0, 0, 0xc3],    // conditional edge into immediate
            &[0x0f, 0x05],                            // unsupported syscall
        ] {
            let raw = stripped(code);
            let image = elf::Executable::load(&raw, None).expect("ELF");
            assert!(lift(&image, &raw, at(0)).is_err(), "admitted {code:x?}");
        }
        let mut raw = stripped(&[0xb8, 42, 0, 0, 0, 0xc3]);
        let mut image = elf::Executable::load(&raw, None).expect("ELF");
        image.unwind.insert(TEXT, 0);
        assert!(lift(&image, &raw, at(0)).is_ok());
        for len in [0, 4] {
            image.unwind.insert(TEXT + 2, len);
            assert!(lift(&image, &raw, at(0)).is_err(), "foreign FDE length {len}");
        }
        for flags in [4, 7] {
            raw[68] = flags;
            let image = elf::Executable::load(&raw, None).expect("ELF");
            assert!(lift(&image, &raw, at(0)).is_err());
        }
    }

    #[test]
    fn stripped_rejects_page_aliases_even_without_byte_overlap() {
        for flags in [4, 5, 6] {
            let mut raw = stripped(&[0xc3]);
            raw.resize(0x2101, 0);
            second_header(&mut raw, 1, flags, 0x2100, TEXT + 0x100, 1);
            let image = elf::Executable::load(&raw, None).expect("byte-disjoint loads");
            assert!(lift(&image, &raw, at(0)).is_err(), "second flags {flags}");
        }
        let mut raw = stripped(&[0; FILE + 4]);
        raw[FILE] = 0xc3;
        raw[2 * FILE - 2..].copy_from_slice(&[0xb8, 42, 0, 0, 0, 0xc3]);
        raw.resize(0x3101, 0);
        second_header(&mut raw, 1, 4, 0x3100, TEXT + 0x1100, 1);
        let image = elf::Executable::load(&raw, None).expect("shared second page");
        assert_eq!(extents(&lift(&image, &raw, at(0)).expect("private first page")), [(0, 1)]);
        put(&mut raw, 24, TEXT + 0xffe);
        let image = elf::Executable::load(&raw, None).expect("straddling mov");
        assert!(lift(&image, &raw, at(0xffe)).is_err());
    }

    #[test]
    fn stripped_rejects_instruction_straddling_plt() {
        let mut raw = stripped(&[0xb8, 42, 0, 0, 0, 0xc3]);
        let names = b"\0.shstrtab\0.plt.sec\0";
        raw[0x280..0x280 + names.len()].copy_from_slice(names);
        put(&mut raw, 40, 0x300);
        raw[60] = 3;
        raw[62] = 1;
        put(&mut raw, 0x340, 1 | (3 << 32)); // .shstrtab
        put(&mut raw, 0x358, 0x280);
        put(&mut raw, 0x360, names.len() as u64);
        put(&mut raw, 0x380, 11 | (1 << 32)); // .plt.sec
        put(&mut raw, 0x388, 6); // SHF_ALLOC | SHF_EXECINSTR
        put(&mut raw, 0x390, TEXT + 1);
        put(&mut raw, 0x398, FILE as u64 + 1);
        put(&mut raw, 0x3a0, 4);
        let image = elf::Executable::load(&raw, None).expect("ELF with PLT");
        assert!(!image.linkage_stub(TEXT) && image.linkage_stub(TEXT + 1));
        assert!(lift(&image, &raw, at(0)).is_err());
    }

    #[test]
    fn stripped_rejects_rx_headers_and_loader_tables() {
        let mut raw = stripped(&[0xc3]);
        put(&mut raw, 72, 0); // Map the whole file RX, including headers.
        put(&mut raw, 96, FILE as u64 + 1);
        put(&mut raw, 104, FILE as u64 + 1);
        for offset in [9, 88, FILE] { // EI_PAD, p_paddr, actual code
            raw[offset] = 0xc3;
            put(&mut raw, 24, TEXT + offset as u64);
            let image = elf::Executable::load(&raw, None).expect("mapped headers");
            assert_eq!(lift(&image, &raw, at(offset as u64)).is_ok(), offset == FILE);
        }
        for kind in [3, 0x6474_e550] {
            let mut raw = stripped(&[0xb8, 42, 0, 0, 0, 0xc3]);
            second_header(&mut raw, kind, 4, FILE as u64 + 1, TEXT + 1, 2);
            let image = elf::Executable::load(&raw, None).expect("metadata inside mov");
            assert!(lift(&image, &raw, at(0)).is_err());
        }
        for (ptr, size) in [(4, 0), (6, 0), (0x6fff_fef5, 0), (5, 10), (25, 27)] {
            let mut raw = stripped(&[0; 0x200]);
            raw[FILE..FILE + 6].copy_from_slice(&[0xb8, 42, 0, 0, 0, 0xc3]);
            second_header(&mut raw, 2, 4, FILE as u64 + 0x100, TEXT + 0x100, 64);
            for (i, word) in [ptr, TEXT + 1, size, 8].into_iter().enumerate() {
                put(&mut raw, FILE + 0x100 + i * 8, word);
            }
            let image = elf::Executable::load(&raw, None).expect("dynamic metadata");
            assert!(image.immutable_bytes(TEXT, 5));
            assert!(lift(&image, &raw, at(0)).is_err(), "dynamic tag {ptr:#x}");
        }
    }

    fn check_ret_sites(raw: &mut [u8], sites: &[(usize, bool)]) {
        for &(off, allowed) in sites {
            let entry = at(off as u64);
            put(raw, 24, entry.pc);
            let image = elf::Executable::load(raw, None).expect("sectionless ELF");
            assert_eq!(image.extent(entry), None);
            assert_eq!(image.bytes(entry.pc).expect("mapped")[0], 0xc3);
            assert_eq!(lift(&image, raw, entry).is_ok(), allowed, "RET at {off:#x}");
        }
    }

    #[test]
    fn stripped_rejects_unsized_tags_masked_by_unrelated_metadata() {
        for tag in [4, 0x6fff_fef5, 6] {
            for target in [TEXT + 0x48, TEXT + 0x101] { // inside PT_DYNAMIC or DT_STRTAB
                let mut raw = stripped(&[0; 0x200]);
                raw[FILE] = 0xc3;
                second_header(&mut raw, 2, 4, FILE as u64 + 0x40, TEXT + 0x40, 64);
                for (i, word) in [tag, target, 5, TEXT + 0x100, 10, 8].into_iter().enumerate() {
                    put(&mut raw, FILE + 0x40 + i * 8, word);
                }
                let image = elf::Executable::load(&raw, None).expect("aliased metadata");
                assert!(matches!(lift(&image, &raw, at(0)), Err(Refusal::MappingMismatch)));
            }
        }
    }

    #[test]
    fn stripped_requires_gnu_chain_termination_across_adjacent_loads() {
        let mut raw = stripped(&[0; 0x1040]);
        second_header(&mut raw, 2, 4, FILE as u64 + 0x80, TEXT + 0x80, 48);
        put(&mut raw, 96, 0x1000);
        put(&mut raw, 104, 0x1000);
        raw[56] = 3;
        raw[176] = 1; // second RX PT_LOAD starts exactly at the page boundary
        raw[180] = 5;
        put(&mut raw, 184, 0x2000);
        put(&mut raw, 192, TEXT + 0x1000);
        put(&mut raw, 208, 0x40);
        put(&mut raw, 216, 0x40);
        put(&mut raw, 224, 0x1000);
        for (i, word) in [0x6fff_fef5, TEXT + 0xfe0, 6, TEXT + 0x400].into_iter().enumerate() {
            put(&mut raw, FILE + 0x80 + i * 8, word);
        }
        put(&mut raw, FILE + 0xfe0, 1 | (1 << 32));
        put(&mut raw, FILE + 0xfe8, 1 | (5 << 32));
        raw[FILE + 0xff8] = 1; // chain begins at +0xffc
        raw[FILE + 0x1001] = 0xc3; // RET inside an even (nonterminating) chain word
        check_ret_sites(&mut raw, &[(0x1001, false)]);
        raw[FILE + 0x1000] = 1;
        raw[FILE + 0x1004] = 0xc3;
        check_ret_sites(&mut raw, &[(0x1001, false), (0x1004, true)]);
    }

    #[test]
    fn stripped_bounds_hash_and_symbol_tables_inside_rx_load() {
        for hash in [4, 0x6fff_fef5] {
            let mut raw = stripped(&[0; 0x440]);
            second_header(&mut raw, 2, 4, FILE as u64, TEXT, 64);
            for (i, word) in [hash, TEXT + 0x80, 6, TEXT + 0x400, 11, 24].into_iter().enumerate() {
                put(&mut raw, FILE + i * 8, word);
            }
            // nbucket = 195 makes the first hash byte a RET. Both tables
            // describe two symbols; the second st_size also starts with RET.
            let table = FILE + 0x80;
            let end = if hash == 4 {
                put(&mut raw, table, 0xc3 | (2 << 32)); // nchain = 2
                raw[table + 8] = 1;
                0x80 + 8 + 195 * 4 + 2 * 4
            } else {
                put(&mut raw, table, 0xc3 | (1 << 32)); // symoffset = 1
                put(&mut raw, table + 8, 1 | (5 << 32)); // one bloom word
                raw[table + 24] = 1;
                raw[table + 24 + 195 * 4] = 1; // terminating chain word
                0x80 + 24 + 195 * 4 + 4
            };
            for off in [end, 0x428, 0x430] { raw[FILE + off] = 0xc3; }
            check_ret_sites(&mut raw, &[(0x80, false), (end, true), (0x428, false), (0x430, true)]);
        }
    }

    fn sectionless_frames() -> Vec<u8> {
        let mut raw = stripped(&[0; 0x100]);
        second_header(&mut raw, 0x6474_e550, 4, FILE as u64, TEXT, 20);
        // Absolute udata4 header: one function at +0x90, FDE at +0x60.
        raw[FILE..FILE + 4].copy_from_slice(&[1, 3, 3, 3]);
        put(&mut raw, FILE + 4, (TEXT + 0x40) | (1 << 32));
        put(&mut raw, FILE + 12, (TEXT + 0x90) | ((TEXT + 0x60) << 32));
        put(&mut raw, FILE + 0x40, 12); // CIE length, zero ID
        raw[FILE + 0x48..FILE + 0x4d].copy_from_slice(&[1, 0, 1, 0x78, 16]);
        put(&mut raw, FILE + 0x60, 28 | (0x24 << 32)); // FDE length, backward CIE offset
        put(&mut raw, FILE + 0x68, TEXT + 0x90);
        put(&mut raw, FILE + 0x70, 1);
        for off in [0x4f, 0x50, 0x7f, 0x80, 0x90] { raw[FILE + off] = 0xc3; }
        raw
    }

    #[test]
    fn stripped_fences_sectionless_cie_and_fde_through_their_last_byte() {
        for start in [TEXT + 0x90, TEXT + 0x1000] {
            let mut raw = sectionless_frames();
            put(&mut raw, FILE + 12, start | ((TEXT + 0x60) << 32));
            check_ret_sites(&mut raw, &[(0x4f, false), (0x50, true), (0x7f, false), (0x80, true)]);
            let image = elf::Executable::load(&raw, None).expect("frame table");
            assert_eq!(image.unwind.contains_key(&start), start == TEXT + 0x90);
        }
    }

    #[test]
    fn stripped_refuses_incomplete_sectionless_eh_headers() {
        for (addr, len, header) in [
            (TEXT, 8, [1, 3, 0xff, 0xff]), // omitted search table
            (TEXT, 20, [1, 3, 0xff, 3]),
            (TEXT, 20, [1, 3, 3, 0xff]),
            (TEXT, 8, [1, 3, 3, 3]), // truncated count
            (TEXT, 20, [2, 3, 3, 3]),
            (TEXT, 3, [1, 3, 3, 3]),
            (TEXT + 0x200, 20, [1, 3, 3, 3]), // unmapped header
            (TEXT, 20, [1, 0x05, 0, 0]), // unsupported eh_frame_ptr encoding
        ] {
            let mut raw = sectionless_frames();
            second_header(&mut raw, 0x6474_e550, 4, FILE as u64, addr, len);
            raw[FILE..FILE + 4].copy_from_slice(&header);
            raw[FILE + 0x20] = 0xc3; // before eh_frame_ptr, outside the old tail fence
            put(&mut raw, 24, TEXT + 0x20);
            let image = elf::Executable::load(&raw, None).expect("sectionless ELF");
            assert!(matches!(lift(&image, &raw, at(0x20)), Err(Refusal::MappingMismatch)));
        }
        // Multiple PT_GNU_EH_FRAME headers are ambiguous and must fail closed.
        let mut raw = sectionless_frames();
        second_header(&mut raw, 0x6474_e550, 4, FILE as u64, TEXT, 20);
        raw[56] = 3;
        let third = 64 + 2 * 56;
        raw[third..third + 4].copy_from_slice(&0x6474_e550u32.to_le_bytes());
        raw[third + 4] = 4;
        put(&mut raw, third + 8, FILE as u64);
        put(&mut raw, third + 16, TEXT);
        put(&mut raw, third + 24, TEXT);
        put(&mut raw, third + 32, 20);
        put(&mut raw, third + 40, 20);
        put(&mut raw, third + 48, 8);
        raw[FILE + 0x20] = 0xc3;
        put(&mut raw, 24, TEXT + 0x20);
        let image = elf::Executable::load(&raw, None).expect("duplicate eh_frame ELF");
        assert!(image.structural_spans().is_none());
        assert!(image.unwind.is_empty());
        assert!(matches!(lift(&image, &raw, at(0x20)), Err(Refusal::MappingMismatch)));
    }

    #[test]
    fn stripped_refuses_unbounded_sectionless_frame_records() {
        for (record, inside) in [(0x40, 0x4f), (0x60, 0x7f)] {
            for length in [0u32, u32::MAX] {
                let mut raw = sectionless_frames();
                raw[FILE + record..FILE + record + 4].copy_from_slice(&length.to_le_bytes());
                check_ret_sites(&mut raw, &[(inside, false)]);
            }
        }
        for remaining in 1..4 {
            let mut raw = sectionless_frames();
            put(&mut raw, 104, 0x100); // no zero-fill tail
            let off = 0x100 - remaining;
            put(&mut raw, FILE + 12, (TEXT + 0x90) | ((TEXT + off as u64) << 32));
            raw[FILE + off] = 0xc3;
            check_ret_sites(&mut raw, &[(off, false)]);
        }
    }

    #[test]
    fn stripped_checks_full_instruction_against_loader_and_relocation_holes() {
        let mut raw = stripped(&[0; 0x200]);
        raw[FILE..FILE + 6].copy_from_slice(&[0xb8, 42, 0, 0, 0, 0xc3]);
        second_header(&mut raw, 2, 4, FILE as u64 + 0x100, TEXT + 0x100, 64);
        for (i, word) in [7, TEXT + 0x180, 8, 24, 9, 24].into_iter().enumerate() {
            put(&mut raw, FILE + 0x100 + i * 8, word);
        }
        // IRELATIVE is unresolved. RELATIVE writes exactly the original bytes:
        // byte equality alone is insufficient to admit either slot.
        for kind in [37, 8] {
            put(&mut raw, FILE + 0x180, TEXT + 1);
            put(&mut raw, FILE + 0x188, kind);
            put(&mut raw, FILE + 0x190, 0xc3_0000_002a);
            let image = elf::Executable::load(&raw, None).expect("ELF relocation");
            assert_eq!(image.relocation_spans(), [(TEXT + 1, TEXT + 9)]);
            assert_eq!(image.overlaps_unverified_bytes(TEXT, 5), kind == 37);
            assert!(matches!(lift(&image, &raw, at(0)), Err(Refusal::Invalid(s)) if s.contains("unverified")));
            put(&mut raw, FILE + 0x180, TEXT + 6);
            let image = elf::Executable::load(&raw, None).expect("outside code");
            assert_eq!(extents(&lift(&image, &raw, at(0)).expect("unrelated hole")), [(0, 5), (5, 1)]);
        }
        put(&mut raw, 24, TEXT + 0x194); // RET byte inside the RELA addend, not its slot.
        let image = elf::Executable::load(&raw, None).expect("ELF relocation table");
        assert_eq!(image.bytes(TEXT + 0x194).expect("addend")[0], 0xc3);
        assert!(lift(&image, &raw, at(0x194)).is_err());
        put(&mut raw, 24, TEXT + 0x100);
        let image = elf::Executable::load(&raw, None).expect("ELF loader metadata");
        assert!(image.overlaps_unverified_bytes(TEXT + 0x100, 1));
        assert!(lift(&image, &raw, at(0x100)).is_err());
    }
}
