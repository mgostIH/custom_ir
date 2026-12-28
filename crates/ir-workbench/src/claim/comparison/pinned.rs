use super::*;

/// Nonvolatile integer cells, excluding SIMD, system and thread-pointer cells.
pub fn callee_saved_gprs(abi: &arch_common::Abi<'_>) -> Result<Vec<RegId>, String> {
    let bank = match abi.name {
        "sysv" | "win64" => &arch_common::registers::x86::BANK,
        "aapcs" => &arch_common::registers::gba::BANK,
        "o32" => &arch_common::registers::mips::BANK,
        other => return Err(format!("--check-callee-saved is not supported for ABI {other:?}")),
    };
    Ok(abi.callee_saved.iter().copied().filter(|&r| bank.is_gpr(r)).collect())
}

/// Explicit private-stack layout for pinned-RAM / axiom-backed comparisons.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PinnedStackSpec {
    pub frame_bytes: usize,
    pub alignment: u64,
    pub residue: u64,
}

/// Inputs for building a pinned-RAM or call-site-axiom comparison contract.
#[derive(Clone, Debug, Default)]
pub struct PinnedComparisonOptions {
    pub observe_ram: bool,
    pub observed_registers: BTreeSet<RegId>,
    pub init_regs: Vec<(RegId, u64)>,
    pub ram_spans: Vec<(u64, usize)>,
    pub private_stack: Option<PinnedStackSpec>,
    pub assume_default_mxcsr: bool,
    pub max_blocks: Option<usize>,
    pub max_bytes: Option<usize>,
}

/// Canonical metadata describing a prepared pinned-RAM comparison contract.
#[derive(Clone, Debug)]
pub struct PinnedComparisonMetadata {
    pub observe_mode: &'static str,
    pub observed_register_names: Vec<String>,
    pub init_reg_records: Vec<Value>,
    pub ram_spans: Vec<(u64, usize)>,
    pub stack_base: u64,
    pub stack_last: u64,
    pub frame_bytes: usize,
    pub stack_size: usize,
    pub sp_entry: u64,
    pub token: u64,
    pub exit: Address,
    pub link_register: Option<&'static str>,
    pub assume_default_mxcsr: bool,
    pub premises: Vec<String>,
    pub limits: ExactLimits,
}

impl PinnedComparisonMetadata {
    /// Render the contract JSON schema used by `custom-ir compare`.
    pub fn to_contract_json(&self) -> Value {
        let ram_records: Vec<Value> = self
            .ram_spans
            .iter()
            .map(|&(base, len)| json!({"base": format!("{base:#x}"), "bytes": len}))
            .collect();
        let mut description = json!({
            "scope": "machine_pinned_ram",
            "observe": self.observe_mode,
            "observed_registers": self.observed_register_names,
            "ram_spans": ram_records,
            "init_regs": self.init_reg_records,
            "private_stack": {
                "base": format!("{:#x}", self.stack_base),
                "frame_bytes": self.frame_bytes,
                "bytes": self.stack_size,
                "entry_rsp": format!("{:#x}", self.sp_entry),
            },
            "return_slot": {
                "addr": format!("{:#x}", self.sp_entry),
                "value": format!("{:#x}", self.token),
                "exit_context": 0,
                "exit_pc": format!("{:#x}", self.token),
            },
            "assume_default_mxcsr": self.assume_default_mxcsr,
            "premises": self.premises,
            "limits": {
                "blocks": self.limits.max_blocks,
                "bytes": self.limits.max_bytes,
            },
        });
        if let Some(reg) = self.link_register {
            description.as_object_mut().expect("contract object").remove("return_slot");
            description["private_stack"].as_object_mut().expect("stack object").remove("entry_rsp");
            description["private_stack"]["entry_sp"] = json!(format!("{:#x}", self.sp_entry));
            description["return_link"] = json!({
                "reg": reg, "value": format!("{:#x}", self.token),
                "exit_context": self.exit.context.0, "exit_pc": format!("{:#x}", self.exit.pc),
            });
        }
        description
    }
}

/// Validated `SpecContract`, limits, and display metadata produced by [`build_pinned_comparison`].
pub struct PreparedPinnedComparison {
    pub contract: SpecContract,
    pub limits: ExactLimits,
    pub metadata: PinnedComparisonMetadata,
    auth_left: Option<AuthenticatedPlan>,
    auth_right: Option<AuthenticatedPlan>,
}

/// Sealed outcome and non-authoritative diagnostics returned by [`compare_pinned_sealed`].
pub struct PinnedComparisonResult {
    pub verdict: RelationalVerdict,
    pub axiom_descriptions: Vec<Value>,
    pub abstract_assignments: Option<BTreeMap<String, ir_core::ast::Bits>>,
    pub metadata: PinnedComparisonMetadata,
}

fn canonical_half(lo: u64, hi: u64) -> bool {
    const LOW_MAX: u64 = 0x0000_7fff_ffff_ffff;
    const HIGH_MIN: u64 = 0xffff_8000_0000_0000;
    lo <= hi && (hi <= LOW_MAX || lo >= HIGH_MIN)
}

// Project each direct-mapped portion into the other segment at the same
// physical offset. Clip before masking: a span can straddle a segment boundary.
fn n64_direct_aliases(start: u64, end: u64) -> impl Iterator<Item = (u64, u64)> {
    const KSEG0: u64 = 0xffff_ffff_8000_0000;
    const KSEG1: u64 = 0xffff_ffff_a000_0000;
    const PHYSICAL: u64 = 0x1fff_ffff;
    [(KSEG0, KSEG1), (KSEG1, KSEG0)].into_iter().filter_map(move |(from, to)| {
        let lo = start.max(from);
        let hi = end.min(from | PHYSICAL);
        (lo <= hi).then_some((to | (lo & PHYSICAL), to | (hi & PHYSICAL)))
    })
}

fn n64_spans_overlap(machine: MachineKind, a_lo: u64, a_hi: u64, b_lo: u64, b_hi: u64) -> bool {
    if a_lo <= b_hi && b_lo <= a_hi {
        return true;
    }
    machine == MachineKind::MipsO32N64
        && n64_direct_aliases(a_lo, a_hi).any(|(lo, hi)| lo <= b_hi && b_lo <= hi)
}

// The exact comparison model uses Bus::Flat, so KSEG0/KSEG1 aliases of the
// same physical bytes cannot be admitted as independent pinned regions.
pub(super) fn check_n64_region_aliases(machine: MachineKind, contract: &SpecContract) -> Result<(), String> {
    if machine != MachineKind::MipsO32N64 {
        return Ok(());
    }
    let mut resolved = Vec::with_capacity(contract.regions.len());
    for region in &contract.regions {
        let start = contract.resolve(&BTreeMap::new(), region.span)?;
        let end = start + (region.span.len.get() - 1);
        resolved.push((region.kind, start, end));
    }
    for (i, &(a_kind, a_lo, a_hi)) in resolved.iter().enumerate() {
        for &(b_kind, b_lo, b_hi) in &resolved[i + 1..] {
            if a_kind == ir_sat::spec::RegionKind::ReadOnly
                && b_kind == ir_sat::spec::RegionKind::ReadOnly
            {
                continue;
            }
            if n64_spans_overlap(machine, a_lo, a_hi, b_lo, b_hi) {
                return Err(format!(
                    "N64 pinned regions {a_lo:#x}..={a_hi:#x} and {b_lo:#x}..={b_hi:#x} overlap physically"
                ));
            }
        }
    }
    Ok(())
}

// Numeric immutable spans do not include N64 boot RAM. The decoded windows,
// including bundled delay slots, must nevertheless stay fixed during execution.
pub(super) fn check_writable_code(left: &AxiomSubject, right: &AxiomSubject, contract: &SpecContract) -> Result<(), String> {
    for (side, subject) in [("left", left), ("right", right)] {
        let original = subject.program.machine_original();
        let windows = original.as_ref().map_or(subject.active_windows.as_slice(), |body| body.admitted_windows());
        let overlap = |(lo, hi)| windows.iter().find(|&&(at, last)| lo <= last && at.pc <= hi);
        for region in &contract.regions {
            if region.kind == ir_sat::spec::RegionKind::ReadOnly {
                continue;
            }
            let start = contract.resolve(&BTreeMap::new(), region.span)?;
            let end = start + (region.span.len.get() - 1);
            let hit = overlap((start, end)).or_else(|| match subject.program.machine() {
                MachineKind::MipsO32N64 => n64_direct_aliases(start, end).find_map(overlap),
                MachineKind::X86SysVElf64 | MachineKind::X86Win64Pe32Plus | MachineKind::GbaAapcs => None,
            });
            if let Some(&(at, last)) = hit {
                return Err(format!(
                    "writable region {start:#x}..={end:#x} overlaps {side} decoded code {:#x}..={last:#x}", at.pc
                ));
            }
        }
    }
    Ok(())
}

/// Build a validated pinned-RAM [`SpecContract`] for two like-mode machine
/// subjects. Call-site axioms require authenticated unmodified SysV ELF images.
///
/// Uses `RegionKind::Ram` for final-RAM equivalence (rejecting overlapping spans
/// and immutable-span shadowing) and `RegionKind::ObservedRam` when call-site
/// axioms are present. Enforces the 64 KiB `max_bytes` cap and checked arithmetic
/// on every address and size calculation.
pub fn build_pinned_comparison(
    left: &AxiomSubject,
    right: &AxiomSubject,
    l_plan: Option<Arc<SiteAxiomPlan>>,
    r_plan: Option<&SiteAxiomPlan>,
    opts: &PinnedComparisonOptions,
) -> Result<PreparedPinnedComparison, String> {
    build_pinned_comparison_inner(left, right, l_plan, r_plan, None, opts)
}

/// Same as [`build_pinned_comparison`], retaining an authenticated `Arc` for
/// `r_plan` so [`compare_prepared_pinned`] avoids authenticating it twice.
pub fn prepare_pinned_comparison(
    left: &AxiomSubject,
    right: &AxiomSubject,
    l_plan: Option<Arc<SiteAxiomPlan>>,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    opts: &PinnedComparisonOptions,
) -> Result<PreparedPinnedComparison, String> {
    build_pinned_comparison_inner(left, right, l_plan, r_plan.as_deref(), r_plan.clone(), opts)
}

fn build_pinned_comparison_inner(
    left: &AxiomSubject,
    right: &AxiomSubject,
    l_plan: Option<Arc<SiteAxiomPlan>>,
    r_plan: Option<&SiteAxiomPlan>,
    auth_right: Option<Arc<SiteAxiomPlan>>,
    opts: &PinnedComparisonOptions,
) -> Result<PreparedPinnedComparison, String> {
    use ir_core::ast::{Bits, Endian};
    use ir_sat::spec::{BinaryExit, Bus, Byte, MemoryWord, Output, Region, RegionKind, WordInit};

    let has_axioms = l_plan.is_some() || r_plan.is_some();
    left.check_peer(right, has_axioms)?;
    if left.mxcsr != opts.assume_default_mxcsr {
        return Err("AxiomSubject default-MXCSR policy does not match PinnedComparisonOptions::assume_default_mxcsr".into());
    }
    for (side, plan) in [("left", l_plan.as_deref()), ("right", r_plan)] {
        if let Some(plan) = plan
            && plan.sites.is_empty()
        {
            return Err(format!("{side} SiteAxiomPlan must bind at least one call site"));
        }
    }
    let mode_label = if has_axioms { "--axioms" } else { "--ram/--init-reg" };
    if opts.assume_default_mxcsr && has_axioms {
        return Err("x86 lift policies require an ELF/PE behavioral comparison without axioms".into());
    }
    ir_sat::spec::validate_site_axiom_plans([l_plan.as_deref(), r_plan].into_iter().flatten())
        .map_err(|err| format!("SiteAxiomPlan invalid: {err}"))?;
    for (side, subject, plan) in [("left", left, l_plan.as_deref()), ("right", right, r_plan)] {
        let Some(plan) = plan else { continue };
        authenticate_plan(subject.program(), plan, |entry| subject.relift(entry))
            .map_err(|err| format!("{side} SiteAxiomPlan failed authentication: {err}"))?;
    }
    if has_axioms && opts.observe_ram {
        return Err("call-site axioms support --observe return only; --ram spans already compare ordered writes in this mode".into());
    }
    let default_limits = ExactLimits::default();
    let max_bytes = opts.max_bytes.unwrap_or(default_limits.max_bytes);
    if max_bytes == 0 || max_bytes > default_limits.max_bytes {
        return Err(format!("{mode_label} max_bytes {max_bytes} must be in 1..={}", default_limits.max_bytes));
    }
    let limits = ExactLimits {
        max_blocks: opts.max_blocks.unwrap_or(if has_axioms { 64 } else { default_limits.max_blocks }),
        max_bytes,
        ..default_limits
    };

    let machine = left.program.machine();
    let target = machine.target();
    let abi = target.abi();
    let bank = target.bank();
    let x86 = matches!(machine, MachineKind::X86SysVElf64 | MachineKind::X86Win64Pe32Plus);
    let context = left.program.entry().context;
    let mut registers = BTreeMap::new();
    for &r in abi.args.iter().chain(abi.results).chain(abi.callee_saved).chain(&opts.observed_registers) {
        let desc = bank.register(r).ok_or_else(|| format!("unknown physical register {}", r.0))?;
        registers.insert(r, WordInit::Full(desc.width));
    }
    // Seed any other architectural register read by the unsimplified lifted IR
    // (such as r10/r11, xmm*, ymm*h, flags) as a shared unconstrained entry value so
    // idioms like `vpxor ymm1, ymm1, ymm1` or `xor r10d, r10d` do not cut the path.
    let mut seed_reads = |func: &Function| {
        for block in &func.blocks {
            for inst in &block.insts {
                if let Op::ReadReg(r, _) = inst.op
                    && Some(r) != abi.program_counter
                    && !registers.contains_key(&r)
                    && let Some(desc) = bank.register(r)
                {
                    registers.insert(r, WordInit::Full(desc.width));
                }
            }
        }
    };
    seed_reads(left.program().original().function());
    seed_reads(right.program().original().function());
    for plan in [l_plan.as_deref(), r_plan].into_iter().flatten() {
        for body in plan.callee_bodies.values() {
            seed_reads(body);
        }
        for site in plan.sites.values() {
            if let ir_sat::spec::SiteAxiom::ConditionalDispatch { targets, .. } = site {
                for (_, body) in targets {
                    seed_reads(body);
                }
            }
        }
    }

    // The private frame lies below entry SP. A return slot, if any, comes
    // before the caller-provided Win64/O32 argument home area above it.
    let congruence = abi.entry_stack_congruence();
    let modulus = u64::from(congruence.modulus);
    let residue = u64::from(congruence.residue);
    let slot = usize::from(abi.call_return_stack_adjust);
    let home = usize::from(abi.call_stack_home);
    let (stack_base, exit_pc): (u64, u64) = match machine {
        MachineKind::X86SysVElf64 | MachineKind::X86Win64Pe32Plus => (0x7000_0008, 0x0040_9000),
        MachineKind::GbaAapcs => (0x0300_0000, 0x0300_7f80),
        MachineKind::MipsO32N64 => (0xffff_ffff_8030_0000, 0xffff_ffff_8000_1000),
    };
    let (link, token) = match abi.return_address {
        arch_common::ReturnAddress::Stack { .. } => (None, exit_pc),
        arch_common::ReturnAddress::Interwork { reg } => (Some(reg), exit_pc | u64::from(context == THUMB)),
        arch_common::ReturnAddress::Link { reg, .. } => (Some(reg), exit_pc),
        arch_common::ReturnAddress::None => return Err("ABI has no return convention".into()),
    };
    let exit = Address { context, pc: exit_pc };
    let (raw_stack_size, align_check) = if let Some(spec) = opts.private_stack {
        if !spec.alignment.is_power_of_two() || spec.residue >= spec.alignment {
            return Err("--private-stack requires a power-of-two alignment and a smaller residue, for example rsp:256:16:8".into());
        }
        let common = modulus.min(spec.alignment);
        if residue % common != spec.residue % common {
            return Err(format!(
                "{mode_label}: --private-stack incompatible with {} entry SP % {modulus} = {residue}", abi.name
            ));
        }
        (spec.frame_bytes, Some((spec.alignment, spec.residue)))
    } else {
        (256, None)
    };
    if raw_stack_size < 16 {
        return Err(format!("{mode_label} stack size must be at least 16 bytes"));
    }
    let frame_bytes = raw_stack_size
        .checked_next_multiple_of(usize::from(congruence.modulus))
        .ok_or_else(|| format!("{mode_label} --private-stack size overflows"))?;
    let stack_size = frame_bytes
        .checked_add(slot + home)
        .ok_or_else(|| format!("{mode_label} --private-stack size overflows"))?;
    if stack_size > limits.max_bytes {
        return Err(format!(
            "{mode_label} stack size {stack_size} (frame {frame_bytes} + {slot} return slot + {home} home) exceeds mapped byte limit {}",
            limits.max_bytes
        ));
    }
    let stack_end = stack_base
        .checked_add(stack_size as u64)
        .ok_or_else(|| format!("{mode_label} stack address overflows"))?;
    let sp_entry = stack_base
        .checked_add(frame_bytes as u64)
        .ok_or_else(|| format!("{mode_label} stack entry pointer overflows"))?;
    if let Some((align, residue)) = align_check
        && (sp_entry % align) != residue
    {
        return Err(format!(
            "{mode_label}: entry SP {sp_entry:#x} is incompatible with --private-stack {align}:{residue}"
        ));
    }

    let fixed = |value| WordInit::Fixed(Bits::from_u64(abi.pointer_width, value));
    registers.insert(abi.stack_pointer, fixed(sp_entry));
    if let Some(reg) = link {
        registers.insert(reg, fixed(token));
    }
    if machine == MachineKind::GbaAapcs {
        registers.insert(arch_common::registers::gba::T, WordInit::Fixed(Bits::from_u64(Width::B1, context.0.into())));
    }
    if machine == MachineKind::MipsO32N64 {
        registers.insert(RegId(0), fixed(0));
    }

    let mut init_reg_records = Vec::with_capacity(opts.init_regs.len());
    let mut seen_init_regs = BTreeSet::new();
    let mut saw_mxcsr = false;
    for &(reg, val) in &opts.init_regs {
        let desc = bank.register(reg).ok_or_else(|| format!("unknown register width for reg{}", reg.0))?;
        let name = desc.name;
        if !seen_init_regs.insert(reg) {
            return Err(format!("duplicate --init-reg for {name}"));
        }
        if matches!(registers.get(&reg), Some(WordInit::Fixed(_))) || Some(reg) == abi.program_counter {
            return Err(format!("--init-reg cannot override {name} under {mode_label}"));
        }
        let w = desc.width;
        if w.bits() > 64 {
            return Err(format!("--init-reg {name} width {w} exceeds 64 bits"));
        }
        let max = u64::MAX >> (64 - w.bits());
        if val > max {
            return Err(format!("--init-reg {name} value {val:#x} exceeds {w} bits"));
        }
        if x86 && reg == arch_common::registers::x86::MXCSR {
            if opts.assume_default_mxcsr && (val & !0x603f) != 0x1f80 {
                return Err(format!(
                    "--init-reg mxcsr:{val:#x} conflicts with --assume-default-mxcsr (expected MXCSR & !0x603f == 0x1f80)"
                ));
            }
            saw_mxcsr = true;
        }
        registers.insert(reg, WordInit::Fixed(Bits::from_u64(w, val)));
        init_reg_records.push(json!({"reg": name, "value": format!("{val:#x}")}));
    }
    if opts.assume_default_mxcsr && !saw_mxcsr {
        return Err(
            "--assume-default-mxcsr with --ram/--init-reg requires an explicit --init-reg mxcsr:HEX matching MXCSR & !0x603f == 0x1f80 (e.g. mxcsr:0x1f80)".into(),
        );
    }

    let (l_ro, l_ro_ranges) = &left.readonly;
    let (r_ro, r_ro_ranges) = &right.readonly;
    let mut total_mapped_bytes = stack_size;
    let mut parsed_ram: Vec<(u64, u64, usize)> = Vec::with_capacity(opts.ram_spans.len());
    let stack_last = stack_end - 1;
    for &(base, len) in &opts.ram_spans {
        if len == 0 || len > limits.max_bytes {
            return Err(format!("--ram length {len} must be in 1..={}", limits.max_bytes));
        }
        let next_total = total_mapped_bytes
            .checked_add(len)
            .filter(|&sum| sum <= limits.max_bytes)
            .ok_or_else(|| format!("{mode_label} mapped bytes exceed limit {}", limits.max_bytes))?;
        let base = GuestDataAddr::span(abi, base, len as u64)?.get();
        let end = base
            .checked_add(len as u64 - 1)
            .ok_or_else(|| format!("--ram region {base:#x}:{len} wraps"))?;
        if !canonical_half(base, end) {
            return Err(format!("--ram region {base:#x}:{len} crosses or lies in the noncanonical 48-bit hole"));
        }
        if n64_spans_overlap(machine, base, end, stack_base, stack_last) {
            return Err(format!("--ram region {base:#x}:{len} overlaps private stack {stack_base:#x}..={stack_last:#x}"));
        }
        if !has_axioms && parsed_ram.iter().any(|&(p_base, p_end, _)| n64_spans_overlap(machine, base, end, p_base, p_end)) {
            return Err(format!("--ram region {base:#x}:{len} overlaps another --ram span"));
        }
        total_mapped_bytes = next_total;
        parsed_ram.push((base, end, len));
    }
    if !has_axioms {
        // Never allow user-supplied mutable RAM (or the synthetic stack) to shadow immutable
        // loader bytes on either side (regardless of span size), which could hide differing bytes.
        for (side_name, ro_ranges) in [("left", l_ro_ranges), ("right", r_ro_ranges)] {
            for &(ro_base, ro_end) in ro_ranges {
                if n64_spans_overlap(machine, ro_base, ro_end, stack_base, stack_last) {
                    return Err(format!(
                        "private stack {stack_base:#x}..={stack_last:#x} overlaps {side_name} immutable span {ro_base:#x}..={ro_end:#x}"
                    ));
                }
                for &(r_base, r_end, _) in &parsed_ram {
                    if n64_spans_overlap(machine, ro_base, ro_end, r_base, r_end) {
                        return Err(format!(
                            "--ram region {r_base:#x}..={r_end:#x} overlaps {side_name} immutable span {ro_base:#x}..={ro_end:#x}"
                        ));
                    }
                }
            }
        }
    }
    if opts.observe_ram && parsed_ram.is_empty() {
        return Err("--observe ram with --init-reg requires at least one --ram ADDR:BYTES span".into());
    }

    let mut stack_bytes = vec![Byte::ANY; stack_size];
    if slot != 0 {
        stack_bytes[frame_bytes..frame_bytes + slot].copy_from_slice(&token.to_le_bytes().map(Byte::fixed));
    }
    let mut regions = vec![Region::absolute(stack_base, stack_bytes, RegionKind::Ram)?];
    let ram_kind = if has_axioms { RegionKind::ObservedRam } else { RegionKind::Ram };
    for &(base, _, len) in &parsed_ram {
        regions.push(Region::absolute(base, vec![Byte::ANY; len], ram_kind)?);
    }

    const MAX_AUTO_RO_BYTES: usize = 32_768;
    let auto_ro_budget = MAX_AUTO_RO_BYTES.min(limits.max_bytes.saturating_sub(total_mapped_bytes));
    let mut auto_ro_used = 0usize;
    let r_ro_map: BTreeMap<u64, &[u8]> = r_ro.iter().map(|(b, v)| (*b, v.as_slice())).collect();
    for &(base, ref bytes) in l_ro {
        if bytes.is_empty() || r_ro_map.get(&base).copied() != Some(bytes.as_slice()) {
            continue;
        }
        let Some(end) = base.checked_add(bytes.len() as u64 - 1) else { continue };
        if !canonical_half(base, end) || auto_ro_used.saturating_add(bytes.len()) > auto_ro_budget {
            continue;
        }
        let overlaps = regions.iter().any(|r| {
            let start = r.absolute_base().expect("absolute comparison region");
            let r_end = start.saturating_add(r.bytes.len() as u64 - 1);
            base <= r_end && start <= end
        });
        if !overlaps {
            auto_ro_used += bytes.len();
            regions.push(Region::absolute(base, bytes.iter().copied().map(Byte::fixed).collect(), RegionKind::ReadOnly)?);
        }
    }

    let mut obs_regs = opts.observed_registers.clone();
    if obs_regs.is_empty() && !opts.observe_ram {
        obs_regs.extend(abi.results.first().copied());
    }
    let observed_register_names: Vec<String> = obs_regs
        .iter()
        .map(|&r| bank.register(r).map_or_else(|| format!("r{}", r.0), |d| d.name.to_owned()))
        .collect();
    let mut outputs: Vec<(Output, Output)> = obs_regs
        .into_iter()
        .map(|r| (Output::Register(r), Output::Register(r)))
        .collect();
    if opts.observe_ram {
        for &(base, _, len) in &parsed_ram {
            let mut off = 0usize;
            while off < len {
                let rem = len - off;
                let (w, step) = if rem >= 8 { (Width::B64, 8) } else { (Width::B8, 1) };
                let endian = if machine == MachineKind::MipsO32N64 { Endian::Big } else { Endian::Little };
                let word = MemoryWord::absolute(base + off as u64, w, endian)?;
                outputs.push((Output::Memory(word), Output::Memory(word)));
                off += step;
            }
        }
    }

    let observe_mode = if opts.observe_ram { "ram" } else { "return" };
    let link_register = link.and_then(|r| bank.name(r));
    let sp_name = bank.name(abi.stack_pointer).expect("ABI stack pointer");
    let mut premises = vec![
        format!("private_stack: {stack_base:#x}..={stack_last:#x} (frame={frame_bytes}B below entry {sp_name}={sp_entry:#x})"),
        match link_register {
            Some(name) => format!("return_link: {name}={token:#x} (required exit ctx={} pc={exit_pc:#x})", context.0),
            None => format!("return_slot: [{sp_entry:#x}]={token:#x} (required exit ctx=0 pc={token:#x})"),
        },
    ];
    if opts.assume_default_mxcsr {
        premises.push("assume_default_mxcsr".to_owned());
    }
    for r in &init_reg_records {
        premises.push(format!(
            "init_reg: {}={}",
            r["reg"].as_str().unwrap_or(""),
            r["value"].as_str().unwrap_or("")
        ));
    }
    for &(base, _, len) in &parsed_ram {
        premises.push(format!("ram: {base:#x}:{len}"));
    }

    let auth_left = l_plan.clone().map(|plan| AuthenticatedPlan {
        plan,
        subject: SubjectAuthKey::of(left),
    });
    let auth_right = auth_right.map(|plan| AuthenticatedPlan {
        plan,
        subject: SubjectAuthKey::of(right),
    });
    let contract = SpecContract {
        registers,
        regions,
        outputs,
        binary_exit: BinaryExit::Indirect(exit),
        machine: (machine == MachineKind::MipsO32N64).then(|| left.program.clone()),
        binary_bus: if machine == MachineKind::GbaAapcs { Bus::Gba } else { Bus::Flat },
        spec_bus: if machine == MachineKind::GbaAapcs { Bus::Gba } else { Bus::Flat },
        site_axioms: l_plan,
        symbolic_undefined_flags: x86,
        ..SpecContract::default()
    };
    check_writable_code(left, right, &contract)?;
    check_n64_region_aliases(machine, &contract)?;
    if !x86 {
        // Reject mirrors, unsupported bus windows and malformed O32 spans
        // before exposing a supposedly prepared contract.
        contract.validate(left.program.original().function(), right.program.original().function())?;
    }
    let metadata = PinnedComparisonMetadata {
        observe_mode,
        observed_register_names,
        init_reg_records,
        ram_spans: parsed_ram.iter().map(|&(base, _, len)| (base, len)).collect(),
        stack_base,
        stack_last,
        frame_bytes,
        stack_size,
        sp_entry,
        token,
        exit,
        link_register,
        assume_default_mxcsr: opts.assume_default_mxcsr,
        premises,
        limits,
    };
    Ok(PreparedPinnedComparison { contract, limits, metadata, auth_left, auth_right })
}

/// Derive the exact [`ComparisonContract`] expected for an already prepared
/// pinned-RAM or axiom-backed comparison without rebuilding or re-admitting images.
pub fn contract_for_prepared_pinned(
    left: &AxiomSubject,
    right: &AxiomSubject,
    prepared: &PreparedPinnedComparison,
    r_plan: Option<&SiteAxiomPlan>,
) -> ComparisonContract {
    let mut site_axioms = BTreeSet::new();
    for plan in [prepared.contract.site_axioms.as_deref(), r_plan].into_iter().flatten() {
        site_axioms.extend(plan.sites.values().map(|site| site.premise()));
    }
    let receipt_premises = prepared.contract.proof_premises();
    derive_spec_contract(
        left,
        right,
        &prepared.contract,
        r_plan,
        receipt_premises,
        site_axioms,
    )
}

/// Compute the exact [`ComparisonContract`] expected for a pinned-RAM or
/// axiom-backed comparison purely from its inputs (independent of any verdict).
pub fn expected_pinned_contract(
    left: &AxiomSubject,
    right: &AxiomSubject,
    l_plan: Option<Arc<SiteAxiomPlan>>,
    r_plan: Option<&SiteAxiomPlan>,
    opts: &PinnedComparisonOptions,
) -> Result<ComparisonContract, String> {
    let prepared = build_pinned_comparison(left, right, l_plan, r_plan, opts)?;
    Ok(contract_for_prepared_pinned(left, right, &prepared, r_plan))
}

/// Execute an already prepared pinned comparison, skipping duplicate plan
/// authentication only when both the `Arc<SiteAxiomPlan>` pointer and the
/// `AxiomSubject` identity match what [`prepare_pinned_comparison`] already
/// authenticated.
pub fn compare_prepared_pinned(
    left: &AxiomSubject,
    right: &AxiomSubject,
    prepared: &PreparedPinnedComparison,
    r_plan: Option<Arc<SiteAxiomPlan>>,
) -> Result<SpecSealedOutcome, String> {
    compare_spec_sealed_inner(
        left,
        right,
        &prepared.contract,
        r_plan,
        prepared.limits,
        prepared.auth_left.as_ref(),
        prepared.auth_right.as_ref(),
    )
}

/// Build and execute a sealed pinned-RAM or axiom-backed comparison.
pub fn compare_pinned_sealed(
    left: &AxiomSubject,
    right: &AxiomSubject,
    l_plan: Option<Arc<SiteAxiomPlan>>,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    opts: &PinnedComparisonOptions,
) -> Result<PinnedComparisonResult, String> {
    let prepared = prepare_pinned_comparison(left, right, l_plan, r_plan.clone(), opts)?;
    let (verdict, axiom_descriptions, abstract_assignments) =
        compare_prepared_pinned(left, right, &prepared, r_plan)?;
    Ok(PinnedComparisonResult {
        verdict,
        axiom_descriptions,
        abstract_assignments,
        metadata: prepared.metadata,
    })
}
