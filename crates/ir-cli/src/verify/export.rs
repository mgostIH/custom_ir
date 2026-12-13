use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    fs::{self, File, OpenOptions},
    io::{self, Write},
    ops::RangeInclusive,
    path::{Path, PathBuf},
};

use arch_gba::{AAPCS, LR, PC, SP, T};
use gba_image::{ExecutableRom, rom_bytes};
use ir_analysis::project::{
    BoundSummary, ByteRange, Manifest, Project, RegisterBinding, SummaryBus, SummaryContract, SummaryFootprint, SummaryStack,
    ValueConstraint, ValuePrecondition, Verification, VerifiedSummary,
};
use ir_analysis::view::ExecutableMap;
use ir_core::{
    ast::{Function, Op, Operand, RegId},
    provenance::Address,
};
use ir_sat::spec::{BinaryExit, Bus, Contract, ExactLimits, Output, RegionKind, Source as Input, WordInit};

pub(super) struct Source {
    pub name: String,
    pub entry: Address,
    pub body_len: u64,
    pub executable_map: String,
    pub catalog: BTreeMap<Address, (String, u64)>,
    pub readonly: Vec<(u64, usize)>,
    pub spec_text: String,
    pub projection: SummaryContract,
    pub footprint: SummaryFootprint,
}

impl Source {
    /// Whether the proved `binary` is parametric in the entry SP and link the verify
    /// `contract` fixed (see [`super::parametric`]; `limits` bound its exact query); the
    /// receipt's fixed-state note.
    pub(super) fn parametric(&self, binary: &Function, contract: &Contract, limits: ExactLimits) -> Result<String, String> {
        let below_sp = match self.projection.stack {
            SummaryStack::AbiPrivate { below_sp } => below_sp,
            SummaryStack::None => 0,
        };
        super::parametric::check(binary, contract, self.entry, self.body_len, below_sp, limits)
    }

    /// The projection of an exact proof: a narrowed entry range (`--entry-range`) of a
    /// parameter register becomes its precondition (intersected with an existing range
    /// on that register, one guard per register). `fixed` names the entry state the
    /// proof fixed and why the receipt still holds for every ABI-valid SP and return.
    pub(super) fn exact(
        mut self, narrowed: Option<(RegId, RangeInclusive<u64>)>, certificate: &str, fixed: &str,
    ) -> Result<Self, String> {
        let mut scope = String::new();
        if let Some((register, range)) = narrowed {
            let width = self.projection.parameters.iter().find(|p| p.register == register.0).map(|p| p.width)
                .ok_or_else(|| format!("--entry-range narrows r{}, which is not a summary parameter", register.0))?;
            let (mut min, mut max) = (*range.start(), *range.end());
            let preconditions = &mut self.projection.preconditions;
            if let Some(at) = preconditions.iter().position(|p| p.register == register.0) {
                let ValueConstraint::UnsignedRange { min: was_min, max: was_max } = preconditions[at].constraint else {
                    return Err(format!("r{} already carries a non-range precondition", register.0));
                };
                (min, max) = (min.max(was_min), max.min(was_max));
                if min > max {
                    return Err(format!("--entry-range r{} is disjoint from its precondition {was_min:#x}..={was_max:#x}", register.0));
                }
                preconditions.remove(at);
            }
            preconditions.push(ValuePrecondition { register: register.0, width, constraint: ValueConstraint::UnsignedRange { min, max } });
            scope = format!("; precondition r{} in {min:#x}..={max:#x}", register.0);
            self.projection.domain.push_str(&scope);
        }
        self.projection.test_domain = format!("exact proof ({certificate}) under the verify contract{scope}; {fixed}");
        Ok(self)
    }

    /// Seals and appends the receipt with `verification` as its evidence.
    pub(super) fn write(self, rom: &[u8], dir: &Path, verification: Verification) -> Result<BoundSummary, String> {
        self.write_guarded(rom, dir, verification, None)
    }

    pub(super) fn write_guarded(
        self, rom: &[u8], dir: &Path, verification: Verification, claim: Option<ir_analysis::project::GuardedReturnBound>,
    ) -> Result<BoundSummary, String> {
        let Self { name, entry, body_len, executable_map, catalog, readonly, spec_text, projection, footprint } = self;
        let fetch = |entry: Address, len: u64| {
            if catalog.get(&entry).is_none_or(|(_, size)| *size != len || len == 0) {
                return Err(format!("summary extent does not match executable ELF function {entry:?}"));
            }
            rom_bytes(rom, entry.pc, usize::try_from(len).map_err(|error| error.to_string())?)
        };
        let ranges = readonly.into_iter().map(|(base, len)| Ok((base, rom_bytes(rom, base, len)?)))
            .collect::<Result<Vec<_>, String>>()?;
        let image = ir_passes::ReadOnlyImage::new(&ranges)?;
        let bound = VerifiedSummary::seal_with_readonly(
            entry.into(), rom, fetch(entry, body_len)?, format!("specs/{name}.ir"), &spec_text,
            projection, verification, footprint, &AAPCS, &image,
        )?;
        let mut bound = match claim {
            Some(claim) => VerifiedSummary::seal_guarded(bound, claim)?,
            None => bound,
        };
        bound.record = bound.record.with_executable_map(executable_map.clone())?;
        append(dir, crate::inspect::target::Target::Gba.identity(), &bound.record, &spec_text, None, |project| {
            project.check_executable_map(&executable_map)?;
            project.bind_summaries_with_readonly(rom, "gba", "aapcs", &AAPCS, &ranges, fetch).map(|_| ())
        })?;
        Ok(bound)
    }
}

/// The receipt of an exact proof of the ELF function `symbol` under a supplied verify
/// `contract` (`verify --elf --rom --symbol --export-summary`). A receipt is applied at
/// every caller, so each restriction the contract places on the entry state is retained
/// as a caller precondition (a narrowed or fixed spec parameter), shown irrelevant (a
/// non-parameter register the guest never reads before writing; PC and Thumb state fixed
/// to the entry, which every same-mode call establishes; SP and LR, which
/// [`Source::parametric`] generalizes after the proof), or refused by name. Memory must be
/// arbitrary except read-only bytes equal to the image's immutable ones; a private window
/// must end at the fixed SP and be entirely arbitrary (SP relocation does not generalize
/// stack contents).
pub(super) fn from_contract(
    (cartridge, code): (&ExecutableRom<'_, '_>, &ExecutableMap<'_>), (symbol, entry): (&str, Address),
    binary: &Function, spec: &Function, spec_text: String, contract: &Contract,
) -> Result<Source, String> {
    if contract.binary_bus != Bus::Gba {
        return Err("the contract's binary bus is flat; receipts are applied on the GBA bus".into());
    }
    // Widths, regions and the interface first: what follows assumes them valid.
    contract.validate(binary, spec)?;
    let catalog = cartridge.function_catalog();
    let body_len = catalog.get(&entry).map(|(_, len)| *len)
        .ok_or_else(|| format!("{symbol} is not an executable ELF function with a size"))?;
    contract_rom_bytes(contract, cartridge.readonly())?;
    let readonly = cartridge.readonly().iter().map(|&(base, bytes)| (base, bytes.len())).collect();
    if !matches!(contract.binary_exit, BinaryExit::Indirect(_)) {
        return Err("receipts need the machine return: declare an indirect binary exit to the fixed LR".into());
    }
    if !contract.binary_args.is_empty() {
        return Err("binary_args have no receipt form: a lifted ELF function reads registers".into());
    }
    let fixed = |register: RegId| match contract.registers.get(&register) {
        Some(WordInit::Fixed(bits)) => Some(bits.low_u64()),
        Some(WordInit::Range { .. }) | None => None,
    };
    let sp = fixed(SP).ok_or("the proof must fix SP: the private window and the parametricity check are relative to it")?;
    // Spec parameters: registers, each narrowed or fixed domain retained as a guard.
    let mut parameters = Vec::new();
    let mut preconditions = Vec::new();
    for (index, (source, param)) in contract.spec_args.iter().zip(&spec.params).enumerate() {
        let &Input::Register(register) = source else {
            return Err(format!("spec argument {index} is not a register; a receipt binds spec parameters to registers"));
        };
        if parameters.iter().any(|b: &RegisterBinding| b.register == register.0) {
            return Err(format!("r{} binds two spec parameters", register.0));
        }
        let width = param.width.bits();
        if width > 64 {
            return Err(format!("spec parameter {index} is {width} bits wide; receipt parameter ranges hold at most 64"));
        }
        let (lo, hi) = match contract.registers.get(&register) {
            Some(WordInit::Range { width: w, lo, hi }) if w.bits() == width => (*lo, *hi),
            Some(WordInit::Fixed(bits)) if bits.width().bits() == width => (bits.low_u64(), bits.low_u64()),
            Some(_) => return Err(format!("r{}'s entry domain width differs from spec parameter {index}", register.0)),
            None => return Err(format!("spec parameter register r{} has no entry domain", register.0)),
        };
        if lo != 0 || hi != u64::MAX >> (64 - width) {
            preconditions.push(ValuePrecondition { register: register.0, width, constraint: ValueConstraint::UnsignedRange { min: lo, max: hi } });
        }
        parameters.push(RegisterBinding { register: register.0, width });
    }
    if contract.spec_args.len() != spec.params.len() {
        return Err("the contract's spec arguments do not match the spec's parameters".into());
    }
    // Results: register outputs bound to the spec's returns, in order.
    let mut by_return = BTreeMap::new();
    for (binary_place, spec_place) in &contract.outputs {
        let (Output::Register(register), Output::Return(index)) = (binary_place, spec_place) else {
            return Err(format!("output {binary_place:?} -> {spec_place:?} has no receipt form: results bind registers to spec returns"));
        };
        if by_return.insert(*index, *register).is_some() {
            return Err(format!("spec return {index} is observed twice"));
        }
    }
    if by_return.keys().copied().ne(0..spec.returns.len()) {
        return Err("every spec return must be bound to exactly one register output".into());
    }
    let results: Vec<RegisterBinding> = by_return.values().zip(&spec.returns)
        .map(|(register, width)| RegisterBinding { register: register.0, width: width.bits() }).collect();
    // Every other restricted register: implied by the call, irrelevant, or refused. A
    // result the guest may leave unchanged observes its entry value at the exit.
    let (reads, written_at_exit) = register_flow(binary);
    let mut unread = Vec::new();
    for (&register, init) in &contract.registers {
        let restricted = match init {
            WordInit::Fixed(bits) => Some(format!("fixes r{} to {:#x}", register.0, bits.low_u64())),
            WordInit::Range { width, lo, hi } => (*lo != 0 || *hi != u64::MAX >> (64 - width.bits()))
                .then(|| format!("narrows r{} to {lo:#x}..={hi:#x}", register.0)),
        };
        let Some(restriction) = restricted else { continue };
        if parameters.iter().any(|b| b.register == register.0) || register == SP || register == LR {
            continue;
        }
        if register == PC && fixed(PC) == Some(entry.pc) || register == T && fixed(T) == Some(u64::from(entry.context.0)) {
            continue;
        }
        if contract.preserved.contains(&register) {
            return Err(format!(
                "the contract {restriction} and preserves it, but a receipt would claim r{} preserved for every caller value; widen its domain",
                register.0
            ));
        }
        if reads.contains(&register) {
            return Err(format!(
                "the contract {restriction}, which the guest reads; a receipt cannot generalize it (make it a spec parameter or widen its domain)"
            ));
        }
        if results.iter().any(|b| b.register == register.0) && !written_at_exit.contains(&register) {
            return Err(format!(
                "the contract {restriction}, which the guest may return unchanged as a result; a receipt cannot generalize it"
            ));
        }
        unread.push(format!("r{}", register.0));
    }
    // Memory: a private window ending at SP, read-only bytes, and arbitrary RAM.
    let (mut below_sp, mut memory_reads, mut memory_writes) = (0u64, Vec::new(), Vec::new());
    for region in &contract.regions {
        // The shared GBA validator places every byte well below u64::MAX.
        let (start, end) = (region.base, region.base + region.bytes.len() as u64);
        let fixed_byte = region.bytes.iter().position(|byte| byte.free != 0xff).map(|at| start + at as u64);
        match region.kind {
            RegionKind::MmioWrite => {
                return Err(format!("the contract monitors MMIO writes at {start:#010x}; device effects have no receipt form"));
            }
            RegionKind::Ram if end == sp => {
                if let Some(at) = fixed_byte {
                    return Err(format!(
                        "the contract fixes private stack byte SP-{:#x}; SP relocation does not generalize stack contents",
                        sp - at
                    ));
                }
                below_sp = end - start;
            }
            RegionKind::ObservedRam if end == sp => return Err("an observed private stack window has no receipt form".into()),
            RegionKind::Ram | RegionKind::ObservedRam => {
                if let Some(at) = fixed_byte {
                    return Err(format!(
                        "the contract fixes RAM byte {at:#010x}; a receipt holds for every caller's memory, so it must be arbitrary"
                    ));
                }
                memory_reads.push(ByteRange { start, end });
                memory_writes.push(ByteRange { start, end });
            }
            // Fixed read-only bytes were checked against the image's immutable ones.
            RegionKind::ReadOnly => memory_reads.push(ByteRange { start, end }),
        }
    }
    let stack = if below_sp == 0 { SummaryStack::None } else { SummaryStack::AbiPrivate { below_sp } };
    spec_reads_within(spec, contract.spec_bus, &memory_reads)?;
    // May-clobbers: every register the guest writes and the contract does not preserve or
    // map as a result, and the PC the return changes.
    let result_registers: BTreeSet<u16> = results.iter().map(|b| b.register).collect();
    let preserved: BTreeSet<u16> = contract.preserved.iter().map(|r| r.0).collect();
    let written = binary.blocks.iter().flat_map(|b| &b.insts)
        .filter_map(|inst| if let Op::WriteReg(register, _) = inst.op { Some(register.0) } else { None })
        .chain([PC.0]);
    let clobbers: Vec<u16> = written.collect::<BTreeSet<_>>().into_iter()
        .filter(|r| !result_registers.contains(r) && !preserved.contains(r)).collect();
    if let Some(r) = clobbers.iter().find(|&&r| r == SP.0 || AAPCS.callee_saved.contains(&RegId(r))) {
        return Err(format!("the guest writes r{r}, which the ABI preserves but the contract does not; add it to \"preserved\""));
    }
    let register_reads: Vec<u16> = parameters.iter().map(|b| b.register)
        .chain(reads.iter().filter(|&&r| r != PC && r != T && contract.registers.contains_key(&r)).map(|r| r.0))
        .collect::<BTreeSet<_>>().into_iter().collect();
    let register_writes = result_registers.iter().chain(&clobbers).copied().collect::<BTreeSet<_>>().into_iter().collect();
    let span = |r: &[ByteRange]| r.iter().map(|r| format!("[{:#010x},{:#010x})", r.start, r.end)).collect::<Vec<_>>().join(" ");
    let mut domain = format!(
        "{symbol} under a supplied verify contract: parameters {}; results {}; GBA bus",
        names(parameters.iter().map(|b| b.register)), names(results.iter().map(|b| b.register)),
    );
    for p in &preconditions {
        if let ValueConstraint::UnsignedRange { min, max } = p.constraint {
            domain.push_str(&format!("; precondition r{} in {min:#x}..={max:#x}", p.register));
        }
    }
    if below_sp != 0 {
        domain.push_str(&format!("; the {below_sp} bytes directly below entry SP are aligned, writable, disjoint, ABI-private and unobserved"));
    }
    if !memory_reads.is_empty() { domain.push_str(&format!("; may read {}", span(&memory_reads))); }
    if !memory_writes.is_empty() { domain.push_str(&format!("; may write {} (not specified by the spec)", span(&memory_writes))); }
    if !unread.is_empty() { domain.push_str(&format!("; the proof fixed {} but the guest never reads their entry values", unread.join(", "))); }
    domain.push_str("; remaining caller-saved state is not an output");
    let projection = SummaryContract {
        domain, test_domain: String::new(), parameters, results, preserved: preserved.into_iter().collect(), clobbers,
        preconditions, stack, bus: SummaryBus::Gba,
    };
    let footprint = SummaryFootprint { register_reads, register_writes, memory_reads, memory_writes, ..SummaryFootprint::default() };
    Ok(Source { name: symbol.to_owned(), entry, body_len, executable_map: code.fingerprint(), catalog, readonly, spec_text, projection, footprint })
}

fn names(registers: impl Iterator<Item = u16>) -> String {
    let names: Vec<String> = registers.map(|r| format!("r{r}")).collect();
    if names.is_empty() { "none".into() } else { names.join(", ") }
}

/// Registers some path from `f`'s entry reads before writing (their entry values can
/// matter to the proof), and those written on every path to every exit.
fn register_flow(f: &Function) -> (BTreeSet<RegId>, BTreeSet<RegId>) {
    // Registers written on every path to each block's entry; `None` until reached.
    let mut written: Vec<Option<BTreeSet<RegId>>> = vec![None; f.blocks.len()];
    let (mut reads, mut at_exit): (BTreeSet<RegId>, Option<BTreeSet<RegId>>) = (BTreeSet::new(), None);
    let Some(first) = written.first_mut() else { return (reads, BTreeSet::new()) };
    *first = Some(BTreeSet::new());
    let mut pending = VecDeque::from([0]);
    while let Some(n) = pending.pop_front() {
        let mut set = written[n].clone().expect("a queued block was reached");
        for inst in &f.blocks[n].insts {
            if let Op::ReadReg(register, _) = inst.op {
                if !set.contains(&register) { reads.insert(register); }
            } else if let Op::WriteReg(register, _) = inst.op {
                set.insert(register);
            }
        }
        let mut edges = f.blocks[n].term.edges().peekable();
        if edges.peek().is_none() {
            at_exit = Some(at_exit.map_or_else(|| set.clone(), |old| old.intersection(&set).copied().collect()));
        }
        for edge in edges {
            let to = edge.block.0 as usize;
            let next = match &written[to] {
                None => set.clone(),
                Some(old) => old.intersection(&set).copied().collect(),
            };
            if written[to].as_ref() != Some(&next) {
                written[to] = Some(next);
                pending.push_back(to);
            }
        }
    }
    (reads, at_exit.unwrap_or_default())
}

/// A spec memory read must be at a fixed address inside the declared read envelope:
/// export generalizes the guest's SP, not an address in the spec, so a spec read of
/// the proof's private window (or anything else outside the envelope) refuses, as does
/// a spec store or a computed spec address.
fn spec_reads_within(spec: &Function, bus: Bus, envelope: &[ByteRange]) -> Result<(), String> {
    let constants: BTreeMap<_, _> = spec.blocks.iter().flat_map(|b| &b.insts)
        .filter_map(|inst| if let Op::Const(bits) = &inst.op { Some((inst.results[0].id, bits)) } else { None })
        .collect();
    for inst in spec.blocks.iter().flat_map(|b| &b.insts) {
        if let Op::WriteMem(_) = inst.op {
            return Err("the spec writes memory; a receipt's spec is a scalar function of its parameters".into());
        }
        let Op::ReadMem(access) = inst.op else { continue };
        let address = match inst.args.first() {
            Some(Operand::Imm(bits)) => Some(bits),
            Some(Operand::Value(id)) => constants.get(id).copied(),
            None => None,
        }.filter(|bits| bits.width().bits() <= 64)
            .ok_or("the spec reads memory at a computed or wide address; only fixed spec addresses inside the read envelope export")?;
        let address = bus.physical(address.low_u64(), access)?;
        let end = address.checked_add(u64::from(access.width.bits() / 8)).ok_or("spec read wraps the address space")?;
        if !envelope.iter().any(|r| r.start <= address && end <= r.end) {
            return Err(format!("the spec reads {address:#010x}, outside the contract's arbitrary or immutable read regions"));
        }
    }
    Ok(())
}

/// Fixed bits of every read-only contract byte inside the image's immutable spans must
/// equal the image's: elsewhere fixed read-only bytes are a restriction on the caller's
/// memory, refused. The shared validator has already checked the target bus map.
fn contract_rom_bytes(contract: &Contract, spans: &[(u64, &[u8])]) -> Result<(), String> {
    for region in contract.regions.iter().filter(|r| r.kind == RegionKind::ReadOnly) {
        for (offset, byte) in region.bytes.iter().enumerate() {
            // Validated regions end at or below the top of the address space.
            let address = region.base + offset as u64;
            if byte.free == 0xff { continue; }
            let image = spans.iter().find_map(|&(start, bytes)| bytes.get(usize::try_from(address.checked_sub(start)?).ok()?));
            if image.is_none_or(|&image| image & !byte.free != byte.value) {
                return Err(format!(
                    "the contract fixes read-only byte {address:#010x}, which the image does not hold immutably with that value; a receipt holds for every caller's memory"
                ));
            }
        }
    }
    Ok(())
}

/// Whether `check`/`verify --callee-summary` (the L3 ABI-private projection) can
/// substitute the written receipt at direct calls: exportable is not substitutable.
pub(super) fn substitution(bound: &BoundSummary) -> String {
    match ir_analysis::l3::substitutable(bound, &AAPCS) {
        Ok(()) => {
            let guard = if bound.record.contract.preconditions.is_empty() { "" } else { ", behind its precondition guard" };
            let memory = if bound.record.footprint.memory_reads.is_empty() { "" }
                else { "; the caller must admit the same sealed immutable bytes" };
            format!("Substitution: check/verify --callee-summary substitute this receipt at same-mode direct calls{guard}{memory}")
        }
        Err(reason) => format!("Substitution: exported, but L3 substitution keeps calls to it ({reason})"),
    }
}

pub(super) fn append(
    dir: &Path, identity: (&str, &str), record: &VerifiedSummary, text: &str, proof: Option<&ir_sat::spec::Proof>,
    check: impl FnOnce(&Project) -> Result<(), String>,
) -> Result<(), String> {
    let contents = Manifest {
        load_base: None,
        version: 1, sha1: record.image_sha1.clone(), isa: identity.0.into(), abi: identity.1.into(),
        contracts: Vec::new(), rule_packs: Vec::new(), code: Vec::new(), memory: Vec::new(), linked_libraries: Vec::new(),
    };
    // Refuse what the project loader would reject before anything is written.
    record.validate_for(&contents)?;
    let manifest = dir.join("manifest.json");
    // Do not turn a nonempty directory of unrecognized files into a project.
    let new_project = match fs::symlink_metadata(&manifest) {
        Ok(meta) if meta.is_file() => false,
        Ok(_) => return Err(format!("{}: expected a regular manifest file", manifest.display())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => {
            match fs::read_dir(dir) {
                Ok(mut entries) => {
                    if entries.next().is_some() {
                        return Err(format!("{}: nonempty directory without a project manifest", dir.display()));
                    }
                }
                Err(error) if error.kind() == io::ErrorKind::NotFound => {
                    fs::create_dir_all(dir).map_err(|error| path_error(dir, error))?;
                }
                Err(error) => return Err(path_error(dir, error)),
            }
            true
        }
        Err(error) => return Err(path_error(&manifest, error)),
    };
    let facts = dir.join("facts");
    directory(&facts)?;
    let (pending, mut file) = Pending::begin(facts.join(".summaries.pending"))?;
    let mut records = if new_project {
        let bytes = serde_json::to_vec_pretty(&contents).map_err(|error| path_error(&manifest, error))?;
        write_new(&manifest, &bytes)?;
        Vec::new()
    } else {
        let project = Project::load(dir)?;
        check(&project)?;
        record.validate_for(&project.manifest)?;
        project.summaries
    };
    if let Some(prior) = records.iter().find(|prior| prior.entry == record.entry) {
        if prior == record { return Ok(()); }
        return Err(format!("summary {} already exists with different spec, evidence, or projection", record.entry));
    }
    if let Some(proof) = proof {
        let Verification::ExactSatDrat { cnf_sha1, drat_sha1 } = &record.verification else {
            return Err("proof artifacts require DRAT receipt evidence".into());
        };
        let proofs = facts.join("proofs");
        directory(&proofs)?;
        for (digest, ext, data) in [(cnf_sha1, "cnf", &proof.dimacs), (drat_sha1, "drat", &proof.drat)] {
            let path = proofs.join(format!("{digest}.{ext}"));
            match fs::symlink_metadata(&path) {
                Ok(meta) if meta.is_file() && ir_core::io::read_file(&path, data.len()).map_err(|error| path_error(&path, error))? == *data => {}
                Ok(_) => return Err(format!("{}: conflicting proof artifact", path.display())),
                Err(error) if error.kind() == io::ErrorKind::NotFound => write_new(&path, data)?,
                Err(error) => return Err(path_error(&path, error)),
            }
        }
    }
    let specs = facts.join("specs");
    directory(&specs)?;
    let path = facts.join(&record.spec);
    match fs::symlink_metadata(&path) {
        Ok(meta) if meta.is_file() => {
            if super::load::read_data(&path)? != text.as_bytes() {
                return Err(format!("{}: summary spec already exists with different content", path.display()));
            }
        }
        Ok(_) => return Err(format!("{}: expected a regular spec file", path.display())),
        Err(error) if error.kind() == io::ErrorKind::NotFound => write_new(&path, text.as_bytes())?,
        Err(error) => return Err(path_error(&path, error)),
    }
    records.push(record.clone());
    records.sort_unstable_by_key(|r| r.entry);
    for record in &records {
        serde_json::to_writer(&mut file, record).map_err(|error| path_error(pending.path(), error))?;
        file.write_all(b"\n").map_err(|error| path_error(pending.path(), error))?;
    }
    drop(file);
    pending.publish(&facts.join("summaries.jsonl"))
}

fn directory(path: &Path) -> Result<(), String> {
    match fs::create_dir(path) {
        Ok(()) => Ok(()),
        Err(error) if error.kind() == io::ErrorKind::AlreadyExists => match fs::symlink_metadata(path) {
            Ok(meta) if meta.is_dir() => Ok(()),
            Ok(_) => Err(format!("{}: expected a directory, not a symlink", path.display())),
            Err(error) => Err(path_error(path, error)),
        },
        Err(error) => Err(path_error(path, error)),
    }
}

fn create_new(path: &Path) -> Result<File, String> {
    OpenOptions::new().write(true).create_new(true).open(path).map_err(|error| path_error(path, error))
}

fn write_new(path: &Path, bytes: &[u8]) -> Result<(), String> {
    create_new(path)?.write_all(bytes).map_err(|error| path_error(path, error))
}

fn path_error(path: &Path, error: impl std::fmt::Display) -> String { format!("{}: {error}", path.display()) }

struct Pending(Option<PathBuf>);

impl Pending {
    fn begin(path: PathBuf) -> Result<(Self, File), String> {
        let file = create_new(&path)?;
        Ok((Self(Some(path)), file))
    }

    fn path(&self) -> &Path { self.0.as_deref().expect("unpublished file") }

    fn publish(mut self, index: &Path) -> Result<(), String> {
        fs::rename(self.path(), index).map_err(|error| path_error(index, error))?;
        self.0 = None;
        Ok(())
    }
}

impl Drop for Pending {
    fn drop(&mut self) {
        if let Some(path) = self.0.take() { let _ = fs::remove_file(path); }
    }
}

#[cfg(test)]
mod tests {
    use gba_image::parse_elf;
    use ir_core::ast::{Bits, ContextId, Width};
    use ir_sat::spec::{Byte, Region};

    use super::*;

    const ELF: &[u8] = include_bytes!("data/thumb.elf");
    const STACK_TOP: u64 = 0x0300_7f00;
    const IDENTITY: &str = "fn @id(%x: bv32) -> bv32 { entry: ret %x }";

    fn image() -> Vec<u8> {
        super::super::demo::fixture_rom(&parse_elf(ELF).expect("fixture ELF")).expect("fixture ROM")
    }

    /// An ABI receipt's verify contract: r0 to r0, fixed SP and LR, an arbitrary 4-byte
    /// private window, callee-saved registers and SP preserved.
    fn contract() -> Contract {
        let mut c = Contract {
            binary_bus: Bus::Gba, binary_exit: BinaryExit::Indirect(Address { pc: 0x0800_ff00, context: ContextId(1) }),
            ..Contract::default()
        };
        for r in 0..=12 {
            c.registers.insert(RegId(r), WordInit::Range { width: Width::B32, lo: 0, hi: u64::from(u32::MAX) });
        }
        c.registers.insert(SP, WordInit::Fixed(Bits::from_u64(Width::B32, STACK_TOP)));
        c.registers.insert(LR, WordInit::Fixed(Bits::from_u64(Width::B32, 0x0800_ff01)));
        c.regions.push(Region { base: STACK_TOP - 4, bytes: vec![Byte::ANY; 4], kind: RegionKind::Ram });
        c.spec_args = vec![Input::Register(RegId(0))];
        c.outputs = vec![(Output::Register(RegId(0)), Output::Return(0))];
        c.preserved = (4..=11).map(RegId).chain([SP]).collect();
        c
    }

    fn export(guest: &str, contract: &Contract) -> Result<Source, String> {
        export_with_spec(guest, IDENTITY, contract)
    }

    fn export_with_spec(guest: &str, spec_text: &str, contract: &Contract) -> Result<Source, String> {
        use super::super::load::{ElfEntry, elf_entry, executable_map};

        let binary = ir_core::text::parse(guest).expect("guest parses");
        let spec = ir_core::text::parse(spec_text).expect("spec parses");
        let elf = parse_elf(ELF)?;
        let rom = image();
        let cartridge = ExecutableRom::new(&elf, &rom)?;
        let code = executable_map(&cartridge)?;
        let symbol = "__udivsi3";
        let entry = elf_entry(&cartridge, ElfEntry::Symbol(symbol), None)?;
        from_contract((&cartridge, &code), (symbol, entry), &binary, &spec, spec_text.into(), contract)
    }

    fn fix(c: &mut Contract, register: u16, value: u64) {
        c.registers.insert(RegId(register), WordInit::Fixed(Bits::from_u64(Width::B32, value)));
    }

    /// Addendum acceptance: a contract fixing r4 = 0 proves "r4 preserved" for a guest
    /// that writes 0 to r4, which says nothing about other caller values of r4.
    #[test]
    fn fixed_preserved_register_is_refused_not_generalized() {
        let guest = "fn @g() -> () { entry:\n write_reg[4, bv32] 0:bv32\n ret }";
        let mut c = contract();
        fix(&mut c, 4, 0);
        let error = export(guest, &c).map(|_| ()).expect_err("r4's fixed value cannot be generalized");
        assert!(error.contains("fixes r4") && error.contains("preserved"), "{error}");
        let source = export(guest, &contract()).expect("an arbitrary r4 generalizes");
        assert!(source.projection.preserved.contains(&4));
    }

    /// Addendum acceptance: a guest reading a private stack byte before writing it, under
    /// a contract fixing that byte, holds only for that stack content.
    #[test]
    fn fixed_private_stack_byte_is_refused() {
        let guest = "fn @g() -> () { entry:\n %sp: bv32 = read_reg[13, bv32]\n %a: bv32 = sub %sp, 3:bv32\n \
                     %v: bv8 = read_mem[bv8, le, align=1] %a\n ret }";
        let mut c = contract();
        c.regions[0].bytes[1] = Byte::fixed(0x5a);
        let error = export(guest, &c).map(|_| ()).expect_err("fixed stack contents do not move with SP");
        assert!(error.contains("private stack byte SP-0x3"), "{error}");
        let source = export(guest, &contract()).expect("an arbitrary window generalizes");
        assert_eq!(source.projection.stack, SummaryStack::AbiPrivate { below_sp: 4 });
    }

    /// Each restricted register is kept as a parameter precondition, shown unread, or
    /// refused; restricted memory and unsupported observations refuse by name.
    #[test]
    fn restrictions_become_preconditions_are_shown_unread_or_refuse() {
        let reads_r6 = "fn @g() -> () { entry:\n %x: bv32 = read_reg[6, bv32]\n ret }";
        let mut c = contract();
        c.registers.insert(RegId(0), WordInit::Range { width: Width::B32, lo: 0, hi: 0x100 });
        fix(&mut c, 2, 7);
        let source = export(reads_r6, &c).expect("narrowed parameter and unread register");
        assert_eq!(source.projection.preconditions, [ValuePrecondition {
            register: 0, width: 32, constraint: ValueConstraint::UnsignedRange { min: 0, max: 0x100 },
        }]);
        assert!(source.projection.domain.contains("fixed r2 but the guest never reads"), "{}", source.projection.domain);

        let mut c = contract();
        c.preserved.retain(|r| r.0 != 6);
        fix(&mut c, 6, 1);
        let error = export(reads_r6, &c).map(|_| ()).expect_err("a fixed register the guest reads");
        assert!(error.contains("fixes r6 to 0x1, which the guest reads"), "{error}");

        let ram = Region { base: 0x0200_0000, bytes: vec![Byte::ANY, Byte::fixed(1)], kind: RegionKind::Ram };
        let mut c = contract();
        c.regions.push(ram);
        let error = export(IDENTITY_GUEST, &c).map(|_| ()).expect_err("fixed RAM");
        assert!(error.contains("fixes RAM byte 0x02000001"), "{error}");

        let rom = image();
        let elf = parse_elf(ELF).expect("fixture ELF");
        let cartridge = ExecutableRom::new(&elf, &rom).expect("fixture cartridge");
        let &(start, bytes) = cartridge.readonly().iter().find(|(_, bytes)| bytes.len() >= 2).expect("an immutable span");
        let mut c = contract();
        c.regions.push(Region { base: start, bytes: vec![Byte::fixed(bytes[0]), Byte::fixed(bytes[1])], kind: RegionKind::ReadOnly });
        let source = export(IDENTITY_GUEST, &c).expect("image-equal read-only bytes");
        assert_eq!(source.footprint.memory_reads, [ByteRange { start, end: start + 2 }]);
        c.regions.last_mut().expect("pushed").bytes[1] = Byte::fixed(!bytes[1]);
        let error = export(IDENTITY_GUEST, &c).map(|_| ()).expect_err("read-only bytes the image does not hold");
        assert!(error.contains("does not hold immutably"), "{error}");

        let mut c = contract();
        c.regions.push(Region { base: 0x0200_0000, bytes: vec![Byte::ANY; 4], kind: RegionKind::ObservedRam });
        c.outputs[0].0 = Output::Memory(ir_sat::spec::MemoryWord { address: 0x0200_0000, width: Width::B32, endian: ir_core::ast::Endian::Little });
        let error = export(IDENTITY_GUEST, &c).map(|_| ()).expect_err("a memory output");
        assert!(error.contains("has no receipt form"), "{error}");
    }

    /// Review regressions: a fixed non-parameter result the guest may leave unchanged,
    /// a spec read of the projected-out window, an invalid width and a region at the
    /// top of the address space refuse (never panic).
    #[test]
    fn unchanged_results_window_reads_and_malformed_domains_refuse() {
        let constant = "fn @seven() -> bv32 { entry: ret 7:bv32 }";
        let export_with = export_with_spec;
        let mut c = contract();
        c.spec_args.clear();
        fix(&mut c, 0, 7);
        let error = export_with(IDENTITY_GUEST, constant, &c).map(|_| ()).expect_err("r0 may be returned unchanged");
        assert!(error.contains("may return unchanged"), "{error}");
        let writes = "fn @g() -> () { entry:\n write_reg[0, bv32] 7:bv32\n ret }";
        assert!(export_with(writes, constant, &c).is_ok(), "a result written on every path does not observe its entry value");

        let window = "fn @w(%x: bv32) -> bv32 { entry:\n %b: bv8 = read_mem[bv8, le, align=1] 0x03007eff:bv32\n \
                      %r: bv32 = zext[bv32] %b\n ret %r }";
        let mut c = contract();
        c.regions.push(Region { base: 0x0800_0000, bytes: vec![Byte::ANY; 4], kind: RegionKind::ReadOnly });
        let error = export_with(IDENTITY_GUEST, window, &c).map(|_| ()).expect_err("the spec reads the window");
        assert!(error.contains("outside the contract's"), "{error}");

        let mut c = contract();
        c.registers.insert(RegId(5), WordInit::Range { width: Width::new(65).expect("a width"), lo: 0, hi: 0 });
        assert!(export(IDENTITY_GUEST, &c).is_err(), "an invalid domain width refuses");
        let mut c = contract();
        c.regions.push(Region { base: u64::MAX, bytes: vec![Byte::ANY], kind: RegionKind::Ram });
        let error = export(IDENTITY_GUEST, &c).map(|_| ()).expect_err("a region at the top of the address space");
        assert!(error.contains("GBA address space"), "{error}");
        // M5 review regressions: a region beyond the GBA address space would make the
        // project unloadable, and writable memory in the cartridge ROM windows (matched
        // sections, unmatched padding past them, or a mirror) describes stores the sealed
        // image never holds; all refuse.
        let mut c = contract();
        c.regions.push(Region { base: 0x1_0000_0000, bytes: vec![Byte::ANY], kind: RegionKind::ReadOnly });
        let error = export(IDENTITY_GUEST, &c).map(|_| ()).expect_err("a region beyond 32 bits");
        assert!(error.contains("GBA address space"), "{error}");
        let rom = image();
        let elf = parse_elf(ELF).expect("fixture ELF");
        let cartridge = ExecutableRom::new(&elf, &rom).expect("fixture cartridge");
        let &(start, _) = cartridge.readonly().first().expect("an immutable span");
        let padding = cartridge.readonly().iter().map(|&(s, b)| s + b.len() as u64).max().expect("spans") + 0x100;
        for base in [start, padding, 0x0c00_0000] {
            let mut c = contract();
            c.regions.push(Region { base, bytes: vec![Byte::ANY; 4], kind: RegionKind::Ram });
            let error = export(IDENTITY_GUEST, &c).map(|_| ()).expect_err("RAM over cartridge ROM");
            assert!(error.contains("over read-only cartridge ROM"), "{base:#x}: {error}");
        }
        // Round 3: save-bus bytes are not ordinary memory (byte lanes).
        let mut c = contract();
        c.regions.push(Region { base: 0x0e00_0000, bytes: vec![Byte::ANY; 4], kind: RegionKind::Ram });
        let error = export(IDENTITY_GUEST, &c).map(|_| ()).expect_err("ordinary memory on the save bus");
        assert!(error.contains("save bus"), "{error}");
        // Round 2: a fixed parameter wider than a receipt range refuses (no shift overflow).
        let wide = "fn @w(%x: bv65) -> bv32 { entry:\n %t: bv32 = trunc[bv32] %x\n ret %t }";
        let mut c = contract();
        c.spec_args = vec![Input::Register(RegId(5))];
        c.registers.insert(RegId(5), WordInit::Fixed(Bits::from_u64(Width::new(65).expect("a width"), 0)));
        let error = export_with(IDENTITY_GUEST, wide, &c).map(|_| ()).expect_err("a 65-bit parameter");
        assert!(error.contains("at most 64"), "{error}");
    }

    const IDENTITY_GUEST: &str = "fn @g() -> () { entry: ret }";
}
