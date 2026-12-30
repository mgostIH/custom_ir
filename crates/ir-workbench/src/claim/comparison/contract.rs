use super::*;

/// Subject provenance recorded in a [`ComparisonContract`].
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum SubjectScope {
    Ir,
    Machine,
    Originals,
    SpecAxiom,
}

/// Semantic assumption under which a [`ConditionalEquivalence`] holds.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub enum ComparisonPremise {
    DisjointIo(compare::DisjointIoDomain),
    DefaultMxcsr,
    Canonical48,
    AlignedLoads,
    PreparedPrivateStack,
    PrivateStack {
        sp: RegId,
        frame: u64,
        alignment: u64,
        residue: u64,
        single_canonical_half: bool,
    },
    ZeroExtend {
        reg: RegId,
        bits: u16,
    },
    SideOverlay {
        side: u8,
        sha1: String,
    },
    InitReg {
        reg: RegId,
        value: String,
    },
    PinnedRamSpan {
        base: u64,
        len: usize,
    },
    SpecConstraint(String),
    ReceiptPremise(PremiseId),
    SiteAxiom(PremiseId),
}

/// Exact contract metadata bound to a sealed relational comparison verdict.
/// [`RelationalVerdict::require_under`] checks full equality against this value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ComparisonContract {
    pub disjoint_io: Option<compare::DisjointIoDomain>,
    pub subject_scope: [SubjectScope; 2],
    pub subject_ids: [String; 2],
    pub observe: Observe,
    pub canonical_48: bool,
    pub canonical_stack: bool,
    pub assume_default_mxcsr: bool,
    pub aligned_loads: bool,
    pub prepared_private_stack: bool,
    pub private_stack: Option<(RegId, u64, u64, u64)>,
    pub zero_extend: BTreeMap<RegId, u16>,
    pub entry_widths: BTreeMap<RegId, Width>,
    pub side_tables: [Option<String>; 2],
    pub side_images: [Option<String>; 2],
    pub unverified_machine_image: [bool; 2],
    pub registers: BTreeSet<RegId>,
    pub init_regs: BTreeMap<RegId, String>,
    pub ram_spans: BTreeSet<(u64, usize)>,
    pub spec_constraints: BTreeSet<String>,
    pub spec_fingerprint: Option<String>,
    pub receipt_premises: BTreeSet<PremiseId>,
    pub site_axioms: BTreeSet<PremiseId>,
}

fn sha1_hex(bytes: &[u8]) -> String {
    arch_common::hex_bytes(&arch_common::image_sha1(bytes))
}

fn hash_spans(tag: &[u8], spans: &[(u64, &[u8])]) -> Option<String> {
    if spans.is_empty() {
        return None;
    }
    let mut buf = Vec::new();
    buf.extend_from_slice(tag);
    buf.extend_from_slice(&(spans.len() as u64).to_le_bytes());
    for &(base, bytes) in spans {
        buf.extend_from_slice(&base.to_le_bytes());
        buf.extend_from_slice(&(bytes.len() as u64).to_le_bytes());
        buf.extend_from_slice(bytes);
    }
    Some(sha1_hex(&buf))
}

fn hash_side_table(side: &compare::Side<'_>) -> Option<String> {
    let table = side.table.as_ref()?;
    let mut buf = Vec::new();
    buf.extend_from_slice(b"custom-ir-side-table-v1\0");
    buf.extend_from_slice(&table.base.to_le_bytes());
    buf.extend_from_slice(&(table.bytes.len() as u64).to_le_bytes());
    buf.extend_from_slice(&table.bytes);
    Some(sha1_hex(&buf))
}

fn hash_side_image(side: &compare::Side<'_>) -> Option<String> {
    hash_spans(b"custom-ir-side-image-v1\0", side.image.spans())
}

fn subject_scope(body: ComparisonBody<'_, '_>) -> SubjectScope {
    match body {
        ComparisonBody::Ir(_) => SubjectScope::Ir,
        ComparisonBody::Machine(_) => SubjectScope::Machine,
        ComparisonBody::Originals(_) => SubjectScope::Originals,
    }
}

fn format_placement(placement: ir_image::Placement) -> String {
    match placement {
        ir_image::Placement::Elf { load_base, pie, protected_relro } => {
            format!("elf:{load_base:#x}:pie={pie}:relro={protected_relro}")
        }
        ir_image::Placement::Pe { preferred, load_base } => {
            format!("pe:{preferred:#x}:{load_base:#x}")
        }
        ir_image::Placement::MappedBoot { entry } => format!("boot:{entry:#x}"),
        ir_image::Placement::Cartridge { load_base } => format!("cart:{load_base:#x}"),
    }
}

fn subject_id(body: ComparisonBody<'_, '_>) -> String {
    match body {
        ComparisonBody::Ir(f) => format!("ir:{}", sha1_hex(f.to_string().as_bytes())),
        ComparisonBody::Machine(s) => {
            let placement = format_placement(s.image().mapping().placement());
            match s.entry {
                Some(entry) => format!("machine:{}:{placement}:ctx{}:{:#x}", s.image().digest(), entry.context.0, entry.pc),
                None => format!("machine:{}:{placement}", s.image().digest()),
            }
        }
        ComparisonBody::Originals(plan) => {
            format!("originals:{}", arch_common::hex_bytes(&plan.plan().subject_fingerprint()))
        }
    }
}

fn push_addr(buf: &mut Vec<u8>, addr: Address) {
    buf.extend_from_slice(&addr.context.0.to_le_bytes());
    buf.extend_from_slice(&addr.pc.to_le_bytes());
}

fn push_base(buf: &mut Vec<u8>, base: ir_sat::spec::Base) {
    match base {
        ir_sat::spec::Base::Absolute(a) => {
            buf.push(0);
            buf.extend_from_slice(&a.to_le_bytes());
        }
        ir_sat::spec::Base::EntryReg(r) => {
            buf.push(1);
            buf.extend_from_slice(&r.0.to_le_bytes());
        }
        ir_sat::spec::Base::EntrySp => {
            buf.push(2);
        }
    }
}

fn push_span(buf: &mut Vec<u8>, span: ir_sat::spec::ByteSpan) {
    push_base(buf, span.base);
    buf.extend_from_slice(&span.displacement.to_le_bytes());
    buf.extend_from_slice(&span.len.get().to_le_bytes());
}

fn format_span(span: ir_sat::spec::ByteSpan) -> String {
    let base = match span.base {
        ir_sat::spec::Base::Absolute(a) => format!("abs:{a:#x}"),
        ir_sat::spec::Base::EntryReg(r) => format!("reg:{}", r.0),
        ir_sat::spec::Base::EntrySp => "sp".into(),
    };
    format!("{base}+{}:{}", span.displacement, span.len.get())
}

fn push_memory_word(buf: &mut Vec<u8>, word: ir_sat::spec::MemoryWord) {
    push_span(buf, word.span);
    buf.push(match word.endian {
        ir_core::ast::Endian::Little => 0,
        ir_core::ast::Endian::Big => 1,
    });
}

fn push_bits(buf: &mut Vec<u8>, bits: &ir_core::ast::Bits) {
    buf.extend_from_slice(&bits.width().bits().to_le_bytes());
    let le = bits.to_le_bytes();
    buf.extend_from_slice(&(le.len() as u64).to_le_bytes());
    buf.extend_from_slice(&le);
}

fn format_word_init(init: &ir_sat::spec::WordInit) -> String {
    match init {
        ir_sat::spec::WordInit::Full(w) => format!("full:{}", w.bits()),
        ir_sat::spec::WordInit::Fixed(b) => format!("fixed:{}:{}", b.width().bits(), arch_common::hex_bytes(&b.to_le_bytes())),
        ir_sat::spec::WordInit::Range { lo, hi } => format!(
            "range:{}:{}..{}",
            lo.width().bits(),
            arch_common::hex_bytes(&lo.to_le_bytes()),
            arch_common::hex_bytes(&hi.to_le_bytes())
        ),
    }
}

fn push_site_plan(buf: &mut Vec<u8>, tag: u8, plan: Option<&SiteAxiomPlan>) {
    buf.push(tag);
    let Some(plan) = plan else {
        buf.push(0);
        return;
    };
    buf.push(1);
    buf.extend_from_slice(&(plan.sites.len() as u64).to_le_bytes());
    for (&(owner, block), site) in &plan.sites {
        match owner {
            None => buf.push(0),
            Some(addr) => {
                buf.push(1);
                push_addr(buf, addr);
            }
        }
        buf.extend_from_slice(&block.0.to_le_bytes());
        match site {
            ir_sat::spec::SiteAxiom::Pure {
                premise, site, arg_regs, result_regs, preserved, stack_pointer, stack_adjust,
            } => {
                buf.push(0);
                buf.extend_from_slice(premise.key().bytes());
                push_addr(buf, *site);
                buf.extend_from_slice(&(arg_regs.len() as u64).to_le_bytes());
                for r in arg_regs { buf.extend_from_slice(&r.0.to_le_bytes()); }
                buf.extend_from_slice(&(result_regs.len() as u64).to_le_bytes());
                for r in result_regs { buf.extend_from_slice(&r.0.to_le_bytes()); }
                buf.extend_from_slice(&(preserved.len() as u64).to_le_bytes());
                for r in preserved { buf.extend_from_slice(&r.0.to_le_bytes()); }
                buf.push(u8::from(stack_pointer.is_some()));
                if let Some(sp) = stack_pointer { buf.extend_from_slice(&sp.0.to_le_bytes()); }
                buf.extend_from_slice(&stack_adjust.to_le_bytes());
            }
            ir_sat::spec::SiteAxiom::Entropy {
                premise, site, result_reg, preserved, stack_pointer, stack_adjust,
            } => {
                buf.push(1);
                buf.extend_from_slice(premise.key().bytes());
                push_addr(buf, *site);
                buf.extend_from_slice(&result_reg.0.to_le_bytes());
                buf.extend_from_slice(&(preserved.len() as u64).to_le_bytes());
                for r in preserved { buf.extend_from_slice(&r.0.to_le_bytes()); }
                buf.push(u8::from(stack_pointer.is_some()));
                if let Some(sp) = stack_pointer { buf.extend_from_slice(&sp.0.to_le_bytes()); }
                buf.extend_from_slice(&stack_adjust.to_le_bytes());
            }
            ir_sat::spec::SiteAxiom::ConditionalDispatch {
                premise, site, resume, targets, stack_pointer, stack_adjust,
            } => {
                buf.push(2);
                buf.extend_from_slice(premise.key().bytes());
                push_addr(buf, *site);
                push_addr(buf, *resume);
                buf.extend_from_slice(&(targets.len() as u64).to_le_bytes());
                for (addr, func) in targets {
                    push_addr(buf, *addr);
                    let body = func.to_string();
                    let digest = arch_common::image_sha1(body.as_bytes());
                    buf.extend_from_slice(&digest);
                }
                buf.push(u8::from(stack_pointer.is_some()));
                if let Some(sp) = stack_pointer { buf.extend_from_slice(&sp.0.to_le_bytes()); }
                buf.extend_from_slice(&stack_adjust.to_le_bytes());
            }
        }
    }
}

fn push_source(buf: &mut Vec<u8>, src: &ir_sat::spec::Source) {
    match src {
        ir_sat::spec::Source::Constant(b) => {
            buf.push(0);
            push_bits(buf, b);
        }
        ir_sat::spec::Source::Register(r) => {
            buf.push(1);
            buf.extend_from_slice(&r.0.to_le_bytes());
        }
        ir_sat::spec::Source::Memory(word) => {
            buf.push(2);
            push_memory_word(buf, *word);
        }
    }
}

fn push_output(buf: &mut Vec<u8>, out: ir_sat::spec::Output) {
    match out {
        ir_sat::spec::Output::Return(idx) => {
            buf.push(0);
            buf.extend_from_slice(&(idx as u64).to_le_bytes());
        }
        ir_sat::spec::Output::Register(r) => {
            buf.push(1);
            buf.extend_from_slice(&r.0.to_le_bytes());
        }
        ir_sat::spec::Output::Memory(word) => {
            buf.push(2);
            push_memory_word(buf, word);
        }
    }
}

pub(super) fn derive_spec_contract(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<&SiteAxiomPlan>,
    mut receipt_premises: BTreeSet<PremiseId>,
    site_axioms: BTreeSet<PremiseId>,
) -> ComparisonContract {
    let default_mxcsr_id = PremiseId::default_mxcsr();
    let removed_mxcsr = receipt_premises.remove(&default_mxcsr_id);
    let assume_default_mxcsr = removed_mxcsr
        || contract.machine.as_ref().is_some_and(|p| p.lift_policy().default_mxcsr)
        || left.mxcsr
        || right.mxcsr;
    let mut init_regs = BTreeMap::new();
    for (&reg, init) in &contract.registers {
        match init {
            ir_sat::spec::WordInit::Full(_) => {}
            other @ (ir_sat::spec::WordInit::Fixed(_) | ir_sat::spec::WordInit::Range { .. }) => {
                init_regs.insert(reg, format_word_init(other));
            }
        }
    }
    let mut ram_spans = BTreeSet::new();
    let mut spec_constraints = BTreeSet::new();
    for region in &contract.regions {
        let len = region.bytes.len();
        match (region.kind, region.span.base) {
            (ir_sat::spec::RegionKind::Ram, ir_sat::spec::Base::Absolute(base)) => {
                if let Some(addr) = base.checked_add_signed(region.span.displacement) {
                    ram_spans.insert((addr, len));
                } else {
                    spec_constraints.insert(format!("region:Ram:{}", format_span(region.span)));
                }
            }
            (kind, _) => {
                spec_constraints.insert(format!("region:{kind:?}:{}", format_span(region.span)));
            }
        }
    }
    let rule = contract.address_rule();
    spec_constraints.insert(format!("address_rule:{rule:?}"));
    if contract.binary_bus != ir_sat::spec::Bus::Flat || contract.spec_bus != ir_sat::spec::Bus::Flat {
        spec_constraints.insert(format!("bus:{:?}/{:?}", contract.binary_bus, contract.spec_bus));
    }
    if contract.symbolic_undefined_flags {
        spec_constraints.insert("symbolic_undefined_flags".into());
    }
    if !contract.outputs.is_empty() {
        spec_constraints.insert(format!("outputs:{}", contract.outputs.len()));
    }
    if !contract.preserved.is_empty() {
        spec_constraints.insert(format!("preserved:{}", contract.preserved.len()));
    }
    if contract.binary_exit != ir_sat::spec::BinaryExit::Return {
        spec_constraints.insert(format!("binary_exit:{:?}", contract.binary_exit));
    }
    if !contract.binary_args.is_empty() || !contract.spec_args.is_empty() {
        spec_constraints.insert(format!("args:{}/{}", contract.binary_args.len(), contract.spec_args.len()));
    }
    // Canonical deterministic encoding (no Debug formatting of randomized maps).
    let mut fp_buf = Vec::new();
    fp_buf.extend_from_slice(b"custom-ir-spec-contract-v3\0");
    for subject in [left, right] {
        let dig = subject.image_digest().as_bytes();
        fp_buf.extend_from_slice(&(dig.len() as u64).to_le_bytes());
        fp_buf.extend_from_slice(dig);
        let placement = format_placement(subject.image_placement());
        fp_buf.extend_from_slice(&(placement.len() as u64).to_le_bytes());
        fp_buf.extend_from_slice(placement.as_bytes());
        push_addr(&mut fp_buf, subject.program().entry());
        fp_buf.push(subject.program().machine() as u8);
        fp_buf.push(u8::from(subject.mxcsr));
    }
    fp_buf.extend_from_slice(&(contract.registers.len() as u64).to_le_bytes());
    for (&reg, init) in &contract.registers {
        fp_buf.extend_from_slice(&reg.0.to_le_bytes());
        match init {
            ir_sat::spec::WordInit::Full(w) => {
                fp_buf.push(0);
                fp_buf.extend_from_slice(&w.bits().to_le_bytes());
            }
            ir_sat::spec::WordInit::Fixed(b) => {
                fp_buf.push(1);
                push_bits(&mut fp_buf, b);
            }
            ir_sat::spec::WordInit::Range { lo, hi } => {
                fp_buf.push(2);
                push_bits(&mut fp_buf, lo);
                push_bits(&mut fp_buf, hi);
            }
        }
    }
    fp_buf.extend_from_slice(&(contract.regions.len() as u64).to_le_bytes());
    for region in &contract.regions {
        fp_buf.push(match region.kind {
            ir_sat::spec::RegionKind::Ram => 0,
            ir_sat::spec::RegionKind::ReadOnly => 1,
            ir_sat::spec::RegionKind::ObservedRam => 2,
            ir_sat::spec::RegionKind::MmioWrite => 3,
        });
        push_span(&mut fp_buf, region.span);
        fp_buf.extend_from_slice(&(region.bytes.len() as u64).to_le_bytes());
        for b in &region.bytes {
            fp_buf.push(b.value);
            fp_buf.push(b.free);
        }
    }
    fp_buf.extend_from_slice(&(contract.binary_args.len() as u64).to_le_bytes());
    for src in &contract.binary_args { push_source(&mut fp_buf, src); }
    fp_buf.extend_from_slice(&(contract.spec_args.len() as u64).to_le_bytes());
    for src in &contract.spec_args { push_source(&mut fp_buf, src); }
    fp_buf.extend_from_slice(&(contract.outputs.len() as u64).to_le_bytes());
    for &(l, r) in &contract.outputs {
        push_output(&mut fp_buf, l);
        push_output(&mut fp_buf, r);
    }
    fp_buf.extend_from_slice(&(contract.preserved.len() as u64).to_le_bytes());
    for &r in &contract.preserved { fp_buf.extend_from_slice(&r.0.to_le_bytes()); }
    match contract.binary_exit {
        ir_sat::spec::BinaryExit::Return => fp_buf.push(0),
        ir_sat::spec::BinaryExit::Indirect(a) => {
            fp_buf.push(1);
            push_addr(&mut fp_buf, a);
        }
        ir_sat::spec::BinaryExit::MachineReturn => fp_buf.push(2),
    }
    fp_buf.push(contract.binary_bus as u8);
    fp_buf.push(contract.spec_bus as u8);
    fp_buf.push(rule as u8);
    fp_buf.push(u8::from(contract.symbolic_undefined_flags));
    fp_buf.push(u8::from(contract.machine.is_some()));
    if let Some(m) = &contract.machine {
        fp_buf.push(m.machine() as u8);
        push_addr(&mut fp_buf, m.entry());
        fp_buf.push(u8::from(m.lift_policy().default_mxcsr));
    }
    push_site_plan(&mut fp_buf, 0, contract.site_axioms.as_deref());
    push_site_plan(&mut fp_buf, 1, r_plan);
    let spec_fingerprint = Some(sha1_hex(&fp_buf));

    let mem_outputs = contract
        .outputs
        .iter()
        .filter(|(l, r)| matches!(l, ir_sat::spec::Output::Memory(_)) || matches!(r, ir_sat::spec::Output::Memory(_)))
        .count();
    let all_ram_covered = all_ram_bytes_observed(contract);
    if mem_outputs > 0 && !all_ram_covered {
        spec_constraints.insert(format!("partial_memory_outputs:{mem_outputs}"));
    }
    let mut observed_registers = BTreeSet::new();
    for &(l, r) in &contract.outputs {
        if let ir_sat::spec::Output::Register(reg) = l {
            observed_registers.insert(reg);
        }
        if let ir_sat::spec::Output::Register(reg) = r {
            observed_registers.insert(reg);
        }
        match (l, r) {
            (ir_sat::spec::Output::Memory(a), ir_sat::spec::Output::Memory(b)) if a == b => {
                spec_constraints.insert(format!("observed_ram:{}", format_span(a.span)));
            }
            (ir_sat::spec::Output::Memory(a), ir_sat::spec::Output::Memory(b)) => {
                spec_constraints.insert(format!("observed_ram_left:{}", format_span(a.span)));
                spec_constraints.insert(format!("observed_ram_right:{}", format_span(b.span)));
            }
            (ir_sat::spec::Output::Memory(a), ir_sat::spec::Output::Return(_) | ir_sat::spec::Output::Register(_)) => {
                spec_constraints.insert(format!("observed_ram_left:{}", format_span(a.span)));
            }
            (ir_sat::spec::Output::Return(_) | ir_sat::spec::Output::Register(_), ir_sat::spec::Output::Memory(b)) => {
                spec_constraints.insert(format!("observed_ram_right:{}", format_span(b.span)));
            }
            (
                ir_sat::spec::Output::Return(_) | ir_sat::spec::Output::Register(_),
                ir_sat::spec::Output::Return(_) | ir_sat::spec::Output::Register(_),
            ) => {}
        }
    }
    // `Observe::Ram` is reserved for contracts that observe every byte of every
    // `RegionKind::Ram` region (including private stack). Partial memory output
    // spans are recorded explicitly in `spec_constraints` as `observed_ram:...`.
    let observe = if all_ram_covered {
        Observe::Ram
    } else if contract.regions.iter().any(|r| {
        matches!(r.kind, ir_sat::spec::RegionKind::ObservedRam | ir_sat::spec::RegionKind::MmioWrite)
    }) {
        Observe::Events
    } else {
        Observe::Return
    };
    let left_place = format_placement(left.image_placement());
    let right_place = format_placement(right.image_placement());
    let subject_ids = [
        format!("spec:{}:{left_place}:ctx{}:{:#x}", left.image_digest(), left.program().entry().context.0, left.program().entry().pc),
        format!("spec:{}:{right_place}:ctx{}:{:#x}", right.image_digest(), right.program().entry().context.0, right.program().entry().pc),
    ];
    ComparisonContract {
        disjoint_io: None,
        subject_scope: [SubjectScope::SpecAxiom, SubjectScope::SpecAxiom],
        subject_ids,
        observe,
        canonical_48: false,
        canonical_stack: false,
        assume_default_mxcsr,
        aligned_loads: false,
        prepared_private_stack: false,
        private_stack: None,
        zero_extend: BTreeMap::new(),
        entry_widths: BTreeMap::new(),
        side_tables: [None, None],
        side_images: [None, None],
        unverified_machine_image: [false, false],
        registers: observed_registers,
        init_regs,
        ram_spans,
        spec_constraints,
        spec_fingerprint,
        receipt_premises,
        site_axioms,
    }
}

pub(super) fn all_ram_bytes_observed(contract: &SpecContract) -> bool {
    let mut ram_regions = contract.regions.iter().filter(|r| r.kind == ir_sat::spec::RegionKind::Ram).peekable();
    if ram_regions.peek().is_none() {
        return false;
    }
    let machine_sp = contract.machine.as_ref().and_then(|p| p.machine_body()).map(|b| b.sp);
    let key = |span: ir_sat::spec::ByteSpan| -> (Option<ir_sat::spec::Base>, i128, i128) {
        match span.base {
            ir_sat::spec::Base::Absolute(base) => {
                let start = i128::from(base) + i128::from(span.displacement);
                (None, start, start + i128::from(span.len.get()))
            }
            ir_sat::spec::Base::EntrySp => {
                let base = machine_sp.map_or(ir_sat::spec::Base::EntrySp, ir_sat::spec::Base::EntryReg);
                let start = i128::from(span.displacement);
                (Some(base), start, start + i128::from(span.len.get()))
            }
            rel @ ir_sat::spec::Base::EntryReg(_) => {
                let start = i128::from(span.displacement);
                (Some(rel), start, start + i128::from(span.len.get()))
            }
        }
    };
    // Collect symmetric (left == right after normalization) memory output intervals.
    let mut covered: Vec<(Option<ir_sat::spec::Base>, i128, i128)> = Vec::new();
    for &(l, r) in &contract.outputs {
        if let (ir_sat::spec::Output::Memory(a), ir_sat::spec::Output::Memory(b)) = (l, r) {
            let ka = key(a.span);
            if ka == key(b.span) && a.endian == b.endian {
                covered.push(ka);
            }
        }
    }
    for region in ram_regions {
        let (rk, mut cursor, target_end) = key(region.span);
        let mut intervals: Vec<(i128, i128)> = covered
            .iter()
            .filter(|&&(bk, _, _)| bk == rk)
            .map(|&(_, s, e)| (s, e))
            .collect();
        intervals.sort_unstable();
        for (s, e) in intervals {
            if s > cursor {
                break;
            }
            if e > cursor {
                cursor = e;
            }
            if cursor >= target_end {
                break;
            }
        }
        if cursor < target_end {
            return false;
        }
    }
    true
}

impl ComparisonContract {
    /// Contract with default return observation and zero extra assumptions for two machine subjects.
    pub fn closed(registers: BTreeSet<RegId>) -> Self {
        Self::closed_for([String::new(), String::new()], registers)
    }

    /// Contract with default return observation and zero extra assumptions for an explicit subject pair.
    pub fn closed_for(subject_ids: [String; 2], registers: BTreeSet<RegId>) -> Self {
        Self {
            disjoint_io: None,
            subject_scope: [SubjectScope::Machine, SubjectScope::Machine],
            subject_ids,
            observe: Observe::Return,
            canonical_48: false,
            canonical_stack: false,
            assume_default_mxcsr: false,
            aligned_loads: false,
            prepared_private_stack: false,
            private_stack: None,
            zero_extend: BTreeMap::new(),
            entry_widths: BTreeMap::new(),
            side_tables: [None, None],
            side_images: [None, None],
            unverified_machine_image: [false, false],
            registers,
            init_regs: BTreeMap::new(),
            ram_spans: BTreeSet::new(),
            spec_constraints: BTreeSet::new(),
            spec_fingerprint: None,
            receipt_premises: BTreeSet::new(),
            site_axioms: BTreeSet::new(),
        }
    }

    pub fn from_sat_contract(
        left: ComparisonBody<'_, '_>,
        right: ComparisonBody<'_, '_>,
        c: &Contract<'_>,
        aligned_loads: bool,
        mut receipt_premises: BTreeSet<PremiseId>,
    ) -> Self {
        let default_mxcsr_id = PremiseId::default_mxcsr();
        let removed_mxcsr = receipt_premises.remove(&default_mxcsr_id);
        let assume_default_mxcsr = c.assume_default_mxcsr || removed_mxcsr;
        let canonical_stack = c.private_stack.is_some() && c.canonical_stack;
        let prepared_private_stack = matches!(left, ComparisonBody::Machine(s) if s.prepared.frame().is_some())
            || matches!(right, ComparisonBody::Machine(s) if s.prepared.frame().is_some());
        let side_tables = [hash_side_table(&c.sides[0]), hash_side_table(&c.sides[1])];
        let side_images = [hash_side_image(&c.sides[0]), hash_side_image(&c.sides[1])];
        let verify_machine_img = |body: ComparisonBody<'_, '_>, side: &compare::Side<'_>| -> bool {
            match body {
                ComparisonBody::Ir(_) => false,
                ComparisonBody::Originals(_) => true,
                ComparisonBody::Machine(s) => {
                    let expected = s.image().numeric().into_spans();
                    side.image.spans() != expected.as_slice()
                }
            }
        };
        let unverified_machine_image = [
            verify_machine_img(left, &c.sides[0]),
            verify_machine_img(right, &c.sides[1]),
        ];
        Self {
            disjoint_io: c.disjoint_io,
            subject_scope: [subject_scope(left), subject_scope(right)],
            subject_ids: [subject_id(left), subject_id(right)],
            observe: c.observe,
            canonical_48: c.canonical_48,
            canonical_stack,
            assume_default_mxcsr,
            aligned_loads,
            prepared_private_stack,
            private_stack: c.private_stack.map(|p| (p.sp, p.frame, p.alignment, c.entry_stack_residue)),
            zero_extend: c.zero_extend.clone(),
            entry_widths: c.entry_widths.clone(),
            side_tables,
            side_images,
            unverified_machine_image,
            registers: c.registers.clone(),
            init_regs: BTreeMap::new(),
            ram_spans: BTreeSet::new(),
            spec_constraints: BTreeSet::new(),
            spec_fingerprint: None,
            receipt_premises,
            site_axioms: BTreeSet::new(),
        }
    }

    /// Sorted, deduplicated semantic assumptions implied by this contract.
    pub fn premises(&self) -> Vec<ComparisonPremise> {
        let mut out = Vec::new();
        if let Some(domain) = self.disjoint_io {
            out.push(ComparisonPremise::DisjointIo(domain));
        }
        if self.assume_default_mxcsr {
            out.push(ComparisonPremise::DefaultMxcsr);
        }
        if self.canonical_48 {
            out.push(ComparisonPremise::Canonical48);
        }
        if self.aligned_loads {
            out.push(ComparisonPremise::AlignedLoads);
        }
        if self.prepared_private_stack {
            out.push(ComparisonPremise::PreparedPrivateStack);
        }
        if let Some((sp, frame, alignment, residue)) = self.private_stack {
            out.push(ComparisonPremise::PrivateStack {
                sp,
                frame,
                alignment,
                residue,
                single_canonical_half: self.canonical_stack,
            });
        }
        for (&reg, &bits) in &self.zero_extend {
            out.push(ComparisonPremise::ZeroExtend { reg, bits });
        }
        for (idx, table) in self.side_tables.iter().enumerate() {
            if let Some(sha1) = table {
                out.push(ComparisonPremise::SideOverlay {
                    side: idx as u8,
                    sha1: format!("table:{sha1}"),
                });
            }
        }
        for (idx, img) in self.side_images.iter().enumerate() {
            if let Some(sha1) = img
                && self.subject_scope[idx] == SubjectScope::Ir
            {
                out.push(ComparisonPremise::SideOverlay {
                    side: idx as u8,
                    sha1: format!("image:{sha1}"),
                });
            } else if self.unverified_machine_image[idx] {
                out.push(ComparisonPremise::SideOverlay {
                    side: idx as u8,
                    sha1: format!("unverified_image:{}", img.as_deref().unwrap_or("empty")),
                });
            }
        }
        for (&reg, value) in &self.init_regs {
            out.push(ComparisonPremise::InitReg { reg, value: value.clone() });
        }
        for &(base, len) in &self.ram_spans {
            out.push(ComparisonPremise::PinnedRamSpan { base, len });
        }
        for constraint in &self.spec_constraints {
            out.push(ComparisonPremise::SpecConstraint(constraint.clone()));
        }
        for &id in &self.receipt_premises {
            out.push(ComparisonPremise::ReceiptPremise(id));
        }
        for &id in &self.site_axioms {
            out.push(ComparisonPremise::SiteAxiom(id));
        }
        out.sort();
        out.dedup();
        out
    }

    pub fn is_closed(&self) -> bool {
        self.premises().is_empty()
    }
}
