use super::*;
use ir_sat::{
    compare::{self, Contract, Observe, Verdict},
    equiv::{RamExit, RamLimits},
    receipt::{Axiom, MachineKind, Program, RamPlan},
    spec::{
        Contract as SpecContract, ExactLimits, SiteAxiomPlan,
        axioms::{AxiomVerdict, compare_with_axioms},
    },
};

use ir_core::ast::{RegId, Width};
use ir_sat::receipt::PremiseId;
use std::collections::BTreeSet;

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

fn derive_spec_contract(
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

fn all_ram_bytes_observed(contract: &SpecContract) -> bool {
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

/// Proof strategy that discharged a relational equivalence verdict.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RelationalProofKind {
    Complete,
    Specialized { residual_blocks: [Option<usize>; 2] },
    Lockstep { headers: [usize; 2], equalities: usize },
    PhasedLockstep { headers: [usize; 2], strides: [usize; 2], equalities: usize },
    AxiomCertificate(String),
}

/// Sealed proof token for unconditional behavioral equivalence (zero extra assumptions).
/// Cannot be constructed outside `ir_workbench::claim::comparison` or deserialized.
#[derive(Debug)]
pub struct ClosedEquivalence {
    contract: ComparisonContract,
    proof: RelationalProofKind,
}

impl ClosedEquivalence {
    fn mint(contract: ComparisonContract, proof: RelationalProofKind) -> Self {
        assert!(contract.is_closed(), "cannot mint ClosedEquivalence with non-empty premises");
        Self { contract, proof }
    }

    pub fn contract(&self) -> &ComparisonContract { &self.contract }
    pub fn proof(&self) -> &RelationalProofKind { &self.proof }
}

/// Sealed proof token for equivalence holding under non-empty explicit premises.
/// Cannot be constructed outside `ir_workbench::claim::comparison` or deserialized.
#[derive(Debug)]
pub struct ConditionalEquivalence {
    contract: ComparisonContract,
    premises: Vec<ComparisonPremise>,
    proof: RelationalProofKind,
}

impl ConditionalEquivalence {
    fn mint(contract: ComparisonContract, premises: Vec<ComparisonPremise>, proof: RelationalProofKind) -> Self {
        assert!(!premises.is_empty(), "ConditionalEquivalence requires at least one premise");
        assert_eq!(premises, contract.premises(), "ConditionalEquivalence premises must match contract");
        Self { contract, premises, proof }
    }

    pub fn contract(&self) -> &ComparisonContract { &self.contract }
    pub fn premises(&self) -> &[ComparisonPremise] { &self.premises }
    pub fn proof(&self) -> &RelationalProofKind { &self.proof }
}

/// Borrowed proof reference returned by [`RelationalVerdict::require_under`].
#[derive(Clone, Copy, Debug)]
pub enum EquivalenceRef<'a> {
    Closed(&'a ClosedEquivalence),
    Conditional(&'a ConditionalEquivalence),
}

impl<'a> EquivalenceRef<'a> {
    pub fn contract(self) -> &'a ComparisonContract {
        match self {
            Self::Closed(c) => c.contract(),
            Self::Conditional(c) => c.contract(),
        }
    }

    pub fn proof(self) -> &'a RelationalProofKind {
        match self {
            Self::Closed(c) => c.proof(),
            Self::Conditional(c) => c.proof(),
        }
    }

    pub fn premises(self) -> &'a [ComparisonPremise] {
        match self {
            Self::Closed(_) => &[],
            Self::Conditional(c) => c.premises(),
        }
    }
}

/// Replayed concrete difference between the two compared subjects.
#[derive(Debug)]
pub struct ReplayedDifference {
    first: String,
    faults: [Option<String>; 2],
    scope: &'static str,
    binary_outputs: Option<String>,
    spec_outputs: Option<String>,
    binary_output_values: Option<Vec<ir_core::ast::Bits>>,
    spec_output_values: Option<Vec<ir_core::ast::Bits>>,
    replay: Option<Box<ir_sat::equiv::RamCounterexample>>,
}

impl ReplayedDifference {
    pub fn first(&self) -> &str { &self.first }
    pub fn faults(&self) -> &[Option<String>; 2] { &self.faults }
    pub fn scope(&self) -> &'static str { self.scope }
    pub fn binary_outputs(&self) -> Option<&str> { self.binary_outputs.as_deref() }
    pub fn spec_outputs(&self) -> Option<&str> { self.spec_outputs.as_deref() }
    /// Structured concrete outputs observed on the binary/left side when available.
    pub fn binary_output_values(&self) -> Option<&[ir_core::ast::Bits]> {
        self.binary_output_values.as_deref()
    }
    /// Structured concrete outputs observed on the spec/right side when available.
    pub fn spec_output_values(&self) -> Option<&[ir_core::ast::Bits]> {
        self.spec_output_values.as_deref()
    }
    pub fn replay(&self) -> Option<&ir_sat::equiv::RamCounterexample> { self.replay.as_deref() }
}

/// Typed reason a relational comparison could neither prove nor concretely refute.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompareBlocker {
    Unreplayed(String),
    AbstractCountermodel {
        reasons: Vec<String>,
        dispatched_target: Option<u64>,
    },
    Unsupported(String),
    BudgetExceeded(String),
    OpenControl(String),
    Unknown { kind: String, reason: String },
}

/// Error returned when a [`RelationalVerdict`] does not satisfy the caller's required proof contract.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CompareExpectationError {
    NotClosed { premises: Vec<ComparisonPremise> },
    ContractMismatch { expected: Box<ComparisonContract>, actual: Box<ComparisonContract> },
    Divergent { first: String },
    Inconclusive(CompareBlocker),
}

impl std::fmt::Display for CompareExpectationError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Self::NotClosed { premises } => write!(f, "expected closed equivalence, got conditional proof ({} premise(s))", premises.len()),
            Self::ContractMismatch { .. } => f.write_str("equivalence contract differs from expected contract"),
            Self::Divergent { first } => write!(f, "comparison diverged at {first}"),
            Self::Inconclusive(blocker) => write!(f, "comparison inconclusive: {blocker:?}"),
        }
    }
}

impl std::error::Error for CompareExpectationError {}

/// Sealed verdict for relational behavioral comparisons.
#[must_use]
#[derive(Debug)]
pub enum RelationalVerdict {
    Equivalent(ClosedEquivalence),
    Conditional(ConditionalEquivalence),
    Divergent(ReplayedDifference),
    Inconclusive(CompareBlocker),
}

impl RelationalVerdict {
    pub fn exit_code(&self) -> u8 {
        match self {
            Self::Equivalent(_) | Self::Conditional(_) => 0,
            Self::Divergent(_) => 1,
            Self::Inconclusive(_) => 2,
        }
    }

    pub fn require_closed(&self) -> Result<&ClosedEquivalence, CompareExpectationError> {
        match self {
            Self::Equivalent(proof) => Ok(proof),
            Self::Conditional(proof) => Err(CompareExpectationError::NotClosed { premises: proof.premises().to_vec() }),
            Self::Divergent(diff) => Err(CompareExpectationError::Divergent { first: diff.first().to_owned() }),
            Self::Inconclusive(blocker) => Err(CompareExpectationError::Inconclusive(blocker.clone())),
        }
    }

    pub fn require_under<'a>(&'a self, expected: &ComparisonContract) -> Result<EquivalenceRef<'a>, CompareExpectationError> {
        match self {
            Self::Equivalent(proof) => {
                if proof.contract() == expected {
                    Ok(EquivalenceRef::Closed(proof))
                } else {
                    Err(CompareExpectationError::ContractMismatch {
                        expected: Box::new(expected.clone()),
                        actual: Box::new(proof.contract().clone()),
                    })
                }
            }
            Self::Conditional(proof) => {
                if proof.contract() == expected {
                    Ok(EquivalenceRef::Conditional(proof))
                } else {
                    Err(CompareExpectationError::ContractMismatch {
                        expected: Box::new(expected.clone()),
                        actual: Box::new(proof.contract().clone()),
                    })
                }
            }
            Self::Divergent(diff) => Err(CompareExpectationError::Divergent { first: diff.first().to_owned() }),
            Self::Inconclusive(blocker) => Err(CompareExpectationError::Inconclusive(blocker.clone())),
        }
    }
}

fn unwrap_sat_proof(proof: compare::Proof, premises: &mut std::collections::BTreeSet<PremiseId>) -> RelationalProofKind {
    match proof {
        compare::Proof::Conditional { premise, proof } => {
            premises.insert(premise);
            unwrap_sat_proof(*proof, premises)
        }
        compare::Proof::Complete => RelationalProofKind::Complete,
        compare::Proof::Specialized { residual_blocks } => RelationalProofKind::Specialized { residual_blocks },
        compare::Proof::Lockstep { headers, equalities } => RelationalProofKind::Lockstep { headers, equalities },
        compare::Proof::PhasedLockstep { headers, strides, equalities } => {
            RelationalProofKind::PhasedLockstep { headers, strides, equalities }
        }
    }
}

fn classify_blocker(kind: &'static str, reason: String) -> CompareBlocker {
    match kind {
        "open_cfg" => CompareBlocker::OpenControl(reason),
        "budget" | "limits" | "timeout" => CompareBlocker::BudgetExceeded(reason),
        "unsupported" => CompareBlocker::Unsupported(reason),
        "replay" | "unreplayed" => CompareBlocker::Unreplayed(reason),
        _ => CompareBlocker::Unknown { kind: kind.to_owned(), reason },
    }
}

/// Explicit lift policy forwarded by [`super::snapshot::compare_snapshot`] so
/// frozen snapshot comparisons enforce parity and preserve every assumption in
/// the sealed [`ComparisonContract`].
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct SnapshotSidePolicy {
    pub default_mxcsr: bool,
    pub aligned_loads: bool,
    pub include_exceptions: bool,
    pub is_x86: bool,
}

/// Execute a relational comparison for a frozen snapshot subject while keeping
/// [`compare_sealed`] and static comparison semantics completely unchanged.
pub(super) fn compare_frozen_sealed<'a>(
    left: ComparisonBody<'a, '_>,
    right: ComparisonBody<'a, '_>,
    c: &mut Contract<'a>,
    limits: RamLimits,
    policy: SnapshotSidePolicy,
) -> Result<(RelationalVerdict, compare::CompareStats), String> {
    if let ComparisonBody::Machine(m) = right {
        if policy.default_mxcsr != m.mxcsr {
            return Err(
                "frozen snapshot and machine subject have mismatched default_mxcsr policies".into(),
            );
        }
        if policy.aligned_loads != m.aligned {
            return Err(
                "frozen snapshot and machine subject have mismatched aligned_loads policies".into(),
            );
        }
        if policy.is_x86 && policy.include_exceptions != !m.canonical_inputs {
            return Err(
                "frozen snapshot and machine subject have mismatched include_exceptions policies"
                    .into(),
            );
        }
    }
    c.canonical_48 = policy.is_x86 && !policy.include_exceptions;
    c.assume_default_mxcsr = policy.default_mxcsr;
    let (verdict, stats) =
        compare_measured_with_policy(left, right, c, limits, Some(policy))?;
    let sealed = match verdict {
        Verdict::Equivalent(proof) => {
            let mut receipt_premises = BTreeSet::new();
            let kind = unwrap_sat_proof(proof, &mut receipt_premises);
            let mut contract = ComparisonContract::from_sat_contract(
                left,
                right,
                c,
                policy.aligned_loads,
                receipt_premises,
            );
            contract.assume_default_mxcsr = policy.default_mxcsr;
            contract.aligned_loads = policy.aligned_loads;
            contract.canonical_48 = policy.is_x86 && !policy.include_exceptions;
            let premises = contract.premises();
            if premises.is_empty() {
                RelationalVerdict::Equivalent(ClosedEquivalence::mint(contract, kind))
            } else {
                RelationalVerdict::Conditional(ConditionalEquivalence::mint(contract, premises, kind))
            }
        }
        Verdict::Divergent(div) => {
            let compare::Divergence { first, faults, replay } = *div;
            RelationalVerdict::Divergent(ReplayedDifference {
                first,
                faults: faults.map(|f| f.map(|fault| format!("{fault:?}"))),
                scope: "relational_replay",
                binary_outputs: None,
                spec_outputs: None,
                binary_output_values: None,
                spec_output_values: None,
                replay: Some(Box::new(replay)),
            })
        }
        Verdict::Unknown { kind, reason } => RelationalVerdict::Inconclusive(classify_blocker(kind, reason)),
    };
    Ok((sealed, stats))
}

/// Execute a relational comparison and return a sealed [`RelationalVerdict`].
pub fn compare_sealed<'a>(
    left: ComparisonBody<'a, '_>,
    right: ComparisonBody<'a, '_>,
    c: &mut Contract<'a>,
    limits: RamLimits,
) -> Result<(RelationalVerdict, compare::CompareStats), String> {
    let any_machine_mxcsr = left.assumes_default_mxcsr().unwrap_or(false)
        || right.assumes_default_mxcsr().unwrap_or(false);
    let aligned_loads = matches!(left, ComparisonBody::Machine(s) if s.aligned)
        || matches!(right, ComparisonBody::Machine(s) if s.aligned);
    if c.assume_default_mxcsr && !any_machine_mxcsr {
        return Err("assume_default_mxcsr requires a machine subject lifted with default MXCSR".into());
    }
    let (verdict, stats) = compare_measured(left, right, c, limits)?;
    let sealed = match verdict {
        Verdict::Equivalent(proof) => {
            let mut receipt_premises = BTreeSet::new();
            let kind = unwrap_sat_proof(proof, &mut receipt_premises);
            let contract = ComparisonContract::from_sat_contract(left, right, c, aligned_loads, receipt_premises);
            let premises = contract.premises();
            if premises.is_empty() {
                RelationalVerdict::Equivalent(ClosedEquivalence::mint(contract, kind))
            } else {
                RelationalVerdict::Conditional(ConditionalEquivalence::mint(contract, premises, kind))
            }
        }
        Verdict::Divergent(div) => {
            let compare::Divergence { first, faults, replay } = *div;
            RelationalVerdict::Divergent(ReplayedDifference {
                first,
                faults: faults.map(|f| f.map(|fault| format!("{fault:?}"))),
                scope: "relational_replay",
                binary_outputs: None,
                spec_outputs: None,
                binary_output_values: None,
                spec_output_values: None,
                replay: Some(Box::new(replay)),
            })
        }
        Verdict::Unknown { kind, reason } => RelationalVerdict::Inconclusive(classify_blocker(kind, reason)),
    };
    Ok((sealed, stats))
}

/// Execute a pinned-RAM or axiom-backed comparison and return a sealed [`RelationalVerdict`].
///
/// The verdict's [`ComparisonContract`] is derived strictly from `contract`, the
/// authenticated `left`/`right` subjects, `r_plan`, and the proved premise set —
/// callers never supply the contract metadata that gets sealed into the token.
pub fn compare_spec_sealed(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
) -> Result<(RelationalVerdict, Vec<Value>), String> {
    compare_spec_sealed_with_diagnostics(left, right, contract, r_plan, limits)
        .map(|(verdict, descs, _)| (verdict, descs))
}

/// Output of [`compare_spec_sealed_with_diagnostics`], separating the sealed
/// verdict from non-authoritative axiom descriptions and abstract assignments.
pub type SpecSealedOutcome = (RelationalVerdict, Vec<Value>, Option<BTreeMap<String, ir_core::ast::Bits>>);

/// Same as [`compare_spec_sealed`], additionally returning abstract countermodel
/// assignments as non-authoritative diagnostics for CLI rendering.
pub fn compare_spec_sealed_with_diagnostics(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
) -> Result<SpecSealedOutcome, String> {
    compare_spec_sealed_inner(left, right, contract, r_plan, limits, None, None)
}

fn compare_spec_sealed_inner(
    left: &AxiomSubject,
    right: &AxiomSubject,
    contract: &SpecContract,
    r_plan: Option<Arc<SiteAxiomPlan>>,
    limits: ExactLimits,
    auth_left: Option<&AuthenticatedPlan>,
    auth_right: Option<&AuthenticatedPlan>,
) -> Result<SpecSealedOutcome, String> {
    left.check_peer(right, contract.site_axioms.is_some() || r_plan.is_some())?;
    if left.program.machine() == MachineKind::GbaAapcs && contract.binary_bus != ir_sat::spec::Bus::Gba {
        return Err("GBA pinned comparisons require the physical GBA bus".into());
    }
    if left.program.machine() == MachineKind::MipsO32N64 && contract.machine.is_none() {
        return Err("O32 pinned comparisons require a signed-pointer machine binding".into());
    }
    // Public prepared contracts can be edited or paired with another right subject.
    check_writable_code(left, right, contract)?;
    check_n64_region_aliases(left.program.machine(), contract)?;
    if left.mxcsr || right.mxcsr {
        let valid_mxcsr = matches!(
            contract.registers.get(&arch_common::registers::x86::MXCSR),
            Some(ir_sat::spec::WordInit::Fixed(bits))
                if bits.width() == Width::B32 && (bits.low_u64() & !0x603f) == 0x1f80
        );
        if !valid_mxcsr {
            return Err(
                "default-MXCSR comparison requires an explicit fixed 32-bit MXCSR matching MXCSR & !0x603f == 0x1f80".into(),
            );
        }
    }
    if contract.calls.is_some() {
        return Ok((
            RelationalVerdict::Inconclusive(CompareBlocker::Unsupported(
                "compare_spec_sealed does not accept unauthenticated contract.calls".into(),
            )),
            Vec::new(),
            None,
        ));
    }
    if contract.binary_bus != contract.spec_bus {
        return Ok((
            RelationalVerdict::Inconclusive(CompareBlocker::Unsupported(
                "compare_spec_sealed requires binary_bus == spec_bus".into(),
            )),
            Vec::new(),
            None,
        ));
    }
    if contract.binary_exit == ir_sat::spec::BinaryExit::MachineReturn {
        return Ok((
            RelationalVerdict::Inconclusive(CompareBlocker::Unsupported(
                "compare_spec_sealed does not support BinaryExit::MachineReturn in compare mode".into(),
            )),
            Vec::new(),
            None,
        ));
    }
    if !contract.loops.is_empty() || contract.requires.is_some() || contract.postcondition.is_some() {
        return Ok((
            RelationalVerdict::Inconclusive(CompareBlocker::Unsupported(
                "compare_spec_sealed does not support loops, requires, or postcondition".into(),
            )),
            Vec::new(),
            None,
        ));
    }
    if let Some(machine) = &contract.machine {
        let auth = left.program();
        let ret_meta_matches = match (machine.machine_body(), auth.machine_body()) {
            (Some(a), Some(b)) => a.ordinary_rets() == b.ordinary_rets(),
            (None, None) => true,
            _ => false,
        };
        if machine.machine() != auth.machine()
            || machine.entry() != auth.entry()
            || machine.boundary() != auth.boundary()
            || machine.lift_policy().default_mxcsr != left.mxcsr
            || machine.original().function() != auth.original().function()
            || !ret_meta_matches
        {
            return Ok((
                RelationalVerdict::Inconclusive(CompareBlocker::Unknown {
                    kind: "contract".into(),
                    reason: "contract.machine does not match authenticated left subject".into(),
                }),
                Vec::new(),
                None,
            ));
        }
    }
    let mut bound = BTreeSet::new();
    let mut all_descs = Vec::new();
    for (side, subject, plan, cached) in [
        ("left", left, contract.site_axioms.as_ref(), auth_left),
        ("right", right, r_plan.as_ref(), auth_right),
    ] {
        let Some(plan) = plan else { continue };
        if plan.sites.is_empty() {
            return Err(format!("{side} SiteAxiomPlan must bind at least one call site"));
        }
        // Skip re-authentication only when both the exact `Arc<SiteAxiomPlan>` pointer
        // and the full authenticated `AxiomSubject` identity match what
        // `prepare_pinned_comparison` already authenticated.
        let is_cached = cached.is_some_and(|c| {
            Arc::ptr_eq(&c.plan, plan) && c.subject == SubjectAuthKey::of(subject)
        });
        if !is_cached {
            authenticate_plan(subject.program(), plan, |entry| subject.relift(entry))?;
        }
        describe_plan(plan, side, &mut all_descs)?;
        bound.extend(plan.sites.values().map(|site| site.premise()));
    }
    let expected_non_axiom = contract.proof_premises();
    let r_plan_saved = r_plan.clone();
    match compare_with_axioms(
        left.program().original().function(),
        right.program().original().function(),
        contract,
        r_plan,
        limits,
    )? {
        AxiomVerdict::ProvedConditional { certificate, premises } => {
            let mut expected_all = expected_non_axiom.clone();
            expected_all.extend(&bound);
            if expected_all != premises {
                return Ok((
                    RelationalVerdict::Inconclusive(CompareBlocker::Unknown {
                        kind: "premises".into(),
                        reason: "proof premises differ from authenticated site axioms and contract premises".into(),
                    }),
                    all_descs,
                    None,
                ));
            }
            let derived = derive_spec_contract(
                left,
                right,
                contract,
                r_plan_saved.as_deref(),
                expected_non_axiom,
                bound,
            );
            let derived_premises = derived.premises();
            let kind = RelationalProofKind::AxiomCertificate(format!("{certificate:?}"));
            let verdict = if derived_premises.is_empty() {
                RelationalVerdict::Equivalent(ClosedEquivalence::mint(derived, kind))
            } else {
                RelationalVerdict::Conditional(ConditionalEquivalence::mint(derived, derived_premises, kind))
            };
            Ok((verdict, all_descs, None))
        }
        AxiomVerdict::ReplayedCounterexample(cex) => Ok((
            RelationalVerdict::Divergent(ReplayedDifference {
                first: "replayed_counterexample".into(),
                faults: [None, None],
                scope: "original_body_replay",
                binary_outputs: Some(format!("{:?}", cex.binary_outputs)),
                spec_outputs: Some(format!("{:?}", cex.spec_outputs)),
                binary_output_values: Some(cex.binary_outputs.outputs),
                spec_output_values: Some(cex.spec_outputs.outputs),
                replay: None,
            }),
            all_descs,
            None,
        )),
        AxiomVerdict::AbstractCountermodel {
            reasons,
            assignments,
            dispatched_target,
        } => Ok((
            RelationalVerdict::Inconclusive(CompareBlocker::AbstractCountermodel {
                reasons: reasons.iter().map(|r| format!("{r:?}")).collect(),
                dispatched_target: dispatched_target.map(|t| t.pc),
            }),
            all_descs,
            Some(assignments),
        )),
    }
}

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

#[derive(Clone, Eq, PartialEq)]
struct SubjectAuthKey {
    sha1: String,
    placement: ir_image::Placement,
    entry: Address,
    machine: ir_analysis::receipt::subject::MachineKind,
    boundary: Option<arch_common::call::ReturnBoundary>,
    mxcsr: bool,
}

impl SubjectAuthKey {
    fn of(subject: &AxiomSubject) -> Self {
        Self {
            sha1: subject.image_digest().to_owned(),
            placement: subject.image_placement(),
            entry: subject.program.entry(),
            machine: subject.program.machine(),
            boundary: subject.program.boundary(),
            mxcsr: subject.mxcsr,
        }
    }
}

struct AuthenticatedPlan {
    plan: Arc<SiteAxiomPlan>,
    subject: SubjectAuthKey,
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
fn check_n64_region_aliases(machine: MachineKind, contract: &SpecContract) -> Result<(), String> {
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
fn check_writable_code(left: &AxiomSubject, right: &AxiomSubject, contract: &SpecContract) -> Result<(), String> {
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

/// Derived before rendering. Detached JSON is never an input to comparison.
pub struct PropertySummary {
    outcome: Outcome,
    reach: SiteReachability,
    bounds: Option<(AbsVal, bool)>,
}
impl CheckResult {
    pub fn summary(&self) -> PropertySummary {
        PropertySummary {
            outcome: self.outcome(),
            reach: self.reachability().status(),
            bounds: self.bounds,
        }
    }
}
#[derive(Clone, Copy, Debug, Eq, PartialEq, serde::Serialize)]
pub enum CompareVerdict {
    Equivalent,
    Agreement,
    Divergent,
    DifferentBounds,
    DifferentOuterBounds,
    BothFailed,
    LeftFailed,
    RightFailed,
    Unknown,
}

impl CompareVerdict {
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Equivalent => "Equivalent",
            Self::Agreement => "Agreement",
            Self::Divergent => "Divergent",
            Self::DifferentBounds => "DifferentBounds",
            Self::DifferentOuterBounds => "DifferentOuterBounds",
            Self::BothFailed => "BothFailed",
            Self::LeftFailed => "LeftFailed",
            Self::RightFailed => "RightFailed",
            Self::Unknown => "Unknown",
        }
    }

    pub const fn exit_code(self) -> u8 {
        match self {
            Self::Equivalent | Self::Agreement => 0,
            Self::Unknown => 2,
            Self::Divergent
            | Self::DifferentBounds
            | Self::DifferentOuterBounds
            | Self::BothFailed
            | Self::LeftFailed
            | Self::RightFailed => 1,
        }
    }
}

/// Typed comparison result carrying its verdict separately from rendered JSON.
pub struct Comparison {
    pub verdict: CompareVerdict,
    pub report: Value,
}

impl Comparison {
    pub fn new(verdict: CompareVerdict, report: Value) -> Self {
        Self { verdict, report }
    }
}

fn unknown_comparison(kind: &str, reason: &str) -> Comparison {
    Comparison::new(CompareVerdict::Unknown, unknown(kind, reason))
}

fn unknown(kind: &str, reason: &str) -> Value {
    json!({"verdict":"Unknown","blocker":{"kind":kind,"reason":reason}})
}
pub fn compare_properties(kind: CheckKind, l: Option<&PropertySummary>, r: Option<&PropertySummary>) -> Comparison {
    let status = |side: &PropertySummary| match side.outcome {
        Outcome::Holds => Some(true),
        Outcome::Refuted => Some(false),
        Outcome::Unknown => None,
    };
    let (Some(a), Some(b)) = (l, r) else {
        return unknown_comparison("property", "at least one independent check was inconclusive");
    };
    match (status(a), status(b)) {
        (Some(_), Some(_))
            if !matches!(kind, CheckKind::Reach)
                && (a.reach != SiteReachability::Witnessed || b.reach != SiteReachability::Witnessed) =>
        {
            unknown_comparison("reachability", "both observation sites require concrete witnesses")
        }
        (Some(true), Some(true))
            if matches!(kind, CheckKind::Bounds) && a.bounds.map(|x| x.0) != b.bounds.map(|x| x.0) =>
        {
            if [a, b].iter().all(|row| row.bounds.is_some_and(|(_, exact)| exact)) {
                Comparison::new(CompareVerdict::DifferentBounds, json!({"verdict":"DifferentBounds"}))
            } else {
                Comparison::new(
                    CompareVerdict::DifferentOuterBounds,
                    json!({"verdict":"DifferentOuterBounds","note":"Unequal outer enclosures do not establish different reachable ranges."}),
                )
            }
        }
        (Some(true), Some(true)) => Comparison::new(CompareVerdict::Agreement, json!({"verdict":"Agreement"})),
        (Some(false), Some(false)) => Comparison::new(CompareVerdict::BothFailed, json!({"verdict":"BothFailed"})),
        (Some(false), Some(true)) => Comparison::new(CompareVerdict::LeftFailed, json!({"verdict":"LeftFailed"})),
        (Some(true), Some(false)) => Comparison::new(CompareVerdict::RightFailed, json!({"verdict":"RightFailed"})),
        _ => unknown_comparison("property", "at least one independent check was inconclusive"),
    }
}

/// RAM originals are relifted and preflighted as a unit. The RAM comparator
/// additionally checks SP and return-token recovery along feasible paths.
pub struct Originals {
    plan: RamPlan,
    mxcsr: bool,
}
impl Originals {
    pub(super) fn new(plan: RamPlan, mxcsr: bool) -> Self {
        Self { plan, mxcsr }
    }
    pub fn plan(&self) -> &RamPlan {
        &self.plan
    }
    pub fn assumes_default_mxcsr(&self) -> bool {
        self.mxcsr
    }
}
#[derive(Clone, Copy)]
pub enum ComparisonBody<'a, 'i> {
    Ir(&'a Function),
    Machine(&'a MachineSubject<'i>),
    Originals(&'a Originals),
}
impl<'a> ComparisonBody<'a, '_> {
    fn calls(self) -> Option<&'a RamPlan> {
        if let Self::Originals(orig) = self {
            Some(&orig.plan)
        } else {
            None
        }
    }
    fn assumes_default_mxcsr(self) -> Option<bool> {
        match self {
            Self::Ir(_) => None,
            Self::Machine(s) => Some(s.mxcsr),
            Self::Originals(orig) => Some(orig.mxcsr),
        }
    }
    pub fn function(self) -> &'a Function {
        match self {
            Self::Ir(f) => f,
            Self::Machine(s) => s.prepared.function(),
            Self::Originals(orig) => orig.plan.original(),
        }
    }

    /// Runtime diagnostics follow the same machine-control checks as `compare`.
    /// They are not evidence and never affect the claim decision.
    pub fn compare_with_stats(
        self, right: ComparisonBody<'a, '_>, c: &mut Contract<'a>, limits: RamLimits,
    ) -> Result<(Verdict, compare::CompareStats), String> {
        compare_measured(self, right, c, limits)
    }
}

pub fn compare<'a>(
    left: ComparisonBody<'a, '_>,
    right: ComparisonBody<'a, '_>,
    c: &mut Contract<'a>,
    limits: RamLimits,
) -> Result<Verdict, String> {
    compare_measured(left, right, c, limits).map(|(verdict, _)| verdict)
}

fn compare_measured<'a>(
    left: ComparisonBody<'a, '_>, right: ComparisonBody<'a, '_>, c: &mut Contract<'a>, limits: RamLimits,
) -> Result<(Verdict, compare::CompareStats), String> {
    compare_measured_with_policy(left, right, c, limits, None)
}

fn compare_measured_with_policy<'a>(
    left: ComparisonBody<'a, '_>,
    right: ComparisonBody<'a, '_>,
    c: &mut Contract<'a>,
    limits: RamLimits,
    snapshot_policy: Option<SnapshotSidePolicy>,
) -> Result<(Verdict, compare::CompareStats), String> {
    let calls = [left.calls(), right.calls()];
    let specialized = |body: ComparisonBody<'_, '_>| matches!(body, ComparisonBody::Machine(s) if s.canonical_inputs);
    // Both sides constrain one domain. A specialized peer could exclude
    // an exception encoded in the bound original even on canonical inputs.
    if (!c.canonical_48 || calls.iter().any(Option::is_some)) && (specialized(left) || specialized(right)) {
        let reason = if c.canonical_48 {
            "comparison with bound originals requires retained address guards on both sides"
        } else {
            "exception-inclusive comparison requires retained address guards"
        };
        return Ok((Verdict::Unknown { kind: "contract", reason: reason.into() }, compare::CompareStats::default()));
    }
    if let (Some(l_mxcsr), Some(r_mxcsr)) = (left.assumes_default_mxcsr(), right.assumes_default_mxcsr())
        && l_mxcsr != r_mxcsr
    {
        return Err("left and right comparison subjects have mismatched default-MXCSR policies".into());
    }
    c.calls = calls;
    c.assume_default_mxcsr = snapshot_policy.map_or_else(
        || left.assumes_default_mxcsr().unwrap_or(false) || right.assumes_default_mxcsr().unwrap_or(false),
        |policy| policy.default_mxcsr,
    );
    let (verdict, mut stats) = compare::compare_with_stats(left.function(), right.function(), c, limits);
    let blocker = |index: usize, side: ComparisonBody<'_, '_>| -> Result<Option<String>, String> {
        let reason = match side {
            ComparisonBody::Ir(_) => return Ok(None),
            ComparisonBody::Originals(orig) => {
                let Err(why) = orig.plan.check_control() else { return Ok(None) };
                why.to_string()
            }
            ComparisonBody::Machine(s) => {
                let control = assess_control(s);
                if matches!(verdict, Verdict::Equivalent(_)) {
                    let stmt = BoundStatement::bind(
                        Subject::Machine(s), format!("paired {:?} {:?}", c.observe, c.registers),
                        vec![], Property::Equivalent, &[],
                    );
                    let decision = decide(stmt, "paired_projection", json!({}),
                        Evidence::Universal(Property::Equivalent), &control)?;
                    if matches!(decision, Decision::Machine(_))
                        || matches!(&decision, Decision::Conditional(cond) if cond.premises().all(|p| matches!(p, Premise::DefaultMxcsr)))
                    {
                        return Ok(None);
                    }
                } else if control.issue().is_none() {
                    return Ok(None);
                }
                control.issue().map_or_else(|| "conditional control".into(), |issue| issue.to_string())
            }
        };
        if let Verdict::Divergent(w) = &verdict {
            let runs = [&w.replay.left, &w.replay.right];
            let (run, other) = (runs[index], runs[1 - index]);
            // An unmatched event is evidence only on the side that actually
            // produced it. The shorter trace must have a certified end.
            if c.observe != Observe::Return && run.events.iter().enumerate().any(|(i, event)| {
                other.events.get(i) != Some(event) || run.host_state.get(&i) != other.host_state.get(&i)
            }) {
                return Ok(None);
            }
            if matches!(run.exit, RamExit::Fault | RamExit::Trap(_)) {
                return Ok(None);
            }
            if let ComparisonBody::Machine(s) = side
                && let Some(Site::Term(block)) = w.replay.exit_sites[index]
                && s.return_frame().is_ok_and(|f| machine_return(f, block))
            {
                return Ok(None);
            }
        }
        Ok(Some(reason))
    };
    let blocked = match blocker(0, left)? {
        Some(reason) => Some(reason),
        None => blocker(1, right)?,
    };
    if let Some(reason) = blocked {
        stats.projection_telemetry.discard_decisions();
        return Ok((Verdict::Unknown { kind: "open_cfg", reason }, stats));
    }
    Ok((verdict, stats))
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
    readonly: RoSpans,
    // Patched lifts retain decoded extents separately from receipt authority.
    active_windows: Vec<(Address, u64)>,
    // Sole authority for re-lifting axiom callees. Never retained on an
    // active-revision snapshot, even if its root bytes match the base.
    originals: Option<Box<(AdmittedImage, Vec<u8>)>>,
    program: Program,
    mxcsr: bool,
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

    fn check_peer(&self, right: &Self, axioms: bool) -> Result<(), String> {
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
    fn relift(&self, entry: Address) -> Result<Program, String> {
        let (image, raw) = self.originals.as_deref().ok_or("missing authenticated ELF source")?;
        let ImageBytes::Elf(elf) = image.bytes() else { return Err("expected ELF image".into()) };
        let policy = if self.mxcsr { ir_index::MxcsrAssumption::DefaultControlsAtOpSites } else { ir_index::MxcsrAssumption::Checked };
        receipts::x86_program(elf, raw, entry, policy, receipts::DEFAULT_LIFT_BUDGET).map_err(|why| why.to_string())
    }
}

fn authenticate_plan(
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

fn describe_plan(plan: &SiteAxiomPlan, side: &str, out: &mut Vec<Value>) -> Result<(), String> {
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

#[cfg(test)]
mod tests {
    use super::*;
    use ir_sat::{receipt::{MachineKind, PremiseId, PureSymbol, SymbolId}, spec::SiteAxiom};

    #[test]
    fn replay_checks_each_body_owner_resume_and_abi() -> Result<(), String> {
        let at = |pc| Address { context: ContextId(0), pc };
        let abi = &arch_common::abi::SYSV;
        let lift = |entry: Address| Program::linked(
            MachineKind::X86SysVElf64, abi, &ir_image::elf::analysis_lifter(false),
            entry.pc, &[0xe8, 0xfb, 0x0f, 0, 0, 0xc3], entry, &[entry, at(entry.pc + 5)],
        );
        let root = lift(at(0x1000))?;
        let child = lift(at(0x2000))?;
        let ax = Axiom::Pure(PureSymbol { id: SymbolId::new(1, 2), arguments: Box::new([]),
            results: Box::new([ir_core::ast::Width::B64]) });
        let premise = PremiseId::declaration(&ax);
        let mut plan = SiteAxiomPlan::default();
        plan.premises.insert(premise, ax);
        plan.callee_bodies.insert(child.entry(), Arc::new(child.original().function().clone()));
        for (owner, program) in [(None, &root), (Some(child.entry()), &child)] {
            let (&block, call) = program.machine_body().expect("machine").calls.first_key_value().expect("call");
            plan.call_resumes.insert((owner, block), (call.resume(), program.boundary().expect("boundary")));
            plan.sites.insert((owner, block), SiteAxiom::Pure {
                premise, site: call.source(), arg_regs: Box::new([]), result_regs: Box::new([abi.results[0]]),
                preserved: abi.callee_saved.into(), stack_pointer: Some(abi.stack_pointer),
                stack_adjust: i64::from(abi.call_return_stack_adjust),
            });
        }
        let check = |plan: &SiteAxiomPlan| authenticate_plan(&root, plan, lift);
        check(&plan)?;
        let mut forged = plan.clone();
        forged.callee_bodies.insert(child.entry(), Arc::new(root.original().function().clone()));
        assert!(check(&forged).is_err());
        let key = *plan.sites.last_key_value().expect("nested").0;
        let mut forged = plan.clone();
        forged.call_resumes.get_mut(&key).expect("resume").0.pc += 1;
        assert!(check(&forged).is_err());
        forged.call_resumes.remove(&key);
        assert!(check(&forged).is_err());
        for mutation in 0..4 {
            let mut forged = plan.clone();
            let SiteAxiom::Pure { site, result_regs, preserved, stack_adjust, .. } =
                forged.sites.get_mut(&key).expect("site") else { unreachable!() };
            match mutation {
                0 => site.pc += 1,
                1 => result_regs[0] = abi.stack_pointer,
                2 => *preserved = Box::new([]),
                _ => *stack_adjust = 0,
            }
            assert!(check(&forged).is_err());
        }
        Ok(())
    }

    #[test]
    fn sealed_contract_checks_closed_vs_conditional_and_exact_equality() {
        let regs = std::collections::BTreeSet::from([arch_common::registers::x86::RSP]);
        let closed_c = ComparisonContract::closed(regs.clone());
        assert!(closed_c.is_closed());
        let closed_tok = ClosedEquivalence::mint(closed_c.clone(), RelationalProofKind::Complete);
        let closed_v = RelationalVerdict::Equivalent(closed_tok);
        assert!(closed_v.require_closed().is_ok());
        assert!(closed_v.require_under(&closed_c).is_ok());

        let mut mxcsr_c = closed_c.clone();
        mxcsr_c.assume_default_mxcsr = true;
        assert!(!mxcsr_c.is_closed());
        assert_eq!(closed_v.require_under(&mxcsr_c).expect_err("expected contract mismatch"), CompareExpectationError::ContractMismatch {
            expected: Box::new(mxcsr_c.clone()),
            actual: Box::new(closed_c.clone()),
        });

        let cond_tok = ConditionalEquivalence::mint(mxcsr_c.clone(), mxcsr_c.premises(), RelationalProofKind::Complete);
        let cond_v = RelationalVerdict::Conditional(cond_tok);
        assert!(matches!(cond_v.require_closed(), Err(CompareExpectationError::NotClosed { .. })));
        assert!(cond_v.require_under(&mxcsr_c).is_ok());
        assert!(matches!(cond_v.require_under(&closed_c), Err(CompareExpectationError::ContractMismatch { .. })));

        let mut aligned_c = closed_c.clone();
        aligned_c.aligned_loads = true;
        assert!(!aligned_c.is_closed());
        assert_eq!(aligned_c.premises(), vec![ComparisonPremise::AlignedLoads]);

        let mut dedup_mxcsr = closed_c.clone();
        dedup_mxcsr.assume_default_mxcsr = true;
        dedup_mxcsr.receipt_premises.insert(PremiseId::default_mxcsr());
        let mut fake_sat = Contract {
            registers: regs,
            assume_default_mxcsr: true,
            ..Contract::default()
        };
        let ir = ir_core::text::parse("fn @id() -> () { entry: ret }").expect("ir");
        let mem = ir_passes::ReadOnlyImage::new(&[]).expect("mem");
        let subj = IrSubject::new(ir, None, &mem, false).expect("subj");
        let normalized = ComparisonContract::from_sat_contract(
            ComparisonBody::Ir(subj.body.prepared.function()),
            ComparisonBody::Ir(subj.body.prepared.function()),
            &fake_sat,
            false,
            BTreeSet::from([PremiseId::default_mxcsr()]),
        );
        assert_eq!(normalized.premises(), vec![ComparisonPremise::DefaultMxcsr]);

        // Unconstrained `canonical_stack` without `private_stack` is normalized away.
        fake_sat.assume_default_mxcsr = false;
        fake_sat.canonical_stack = true;
        let no_stack = ComparisonContract::from_sat_contract(
            ComparisonBody::Ir(subj.body.prepared.function()),
            ComparisonBody::Ir(subj.body.prepared.function()),
            &fake_sat,
            false,
            BTreeSet::new(),
        );
        assert!(!no_stack.canonical_stack && no_stack.is_closed());

        // Machine-side synthetic table overlay blocks ClosedEquivalence.
        fake_sat.canonical_stack = false;
        fake_sat.sides[0].table = Some(compare::Table { base: 0x1000, bytes: vec![7] });
        let tabled = ComparisonContract::from_sat_contract(
            ComparisonBody::Ir(subj.body.prepared.function()),
            ComparisonBody::Ir(subj.body.prepared.function()),
            &fake_sat,
            false,
            BTreeSet::new(),
        );
        assert!(!tabled.is_closed());
        assert!(matches!(tabled.premises().first(), Some(ComparisonPremise::SideOverlay { side: 0, .. })));

        // Even with SubjectScope::Machine, a side table and an unverified image stay non-closed.
        let mut machine_like = closed_c.clone();
        machine_like.side_tables[0] = Some("deadbeef".into());
        machine_like.unverified_machine_image[1] = true;
        assert!(!machine_like.is_closed());
        assert_eq!(machine_like.premises().len(), 2);

        // Lifting-time prepared_private_stack stays emitted even when c.private_stack is set.
        let mut lifted_stack = closed_c.clone();
        lifted_stack.prepared_private_stack = true;
        assert_eq!(lifted_stack.premises(), vec![ComparisonPremise::PreparedPrivateStack]);
        lifted_stack.private_stack = Some((arch_common::registers::x86::RSP, 64, 16, 8));
        assert!(lifted_stack.premises().contains(&ComparisonPremise::PreparedPrivateStack));
        assert!(lifted_stack.premises().iter().any(|p| matches!(p, ComparisonPremise::PrivateStack { .. })));

        // Partial memory output over a Ram region is NOT labeled Observe::Ram.
        let mut spec_c = SpecContract {
            regions: vec![ir_sat::spec::Region::absolute(0x1000, vec![ir_sat::spec::Byte::ANY; 16], ir_sat::spec::RegionKind::Ram).expect("ram")],
            outputs: vec![{
                let w = ir_sat::spec::MemoryWord::absolute(0x1000, ir_core::ast::Width::B64, ir_core::ast::Endian::Little).expect("word");
                (ir_sat::spec::Output::Memory(w), ir_sat::spec::Output::Memory(w))
            }],
            ..SpecContract::default()
        };
        assert!(!all_ram_bytes_observed(&spec_c));
        let w2 = ir_sat::spec::MemoryWord::absolute(0x1008, ir_core::ast::Width::B64, ir_core::ast::Endian::Little).expect("word2");
        let w2_alt = ir_sat::spec::MemoryWord {
            span: ir_sat::spec::ByteSpan {
                base: ir_sat::spec::Base::Absolute(0x1000),
                displacement: 8,
                len: std::num::NonZeroU64::new(8).expect("len"),
            },
            endian: ir_core::ast::Endian::Little,
        };
        spec_c.outputs.push((ir_sat::spec::Output::Memory(w2), ir_sat::spec::Output::Memory(w2_alt)));
        assert!(all_ram_bytes_observed(&spec_c));

        // Different subject IDs fail require_under even with identical scopes and premises.
        let other_ids = ComparisonContract::closed_for(["machine:a".into(), "machine:b".into()], closed_c.registers.clone());
        assert!(matches!(closed_v.require_under(&other_ids), Err(CompareExpectationError::ContractMismatch { .. })));
    }

    #[test]
    fn mxcsr_policy_mismatches_and_spec_fingerprint_domain_separation() -> Result<(), String> {
        // Minimal valid ET_EXEC x86-64 ELF64 containing a single `ret` function at 0x401000.
        let text_base = 0x401000u64;
        let text_file = 0x1000usize;
        let text_size = 0x100usize;
        let shoff = 0x1200usize;
        let symtab_off = 0x1380usize;
        let strtab_off = 0x1400usize;
        let shstrtab_off = 0x1440usize;
        let mut elf = vec![0u8; 0x1500usize];
        let u32_at = |buf: &mut [u8], at: usize, v: u32| buf[at..at + 4].copy_from_slice(&v.to_le_bytes());
        let u64_at = |buf: &mut [u8], at: usize, v: u64| buf[at..at + 8].copy_from_slice(&v.to_le_bytes());
        elf[..7].copy_from_slice(b"\x7fELF\x02\x01\x01");
        elf[16..20].copy_from_slice(&[2, 0, 62, 0]);
        u32_at(&mut elf, 20, 1);
        u64_at(&mut elf, 24, text_base);
        u64_at(&mut elf, 32, 64);
        u64_at(&mut elf, 40, shoff as u64);
        elf[52..64].copy_from_slice(&[64, 0, 56, 0, 1, 0, 64, 0, 5, 0, 4, 0]);
        u32_at(&mut elf, 64, 1);
        u32_at(&mut elf, 68, 5);
        u64_at(&mut elf, 72, text_file as u64);
        u64_at(&mut elf, 80, text_base);
        u64_at(&mut elf, 88, text_base);
        u64_at(&mut elf, 96, text_size as u64);
        u64_at(&mut elf, 104, text_size as u64);
        u64_at(&mut elf, 112, 0x1000);
        elf[text_file] = 0xc3; // ret
        let mut symbols = vec![0u8; 24];
        symbols.extend_from_slice(&1u32.to_le_bytes());
        symbols.extend_from_slice(&[0x12, 0, 1, 0]);
        symbols.extend_from_slice(&text_base.to_le_bytes());
        symbols.extend_from_slice(&1u64.to_le_bytes());
        let strings = b"\0f\0";
        let shstrtab = b"\0.text\0.symtab\0.strtab\0.shstrtab\0";
        elf[symtab_off..symtab_off + symbols.len()].copy_from_slice(&symbols);
        elf[strtab_off..strtab_off + strings.len()].copy_from_slice(strings);
        elf[shstrtab_off..shstrtab_off + shstrtab.len()].copy_from_slice(shstrtab);
        for (i, (name, kind, flags, addr, off, size, link, info, align, entsize)) in [
            (1u32, 1u32, 6u64, text_base, text_file as u64, text_size as u64, 0u32, 0u32, 16u64, 0u64),
            (7, 2, 0, 0, symtab_off as u64, symbols.len() as u64, 3, 1, 8, 24),
            (15, 3, 0, 0, strtab_off as u64, strings.len() as u64, 0, 0, 1, 0),
            (23, 3, 0, 0, shstrtab_off as u64, shstrtab.len() as u64, 0, 0, 1, 0),
        ]
        .into_iter()
        .enumerate()
        {
            let at = shoff + 64 * (i + 1);
            u32_at(&mut elf, at, name);
            u32_at(&mut elf, at + 4, kind);
            u64_at(&mut elf, at + 8, flags);
            u64_at(&mut elf, at + 16, addr);
            u64_at(&mut elf, at + 24, off);
            u64_at(&mut elf, at + 32, size);
            u32_at(&mut elf, at + 40, link);
            u32_at(&mut elf, at + 44, info);
            u64_at(&mut elf, at + 48, align);
            u64_at(&mut elf, at + 56, entsize);
        }
        let entry = Address { context: arch_common::registers::x86::LONG, pc: text_base };
        let make_subj = |mxcsr: bool| -> Result<AxiomSubject, String> {
            let admitted = ir_image::admit(
                ir_image::ImageSource::Elf(&elf),
                ir_image::PlacementRequest::default(),
                ir_image::AdmissionPolicy::AllowRawCartridge,
            )
            .map_err(|e| e.to_string())?;
            AxiomSubject::elf_with_mxcsr(admitted, elf.clone(), entry, mxcsr)
        };
        let l_mx = make_subj(true)?;
        let r_mx = make_subj(true)?;
        let l_no = make_subj(false)?;
        let r_no = make_subj(false)?;

        // #2: both AxiomSubjects lifted with mxcsr=true must be rejected when opts.assume_default_mxcsr=false.
        let opts_false = PinnedComparisonOptions::default();
        let err = build_pinned_comparison(&l_mx, &r_mx, None, None, &opts_false)
            .err()
            .expect("must reject mxcsr=true subjects when opts.assume_default_mxcsr=false");
        assert!(err.contains("assume_default_mxcsr"), "{err}");

        // #7 / HIGH: compare_axioms rejects default-MXCSR lifting as well as mismatched policies.
        let ax_err = compare_axioms(&l_mx, &r_no, &SpecContract::default(), None, ExactLimits::default())
            .err()
            .expect("compare_axioms must reject mismatched mxcsr policies");
        assert!(ax_err.contains("MXCSR"), "{ax_err}");
        let ax_mx_err = compare_axioms(&l_mx, &r_mx, &SpecContract::default(), None, ExactLimits::default())
            .err()
            .expect("compare_axioms must reject default-MXCSR lifting");
        assert!(ax_mx_err.contains("default-MXCSR"), "{ax_mx_err}");

        // MEDIUM: compare_spec_sealed_with_diagnostics requires fixed default MXCSR when lifted with mxcsr=true.
        let spec_mx_missing = compare_spec_sealed_with_diagnostics(&l_mx, &r_mx, &SpecContract::default(), None, ExactLimits::default())
            .expect_err("must reject missing fixed MXCSR");
        assert!(spec_mx_missing.contains("MXCSR"), "{spec_mx_missing}");
        let mut spec_mx_bad = SpecContract::default();
        spec_mx_bad.registers.insert(
            arch_common::registers::x86::MXCSR,
            ir_sat::spec::WordInit::Fixed(ir_core::ast::Bits::from_u64(Width::B32, 0)),
        );
        let spec_mx_bad_err = compare_spec_sealed_with_diagnostics(&l_mx, &r_mx, &spec_mx_bad, None, ExactLimits::default())
            .expect_err("must reject non-default MXCSR");
        assert!(spec_mx_bad_err.contains("MXCSR"), "{spec_mx_bad_err}");
        let mut spec_machine_mismatch = spec_mx_bad.clone();
        spec_machine_mismatch.registers.insert(
            arch_common::registers::x86::MXCSR,
            ir_sat::spec::WordInit::Fixed(ir_core::ast::Bits::from_u64(Width::B32, 0x1f80)),
        );
        spec_machine_mismatch.machine = Some(l_no.program().clone());
        let (mismatch_verdict, _, _) =
            compare_spec_sealed_with_diagnostics(&l_mx, &r_mx, &spec_machine_mismatch, None, ExactLimits::default())?;
        assert!(matches!(mismatch_verdict, RelationalVerdict::Inconclusive(_)));

        // #3: spec_fingerprint distinguishes mxcsr=false vs mxcsr=true when contract.machine is None,
        // registers contains only observed Output::Register(r), and memory outputs appear in spec_constraints.
        let mut spec_c = SpecContract::default();
        spec_c.registers.insert(RegId(0), ir_sat::spec::WordInit::Full(Width::B64));
        spec_c.registers.insert(RegId(7), ir_sat::spec::WordInit::Full(Width::B64));
        let w = ir_sat::spec::MemoryWord::absolute(0x500000, Width::B64, ir_core::ast::Endian::Little)?;
        spec_c.outputs.push((ir_sat::spec::Output::Register(RegId(7)), ir_sat::spec::Output::Register(RegId(7))));
        spec_c.outputs.push((ir_sat::spec::Output::Memory(w), ir_sat::spec::Output::Memory(w)));
        let c_no = derive_spec_contract(&l_no, &r_no, &spec_c, None, BTreeSet::new(), BTreeSet::new());
        let c_mx = derive_spec_contract(&l_mx, &r_mx, &spec_c, None, BTreeSet::new(), BTreeSet::new());
        assert_ne!(c_no.spec_fingerprint, c_mx.spec_fingerprint);
        assert!(!c_no.assume_default_mxcsr);
        assert!(c_mx.assume_default_mxcsr);
        assert_eq!(c_no.registers, BTreeSet::from([RegId(7)]));
        assert!(c_no.spec_constraints.contains("observed_ram:abs:0x500000+0:8"));
        Ok(())
    }
}
