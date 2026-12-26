//! Import-slot authentication, raw ELF/PE section checks, PLT stub decoding,
//! and local CFG completeness checks for opt-in `--index-import-callbacks`.
use std::collections::{BTreeMap, BTreeSet};

use arch_common::{Abi, registers::x86::LONG};
use ir_analysis::{
    discover::{DiagnosticKind, Discovery},
    elf as elf_layout,
    geometry::Permissions,
    pe as pe_layout,
    project::CodeRange,
};
use ir_core::{
    ast::{BlockId, Op, RegId, Term, TrapReason},
    provenance::{Address, Site},
};
use ir_image::LoadedExecutable;
use ir_index::{
    PublishedSummary,
    whole::registrations::{self, RegistrationBinding, RegistrationInput},
};
use ir_passes::ReadOnlyImage;

const DT_NULL: i64 = 0;
const DT_PLTRELSZ: i64 = 2;
const DT_PLTGOT: i64 = 3;
const DT_SYMTAB: i64 = 6;
const DT_RELA: i64 = 7;
const DT_RELASZ: i64 = 8;
const DT_RELAENT: i64 = 9;
const DT_SYMENT: i64 = 11;
const DT_PLTREL: i64 = 20;
const DT_JMPREL: i64 = 23;
const R_X86_64_GLOB_DAT: u32 = 6;
const R_X86_64_JUMP_SLOT: u32 = 7;
const STB_GLOBAL: u8 = 1;
const STT_FUNC: u8 = 2;
const SHN_UNDEF: u16 = 0;

#[derive(Clone, Debug)]
pub(super) struct AuthenticatedImport {
    pub(super) slot: u64,
    pub(super) import_name: String,
    pub(super) role: &'static str,
    pub(super) arg_ordinal: usize,
    pub(super) arg_reg: RegId,
}

pub(in super::super) struct AuthenticatedImports {
    pub(super) slots: BTreeMap<u64, AuthenticatedImport>,
    pub(super) by_synthetic: BTreeMap<Address, Vec<AuthenticatedImport>>,
    pub(super) raw_auth: RawImageAuth,
    pub(in super::super) replay_input: RegistrationInput,
}

/// Raw ELF/PE metadata certificates read directly from the SHA-1-verified input bytes.
pub(super) enum RawImageAuth {
    Elf {
        exec_segments: Vec<(u64, u64)>,
        pltgot_header: Option<(u64, u64)>,
        pltgot_overflow: bool,
        reloc_syms: BTreeMap<u64, bool>,
    },
    Pe {
        base: u64,
        sections: Vec<PeRawSection>,
    },
    None,
}

pub(super) struct PeRawSection {
    start: u32,
    virtual_end: u32,
    backed_end: u32,
    flags: u32,
}

impl RawImageAuth {
    fn from_elf(raw: &[u8], load_base: u64) -> Result<Self, String> {
        let layout = elf_layout::layout(raw, load_base)?;
        let exec_segments: Vec<(u64, u64)> = layout
            .loads
            .iter()
            .filter(|seg| seg.flags & elf_layout::PF_X != 0 && seg.flags & elf_layout::PF_W == 0 && seg.filesz > 0)
            .filter_map(|seg| Some((seg.vaddr, seg.vaddr.checked_add(seg.filesz)?)))
            .collect();
        let read_seg = |addr: u64, len: u64| -> Option<&[u8]> {
            let end = addr.checked_add(len)?;
            for seg in &layout.loads {
                let seg_end = seg.vaddr.checked_add(seg.filesz)?;
                if seg.vaddr <= addr && end <= seg_end {
                    let start = usize::try_from(addr - seg.vaddr).ok()?;
                    let size = usize::try_from(len).ok()?;
                    return seg.data.get(start..start.checked_add(size)?);
                }
            }
            None
        };
        let mut pltgot_header = None;
        let mut pltgot_overflow = false;
        let mut reloc_syms: BTreeMap<u64, bool> = BTreeMap::new();
        if let Some(dyn_span) = layout.dynamic
            && let Some(dyn_bytes) = read_seg(dyn_span.start().get(), dyn_span.len())
        {
            let mut tags = BTreeMap::new();
            for entry in dyn_bytes.as_chunks::<16>().0 {
                let tag = i64::from_le_bytes(entry[0..8].try_into().expect("8 bytes"));
                if tag == DT_NULL {
                    break;
                }
                let val = u64::from_le_bytes(entry[8..16].try_into().expect("8 bytes"));
                if tags.insert(tag, val).is_some()
                    && matches!(
                        tag,
                        DT_PLTGOT
                            | DT_SYMTAB
                            | DT_RELA
                            | DT_RELASZ
                            | DT_RELAENT
                            | DT_SYMENT
                            | DT_JMPREL
                            | DT_PLTRELSZ
                            | DT_PLTREL
                    )
                {
                    return Ok(Self::None);
                }
            }
            if let Some(&raw_pltgot) = tags.get(&DT_PLTGOT) {
                match load_base
                    .checked_add(raw_pltgot)
                    .and_then(|start| Some((start, start.checked_add(24)?)))
                {
                    Some(span) => pltgot_header = Some(span),
                    None => pltgot_overflow = true,
                }
            }
            let syment_ok = tags.get(&DT_SYMENT).is_none_or(|&n| n == 24);
            let relaent_ok = tags.get(&DT_RELAENT).is_none_or(|&n| n == 24);
            let pltrel_ok = tags.get(&DT_PLTREL).is_none_or(|&k| k == DT_RELA as u64);
            let symtab = tags.get(&DT_SYMTAB).and_then(|&v| load_base.checked_add(v));
            if syment_ok && relaent_ok && pltrel_ok && let Some(symtab) = symtab {
                for (addr_tag, size_tag) in [(DT_RELA, DT_RELASZ), (DT_JMPREL, DT_PLTRELSZ)] {
                    let (Some(&raw_addr), Some(&size)) = (tags.get(&addr_tag), tags.get(&size_tag)) else {
                        continue;
                    };
                    let Some(table_addr) = load_base.checked_add(raw_addr) else {
                        continue;
                    };
                    if !size.is_multiple_of(24) {
                        continue;
                    }
                    let Some(table_bytes) = read_seg(table_addr, size) else {
                        continue;
                    };
                    for entry in table_bytes.as_chunks::<24>().0 {
                        let r_offset = u64::from_le_bytes(entry[0..8].try_into().expect("8 bytes"));
                        let r_info = u64::from_le_bytes(entry[8..16].try_into().expect("8 bytes"));
                        let r_type = (r_info & 0xffff_ffff) as u32;
                        if !matches!(r_type, R_X86_64_GLOB_DAT | R_X86_64_JUMP_SLOT) {
                            continue;
                        }
                        let slot = load_base.wrapping_add(r_offset);
                        let sym_idx = r_info >> 32;
                        let valid_sym = sym_idx != 0
                            && sym_idx
                                .checked_mul(24)
                                .and_then(|off| symtab.checked_add(off))
                                .and_then(|at| read_seg(at, 24))
                                .is_some_and(|sym| {
                                    let st_info = sym[4];
                                    let st_bind = st_info >> 4;
                                    let st_type = st_info & 0x0f;
                                    let st_shndx = u16::from_le_bytes(sym[6..8].try_into().expect("2 bytes"));
                                    st_bind == STB_GLOBAL && st_type == STT_FUNC && st_shndx == SHN_UNDEF
                                });
                        reloc_syms
                            .entry(slot)
                            .and_modify(|prev| *prev = false)
                            .or_insert(valid_sym);
                    }
                }
            }
        }
        Ok(Self::Elf {
            exec_segments,
            pltgot_header,
            pltgot_overflow,
            reloc_syms,
        })
    }

    fn from_pe(raw: &[u8], base: u64) -> Result<Self, String> {
        let layout = pe_layout::layout(raw, Some(base))?;
        let sections = layout
            .sections
            .into_iter()
            .filter(|s| s.start != 0)
            .filter_map(|s| {
                let virtual_end = s.start.checked_add(s.size)?;
                let backed_len = u32::try_from(s.data.len()).ok()?;
                let backed_end = s.start.checked_add(backed_len)?;
                Some(PeRawSection {
                    start: s.start,
                    virtual_end,
                    backed_end,
                    flags: s.flags,
                })
            })
            .collect();
        Ok(Self::Pe { base, sections })
    }

    pub(super) fn is_immutable_exec(&self, addr: u64, len: u64) -> bool {
        if len == 0 {
            return false;
        }
        let Some(end) = addr.checked_add(len) else {
            return false;
        };
        match self {
            Self::Elf { exec_segments, .. } => exec_segments.iter().any(|&(lo, hi)| lo <= addr && end <= hi),
            Self::Pe { base, sections } => {
                let (Ok(rva), Ok(rva_end)) = (
                    addr.checked_sub(*base).ok_or(()).and_then(|v| u32::try_from(v).map_err(|_| ())),
                    end.checked_sub(*base).ok_or(()).and_then(|v| u32::try_from(v).map_err(|_| ())),
                ) else {
                    return false;
                };
                sections.iter().any(|s| {
                    s.start <= rva
                        && rva_end <= s.virtual_end
                        && rva_end <= s.backed_end
                        && s.flags & pe_layout::EXECUTE != 0
                        && s.flags & pe_layout::WRITE == 0
                })
            }
            Self::None => false,
        }
    }

    fn elf_slot_certified(&self, slot: u64) -> bool {
        let Some(slot_end) = slot.checked_add(8) else {
            return false;
        };
        let Self::Elf {
            pltgot_header,
            pltgot_overflow,
            reloc_syms,
            ..
        } = self
        else {
            return false;
        };
        if *pltgot_overflow {
            return false;
        }
        if let Some((lo, hi)) = *pltgot_header
            && slot < hi
            && lo < slot_end
        {
            return false;
        }
        reloc_syms.get(&slot).copied() == Some(true)
    }

    fn pe_slot_certified(&self, slot: u64) -> bool {
        let Some(slot_end) = slot.checked_add(8) else {
            return false;
        };
        let Self::Pe { base, sections } = self else {
            return false;
        };
        let (Ok(rva), Ok(rva_end)) = (
            slot.checked_sub(*base).ok_or(()).and_then(|v| u32::try_from(v).map_err(|_| ())),
            slot_end.checked_sub(*base).ok_or(()).and_then(|v| u32::try_from(v).map_err(|_| ())),
        ) else {
            return false;
        };
        sections.iter().any(|s| {
            s.start <= rva
                && rva_end <= s.virtual_end
                && rva_end <= s.backed_end
                && s.flags & Permissions::PE_READ != 0
                && s.flags & pe_layout::WRITE == 0
                && s.flags & pe_layout::EXECUTE == 0
        })
    }
}

/// Collect authenticated registration imports from the loader's verified slot tables
/// and SHA-1-verified raw ELF/PE metadata.
pub(in super::super) fn prepare_import_callbacks(
    executable: Option<LoadedExecutable<'_>>,
    raw: &[u8],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    declared: &BTreeMap<Address, ir_core::ast::Function>,
    linked_overrides: &BTreeSet<Address>,
    max_roots: usize,
) -> Result<AuthenticatedImports, String> {
    let ro = ReadOnlyImage::new(readonly)?;
    let mut slots = BTreeMap::new();
    let mut by_synthetic: BTreeMap<Address, Vec<AuthenticatedImport>> = BTreeMap::new();
    let mut bindings = Vec::new();
    let mut record = |synthetic: Address, imp: AuthenticatedImport| {
        bindings.push(RegistrationBinding {
            slot: imp.slot,
            target: synthetic.into(),
            import_name: imp.import_name.clone(),
            arg_ordinal: imp.arg_ordinal,
            role: imp.role.to_owned(),
        });
        slots.insert(imp.slot, imp.clone());
        by_synthetic.entry(synthetic).or_default().push(imp);
    };
    let raw_auth = match executable {
        Some(LoadedExecutable::Elf(elf)) => {
            let auth = RawImageAuth::from_elf(raw, elf.base)?;
            for (&slot, &synthetic) in &elf.import_words {
                if synthetic.context != LONG
                    || declared.contains_key(&synthetic)
                    || linked_overrides.contains(&synthetic)
                    || !span_in_readonly(&ro, slot, 8)
                    || !elf_slot_is_bound_relro(elf, slot)
                    || !auth.elf_slot_certified(slot)
                {
                    continue;
                }
                let Some(name) = elf.imports.get(&synthetic.pc) else {
                    continue;
                };
                let Some((role, arg_reg)) = registrations::lookup(abi, None, name) else {
                    continue;
                };
                record(
                    synthetic,
                    AuthenticatedImport {
                        slot,
                        import_name: name.clone(),
                        role: role.role,
                        arg_ordinal: role.arg_ordinal,
                        arg_reg,
                    },
                );
            }
            auth
        }
        Some(LoadedExecutable::Pe(pe)) => {
            let auth = RawImageAuth::from_pe(raw, pe.base())?;
            for import in pe.import_table() {
                // Reject ordinal-only imports; delay imports are absent from `import_table()`.
                let ir_image::pe::ImportName::Name(symbol) = &import.name else {
                    continue;
                };
                if pe.eager_binding(import.slot) != Some(import.address) {
                    continue;
                }
                let synthetic = Address {
                    context: LONG,
                    pc: import.address,
                };
                if declared.contains_key(&synthetic)
                    || linked_overrides.contains(&synthetic)
                    || !span_in_readonly(&ro, import.slot, 8)
                    || !pe_slot_is_readonly(pe, import.slot)
                    || !auth.pe_slot_certified(import.slot)
                {
                    continue;
                }
                let Some((role, arg_reg)) = registrations::lookup(abi, Some(&import.dll), symbol) else {
                    continue;
                };
                record(
                    synthetic,
                    AuthenticatedImport {
                        slot: import.slot,
                        import_name: format!("{}!{symbol}", import.dll),
                        role: role.role,
                        arg_ordinal: role.arg_ordinal,
                        arg_reg,
                    },
                );
            }
            auth
        }
        None => RawImageAuth::None,
    };
    let replay_input = RegistrationInput::new(max_roots, bindings);
    Ok(AuthenticatedImports {
        slots,
        by_synthetic,
        raw_auth,
        replay_input,
    })
}

fn elf_slot_is_bound_relro(elf: &ir_image::elf::Executable, slot: u64) -> bool {
    let Some(slot_end) = slot.checked_add(8) else {
        return false;
    };
    let Some((relro_lo, relro_hi)) = elf.eval_relro else {
        return false;
    };
    relro_lo <= slot
        && slot_end <= relro_hi
        && elf.writable_ram_region(slot).is_none()
        && elf.writable_ram_region(slot_end - 1).is_none()
}

fn pe_slot_is_readonly(pe: &ir_image::pe::Executable, slot: u64) -> bool {
    let Some(slot_end) = slot.checked_add(8) else {
        return false;
    };
    pe.writable_ram_region(slot).is_none()
        && pe.writable_ram_region(slot_end - 1).is_none()
        && pe.code_bytes(Address { context: LONG, pc: slot }, 8).is_none()
}

fn span_in_readonly(ro: &ReadOnlyImage<'_>, addr: u64, len: u64) -> bool {
    let Some(end) = addr.checked_add(len) else {
        return false;
    };
    let ranges = ro.ranges();
    let idx = ranges.partition_point(|&(start, _)| start <= addr);
    idx.checked_sub(1).is_some_and(|i| {
        let (start, bytes) = ranges[i];
        start.checked_add(bytes.len() as u64).is_some_and(|hi| end <= hi)
    })
}

pub(super) fn span_in_code_ranges(ranges: &[CodeRange], addr: u64, len: u64) -> bool {
    if len == 0 {
        return false;
    }
    let Some(end) = addr.checked_add(len) else {
        return false;
    };
    ranges
        .iter()
        .any(|r| r.context == LONG.0 && r.start <= addr && end <= r.end)
}

pub(super) fn is_synthetic_import(executable: LoadedExecutable<'_>, pc: u64) -> bool {
    match executable {
        LoadedExecutable::Elf(elf) => elf.synthetic_import(pc),
        LoadedExecutable::Pe(pe) => pe.synthetic_import(pc),
    }
}

pub(super) fn code_bytes_at<'a>(executable: LoadedExecutable<'a>, pc: u64) -> Option<(&'a [u8], u64)> {
    match executable {
        LoadedExecutable::Elf(elf) => {
            let end = elf.code_end(pc)?;
            let len = usize::try_from(end.checked_sub(pc)?).ok()?.min(16);
            let bytes = elf.bytes(pc)?.get(..len)?;
            Some((bytes, end))
        }
        LoadedExecutable::Pe(pe) => {
            let end = pe.code_end(pc)?;
            let len = end.checked_sub(pc)?.min(16);
            let bytes = pe.code_bytes(Address { context: LONG, pc }, len)?;
            Some((bytes, end))
        }
    }
}

/// Decode an exact x86-64 RIP-relative indirect jump thunk or call/tail-jump slot.
/// Returns `(slot_va, instruction_len)`.
pub(super) fn decode_rip_relative_slot(bytes: &[u8], pc: u64, end: u64, allow_call: bool) -> Option<(u64, u64)> {
    let mut rest = bytes;
    let mut consumed = 0u64;
    if let Some(after) = rest.strip_prefix(&[0xf3, 0x0f, 0x1e, 0xfa]) {
        rest = after;
        consumed += 4;
    }
    if let Some(after) = rest.strip_prefix(&[0xf2]) {
        rest = after;
        consumed += 1;
    }
    if allow_call && let Some(after) = rest.strip_prefix(&[0x48]) {
        rest = after;
        consumed += 1;
    }
    let &[0xff, modrm, d0, d1, d2, d3, ..] = rest else {
        return None;
    };
    let valid_modrm = modrm == 0x25 || (allow_call && modrm == 0x15);
    if !valid_modrm {
        return None;
    }
    consumed += 6;
    let next = pc.checked_add(consumed)?;
    if next > end {
        return None;
    }
    let disp = i32::from_le_bytes([d0, d1, d2, d3]);
    Some((next.wrapping_add_signed(i64::from(disp)), consumed))
}

pub(super) fn elf_span_unverified(executable: LoadedExecutable<'_>, addr: u64, len: u64) -> bool {
    match executable {
        LoadedExecutable::Elf(elf) => match usize::try_from(len) {
            Ok(n) => elf.overlaps_unverified_bytes(addr, n),
            Err(_) => true,
        },
        LoadedExecutable::Pe(_) => false,
    }
}

pub(super) fn collect_elf_plt_stubs(
    elf: &ir_image::elf::Executable,
    primary_rows: &[PublishedSummary],
    slots: &BTreeMap<u64, AuthenticatedImport>,
    raw_auth: &RawImageAuth,
    code_ranges: &[CodeRange],
) -> BTreeMap<Address, AuthenticatedImport> {
    let mut stubs = BTreeMap::new();
    if slots.is_empty() {
        return stubs;
    }
    for row in primary_rows {
        if row.failure().is_some() {
            continue;
        }
        let entry = Address::from(row.entry);
        let Some((bytes, end)) = code_bytes_at(LoadedExecutable::Elf(elf), entry.pc) else {
            continue;
        };
        if let Some((slot, stub_len)) = decode_rip_relative_slot(bytes, entry.pc, end, false)
            && span_in_code_ranges(code_ranges, entry.pc, stub_len)
            && raw_auth.is_immutable_exec(entry.pc, stub_len)
            && !elf_span_unverified(LoadedExecutable::Elf(elf), entry.pc, stub_len)
            && let Some(imp) = slots.get(&slot)
        {
            stubs.insert(entry, imp.clone());
        }
    }
    stubs
}

/// Reject callers whose local CFG may have dropped or stopped a sibling path
/// before reaching a registration call (while permitting ordinary opaque calls).
pub(super) fn has_incomplete_local_cfg(
    found: &Discovery,
    caller: Address,
    body: &ir_core::ast::Function,
    prov: Option<&ir_core::provenance::Provenance>,
    ranges: &ir_analysis::value::ValueAnalysis,
) -> bool {
    let mut call_sources = BTreeSet::new();
    for (idx, block) in body.blocks.iter().enumerate() {
        let block_id = BlockId(idx as u32);
        if !ranges.reachable(block_id) {
            continue;
        }
        if matches!(block.term, Term::TrapExit(TrapReason::Unimplemented))
            || block.insts.iter().any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented)))
        {
            return true;
        }
        if matches!(block.term, Term::Call { .. })
            && let Some(source) = prov.and_then(|p| p.get(&Site::Term(block_id))).and_then(|b| b.first())
        {
            call_sources.insert(source.address);
        }
    }
    found.graph.diagnostics.iter().filter(|d| d.function == caller).any(|d| match &d.kind {
        DiagnosticKind::MxcsrControlGuard
        | DiagnosticKind::MachineReturn
        | DiagnosticKind::ObservedGuard
        | DiagnosticKind::ObservedExternalEntry => false,
        DiagnosticKind::FunctionLimit => d.target.is_none() || !call_sources.contains(&d.source),
        DiagnosticKind::ReadOnlyBytesUnavailable | DiagnosticKind::ResidualIndirect => {
            !call_sources.contains(&d.source)
        }
        DiagnosticKind::Unavailable
        | DiagnosticKind::DecodeFailed(_)
        | DiagnosticKind::InvalidLift(_)
        | DiagnosticKind::UnsupportedInstruction
        | DiagnosticKind::InvalidTarget
        | DiagnosticKind::BlockLimit
        | DiagnosticKind::IndirectLimit
        | DiagnosticKind::IndirectAnalysisLimit
        | DiagnosticKind::ValueBudgetExceeded
        | DiagnosticKind::ValueAnalysisFailed(_)
        | DiagnosticKind::ResolverFailed(_)
        | DiagnosticKind::ResolverStopped(_) => true,
    })
}
