//! Join checked image slots to the ABI-specific registration inventory.
use arch_common::registers::x86::LONG;
use ir_analysis::{
    discover::{DiagnosticKind, Discovery},
    project::CodeRange,
};
use ir_core::{
    ast::{BlockId, Op, RegId, Term, TrapReason},
    provenance::{Address, Site},
};
use ir_image::{
    AdmittedImage, LoadedExecutable,
    auth::{AuthenticatedExecutable, TransferKind},
};
use ir_index::{
    PublishedSummary,
    whole::registrations::{self, RegistrationBinding, RegistrationInput},
};
use ir_passes::ReadOnlyImage;
use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Debug)]
pub(super) struct AuthenticatedImport {
    pub(super) slot: u64,
    pub(super) import_name: String,
    pub(super) role: &'static str,
    pub(super) arg_ordinal: usize,
    pub(super) arg_reg: RegId,
}

pub(in super::super) struct AuthenticatedImports<'a> {
    pub(super) slots: BTreeMap<u64, AuthenticatedImport>,
    pub(super) by_synthetic: BTreeMap<Address, Vec<AuthenticatedImport>>,
    pub(super) raw_auth: AuthenticatedExecutable<'a>,
    pub(in super::super) replay_input: RegistrationInput,
}

pub(in super::super) fn prepare_import_callbacks<'a>(
    image: &'a AdmittedImage,
    raw: &[u8],
    readonly: &[(u64, &[u8])],
    declared: &BTreeMap<Address, ir_core::ast::Function>,
    linked_overrides: &BTreeSet<Address>,
    max_roots: usize,
) -> Result<AuthenticatedImports<'a>, String> {
    let raw_auth = AuthenticatedExecutable::new(image, raw)?;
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

    raw_auth.visit_imports(|slot| {
        if declared.contains_key(&slot.synthetic)
            || linked_overrides.contains(&slot.synthetic)
            || !span_in_readonly(&ro, slot.address, 8)
        {
            return;
        }
        if let Some((role, arg_reg)) = registrations::lookup(image.abi(), slot.library, slot.name) {
            record(
                slot.synthetic,
                AuthenticatedImport {
                    slot: slot.address,
                    import_name: match slot.library {
                        Some(dll) => format!("{dll}!{}", slot.name),
                        None => slot.name.to_owned(),
                    },
                    role: role.role,
                    arg_ordinal: role.arg_ordinal,
                    arg_reg,
                },
            );
        }
    });
    let replay_input = RegistrationInput::new(max_roots, bindings);
    Ok(AuthenticatedImports {
        slots,
        by_synthetic,
        raw_auth,
        replay_input,
    })
}

fn span_in_readonly(ro: &ReadOnlyImage<'_>, addr: u64, len: u64) -> bool {
    let Some(end) = addr.checked_add(len) else {
        return false;
    };
    let ranges = ro.ranges();
    let idx = ranges.partition_point(|&(start, _)| start <= addr);
    idx.checked_sub(1).is_some_and(|i| {
        let (start, bytes) = ranges[i];
        start
            .checked_add(bytes.len() as u64)
            .is_some_and(|hi| end <= hi)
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

pub(super) fn collect_elf_plt_stubs(
    primary_rows: &[PublishedSummary],
    slots: &BTreeMap<u64, AuthenticatedImport>,
    raw_auth: &AuthenticatedExecutable<'_>,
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
        if let Some((slot, stub_len)) = raw_auth.rip_slot(entry, TransferKind::Thunk)
            && span_in_code_ranges(code_ranges, entry.pc, stub_len)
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
            || block
                .insts
                .iter()
                .any(|inst| matches!(inst.op, Op::Trap(TrapReason::Unimplemented)))
        {
            return true;
        }
        if matches!(block.term, Term::Call { .. })
            && let Some(source) = prov
                .and_then(|p| p.get(&Site::Term(block_id)))
                .and_then(|b| b.first())
        {
            call_sources.insert(source.address);
        }
    }
    found
        .graph
        .diagnostics
        .iter()
        .filter(|d| d.function == caller)
        .any(|d| match &d.kind {
            DiagnosticKind::MxcsrControlGuard
            | DiagnosticKind::MachineReturn
            | DiagnosticKind::ObservedGuard
            | DiagnosticKind::ObservedExternalEntry => false,
            DiagnosticKind::FunctionLimit => {
                d.target.is_none() || !call_sources.contains(&d.source)
            }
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
