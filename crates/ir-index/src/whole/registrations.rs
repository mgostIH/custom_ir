//! Curated, ABI-keyed import callback registration roles and evidence records.
//!
//! Strictly separated from `CalleeContract` (never triggers declared-body
//! semantics), `Tails::starts` (never alters primary tail classification), and
//! `leaf_vtables`. Recovered targets run in one bounded secondary structural
//! partition with no direct caller-to-callback CFG edge.
use std::collections::{BTreeMap, BTreeSet};

use arch_common::Abi;
use ir_core::{ast::RegId, provenance::Address};
use serde::{Deserialize, Serialize};

use crate::Pc;

mod authority;
pub use authority::publish_partition;

/// Header contract emitted when `--index-import-callbacks` is enabled.
pub const CONTRACT: &str = "import-callbacks: opt-in recovery of unnamed callback targets passed to curated authenticated external imports (ELF SysV: qsort arg 3, pthread_create arg 2; PE Win64: user32.dll!EnumWindows arg 0, kernel32.dll!CreateThread arg 2); one bounded secondary structural partition; no direct caller->callback CFG edge; non-exhaustive";

/// Publication note prefix on rows carrying recovered import-callback provenance.
pub const NOTE_PREFIX: &str = "import-callback: ";

/// Header contract prefix reporting callback budget truncation or deferral.
pub const BUDGET_NOTE_PREFIX: &str = "import-callback-budget: ";

/// Hard cap on secondary callback roots admitted per index build, further
/// bounded by any explicit `--max-functions` budget remaining after ordinary discovery.
pub const MAX_CALLBACK_ROOTS: usize = 1024;

/// Maximum provenance witnesses retained per target row (deterministic sorted prefix).
pub const MAX_WITNESSES_PER_TARGET: usize = 64;

/// Preview cap for deferred target addresses in the header budget note.
const MAX_DEFERRED_PREVIEW: usize = 8;

/// Loader namespace qualifying an authenticated import symbol.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ImportNamespace {
    /// ELF flat dynamic symbol namespace (no DLL qualifier).
    ElfFlat,
    /// PE eager import DLL name (exact ASCII case-insensitive match including `.dll`).
    PeDll(&'static str),
}

/// One curated external API parameter known to receive a callback code pointer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct RegistrationRole {
    pub abi_name: &'static str,
    pub namespace: ImportNamespace,
    pub symbol: &'static str,
    /// Zero-based index into `abi.args` (never a hardcoded register ID).
    pub arg_ordinal: usize,
    pub role: &'static str,
}

/// Curated registration roles keyed strictly by `(ABI, loader import identity, arg ordinal)`.
pub const ROLES: &[RegistrationRole] = &[
    RegistrationRole {
        abi_name: "sysv",
        namespace: ImportNamespace::ElfFlat,
        symbol: "qsort",
        arg_ordinal: 3,
        role: "qsort.comparator",
    },
    RegistrationRole {
        abi_name: "sysv",
        namespace: ImportNamespace::ElfFlat,
        symbol: "pthread_create",
        arg_ordinal: 2,
        role: "pthread_create.start_routine",
    },
    RegistrationRole {
        abi_name: "win64",
        namespace: ImportNamespace::PeDll("user32.dll"),
        symbol: "EnumWindows",
        arg_ordinal: 0,
        role: "EnumWindows.enum_func",
    },
    RegistrationRole {
        abi_name: "win64",
        namespace: ImportNamespace::PeDll("kernel32.dll"),
        symbol: "CreateThread",
        arg_ordinal: 2,
        role: "CreateThread.start_address",
    },
];

/// Look up a curated registration role and resolve its parameter register via `abi.args`.
///
/// Rejects ABI mismatches, wrong or missing DLL qualifiers, non-exact symbol
/// names, and any ordinal outside `abi.args`.
pub fn lookup(abi: &Abi<'_>, dll: Option<&str>, symbol: &str) -> Option<(&'static RegistrationRole, RegId)> {
    let role = ROLES.iter().find(|entry| {
        if entry.abi_name != abi.name || entry.symbol != symbol {
            return false;
        }
        match (entry.namespace, dll) {
            (ImportNamespace::ElfFlat, None) => true,
            (ImportNamespace::PeDll(expected), Some(actual)) => actual.eq_ignore_ascii_case(expected),
            (ImportNamespace::ElfFlat, Some(_)) | (ImportNamespace::PeDll(_), None) => false,
        }
    })?;
    let reg = abi.args.get(role.arg_ordinal).copied()?;
    Some((role, reg))
}

/// One authenticated import slot digested into SCC replay keys when opt-in mode is enabled.
///
/// `target` is the synthetic loader binding address used only for identity
/// matching and replay invalidation — never as a numeric proof fact.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
pub struct RegistrationBinding {
    pub slot: u64,
    pub target: Pc,
    pub import_name: String,
    pub arg_ordinal: usize,
    pub role: String,
}

/// Replay-digest commitment to opt-in callback registration inputs.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
pub struct RegistrationInput {
    pub max_roots: usize,
    pub bindings: Vec<RegistrationBinding>,
}

impl RegistrationInput {
    /// Construct a canonically sorted, deduplicated registration input digest descriptor.
    pub fn new(max_roots: usize, mut bindings: Vec<RegistrationBinding>) -> Self {
        bindings.sort();
        bindings.dedup();
        Self { max_roots, bindings }
    }
}

/// Full provenance witness for one recovered callback argument at an authenticated import call.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct CallbackWitness {
    pub resolved_candidate: Address,
    pub caller: Address,
    pub source_pc: Address,
    pub import_name: String,
    pub slot: u64,
    pub role: &'static str,
    pub arg_ordinal: usize,
    pub raw_ptr: u64,
}

impl CallbackWitness {
    /// Render deterministic publication provenance without changing the QIDX wire schema.
    pub fn format_note(&self) -> String {
        format!(
            "{NOTE_PREFIX}caller={:#x} source={:#x} import={} slot={:#x} role={} arg={} raw={:#x} target={:#x}",
            self.caller.pc,
            self.source_pc.pc,
            self.import_name,
            self.slot,
            self.role,
            self.arg_ordinal,
            self.raw_ptr,
            self.resolved_candidate.pc,
        )
    }
}

/// Bounded, sorted, deduplicated plan for the single secondary callback partition.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct PartitionPlan {
    /// New candidate roots (disjoint from primary/known rows) with retained witnesses.
    pub selected: BTreeMap<Address, Vec<CallbackWitness>>,
    /// Already-known rows that received callback witnesses (never duplicated or re-analyzed).
    pub already_known: BTreeMap<Address, Vec<CallbackWitness>>,
    /// Count of witnesses omitted per target when exceeding [`MAX_WITNESSES_PER_TARGET`].
    pub omitted_witnesses: BTreeMap<Address, usize>,
    /// Targets skipped from the secondary partition because they already exist in the catalog.
    pub skipped_known: usize,
    /// Candidate roots deferred because the function budget was exhausted (sorted).
    pub budget_deferred: Vec<Address>,
    /// Effective root budget applied to this secondary partition.
    pub budget_limit: usize,
    /// True when at least one candidate root could not be admitted within `budget_limit`.
    pub truncated_by_budget: bool,
}

impl PartitionPlan {
    /// Format a bounded header note when budget truncation occurred.
    pub fn budget_note(&self) -> Option<String> {
        if !self.truncated_by_budget {
            return None;
        }
        let preview: Vec<String> = self
            .budget_deferred
            .iter()
            .take(MAX_DEFERRED_PREVIEW)
            .map(|a| format!("{:#x}", a.pc))
            .collect();
        let more = self.budget_deferred.len().saturating_sub(preview.len());
        let suffix = if more == 0 {
            String::new()
        } else {
            format!(",+{more}")
        };
        Some(format!(
            "{BUDGET_NOTE_PREFIX}admitted={} deferred={} limit={} sample=[{}{suffix}]",
            self.selected.len(),
            self.budget_deferred.len(),
            self.budget_limit,
            preview.join(","),
        ))
    }

    /// Format an optional omitted-witness note for one target row.
    pub fn omitted_note(&self, target: Address) -> Option<String> {
        let count = self.omitted_witnesses.get(&target).copied().filter(|&n| n != 0)?;
        Some(format!(
            "{NOTE_PREFIX}omitted-witnesses={count} target={:#x}",
            target.pc,
        ))
    }
}

/// Sort and deduplicate witnesses by target while preserving multiple witnesses
/// and enforcing `max_new_roots` deterministically in address order.
pub fn plan_partition(
    mut witnesses: Vec<CallbackWitness>,
    known: &BTreeSet<Address>,
    max_new_roots: usize,
) -> PartitionPlan {
    witnesses.sort();
    witnesses.dedup();
    let mut grouped: BTreeMap<Address, Vec<CallbackWitness>> = BTreeMap::new();
    for witness in witnesses {
        grouped.entry(witness.resolved_candidate).or_default().push(witness);
    }
    let mut plan = PartitionPlan {
        budget_limit: max_new_roots,
        ..PartitionPlan::default()
    };
    for (target, mut list) in grouped {
        if list.len() > MAX_WITNESSES_PER_TARGET {
            let omitted = list.len() - MAX_WITNESSES_PER_TARGET;
            list.truncate(MAX_WITNESSES_PER_TARGET);
            plan.omitted_witnesses.insert(target, omitted);
        }
        if known.contains(&target) {
            plan.skipped_known += 1;
            plan.already_known.insert(target, list);
        } else if plan.selected.len() < max_new_roots {
            plan.selected.insert(target, list);
        } else {
            plan.truncated_by_budget = true;
            plan.budget_deferred.push(target);
        }
    }
    plan
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::abi::{SYSV, WIN64};
    use arch_common::registers::x86::LONG;

    #[test]
    fn curated_roles_resolve_registers_via_abi_args() {
        let (role, reg) = lookup(&SYSV, None, "qsort").expect("sysv qsort");
        assert_eq!(role.arg_ordinal, 3);
        assert_eq!(role.role, "qsort.comparator");
        assert_eq!(reg, SYSV.args[3]);
        assert_eq!(reg, RegId(1)); // RCX

        let (role, reg) = lookup(&SYSV, None, "pthread_create").expect("sysv pthread_create");
        assert_eq!(role.arg_ordinal, 2);
        assert_eq!(role.role, "pthread_create.start_routine");
        assert_eq!(reg, SYSV.args[2]);
        assert_eq!(reg, RegId(2)); // RDX

        let (role, reg) = lookup(&WIN64, Some("USER32.dll"), "EnumWindows").expect("win64 EnumWindows");
        assert_eq!(role.arg_ordinal, 0);
        assert_eq!(role.role, "EnumWindows.enum_func");
        assert_eq!(reg, WIN64.args[0]);
        assert_eq!(reg, RegId(1)); // RCX

        let (role, reg) = lookup(&WIN64, Some("KERNEL32.DLL"), "CreateThread").expect("win64 CreateThread");
        assert_eq!(role.arg_ordinal, 2);
        assert_eq!(role.role, "CreateThread.start_address");
        assert_eq!(reg, WIN64.args[2]);
        assert_eq!(reg, RegId(8)); // R8

        // Negative checks: wrong ABI, wrong DLL, missing .dll, lookalike names.
        assert!(lookup(&SYSV, Some("user32.dll"), "EnumWindows").is_none());
        assert!(lookup(&SYSV, Some("libc.so.6"), "qsort").is_none());
        assert!(lookup(&WIN64, None, "qsort").is_none());
        assert!(lookup(&WIN64, None, "EnumWindows").is_none());
        assert!(lookup(&WIN64, Some("other.dll"), "EnumWindows").is_none());
        assert!(lookup(&WIN64, Some("user32"), "EnumWindows").is_none());
        assert!(lookup(&WIN64, Some("evil_user32.dll"), "EnumWindows").is_none());
        assert!(lookup(&WIN64, Some("user32.dll"), "CreateThread").is_none());
        assert!(lookup(&WIN64, Some("kernel32.dll"), "EnumWindows").is_none());
        assert!(lookup(&SYSV, None, "qsort_r").is_none());
        assert!(lookup(&SYSV, None, "my_qsort").is_none());
        assert!(lookup(&WIN64, Some("user32.dll"), "enumwindows").is_none());

        // Win64 RDI (7) and RSI (6) are callee-saved, never argument registers.
        assert!(!WIN64.args.contains(&RegId(6)));
        assert!(!WIN64.args.contains(&RegId(7)));
    }

    #[test]
    fn plan_partition_preserves_multiple_witnesses_and_reports_budget() {
        let addr = |pc| Address { context: LONG, pc };
        let w = |target, caller, source| CallbackWitness {
            resolved_candidate: addr(target),
            caller: addr(caller),
            source_pc: addr(source),
            import_name: "qsort".into(),
            slot: 0x403ff8,
            role: "qsort.comparator",
            arg_ordinal: 3,
            raw_ptr: target,
        };
        let known = BTreeSet::from([addr(0x401000)]);
        let plan = plan_partition(
            vec![
                w(0x401200, 0x401040, 0x401050),
                w(0x401200, 0x401040, 0x401050), // duplicate
                w(0x401200, 0x401060, 0x401070), // second distinct witness
                w(0x401000, 0x401040, 0x401058), // already known
                w(0x401300, 0x401040, 0x40105c), // deferred by budget=1
            ],
            &known,
            1,
        );
        assert_eq!(plan.skipped_known, 1);
        assert_eq!(plan.already_known[&addr(0x401000)].len(), 1);
        assert_eq!(plan.selected.len(), 1);
        assert_eq!(plan.selected[&addr(0x401200)].len(), 2);
        assert!(plan.truncated_by_budget);
        assert_eq!(plan.budget_deferred, vec![addr(0x401300)]);
        let note = plan.budget_note().expect("budget note");
        assert!(note.contains("admitted=1 deferred=1 limit=1 sample=[0x401300]"), "{note}");
    }

    #[test]
    fn plan_partition_caps_witnesses_at_64_per_target() {
        let addr = |pc| Address { context: LONG, pc };
        let target = addr(0x402000);
        let witnesses: Vec<CallbackWitness> = (0..(MAX_WITNESSES_PER_TARGET + 1))
            .map(|i| CallbackWitness {
                resolved_candidate: target,
                caller: addr(0x401000 + (i as u64) * 0x10),
                source_pc: addr(0x401004 + (i as u64) * 0x10),
                import_name: "qsort".into(),
                slot: 0x403ff8,
                role: "qsort.comparator",
                arg_ordinal: 3,
                raw_ptr: target.pc,
            })
            .collect();
        let plan = plan_partition(witnesses, &BTreeSet::new(), MAX_CALLBACK_ROOTS);
        assert_eq!(plan.selected[&target].len(), MAX_WITNESSES_PER_TARGET);
        assert_eq!(plan.omitted_witnesses.get(&target).copied(), Some(1));
        let omitted = plan.omitted_note(target).expect("omitted witness note");
        assert!(omitted.contains("omitted-witnesses=1"), "{omitted}");
        assert!(omitted.contains("target=0x402000"), "{omitted}");
    }

    #[test]
    fn plan_partition_caps_roots_at_1024() {
        let addr = |pc| Address { context: LONG, pc };
        let witnesses: Vec<CallbackWitness> = (0..(MAX_CALLBACK_ROOTS + 1))
            .map(|i| {
                let target = addr(0x500000 + (i as u64) * 0x10);
                CallbackWitness {
                    resolved_candidate: target,
                    caller: addr(0x401000),
                    source_pc: addr(0x401004 + (i as u64) * 4),
                    import_name: "qsort".into(),
                    slot: 0x403ff8,
                    role: "qsort.comparator",
                    arg_ordinal: 3,
                    raw_ptr: target.pc,
                }
            })
            .collect();
        let plan = plan_partition(witnesses, &BTreeSet::new(), MAX_CALLBACK_ROOTS);
        assert_eq!(plan.selected.len(), MAX_CALLBACK_ROOTS);
        assert!(plan.truncated_by_budget);
        assert_eq!(plan.budget_deferred, vec![addr(0x500000 + (MAX_CALLBACK_ROOTS as u64) * 0x10)]);
        let note = plan.budget_note().expect("budget note");
        assert!(note.contains("admitted=1024 deferred=1 limit=1024"), "{note}");
    }
}
