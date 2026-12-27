use std::collections::{BTreeMap, btree_map::Entry};

use arch_common::{Abi, Lifted};
use ir_analysis::{
    discover::{
        DiagnosticKind, Discovery, Limits, ResolverStop, Tails, discover_scoped,
        discover_with_declared,
    },
    frame::FrameContract,
    l3::{self, ContinuationObservation},
    project::Project,
    view::{self, IrView, SupportInputs},
};
use ir_core::{
    ast::{BlockId, Function},
    provenance::{Address, Provenance},
};
use ir_sat::{path::SolverBudget, resolve::PathSatResolver};

pub(crate) struct Audit<'a> {
    pub solver: &'a SolverBudget,
    pub output: &'a mut Option<[Explanation; 2]>,
}

pub(crate) struct Explanation {
    pub entry: Address,
    pub function: Function,
    pub source: Provenance,
    pub continuations: BTreeMap<BlockId, ContinuationObservation>,
    pub support: SupportInputs,
    pub immutable_image_reads: bool,
    pub discovery_limited: bool,
}

pub(crate) struct Source<'a> {
    pub entry: Address,
    pub abi: &'a Abi<'a>,
    pub view: IrView,
    pub readonly: &'a [(u64, &'a [u8])],
    pub project: Option<&'a Project>,
    pub bodies: &'a BTreeMap<Address, Function>,
    pub limits: Limits,
    pub tails: Tails<'a>,
    pub resolve_indirect: bool,
    pub restrict_support: bool,
}

// One limit for distinct image windows across both graph recoveries and their support scans.
const MAX_WINDOWS: usize = 8192;

impl Audit<'_> {
    pub(crate) fn run(
        self,
        source: Source<'_>,
        mut lift: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    ) -> Result<(), String> {
        self.run_with(source, true, MAX_WINDOWS, |_, root, at| lift(root, at))
    }

    fn run_with(
        self,
        source: Source<'_>,
        cache: bool,
        mut remaining: usize,
        mut lift: impl FnMut(FrameContract, Address, Address) -> Result<Option<Lifted>, String>,
    ) -> Result<(), String> {
        let Source {
            entry,
            abi,
            readonly,
            project,
            bodies,
            mut limits,
            tails,
            resolve_indirect,
            restrict_support,
            ..
        } = source;
        let mut windows: BTreeMap<_, Result<Option<Lifted>, String>> = BTreeMap::new();
        const EXHAUSTED: &str = "L3 explanation exhausted the shared decoded-window budget";
        let exhausted = std::cell::Cell::new(false);
        let mut decode = |frame, root, at| {
            let mut fresh = || {
                remaining = remaining.checked_sub(1).ok_or_else(|| {
                    exhausted.set(true);
                    EXHAUSTED
                })?;
                lift(frame, root, at)
            };
            if !cache {
                return fresh();
            }
            match windows.entry((root, at)) {
                Entry::Occupied(slot) => slot.get().clone(),
                Entry::Vacant(slot) => slot.insert(fresh()).clone(),
            }
        };
        // Each frame can change tail edges, but both recoveries use the same
        // admitted windows, declarations, and solver allowance.
        limits.max_functions = limits.max_functions.min(32);
        limits.max_blocks_per_function = limits.max_blocks_per_function.min(512);
        let mut recover = |frame| {
            let mut decode = |root, at| decode(frame, root, at);
            let mut resolver = PathSatResolver::default().with_solver_budget(self.solver);
            let resolver = resolve_indirect
                .then_some(&mut resolver as &mut dyn ir_analysis::discover::IndirectResolver);
            let tails = Tails {
                contract: frame,
                ..tails
            };
            if let Some(project) = project {
                project.discover_with_declared(
                    &[entry],
                    abi,
                    readonly,
                    limits,
                    &mut decode,
                    resolver,
                    bodies,
                    tails,
                )
            } else {
                discover_scoped(
                    &[entry],
                    abi,
                    readonly,
                    limits,
                    &mut decode,
                    resolver,
                    tails,
                )
            }
        };
        let strict = recover(FrameContract::StrictFlatMemory)?;
        let private = recover(FrameContract::AbiPrivateLocals)?;
        if exhausted.get() {
            return Err(EXHAUSTED.into());
        }
        // Auxiliary argument scans can consume only the remaining windows.
        // support_inputs retains a failed scan as a conservative diagnostic.
        let mut explain = |frame, d: Discovery| {
            let support = view::support_inputs(&d, abi, frame, |entries, limits| {
                let scan = support_discovery(
                    entries,
                    abi,
                    readonly,
                    limits,
                    |root, at| decode(frame, root, at),
                    bodies,
                    project.filter(|_| restrict_support),
                );
                if exhausted.replace(false) {
                    Err(EXHAUSTED.into())
                } else {
                    scan
                }
            });
            explain_view(&d, &source, frame, support)
        };
        let strict = explain(FrameContract::StrictFlatMemory, strict)?;
        let private = explain(FrameContract::AbiPrivateLocals, private)?;
        *self.output = Some([strict, private]);
        Ok(())
    }
}

pub(super) fn support_discovery(
    entries: &[Address],
    abi: &Abi<'_>,
    readonly: &[(u64, &[u8])],
    limits: Limits,
    mut decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>,
    bodies: &BTreeMap<Address, Function>,
    project: Option<&Project>,
) -> Result<Discovery, String> {
    let project = project.filter(|p| !p.manifest.code.is_empty());
    discover_with_declared(
        entries,
        abi,
        readonly,
        limits,
        |root, at| {
            if project.is_some_and(|p| !p.admits_code(at, 1)) {
                return Ok(None);
            }
            Ok(decode(root, at)?
                .filter(|u| project.is_none_or(|p| p.admits_code(at, u.len as u64))))
        },
        None,
        bodies,
    )
}

fn explain_view(
    d: &Discovery,
    spec: &Source<'_>,
    frame: FrameContract,
    support: SupportInputs,
) -> Result<Explanation, String> {
    let Source {
        entry,
        abi,
        view,
        readonly,
        ..
    } = *spec;
    let canonical = d.function(&entry).ok_or("no lifted root function")?;
    let (function, source) = if d.is_declared(entry) {
        (canonical.clone(), Provenance::new())
    } else {
        let source = d
            .source(&entry)
            .ok_or("lifted root has no provenance map")?;
        view::prepare(canonical, source, abi, frame, view)?
    };
    let continuations = l3::continuations(&function, abi, frame, &support.inputs)?;
    let discovery_limited = d.graph.diagnostics.iter().any(|row| {
        matches!(
            row.kind,
            DiagnosticKind::BlockLimit
                | DiagnosticKind::FunctionLimit
                | DiagnosticKind::IndirectLimit
                | DiagnosticKind::IndirectAnalysisLimit
                | DiagnosticKind::ResolverStopped(
                    ResolverStop::BudgetExhausted | ResolverStop::TargetLimit
                )
        )
    });
    Ok(Explanation {
        entry,
        function,
        source,
        continuations,
        support,
        immutable_image_reads: !readonly.is_empty(),
        discovery_limited,
    })
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::{Lifter, Window};
    use ir_core::ast::Term;

    #[test]
    fn auxiliary_windows_cannot_preempt_either_primary_recovery() -> Result<(), String> {
        let entry = Address {
            context: arch_common::registers::x86::LONG,
            pc: 0x1000,
        };
        let solver = SolverBudget::new(1, ir_sat::resolve::RESOLVER_TICKS);
        let mut output = None;
        let code = [0xe8, 1, 0, 0, 0, 0xc3, 0xc3];
        Audit {
            solver: &solver,
            output: &mut output,
        }
        .run_with(
            Source {
                entry,
                abi: &arch_common::abi::SYSV,
                view: IrView::Canonical,
                readonly: &[],
                project: None,
                bodies: &BTreeMap::new(),
                limits: Limits {
                    max_functions: 1,
                    ..Limits::default()
                },
                tails: Tails::REFUSED,
                resolve_indirect: false,
                restrict_support: false,
            },
            false,
            4,
            |_, _, at| {
                arch_x86::X86
                    .lift(Window {
                        address: at,
                        bytes: &code[(at.pc - entry.pc) as usize..],
                    })
                    .map(Some)
            },
        )?;
        for projection in output.expect("both primary recoveries") {
            assert!(
                projection
                    .function
                    .blocks
                    .iter()
                    .any(|b| matches!(b.term, Term::Call { .. }))
            );
            assert!(
                projection
                    .support
                    .diagnostic
                    .is_some_and(|s| s.contains("decoded-window budget"))
            );
        }
        Ok(())
    }

    #[test]
    fn both_projections_keep_a_residual_target_when_the_shared_solver_budget_expires()
    -> Result<(), String> {
        let entry = Address {
            context: arch_common::registers::x86::LONG,
            pc: 0x1000,
        };
        let mut output = None;
        let solver = SolverBudget::new(1, ir_sat::resolve::RESOLVER_TICKS);
        let bodies = BTreeMap::new();
        Audit {
            solver: &solver,
            output: &mut output,
        }
        .run(
            Source {
                entry,
                abi: &arch_common::abi::SYSV,
                view: IrView::Canonical,
                readonly: &[],
                project: None,
                bodies: &bodies,
                limits: Limits::default(),
                tails: Tails::REFUSED,
                resolve_indirect: true,
                restrict_support: false,
            },
            |_, at| {
                (at == entry)
                    .then(|| {
                        arch_x86::X86.lift(Window {
                            address: entry,
                            bytes: &[0xff, 0xe7],
                        })
                    })
                    .transpose()
            },
        )?;
        let output = output.expect("both projection results");
        assert_eq!(
            solver.work().0,
            1,
            "both projections must share the same query ledger"
        );
        for projection in output {
            assert!(projection.discovery_limited);
            assert!(
                projection
                    .function
                    .blocks
                    .iter()
                    .any(|b| matches!(b.term, Term::IndirectJump { .. }))
            );
        }
        Ok(())
    }
}
