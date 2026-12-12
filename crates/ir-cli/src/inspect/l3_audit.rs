use std::collections::{BTreeMap, btree_map::Entry};

use arch_common::{Abi, Lifted};
use ir_analysis::{
    discover::{DiagnosticKind, Discovery, Limits, ResolverStop, Tails, discover_scoped, discover_with_declared},
    frame::FrameContract,
    l3::{Application, RetainedCall},
    project::{BoundSummaries, Project},
    view::{self, IrView, SupportInputs},
};
use ir_core::{ast::Function, provenance::{Address, Provenance}};
use ir_sat::{path::SolverBudget, resolve::PathSatResolver};

pub(crate) struct Audit<'a> {
    pub bound: &'a BoundSummaries,
    pub solver: &'a SolverBudget,
    pub output: &'a mut Option<[Explanation; 2]>,
}

pub(crate) struct Explanation {
    pub entry: Address,
    pub function: Function,
    pub source: Provenance,
    pub eligible: Vec<Application>,
    pub retained: Vec<RetainedCall>,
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
    pub(crate) fn run(self, source: Source<'_>, mut lift: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>) -> Result<(), String> {
        self.run_with(source, true, |_, root, at| lift(root, at))
    }

    pub(super) fn run_stateful(self, source: Source<'_>, decode: impl FnMut(FrameContract, Address, Address) -> Result<Option<Lifted>, String>) -> Result<(), String> {
        self.run_with(source, false, decode)
    }

    fn run_with(self, source: Source<'_>, cache: bool, mut lift: impl FnMut(FrameContract, Address, Address) -> Result<Option<Lifted>, String>) -> Result<(), String> {
        let Source { entry, abi, readonly, project, bodies, mut limits, tails, resolve_indirect, restrict_support, .. } = source;
        let mut windows: BTreeMap<_, Result<Option<Lifted>, String>> = BTreeMap::new();
        let mut remaining = MAX_WINDOWS;
        let mut exhausted = false;
        let mut lift = |frame, root, at| {
            if remaining == 0 {
                exhausted = true;
                return Err("L3 explanation exhausted the shared decoded-window budget".into());
            }
            remaining -= 1;
            lift(frame, root, at)
        };
        // Each frame can change tail edges, but both recoveries use the same
        // admitted windows, declarations, and solver allowance.
        limits.max_functions = limits.max_functions.min(32);
        limits.max_blocks_per_function = limits.max_blocks_per_function.min(512);
        let mut explain = |frame| {
            let mut decode = |root, at| {
                if !cache { return lift(frame, root, at); }
                match windows.entry((root, at)) {
                    Entry::Occupied(slot) => slot.get().clone(),
                    Entry::Vacant(slot) => slot.insert(lift(frame, root, at)).clone(),
                }
            };
            let mut resolver = PathSatResolver::default().with_solver_budget(self.solver);
            let resolver = resolve_indirect.then_some(&mut resolver as &mut dyn ir_analysis::discover::IndirectResolver);
            let tails = Tails { contract: frame, ..tails };
            let d = if let Some(project) = project {
                project.discover_with_declared(&[entry], abi, readonly, limits, &mut decode, resolver, bodies, tails)?
            } else {
                discover_scoped(&[entry], abi, readonly, limits, &mut decode, resolver, tails)?
            };
            let support_project = project.filter(|_| restrict_support);
            let support = view::support_inputs(&d, abi, frame, Some(self.bound), |entries, limits| {
                support_discovery(entries, abi, readonly, limits, &mut decode, bodies, support_project)
            });
            explain_view(&d, &source, frame, self.bound, support)
        };
        let strict = explain(FrameContract::StrictFlatMemory)?;
        let private = explain(FrameContract::AbiPrivateLocals)?;
        if exhausted { return Err("L3 explanation exhausted the shared decoded-window budget".into()); }
        *self.output = Some([strict, private]);
        Ok(())
    }
}

pub(super) fn support_discovery(entries: &[Address], abi: &Abi<'_>, readonly: &[(u64, &[u8])], limits: Limits,
    mut decode: impl FnMut(Address, Address) -> Result<Option<Lifted>, String>, bodies: &BTreeMap<Address, Function>,
    project: Option<&Project>,
) -> Result<Discovery, String> {
    let project = project.filter(|p| !p.manifest.code.is_empty());
    discover_with_declared(entries, abi, readonly, limits, |root, at| {
        if project.is_some_and(|p| !p.admits_code(at, 1)) { return Ok(None); }
        Ok(decode(root, at)?.filter(|u| project.is_none_or(|p| p.admits_code(at, u.len as u64))))
    }, None, bodies)
}

fn explain_view(d: &Discovery, spec: &Source<'_>, frame: FrameContract, bound: &BoundSummaries,
    support: SupportInputs,
) -> Result<Explanation, String> {
    let Source { entry, abi, view, readonly, .. } = *spec;
    let canonical = d.functions.get(&entry).ok_or("no lifted root function")?;
    let ((function, source), (eligible, retained)) = if d.is_declared(entry) {
        ((canonical.clone(), Provenance::new()), (Vec::new(), Vec::new()))
    } else {
        let source = d.provenance.get(&entry).ok_or("lifted root has no provenance map")?;
        let (body, source) = view::prepare(canonical, source, abi, frame, view)?;
        let calls = support.explain(&body, &source, abi, bound, frame)?;
        ((body, source), calls)
    };
    let discovery_limited = d.diagnostics.iter().any(|row| matches!(row.kind,
        DiagnosticKind::BlockLimit | DiagnosticKind::FunctionLimit | DiagnosticKind::IndirectLimit
        | DiagnosticKind::IndirectAnalysisLimit | DiagnosticKind::ResolverStopped(ResolverStop::BudgetExhausted | ResolverStop::TargetLimit)));
    Ok(Explanation { entry, function, source, eligible, retained, support, immutable_image_reads: !readonly.is_empty(), discovery_limited })
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::{Lifter, Window};
    use ir_core::ast::Term;

    #[test]
    fn both_projections_keep_a_residual_target_when_the_shared_solver_budget_expires() -> Result<(), String> {
        let entry = Address { context: arch_x86::LONG, pc: 0x1000 };
        let mut output = None;
        let bound = BoundSummaries::default();
        let solver = SolverBudget::new(1, ir_sat::resolve::RESOLVER_TICKS);
        let bodies = BTreeMap::new();
        Audit { bound: &bound, solver: &solver, output: &mut output }.run(Source {
            entry, abi: &arch_x86::SYSV, view: IrView::Canonical, readonly: &[], project: None, bodies: &bodies,
            limits: Limits::default(), tails: Tails::REFUSED, resolve_indirect: true, restrict_support: false,
        }, |_, at| {
            (at == entry).then(|| arch_x86::X86.lift(Window { address: entry, bytes: &[0xff, 0xe7] })).transpose()
        })?;
        let output = output.expect("both projection results");
        assert_eq!(solver.work().0, 1, "both projections must share the same query ledger");
        for projection in output {
            assert!(projection.discovery_limited);
            assert!(projection.function.blocks.iter().any(|b| matches!(b.term, Term::IndirectJump { .. })));
        }
        Ok(())
    }
}
