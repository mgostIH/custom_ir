use super::{Addr, indexed, list};
use ir_analysis::{discover::{DiagnosticKind, EdgeEvidence, ObservedTargetKind}, project::TargetKind};
use crate::{dossier::Input, render};
use ir_core::provenance::Address;
use std::{collections::BTreeMap, fmt, io::{self, Write}};

#[derive(Clone, Copy, Eq, Ord, PartialEq, PartialOrd)]
enum Evidence<'a> {
    Transfer(EdgeEvidence),
    Diagnostic(&'a DiagnosticKind),
}

impl fmt::Display for Evidence<'_> {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        let label = match *self {
            Self::Transfer(edge) => match edge {
                EdgeEvidence::Direct => "direct-call",
                EdgeEvidence::RomStatic { exhaustive: true } => "ROM-candidate/exhaustive",
                EdgeEvidence::RomStatic { exhaustive: false } => "ROM-candidate/partial",
                EdgeEvidence::SatExhaustive => "SAT-exhaustive",
                EdgeEvidence::ExternallyResolved { exhaustive: true } => "external-resolver/exhaustive",
                EdgeEvidence::ExternallyResolved { exhaustive: false } => "external-resolver/partial",
                EdgeEvidence::Dynamic(ObservedTargetKind::SameFunction) => "observed-guard",
                EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry) => "observed-entry",
                EdgeEvidence::ObservedReturn => "observed-return",
                EdgeEvidence::ProjectHint { origin, kind } => {
                    return write!(out, "project-{}/{} (candidate)", render::origin(origin), render::transfer(kind));
                }
            },
            Self::Diagnostic(diagnostic) => match diagnostic {
                DiagnosticKind::Unavailable => "unavailable",
                DiagnosticKind::DecodeFailed(msg) => return write!(out, "decode failed {msg:?}"),
                DiagnosticKind::InvalidLift(msg) => return write!(out, "invalid lift {msg:?}"),
                DiagnosticKind::UnsupportedInstruction => "unsupported instruction",
                DiagnosticKind::MxcsrControlGuard => "MXCSR-control guard",
                DiagnosticKind::InvalidTarget => "invalid target",
                DiagnosticKind::FunctionLimit => "function limit",
                DiagnosticKind::BlockLimit => "block limit",
                DiagnosticKind::IndirectLimit => "indirect target limit",
                DiagnosticKind::IndirectAnalysisLimit => "indirect analysis limit",
                DiagnosticKind::ReadOnlyBytesUnavailable => "immutable bytes unavailable",
                DiagnosticKind::ValueAnalysisFailed(msg) => return write!(out, "value analysis failed {msg:?}"),
                DiagnosticKind::ResolverFailed(msg) => return write!(out, "resolver failed {msg:?}"),
                DiagnosticKind::ResolverStopped(stop) => return write!(out, "resolver stopped: {}", stop.reason()),
                DiagnosticKind::MachineReturn => "machine-return (proved under ABI)",
                DiagnosticKind::ResidualIndirect => "residual-indirect (unresolved)",
                DiagnosticKind::ObservedGuard => "observed-guard",
                DiagnosticKind::ObservedExternalEntry => "observed-entry",
            },
        };
        out.write_str(label)
    }
}

#[derive(Default)]
struct Target<'a> {
    sites: BTreeMap<(Address, Address), Vec<Evidence<'a>>>,
    direct: bool,
    entry_requested: bool,
    inlined: usize,
    retained: usize,
    guarded: usize,
}

impl<'a> Target<'a> {
    fn record(&mut self, function: Address, source: Address, evidence: Evidence<'a>) {
        self.sites.entry((function, source)).or_default().push(evidence);
    }
}

fn named(out: &mut impl Write, input: &Input<'_>, address: Address) -> io::Result<()> {
    write!(out, "{}", Addr(address))?;
    let project = input.supplements.project.and_then(|project| project.function_name(address));
    if let Some(name) = project { write!(out, " {name:?} [project]")?; }
    if let Some(name) = input.supplements.names.and_then(|names| names.get(&address))
        && project != Some(name.as_str())
    {
        write!(out, " {name:?}")?;
    }
    Ok(())
}

pub(super) fn write(out: &mut impl Write, input: &Input<'_>) -> io::Result<()> {
    let discovery = input.discovery;
    let roots = input.supplements.report_roots;
    let mut targets = BTreeMap::<Address, Target<'_>>::new();
    for edge in roots.is_none().then(|| discovery.edges()).into_iter().flatten() {
        let target = targets.entry(edge.target).or_default();
        target.direct |= edge.evidence == EdgeEvidence::Direct;
        target.entry_requested |= matches!(edge.evidence,
            EdgeEvidence::Direct | EdgeEvidence::Dynamic(ObservedTargetKind::ExternalEntry)
            | EdgeEvidence::ProjectHint { kind: TargetKind::Call | TargetKind::Entry, .. });
        target.record(edge.function, edge.source, Evidence::Transfer(edge.evidence));
    }
    let mut diagnostics: Vec<_> = discovery.diagnostics.iter().filter(|diag| {
        if let Some(roots) = roots {
            roots.contains(&diag.function) || diag.target.is_some_and(|target| {
                roots.contains(&target) && !discovery.functions.contains_key(&target)
            })
        } else {
            // These diagnostics already have their own edge witnesses.
            !matches!(diag.kind, DiagnosticKind::ObservedGuard | DiagnosticKind::ObservedExternalEntry | DiagnosticKind::MxcsrControlGuard)
        }
    }).collect();
    diagnostics.sort_unstable();
    diagnostics.dedup();
    for diag in &diagnostics {
        if let Some(address) = diag.target {
            let target = targets.entry(address).or_default();
            target.entry_requested |= roots.map_or(diag.kind == DiagnosticKind::FunctionLimit, |roots| roots.contains(&address));
            target.record(diag.function, diag.source, Evidence::Diagnostic(&diag.kind));
        }
    }
    if let Some(log) = input.supplements.summary {
        // Discovery describes the canonical guest. Only decisions from the live
        // projection can say whether its call sites are inlined or retained.
        for (_, site) in &log.applied {
            if let Some(target) = targets.get_mut(&site.callee) {
                target.inlined += 1;
                target.guarded += usize::from(site.guarded);
            }
        }
        for (_, site) in &log.retained {
            if let Some(target) = site.callee.and_then(|callee| targets.get_mut(&callee)) {
                target.retained += 1;
            }
        }
    }
    if targets.is_empty() && diagnostics.is_empty() { return Ok(()); }

    writeln!(out, "\nDiscovery (observed = individual witnesses; exhaustiveness applies only to the resolver round; \
        repeated sites summarized, exact witnesses: --format dossier):")?;
    for (address, target) in targets {
        let unavailable = target.entry_requested && !discovery.functions.contains_key(&address);
        write!(out, "  target ")?;
        named(out, input, address)?;
        if unavailable { write!(out, " (body unavailable)")?; }
        if target.inlined != 0 || target.retained != 0 {
            write!(out, " (L3: {} inlined, {} retained", target.inlined, target.retained)?;
            if target.guarded != 0 {
                let suffix = if target.guarded == 1 { "" } else { "s" };
                write!(out, ", including {} guard fallback{suffix}", target.guarded)?;
            }
            write!(out, ")")?;
        }
        write!(out, ": ")?;
        // Render coincident call/diagnostic witnesses together, but retain
        // different evidence at different sites, including non-call transfers.
        let mut groups = BTreeMap::<_, (Address, usize)>::new();
        for ((function, source), mut evidence) in target.sites {
            evidence.sort_unstable();
            evidence.dedup();
            let (_, count) = groups.entry((function, source.context, evidence)).or_insert((source, 0));
            *count += 1;
        }
        list(out, groups, "; ", |out, ((function, _, evidence), (first, count))| {
            list(out, evidence, ", ", |out, kind| write!(out, "{kind}"))?;
            write!(out, " from ")?;
            named(out, input, function)?;
            write!(out, " @{}", Addr(first))?;
            if count > 1 { write!(out, " ({count} sites)")?; }
            Ok(())
        })?;
        writeln!(out)?;
        if unavailable && target.direct && (target.inlined == 0 || target.retained != 0) {
            indexed::write_target(out, input, address)?;
        }
    }
    for diag in diagnostics.into_iter().filter(|diag| diag.target.is_none()) {
        write!(out, "  ")?;
        named(out, input, diag.function)?;
        writeln!(out, " @{}: {}", Addr(diag.source), Evidence::Diagnostic(&diag.kind))?;
    }
    Ok(())
}
