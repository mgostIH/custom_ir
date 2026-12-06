use crate::{
    Analysis,
    discover::{Discovery, Limits},
    frame::FrameContract,
    l3::{self, Application, RetainedCall, StatefulDisposition},
    project::BoundSummaries,
    view::IrView,
};
use arch_common::Abi;
use ir_core::{
    ast::Function,
    provenance::{Address, Provenance},
};
use ir_passes::ReadOnlyImage;
use std::{
    borrow::Cow,
    collections::{BTreeMap, BTreeSet},
    io::{self, Write},
};

/// The exact decisions for this presentation, never a modification of discovery edges.
pub struct SummaryLog<'a> {
    pub bound: &'a BoundSummaries,
    pub applied: Vec<(Address, Application)>,
    pub retained: Vec<(Address, RetainedCall)>,
    pub frame: FrameContract,
    pub support: SupportInputs,
}

/// Auxiliary bodies witness incoming argument-register reads; they do not
/// become reported roots, substituted callees or evidence of termination.
#[derive(Default)]
pub struct SupportInputs {
    inputs: l3::CalleeInputs,
    /// The bounds the auxiliary scan ran under (absent if none ran).
    pub limits: Option<Limits>,
    pub scanned: usize,
    pub direct: Vec<(Address, Vec<u16>)>,
    pub diagnostic: Option<String>,
}

/// Bounds for the auxiliary argument-read scan. A switch-table callee must
/// close within the target limit or every caller sees all ABI arguments as
/// possibly read (Emerald `GetMonData2`: 34 arms, `GetBoxMonData2`: 69).
pub const SUPPORT_LIMITS: Limits = Limits {
    max_functions: 64,
    max_blocks_per_function: 512,
    max_indirect_targets: crate::discover::DEFAULT_INDIRECT_TARGETS,
};

pub fn support_inputs(
    d: &Discovery,
    abi: &Abi<'_>,
    frame: FrameContract,
    bound: Option<&BoundSummaries>,
    scan: impl FnOnce(&[Address], Limits) -> Result<Discovery, String>,
) -> SupportInputs {
    let Some(bound) = bound.filter(|b| !b.is_empty() && frame == FrameContract::AbiPrivateLocals)
    else {
        return SupportInputs::default();
    };
    let mut roots = BTreeSet::new();
    let mut receipted = BTreeSet::new();
    for f in d.functions.values() {
        let calls = || {
            f.blocks
                .iter()
                .filter_map(|b| crate::extract::destination(&b.term))
        };
        if calls().any(|at| bound.get(&at).is_some()) {
            for at in calls() {
                // A receipt can still execute the actual body on guard failure
                // or when scalar substitution was refused.
                if bound.get(&at).is_some() { receipted.insert(at); } else { roots.insert(at); }
            }
        }
    }
    // Prioritize unreceipted direct callees in the bounded support scan.
    let roots: Vec<_> = roots.into_iter().chain(receipted).collect();
    if roots.is_empty() {
        return SupportInputs::default();
    }
    let result = scan(&roots, SUPPORT_LIMITS)
    .and_then(|d| {
        let scanned = d.functions.len();
        let inputs = l3::CalleeInputs::recover(&d, abi)?;
        let direct = roots
            .iter()
            .filter_map(|at| Some((*at, inputs.get(at)?.iter().map(|r| r.0).collect())))
            .collect();
        Ok(SupportInputs {
            inputs,
            limits: Some(SUPPORT_LIMITS),
            scanned,
            direct,
            diagnostic: None,
        })
    });
    result.unwrap_or_else(|e| SupportInputs {
        limits: Some(SUPPORT_LIMITS),
        diagnostic: Some(e),
        ..SupportInputs::default()
    })
}

pub struct PreparedModule<'a> {
    pub functions: Cow<'a, BTreeMap<Address, Function>>,
    pub provenance: Cow<'a, BTreeMap<Address, Provenance>>,
    pub summary: Option<SummaryLog<'a>>,
}

pub fn prepare_module<'a>(
    d: &'a Discovery,
    abi: &Abi<'_>,
    frame: FrameContract,
    view: IrView,
    bound: Option<&'a BoundSummaries>,
    support: SupportInputs,
) -> Result<PreparedModule<'a>, String> {
    if view == IrView::Canonical && bound.is_none() {
        if let Some(entry) = d.functions.keys().find(|e| !d.provenance.contains_key(e)) {
            return Err(format!("missing provenance for {entry:?}"));
        }
        return Ok(PreparedModule {
            functions: Cow::Borrowed(&d.functions),
            provenance: Cow::Borrowed(&d.provenance),
            summary: None,
        });
    }
    let mut functions = BTreeMap::new();
    let mut provenance = BTreeMap::new();
    let mut summary = bound.map(|bound| SummaryLog {
        bound,
        applied: Vec::new(),
        retained: Vec::new(),
        frame,
        support,
    });
    for (&entry, canonical) in &d.functions {
        let canonical_source = d.provenance.get(&entry)
            .ok_or_else(|| format!("missing provenance for {entry:?}"))?;
        let (mut body, mut source) =
            super::prepare(canonical, canonical_source, abi, frame, view)
                .map_err(|e| format!("prepare {view:?} at {entry:?}: {e}"))?;
        if let Some(log) = &mut summary {
            let decisions = match frame {
                FrameContract::AbiPrivateLocals => l3::substitute_with_inputs(
                    &mut body,
                    &source,
                    abi,
                    log.bound,
                    l3::Projection::AbiPrivate,
                    &log.support.inputs,
                ),
                FrameContract::StrictFlatMemory => {
                    l3::substitute(&mut body, &source, abi, log.bound)
                }
            }
            .map_err(|e| format!("summary projection at {entry:?}: {e}"))?;
            source = decisions.provenance;
            log.applied
                .extend(decisions.applied.into_iter().map(|a| (entry, a)));
            log.retained
                .extend(decisions.retained.into_iter().map(|r| (entry, r)));
        }
        functions.insert(entry, body);
        provenance.insert(entry, source);
    }
    Ok(PreparedModule {
        functions: Cow::Owned(functions),
        provenance: Cow::Owned(provenance),
        summary,
    })
}

impl PreparedModule<'_> {
    pub fn analyze(
        &self,
        abi: &Abi<'_>,
        limit: usize,
        frame: FrameContract,
        readonly: &[(u64, &[u8])],
    ) -> Result<Analysis, String> {
        if let Some(log) = &self.summary {
            let image = ReadOnlyImage::new(readonly)?;
            l3::analyze(
                &self.functions,
                abi,
                limit,
                &self.provenance,
                frame,
                Some(&image),
                log.bound,
            )
        } else {
            crate::analyze_with_readonly(
                &self.functions,
                abi,
                limit,
                &self.provenance,
                frame,
                readonly,
            )
        }
    }
}

impl SummaryLog<'_> {
    pub fn contract(&self) -> &'static str {
        match self.frame {
            FrameContract::AbiPrivateLocals => l3::ABI_PRIVATE_PROJECTION_CONTRACT,
            FrameContract::StrictFlatMemory => l3::ABI_REGISTER_PROJECTION_CONTRACT,
        }
    }

    /// Count local inlines, admitted stateful call interfaces, and remaining executable calls separately.
    pub fn counts(&self, analysis: &Analysis) -> BTreeMap<Address, (usize, usize, usize)> {
        let mut counts = BTreeMap::<Address, (usize, usize, usize)>::new();
        for (_, a) in &self.applied {
            counts.entry(a.callee).or_default().0 += 1;
        }
        for (_, r) in &self.retained {
            if let Some(at) = r.callee
                && self.bound.get(&at).is_some()
            {
                counts.entry(at).or_default().2 += 1;
            }
        }
        for (_, call) in analysis.stateful_calls() {
            if matches!(call.disposition, StatefulDisposition::Applied) {
                counts.entry(call.callee).or_default().1 += 1;
            }
        }
        counts
    }

    pub fn write_text(&self, out: &mut impl Write, analysis: &Analysis) -> io::Result<()> {
        writeln!(
            out,
            "L3 conditional summary projection; canonical executable unchanged. {}",
            self.contract()
        )?;
        writeln!(
            out,
            "  Image/target/spec/receipt hashes checked, not authenticated. Verification was recorded for the tested domain; differential is not a proof of the projection."
        )?;
        if self.support.scanned != 0 {
            let limits = self.support.limits.unwrap_or(SUPPORT_LIMITS);
            writeln!(
                out,
                "  Auxiliary static argument-read analysis: {} canonical bodies, limit {} functions / {} blocks / {} targets; no additional call substitution",
                self.support.scanned, limits.max_functions, limits.max_blocks_per_function, limits.max_indirect_targets
            )?;
            for (at, args) in &self.support.direct {
                writeln!(
                    out,
                    "    {:#x}/ctx{} may read incoming ABI argument registers {:?} before replacement",
                    at.pc, at.context.0, args
                )?;
            }
        } else if let Some(reason) = &self.support.diagnostic {
            writeln!(
                out,
                "  Auxiliary argument-read analysis unavailable: {reason}"
            )?;
        }
        for (addr, (scalar, stateful, retained)) in self.counts(analysis) {
            let Some(s) = self.bound.get(&addr) else {
                continue;
            };
            let r = &s.record;
            writeln!(
                out,
                "  {:#x}/ctx{} {}: {scalar} scalar inlines; {stateful} stateful interfaces; {retained} retained call sites; {}",
                addr.pc,
                addr.context.0,
                r.spec,
                serde_json::to_string(&r.verification).map_err(io::Error::other)?
            )?;
            writeln!(
                out,
                "    contract: {}; verified domain: {}",
                r.contract.domain, r.contract.test_domain
            )?;
        }
        let mut reasons = BTreeMap::new();
        for (_, r) in &self.retained {
            *reasons.entry(r.reason.as_str()).or_insert(0usize) += 1;
        }
        for (_, call) in analysis.stateful_calls() {
            if let StatefulDisposition::Retained { reason } = &call.disposition {
                *reasons.entry(reason.as_str()).or_insert(0usize) += 1;
            }
        }
        for (why, n) in reasons {
            writeln!(out, "  retained ({n}): {why}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_provenance_rejects_borrowed_and_rewritten_views() -> Result<(), String> {
        let mut d = Discovery::default();
        let entry = Address { context: arch_gba::THUMB, pc: 0x1000 };
        d.functions.insert(entry, ir_core::text::parse("fn @leaf() -> () { entry: ret }")?);
        for view in [IrView::Canonical, IrView::FactGuided] {
            let err = prepare_module(&d, &arch_gba::AAPCS, FrameContract::default(), view, None,
                SupportInputs::default()).err().ok_or("accepted missing provenance")?;
            assert_eq!(err, format!("missing provenance for {entry:?}"));
        }
        Ok(())
    }
}
