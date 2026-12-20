//! Read-only hints from original machine bodies. Neither argument recovery nor
//! continuation liveness establishes a call transition or a return value.
mod inputs;
mod liveness;
mod tidy;

pub use inputs::CalleeInputs;
pub use liveness::continuations;

use arch_common::Abi;
use ir_core::{ast::{BlockId, Function, RegId}, provenance::Provenance, verify::verify};

#[derive(Debug)]
pub struct ContinuationObservation {
    pub block: BlockId,
    pub registers: Vec<RegId>,
    pub host_observations: Vec<&'static str>,
}

/// Eliminate dead register operations on an ABI-private presentation copy.
/// Requires normal memory, initialized registers and same-image callee facts.
/// No call is replaced, and this analysis cannot supply a proof subject.
pub fn cleanup_private(
    f: &mut Function, source: &mut Provenance, abi: &Abi<'_>, inputs: &CalleeInputs,
) -> Result<(), String> {
    verify(f)?;
    let calls = liveness::Calls { abi, inputs };
    tidy::clean(f, source)?;
    while liveness::trim_writes(f, source, &calls)? {
        tidy::clean(f, source)?;
    }
    Ok(())
}

#[cfg(test)]
mod tests;
