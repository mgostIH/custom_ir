//! L1 treats registers as independent, initialized, infallible storage cells. MMIO must be
//! expressed as memory/device events, never as a register callback with hidden side effects.
//! The memory contract determines whether an ordinary access observes a register snapshot.
pub use ir_core::MemoryContract;
use ir_core::{ast::Function, verify::verify};
pub mod cfg;
pub mod correspondence;
pub use correspondence::{SiteMap, SiteStatus, TransformedBody};
mod cse;
pub mod inline;
pub mod promote;
mod readonly;
pub use readonly::{
    ReadOnlyImage, ViewSources, canonicalize_observing_registers_with_sources, canonicalize_with_sources,
    canonicalize_faults_with_sources,
    clean_with_pack_sources, cleanup_with_sources, fold_readonly_memory,
    fold_readonly_memory_with_sites, saturate_with_fact_sources, saturate_with_pack_sources,
};
pub mod saturate;
pub use saturate::{KnownBits, saturate_with_facts, saturate_with_facts_profiled};
pub mod returns;
pub mod simplify;
pub mod specialize;

/// Produce an independent analysis artifact. Neither L0 nor its byte provenance is mutated.
pub fn canonicalize(l0: &Function) -> Result<Function, String> {
    canonicalize_with_contract(l0, MemoryContract::Normal)
}

/// Canonical L1: promoted registers, cleanup, then removal of unused
/// register reads that cannot fault under the selected contract.
pub fn canonicalize_with_contract(
    l0: &Function,
    contract: MemoryContract,
) -> Result<Function, String> {
    verify(l0)?;
    let mut l1 = l0.clone();
    promote::registers(&mut l1, contract, false)?;
    simplify::simplify(&mut l1)?;
    promote::drop_unused_reads(&mut l1, contract);
    verify(&l1)?;
    Ok(l1)
}

/// Run the shared algebraic rules on canonical L1, then clean up extracted expressions.
pub fn optimize(l0: &Function) -> Result<Function, String> {
    optimize_with_contract(l0, MemoryContract::Normal)
}

pub fn optimize_with_contract(l0: &Function, contract: MemoryContract) -> Result<Function, String> {
    let mut l1 = canonicalize_with_contract(l0, contract)?;
    saturate::saturate(&mut l1)?;
    simplify::simplify(&mut l1)?;
    promote::drop_unused_reads(&mut l1, contract);
    verify(&l1)?;
    Ok(l1)
}
