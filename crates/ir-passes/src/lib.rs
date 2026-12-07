//! L1 treats registers as independent, initialized, infallible storage cells. MMIO must be
//! expressed as memory/device events, never as a register callback with hidden side effects.
//! The memory contract determines whether an ordinary access observes a register snapshot.
pub use ir_core::MemoryContract;
use ir_core::{ast::Function, verify::verify};
pub mod cfg;
mod cse;
pub mod inline;
pub mod promote;
mod readonly;
pub use readonly::{
    ReadOnlyImage, ViewSources, canonicalize_with_sources, clean_with_pack_sources, cleanup_with_sources, fold_readonly_memory,
    fold_readonly_memory_with_sites, saturate_with_fact_sources, saturate_with_pack_sources,
};
pub mod saturate;
pub use saturate::{KnownBits, saturate_with_facts, saturate_with_facts_profiled};
pub mod returns;
pub mod simplify;

/// Produce an independent analysis artifact. Neither L0 nor its byte provenance is mutated.
pub fn canonicalize(l0: &Function) -> Result<Function, String> {
    canonicalize_with_contract(l0, MemoryContract::Normal)
}

pub fn canonicalize_with_contract(
    l0: &Function,
    contract: MemoryContract,
) -> Result<Function, String> {
    Ok(canonicalize_seeded(l0, contract)?.0)
}

/// Canonical L1 and the entry reads promotion added that are still in use:
/// a later cleanup may leave one unused, and then drops it.
fn canonicalize_seeded(l0: &Function, contract: MemoryContract) -> Result<(Function, Vec<ir_core::ast::ValueId>), String> {
    verify(l0)?;
    let mut l1 = l0.clone();
    let seeds = promote::registers(&mut l1, contract)?;
    simplify::simplify(&mut l1)?;
    promote::drop_unused(&mut l1, &seeds);
    verify(&l1)?;
    Ok((l1, seeds))
}

/// Run the shared algebraic rules on canonical L1, then clean up extracted expressions.
pub fn optimize(l0: &Function) -> Result<Function, String> {
    optimize_with_contract(l0, MemoryContract::Normal)
}

pub fn optimize_with_contract(l0: &Function, contract: MemoryContract) -> Result<Function, String> {
    let (mut l1, seeds) = canonicalize_seeded(l0, contract)?;
    saturate::saturate(&mut l1)?;
    simplify::simplify(&mut l1)?;
    // Saturation keeps the identity of every register read it does not remove.
    promote::drop_unused(&mut l1, &seeds);
    verify(&l1)?;
    Ok(l1)
}
