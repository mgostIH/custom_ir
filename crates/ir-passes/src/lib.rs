//! Register promotion, canonicalization and specialization under an explicit observation contract.
pub use ir_core::{MemoryContract, observation::{HostBus, ObservationContract}};
use ir_core::{ast::Function, provenance::Provenance, verify::verify};

/// Pass diagnostics include the offending source site where available.
pub type PassError = String;
pub static CANONICAL: ObservationContract = ObservationContract::canonical(MemoryContract::Normal, HostBus::GenericBus);
pub mod cfg;
pub mod correspondence;
pub use correspondence::{SiteMap, SiteStatus, TransformedBody};
mod cse;
pub mod inline;
pub mod promote;
mod readonly;
pub use readonly::{
    ReadOnlyImage, Canonicalization, canonicalize,
    clean_with_pack_sources, cleanup_with_sources, fold_readonly_memory,
    fold_readonly_memory_with_sites, saturate_with_fact_sources, saturate_with_pack_sources,
};
pub mod saturate;
pub use saturate::{KnownBits, saturate_with_facts, saturate_with_facts_profiled};
pub mod returns;
pub mod simplify;
pub mod specialize;

pub use specialize::{SpecializationInput, specialize};

/// Produce an independent body when there is no image or source map to remap.
pub fn canonical_body(l0: &Function, observation: &ObservationContract) -> Result<Function, PassError> {
    let mut body = l0.clone();
    canonicalize(&mut body, &Provenance::new(), &ReadOnlyImage::new(&[])?, observation)?;
    Ok(body)
}

/// Run the shared algebraic rules on canonical L1, then clean up extracted expressions.
pub fn optimize(l0: &Function) -> Result<Function, String> {
    optimize_with_contract(l0, MemoryContract::Normal)
}

pub fn optimize_with_contract(l0: &Function, contract: MemoryContract) -> Result<Function, String> {
    let observation = ObservationContract::canonical(contract, HostBus::GenericBus);
    let mut l1 = canonical_body(l0, &observation)?;
    saturate::saturate(&mut l1)?;
    simplify::simplify(&mut l1)?;
    promote::drop_unused_reads(&mut l1, &observation);
    verify(&l1)?;
    Ok(l1)
}
