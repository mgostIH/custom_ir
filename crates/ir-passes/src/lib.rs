//! L1 treats registers as independent, initialized, infallible storage cells. MMIO must be
//! expressed as memory/device events, never as a register callback with hidden side effects.
//! Every external observation sees committed register state and may replace it on return.
use ir_core::{ast::Function, verify::verify};
pub mod cfg;
pub mod promote;
pub mod saturate;
pub mod simplify;

/// Produce an independent analysis artifact. Neither L0 nor its byte provenance is mutated.
pub fn canonicalize(l0: &Function) -> Result<Function, String> {
    verify(l0)?;
    let mut l1 = l0.clone();
    promote::registers(&mut l1)?;
    simplify::simplify(&mut l1)?;
    verify(&l1)?;
    Ok(l1)
}

/// Run the shared algebraic rules on canonical L1, then clean up extracted expressions.
pub fn optimize(l0: &Function) -> Result<Function, String> {
    let mut l1 = canonicalize(l0)?;
    saturate::saturate(&mut l1)?;
    simplify::simplify(&mut l1)?;
    verify(&l1)?;
    Ok(l1)
}
