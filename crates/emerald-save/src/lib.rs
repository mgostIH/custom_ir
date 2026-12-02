//! Optional SAT-backed control-flow inspection. The L2 library itself does not depend on SAT.
mod resolve;
pub use resolve::SatResolver;
