//! Public contracts for solver projections.

use ir_core::ast::{RegId, Width};

/// The precision requested by the caller, not a backend fallback policy.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Precision {
    Exact,
    Bounded { steps: usize, bitwidth: Width },
}

/// A location observed by a projection.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum AccessPoint {
    Register(RegId),
    Memory { base: u64, width_bytes: u16 },
    ReturnSlot(usize),
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProjectionRequest {
    pub name: String,
    pub precision: Precision,
    /// Observation order determines the order of projected values.
    pub observations: Vec<AccessPoint>,
}

impl ProjectionRequest {
    /// Check the request without changing its precision. `Width` guarantees a
    /// nonzero bit width at construction.
    pub fn validate(&self) -> Result<(), String> {
        if let Precision::Bounded { steps: 0, .. } = self.precision {
            return Err("bounded projection requires at least one step".into());
        }
        for (index, observation) in self.observations.iter().enumerate() {
            if let AccessPoint::Memory { width_bytes: 0, .. } = observation {
                return Err(format!("memory observation {index} requires a nonzero byte width"));
            }
        }
        Ok(())
    }
}

/// Metadata describing how a projection was proved.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum Certificate {
    /// A trusted SMT solver verdict, not a replayable proof artifact.
    SmtUnsat,
    /// DRAT refutation bytes for the corresponding query's CNF.
    Drat(Vec<u8>),
    Exhaustive { cases: u64 },
    Inductive,
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum InconclusiveReason {
    SolverBudget,
    UnsupportedOp(String),
    WitnessReplayFailed(String),
    BoundedIncomplete,
}

#[cfg(test)]
mod tests {
    use super::*;

    const INPUT: RegId = RegId(0);

    #[test]
    fn validation_preserves_exact_and_bounded_precision() {
        let exact = ProjectionRequest {
            name: "return byte".into(),
            precision: Precision::Exact,
            observations: vec![AccessPoint::ReturnSlot(0)],
        };
        let bounded = ProjectionRequest {
            precision: Precision::Bounded {
                steps: 1,
                bitwidth: Width::B8,
            },
            ..exact.clone()
        };
        assert_eq!(exact.validate(), Ok(()));
        assert_eq!(bounded.validate(), Ok(()));
        assert_ne!(exact, bounded);
        assert!(Width::new(0).is_none());

        let zero_steps = ProjectionRequest {
            precision: Precision::Bounded {
                steps: 0,
                bitwidth: Width::B8,
            },
            ..bounded
        };
        assert!(zero_steps.validate().is_err());
    }

    #[test]
    fn validation_rejects_zero_width_memory_at_either_precision() {
        for precision in [
            Precision::Exact,
            Precision::Bounded {
                steps: 1,
                bitwidth: Width::B8,
            },
        ] {
            let request = ProjectionRequest {
                name: "memory byte".into(),
                precision,
                observations: vec![
                    AccessPoint::Register(INPUT),
                    AccessPoint::Memory {
                        base: 0,
                        width_bytes: 1,
                    },
                ],
            };
            assert_eq!(request.validate(), Ok(()));
            let mut invalid = request;
            invalid.observations[1] = AccessPoint::Memory {
                base: 0,
                width_bytes: 0,
            };
            assert!(invalid.validate().is_err());
        }
    }
}
