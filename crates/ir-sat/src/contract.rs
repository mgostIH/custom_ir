//! Public contracts for solver projections and concretely replayed counterexamples.

use ir_core::ast::{Bits, RegId, Width};
use std::collections::BTreeMap;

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

/// A counterexample confirmed by concrete replay. Use
/// [`CheckedAnswer::from_candidate_witness`] to check a solver candidate.
///
/// ```compile_fail
/// use ir_sat::ReplayedWitness;
/// use std::collections::BTreeMap;
///
/// let _ = ReplayedWitness {
///     inputs: BTreeMap::new(),
///     expected: Vec::new(),
///     observed: Vec::new(),
/// };
/// ```
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReplayedWitness {
    inputs: BTreeMap<RegId, Bits>,
    expected: Vec<Bits>,
    observed: Vec<Bits>,
}

impl ReplayedWitness {
    fn verify_and_build(
        inputs: BTreeMap<RegId, Bits>,
        expected: Vec<Bits>,
        observed: Vec<Bits>,
        replay: impl FnOnce(&BTreeMap<RegId, Bits>) -> Result<Vec<Bits>, String>,
    ) -> Result<Self, InconclusiveReason> {
        let replayed = replay(&inputs).map_err(InconclusiveReason::WitnessReplayFailed)?;
        if replayed != observed {
            return Err(InconclusiveReason::WitnessReplayFailed(
                "replay disagrees with the solver observations".into(),
            ));
        }
        if replayed == expected {
            return Err(InconclusiveReason::WitnessReplayFailed(
                "replay matches the expected observations".into(),
            ));
        }
        Ok(Self {
            inputs,
            expected,
            observed,
        })
    }

    pub fn inputs(&self) -> &BTreeMap<RegId, Bits> {
        &self.inputs
    }

    pub fn expected(&self) -> &[Bits] {
        &self.expected
    }

    pub fn observed(&self) -> &[Bits] {
        &self.observed
    }
}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum CheckedAnswer {
    Proved(Certificate),
    Counterexample(ReplayedWitness),
    Inconclusive(InconclusiveReason),
}

impl CheckedAnswer {
    /// Run the caller's concrete verifier on the candidate inputs. The replay
    /// must return values in the same order as `expected` and `observed`.
    pub fn from_candidate_witness(
        inputs: BTreeMap<RegId, Bits>,
        expected: Vec<Bits>,
        observed: Vec<Bits>,
        replay: impl FnOnce(&BTreeMap<RegId, Bits>) -> Result<Vec<Bits>, String>,
    ) -> Self {
        match ReplayedWitness::verify_and_build(inputs, expected, observed, replay) {
            Ok(witness) => Self::Counterexample(witness),
            Err(reason) => Self::Inconclusive(reason),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const INPUT: RegId = RegId(0);

    fn byte(value: u64) -> Bits {
        Bits::from_u64(Width::B8, value)
    }

    fn replay_increment(inputs: &BTreeMap<RegId, Bits>) -> Result<Vec<Bits>, String> {
        let input = inputs.get(&INPUT).ok_or("missing input register")?;
        Ok(vec![byte(input.low_u64() + 1)])
    }

    #[test]
    fn candidate_replays_to_a_counterexample() {
        let answer = CheckedAnswer::from_candidate_witness(
            BTreeMap::from([(INPUT, byte(255))]),
            vec![byte(1)],
            vec![byte(0)],
            replay_increment,
        );
        let CheckedAnswer::Counterexample(witness) = answer else {
            panic!("expected a replayed counterexample, got {answer:?}");
        };
        assert_eq!(witness.inputs()[&INPUT], byte(255));
        assert_eq!(witness.expected(), &[byte(1)]);
        assert_eq!(witness.observed(), &[byte(0)]);
    }

    #[test]
    fn replay_rejects_stale_solver_observations() {
        let inputs = BTreeMap::from([(INPUT, byte(255))]);
        let expected = vec![byte(1)];
        let observed = vec![byte(2)];
        let Err(reason @ InconclusiveReason::WitnessReplayFailed(_)) =
            ReplayedWitness::verify_and_build(
                inputs.clone(),
                expected.clone(),
                observed.clone(),
                replay_increment,
            )
        else {
            panic!("stale solver observations must fail witness replay");
        };
        assert_eq!(
            CheckedAnswer::from_candidate_witness(inputs, expected, observed, replay_increment),
            CheckedAnswer::Inconclusive(reason),
        );
    }

    #[test]
    fn replay_rejects_agreement_with_expected_observations() {
        assert!(matches!(
            ReplayedWitness::verify_and_build(
                BTreeMap::from([(INPUT, byte(255))]),
                vec![byte(0)],
                vec![byte(0)],
                replay_increment,
            ),
            Err(InconclusiveReason::WitnessReplayFailed(_)),
        ));
    }

    #[test]
    fn replay_errors_refuse_the_witness() {
        assert_eq!(
            ReplayedWitness::verify_and_build(
                BTreeMap::new(),
                vec![byte(1)],
                vec![byte(0)],
                replay_increment,
            ),
            Err(InconclusiveReason::WitnessReplayFailed(
                "missing input register".into(),
            )),
        );
    }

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
