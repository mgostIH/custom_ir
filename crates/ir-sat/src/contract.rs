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

/// A counterexample confirmed by concrete `ir-eval` replay of executable IR.
/// Construction is restricted to this crate so external callers cannot forge
/// a replay witness with an arbitrary closure.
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
    #[cfg_attr(not(test), allow(dead_code))]
    #[cfg(test)]
    #[allow(clippy::too_many_arguments)]
    pub(crate) fn from_ir_eval(
        function: &ir_core::ast::Function,
        provenance: &ir_core::provenance::Provenance,
        entry: ir_core::provenance::Address,
        config: &ir_eval::sandbox::SandboxConfig,
        resolver: &mut impl ir_eval::sandbox::CalleeResolver,
        inputs: BTreeMap<RegId, Bits>,
        required_prepared: &BTreeMap<RegId, Bits>,
        expected: Vec<Bits>,
        observed: Vec<Bits>,
    ) -> Result<Self, InconclusiveReason> {
        let result = ir_eval::sandbox::evaluate_with_registers(
            function,
            provenance,
            entry,
            config,
            resolver,
            &inputs,
            required_prepared,
        )
        .map_err(InconclusiveReason::WitnessReplayFailed)?;
        if result.verdict != ir_eval::sandbox::Verdict::Returned {
            return Err(InconclusiveReason::WitnessReplayFailed(format!(
                "replay did not return cleanly: {:?}",
                result.verdict
            )));
        }
        Self::validate_observations(inputs, expected, observed, &result.return_values)
    }

    #[cfg(test)]
    fn validate_observations(
        inputs: BTreeMap<RegId, Bits>,
        expected: Vec<Bits>,
        observed: Vec<Bits>,
        replayed: &[Bits],
    ) -> Result<Self, InconclusiveReason> {
        if expected.is_empty() || expected.len() != observed.len() || replayed.len() != expected.len() {
            return Err(InconclusiveReason::WitnessReplayFailed(
                "replay observation arity mismatch".into(),
            ));
        }
        for ((exp, obs), rep) in expected.iter().zip(&observed).zip(replayed) {
            if exp.width() != obs.width() || exp.width() != rep.width() {
                return Err(InconclusiveReason::WitnessReplayFailed(
                    "replay observation width mismatch".into(),
                ));
            }
        }
        if replayed != observed.as_slice() {
            return Err(InconclusiveReason::WitnessReplayFailed(
                "replay disagrees with the solver observations".into(),
            ));
        }
        if replayed == expected.as_slice() {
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

#[cfg(test)]
mod tests {
    use super::*;

    const INPUT: RegId = RegId(0);

    fn byte(value: u64) -> Bits {
        Bits::from_u64(Width::B8, value)
    }

    #[test]
    fn ir_eval_replay_mints_witness_and_rejects_mismatches() {
        let function = ir_core::text::parse(
            "fn @inc() -> (bv8) {
                entry: %x:bv8 = read_reg[0, bv8]
                %y:bv8 = add %x, 1:bv8
                ret %y
            }",
        )
        .expect("parse fixture");
        let provenance = ir_core::provenance::Provenance::new();
        let entry = ir_core::provenance::Address {
            context: ir_core::ast::ContextId(0),
            pc: 0x1000,
        };
        let config = ir_eval::sandbox::SandboxConfig {
            addr_bits: 32,
            endian: ir_core::ast::Endian::Little,
            sp_reg: RegId(1),
            stack_size: 0x100,
            max_steps: 64,
            ..Default::default()
        };
        let mut resolver = ir_eval::sandbox::NoCallees;
        let inputs = BTreeMap::from([(INPUT, byte(255))]);
        let witness = ReplayedWitness::from_ir_eval(
            &function,
            &provenance,
            entry,
            &config,
            &mut resolver,
            inputs.clone(),
            &BTreeMap::new(),
            vec![byte(1)],
            vec![byte(0)],
        )
        .expect("replay confirms counterexample");
        assert_eq!(witness.inputs()[&INPUT], byte(255));
        assert_eq!(witness.expected(), &[byte(1)]);
        assert_eq!(witness.observed(), &[byte(0)]);

        assert!(matches!(
            ReplayedWitness::from_ir_eval(
                &function,
                &provenance,
                entry,
                &config,
                &mut resolver,
                inputs.clone(),
                &BTreeMap::new(),
                vec![byte(1)],
                vec![byte(2)],
            ),
            Err(InconclusiveReason::WitnessReplayFailed(_))
        ));
        assert!(matches!(
            ReplayedWitness::from_ir_eval(
                &function,
                &provenance,
                entry,
                &config,
                &mut resolver,
                inputs.clone(),
                &BTreeMap::new(),
                vec![byte(0)],
                vec![byte(0)],
            ),
            Err(InconclusiveReason::WitnessReplayFailed(_))
        ));
        assert!(matches!(
            ReplayedWitness::validate_observations(
                inputs.clone(),
                vec![Bits::from_u64(Width::B16, 1)],
                vec![byte(0)],
                &[byte(0)],
            ),
            Err(InconclusiveReason::WitnessReplayFailed(_))
        ));
        assert!(matches!(
            ReplayedWitness::validate_observations(inputs, Vec::new(), Vec::new(), &[]),
            Err(InconclusiveReason::WitnessReplayFailed(_))
        ));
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
