//! Typed failures from type analysis and its bounded solver.
use std::{error::Error, fmt};

use ir_core::verified::VerifyError;

pub(crate) const AFFINE_STAGE: &str = "affine field projection";

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AnalysisBudget {
    FieldWork { stage: &'static str, limit: usize },
    FieldRelation { limit: usize },
    AffineObservation { limit: usize },
    AffineState,
    FieldShape { limit: usize },
    SummaryWork,
    SummaryNode,
    TypeConstraintNode,
    StatefulSpecNode,
}

impl AnalysisBudget {
    pub fn is_field_budget(&self) -> bool {
        matches!(self, Self::FieldWork { .. } | Self::FieldRelation { .. }
            | Self::AffineObservation { .. } | Self::AffineState | Self::FieldShape { .. })
    }

    pub fn is_summary_budget(&self) -> bool {
        self.is_field_budget() || matches!(self, Self::SummaryWork | Self::SummaryNode)
    }

    pub fn is_region_type_budget(&self) -> bool {
        self.is_summary_budget() || matches!(self, Self::TypeConstraintNode)
    }

    pub(crate) fn is_affine_projection_budget(&self) -> bool {
        matches!(self, Self::FieldWork { stage: AFFINE_STAGE, .. }
            | Self::AffineObservation { .. } | Self::AffineState)
    }
}

impl fmt::Display for AnalysisBudget {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::FieldWork { stage, limit } => write!(out, "{stage} exceeds analysis field work budget ({limit} units)"),
            Self::FieldRelation { limit } => write!(out, "field closure exceeds analysis relation budget ({limit} live rows)"),
            Self::AffineObservation { limit } => write!(out, "affine field projection exceeds analysis observation budget ({limit} rows)"),
            Self::AffineState => out.write_str("affine field projection exceeds analysis state budget"),
            Self::FieldShape { limit } => write!(out, "field sketch materialization exceeds analysis shape budget ({limit} target and provenance slots)"),
            Self::SummaryWork => out.write_str("type summary projection exceeds analysis work budget"),
            Self::SummaryNode => out.write_str("type summary exceeds analysis node budget"),
            Self::TypeConstraintNode => out.write_str("type constraints exceed analysis node budget"),
            Self::StatefulSpecNode => out.write_str("stateful spec exceeds analysis node budget"),
        }
    }
}

impl Error for AnalysisBudget {}

#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AnalysisError {
    Budget(AnalysisBudget),
    Verification(VerifyError),
    Internal(String),
}

impl fmt::Display for AnalysisError {
    fn fmt(&self, out: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Budget(budget) => budget.fmt(out),
            Self::Verification(error) => error.fmt(out),
            Self::Internal(error) => out.write_str(error),
        }
    }
}

impl Error for AnalysisError {
    fn source(&self) -> Option<&(dyn Error + 'static)> {
        match self {
            Self::Budget(budget) => Some(budget),
            Self::Verification(error) => Some(error),
            Self::Internal(_) => None,
        }
    }
}

impl From<AnalysisBudget> for AnalysisError {
    fn from(budget: AnalysisBudget) -> Self {
        Self::Budget(budget)
    }
}

#[cfg(test)]
mod tests {
    use super::{AFFINE_STAGE, AnalysisBudget::*};

    #[test]
    fn budget_tiers_and_diagnostics() {
        for (budget, tiers, affine, diagnostic) in [
            (FieldWork { stage: "field closure", limit: 1 }, (true, true, true), false, "field closure exceeds analysis field work budget (1 units)"),
            (FieldWork { stage: AFFINE_STAGE, limit: 2 }, (true, true, true), true, "affine field projection exceeds analysis field work budget (2 units)"),
            (FieldRelation { limit: 3 }, (true, true, true), false, "field closure exceeds analysis relation budget (3 live rows)"),
            (AffineObservation { limit: 4 }, (true, true, true), true, "affine field projection exceeds analysis observation budget (4 rows)"),
            (AffineState, (true, true, true), true, "affine field projection exceeds analysis state budget"),
            (FieldShape { limit: 5 }, (true, true, true), false, "field sketch materialization exceeds analysis shape budget (5 target and provenance slots)"),
            (SummaryWork, (false, true, true), false, "type summary projection exceeds analysis work budget"),
            (SummaryNode, (false, true, true), false, "type summary exceeds analysis node budget"),
            (TypeConstraintNode, (false, false, true), false, "type constraints exceed analysis node budget"),
            (StatefulSpecNode, (false, false, false), false, "stateful spec exceeds analysis node budget"),
        ] {
            assert_eq!((budget.is_field_budget(), budget.is_summary_budget(), budget.is_region_type_budget()), tiers, "{budget:?}");
            assert_eq!(budget.is_affine_projection_budget(), affine, "{budget:?}");
            assert_eq!(budget.to_string(), diagnostic);
        }
    }
}
