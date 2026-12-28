//! Stable wire names. Exhaustive matches keep additions to L1 and the
//! presentation vocabulary from silently turning into Rust debug output.
use crate::pseudo::{ElisionReason, ProofCompleteness, ProofSource, ProofValidity, SummaryKind};
use ir_analysis::{discover::DiagnosticKind, view::LiftDiscipline};
use ir_core::{
    ast::ObservationOp,
    fp::{FpFormat, FpInst, FpKind, NanPolicy, Tininess},
};
use serde_json::{Value, json};

macro_rules! names {
    ($name:ident, $ty:ident, $($case:ident),+ $(,)?) => {
        pub(super) fn $name(value: $ty) -> &'static str {
            match value { $($ty::$case => stringify!($case),)+ }
        }
    };
}
names!(
    summary,
    SummaryKind,
    Frame,
    FpStatusUpdate,
    StructuredTransfer,
    ReturnJoin,
    RetainedState
);
names!(
    elision,
    ElisionReason,
    DominatedControlGuard,
    DominatedAlignmentGuard,
    FrameAlignment,
    DeadStatusUpdate,
    DeadRegister,
    UnusedProducer,
    ImmutableRead
);
names!(
    discipline,
    LiftDiscipline,
    Numeric,
    StaticDispatch,
    ProofLossless,
    LeanCanonical,
    MatchedCartridge
);
names!(completeness, ProofCompleteness, Complete, Partial, Unknown);
names!(validity, ProofValidity, Valid, Conditional, Unverified);
names!(source, ProofSource, SatSmt, External, Unknown);

pub(super) fn diagnostic(kind: &DiagnosticKind) -> (&'static str, Option<&str>) {
    use DiagnosticKind::*;
    match kind {
        Unavailable => ("Unavailable", None),
        DecodeFailed(s) => ("DecodeFailed", Some(s)),
        InvalidLift(s) => ("InvalidLift", Some(s)),
        UnsupportedInstruction => ("UnsupportedInstruction", None),
        MxcsrControlGuard => ("MxcsrControlGuard", None),
        InvalidTarget => ("InvalidTarget", None),
        FunctionLimit => ("FunctionLimit", None),
        BlockLimit => ("BlockLimit", None),
        IndirectLimit => ("IndirectLimit", None),
        IndirectAnalysisLimit => ("IndirectAnalysisLimit", None),
        ReadOnlyBytesUnavailable => ("ReadOnlyBytesUnavailable", None),
        ValueBudgetExceeded => ("ValueBudgetExceeded", None),
        ValueAnalysisFailed(s) => ("ValueAnalysisFailed", Some(s)),
        ResolverFailed(s) => ("ResolverFailed", Some(s)),
        ResolverStopped(stop) => ("ResolverStopped", Some(stop.reason())),
        MachineReturn => ("MachineReturn", None),
        ResidualIndirect => ("ResidualIndirect", None),
        ObservedGuard => ("ObservedGuard", None),
        ObservedExternalEntry => ("ObservedExternalEntry", None),
    }
}

pub(super) fn observe(op: ObservationOp) -> Value {
    use ObservationOp::*;
    let (operator, slot) = match op {
        RequireConcrete(w) => {
            return json!({"kind":"observe", "operator":"require_concrete", "width_bits":w.bits()});
        }
        RequireValid(s) => ("require_valid", s),
        Invalidate(s) => ("invalidate", s),
        WriteStatus(s) => ("write_status", s),
    };
    json!({"kind":"observe", "operator":operator, "slot":slot.index()})
}

pub(super) fn floating_point(op: FpInst) -> Value {
    use FpKind::*;
    let format = |f| match f {
        FpFormat::F32 => "f32",
        FpFormat::F64 => "f64",
    };
    let operator = match op.kind {
        Add => "add",
        Sub => "sub",
        Mul => "mul",
        Div => "div",
        Sqrt => "sqrt",
        Fma => "fma",
        Eq => "eq",
        Lt => "lt",
        Le => "le",
        Unordered => "unordered",
        ToInt { .. } => "to_int",
        FromInt { .. } => "from_int",
        Convert(_) => "convert",
    };
    let policy = op.policy;
    let nan = match policy.nan {
        NanPolicy::First => "first",
        NanPolicy::FirstNegative => "first_negative",
        NanPolicy::Canonical => "canonical",
    };
    let tininess = match policy.tininess {
        Tininess::Before => "before",
        Tininess::After => "after",
    };
    let mut row = json!({"kind":"fp", "operator":operator, "format":format(op.format),
        "policy":{"daz":policy.daz, "ftz":policy.ftz, "nan":nan, "tininess":tininess, "trap_subnormal":policy.trap_subnormal}});
    match op.kind {
        ToInt { width, signed } | FromInt { width, signed } => {
            row["integer"] = json!({"width_bits":width.bits(), "signed":signed});
        }
        Convert(dst) => row["destination_format"] = json!(format(dst)),
        Add | Sub | Mul | Div | Sqrt | Fma | Eq | Lt | Le | Unordered => {}
    }
    row
}
