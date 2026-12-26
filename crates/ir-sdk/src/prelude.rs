//! Convenience re-exports for `ir-sdk` programs and examples.

pub use crate::{
    error::{Result, SdkError},
    program::{Base, Code, CodeState, Patched, Program, Revision},
    target::{Elf64, Gba, GbaReg, MipsReg, N64, Pe64, Register, Target, X86Reg, X86Target},
    view::{FuncRef, LiftDiscipline},
    workspace::{Workspace, WorkspaceOptions},
};
pub use ir_workbench::claim::{
    ClosedEquivalence, CompareBlocker, CompareExpectationError, ComparisonContract,
    ComparisonPremise, ConditionalEquivalence, EquivalenceRef, RelationalProofKind,
    RelationalVerdict as CompareVerdict, ReplayedDifference, SubjectScope,
};
