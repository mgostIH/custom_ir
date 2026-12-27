//! Function handles and lifting-discipline descriptors.
//!
//! [`FuncRef`] binds an [`ExecutionPc`] (preserving Thumb context on GBA and
//! FR0/FR1 context on N64) to a borrowed [`Code<T, K>`]. It intentionally does
//! not expose an open `ExecutableView::as_admitted_image()` trait so future
//! dynamic/writable code views cannot forge static machine proof authority.

use arch_common::target::ExecutionPc;
use ir_analysis::discover::Limits;
use ir_core::provenance::Address;

use crate::{
    error::Result,
    inspect::{DisasmBuilder, LiftedFunction, lift_function},
    program::{Code, CodeState},
    target::Target,
};

/// Lifting and memory-view policy selected by each SDK operation.
///
/// Unifying subject selection via [`FuncRef`] does not flatten these distinct
/// semantic disciplines: numeric evaluation, static dispatch, proof lifting,
/// Lean export, and matched-cartridge GBA claims keep their exact policies.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum LiftDiscipline {
    /// Numeric evaluation view (`AdmittedImage::numeric()`).
    Numeric,
    /// Conservative static-dispatch view (`AdmittedImage::static_dispatch()`).
    StaticDispatch,
    /// Exception-inclusive proof lifting (retains address and undefined-flag guards).
    ProofLossless,
    /// Canonicalized IR export for Lean 4 semantics.
    LeanCanonical,
    /// Matched cartridge ROM + ELF evidence for GBA claims.
    MatchedCartridge,
}

/// Borrowed handle to a function entry within a [`Code<T, K>`] image or revision.
///
/// Preserves the target type `T`, revision state `K` (`Base` or `Patched`),
/// and full [`ExecutionPc`] (including ARM/Thumb and MIPS FR0/FR1 contexts).
pub struct FuncRef<'a, T: Target, K: CodeState> {
    code: &'a Code<T, K>,
    entry: ExecutionPc,
}

impl<'a, T: Target, K: CodeState> Clone for FuncRef<'a, T, K> {
    fn clone(&self) -> Self { *self }
}

impl<'a, T: Target, K: CodeState> Copy for FuncRef<'a, T, K> {}

impl<'a, T: Target, K: CodeState> std::fmt::Debug for FuncRef<'a, T, K> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_struct("FuncRef")
            .field("target", &T::MACHINE.identity())
            .field("entry", &self.entry.address())
            .finish()
    }
}

impl<'a, T: Target, K: CodeState> FuncRef<'a, T, K> {
    pub(crate) fn new(code: &'a Code<T, K>, entry: ExecutionPc) -> Self {
        Self { code, entry }
    }

    /// The owning program or patched revision.
    pub fn code(&self) -> &'a Code<T, K> {
        self.code
    }

    /// Validated execution PC including architectural context (Thumb / FR1).
    pub fn entry(&self) -> ExecutionPc {
        self.entry
    }

    /// Raw provenance address (`ContextId`, `pc`).
    pub fn address(&self) -> Address {
        self.entry.address()
    }

    /// Raw virtual address without context metadata.
    pub fn pc(&self) -> u64 {
        self.entry.address().pc
    }

    /// Symbol name recorded in the image's catalog, when available.
    pub fn symbol_name(&self) -> Option<&'a str> {
        self.code
            .image()
            .symbols()
            .functions()
            .get(&self.entry.address())
            .map(|(name, _)| name.as_str())
    }

    /// Start a fluent disassembly window centered on this function entry.
    pub fn disasm(&self) -> DisasmBuilder<'a, T, K> {
        DisasmBuilder::new(*self)
    }

    /// Lift this function with default discovery limits under `discipline`.
    pub fn lift(&self, discipline: LiftDiscipline) -> Result<LiftedFunction> {
        lift_function(*self, discipline, Limits::default())
    }

    /// Lift this function with explicit discovery limits under `discipline`.
    pub fn lift_with_limits(
        &self,
        discipline: LiftDiscipline,
        limits: Limits,
    ) -> Result<LiftedFunction> {
        lift_function(*self, discipline, limits)
    }
}
