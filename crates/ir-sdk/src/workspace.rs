//! Scoped workspace openings for mutable caches, receipt sessions, and atomic
//! overlay annotation transactions.
//!
//! Ordinary image-only operations work directly on [`Program<T>`] or
//! [`Revision<T>`]. Base-only receipt and annotation sessions require
//! [`Program::with_workspace`], which borrows [`BaseData`] without copying the
//! source bytes and prevents sessions from escaping the opening closure.

use std::{marker::PhantomData, path::PathBuf, sync::Arc};

use ir_image::{AdmittedImage, ImageBytes, Placement};
use ir_index::{
    WorkspaceSession,
    overlay::Overlay,
};
use ir_workbench::workspace::{
    Capabilities, Capability, GenerationId, Identity, OpenOptions, Package, PinnedIndex, Sessions,
    WorkspaceGeneration, tx,
};

use crate::{
    error::{Result, SdkError},
    program::{Base, Code},
    target::Target,
};

/// Options passed to [`Program::with_workspace`].
#[derive(Default)]
pub struct WorkspaceOptions {
    pub capabilities: Capabilities,
    pub project: Option<PathBuf>,
    pub summary_package: Option<PathBuf>,
    pub overlay: Option<PathBuf>,
    pub index: Option<WorkspaceSession>,
    pub mxcsr: bool,
}

/// Active generation-scoped workspace borrowed inside [`Program::with_workspace`].
///
/// Overlay edits committed through [`Self::annotate`] are presentation metadata
/// only and never become accepted semantic premises.
pub struct Workspace<'a, T: Target> {
    generation: &'a WorkspaceGeneration<&'a AdmittedImage>,
    sessions: Sessions<'a>,
    _target: PhantomData<T>,
}

impl<'a, T: Target> Workspace<'a, T> {
    /// Monotonic process-local workspace generation identifier.
    pub fn id(&self) -> GenerationId {
        self.generation.id()
    }

    /// Capabilities admitted for this opening.
    pub fn capabilities(&self) -> Capabilities {
        self.generation.capabilities()
    }

    /// Borrow the pinned query index session when one was supplied.
    pub fn index(&mut self) -> Option<&mut PinnedIndex<'a>> {
        self.sessions.index.as_mut()
    }

    /// Borrow the loaded project manifest bound to this workspace, if any.
    pub fn project(&self) -> Option<&ir_analysis::project::Project> {
        self.generation.project()
    }

    /// Borrow the loaded v5 receipt session when `Capability::Proof` was granted.
    ///
    /// Pass directly into [`CheckBuilder::with_receipts`](crate::check::CheckBuilder::with_receipts)
    /// or [`CompareRequest::with_left_receipts`](crate::compare::CompareRequest::with_left_receipts)
    /// / [`with_right_receipts`](crate::compare::CompareRequest::with_right_receipts) /
    /// [`with_receipts`](crate::compare::CompareRequest::with_receipts).
    pub fn receipts(&self) -> Option<&ir_workbench::claim::receipts::Session<'a>> {
        self.sessions.receipts.as_ref()
    }

    /// Borrow the currently loaded presentation overlay, if any.
    pub fn overlay(&self) -> Option<&Overlay> {
        self.sessions.overlay.as_ref()
    }

    /// Preview typed presentation edits atomically without modifying disk state.
    ///
    /// Requires `Capability::WritableOverlay` and an explicit overlay path.
    pub fn preview_annotations(
        &self,
        expected_revision: Option<tx::Revision>,
        policy: tx::ConflictPolicy,
        ops: &[tx::EditOp],
    ) -> Result<tx::PreviewReport> {
        let (path, expected_sha1, expected_base) = self.writable_overlay_target()?;
        tx::preview(path, expected_sha1, expected_base, expected_revision, policy, ops)
            .map_err(SdkError::workspace)
    }

    /// Commit typed presentation edits atomically using `ir_workbench::workspace::tx`.
    ///
    /// Requires `Capability::WritableOverlay` and an explicit overlay path.
    /// Committed edits remain presentation metadata and never become semantic premises.
    pub fn annotate(
        &mut self,
        expected_revision: Option<tx::Revision>,
        policy: tx::ConflictPolicy,
        ops: &[tx::EditOp],
    ) -> Result<tx::CommitResult> {
        let (path, expected_sha1, expected_base) = self.writable_overlay_target()?;
        let (committed, updated_overlay, _hyps) = tx::commit_returning_state(
            path,
            expected_sha1,
            expected_base,
            expected_revision,
            policy,
            ops,
        )
        .map_err(SdkError::workspace)?;
        if let Some(ov) = updated_overlay {
            self.sessions.overlay = Some(ov);
        }
        Ok(committed)
    }

    fn writable_overlay_target(&self) -> Result<(&std::path::Path, &str, Option<u64>)> {
        if !self.generation.capabilities().contains(Capability::WritableOverlay) {
            return Err(SdkError::workspace(
                "overlay annotation requires Capability::WritableOverlay",
            ));
        }
        let path = self
            .sessions
            .overlay_output
            .as_deref()
            .ok_or_else(|| SdkError::workspace("writable overlay requires an overlay path"))?;
        let image = self
            .generation
            .image()
            .ok_or_else(|| SdkError::workspace("writable overlay requires an admitted image"))?;
        let expected_base = match image.bytes() {
            ImageBytes::Gba { .. } | ImageBytes::N64(_) => {
                Identity::image(image).overlay_base()
            }
            ImageBytes::Elf(_) | ImageBytes::Pe(_) => {
                debug_assert_eq!(
                    Identity::image(image).overlay_base(),
                    match image.mapping().placement() {
                        Placement::Elf { load_base, .. } | Placement::Pe { load_base, .. } => Some(load_base),
                        Placement::Cartridge { .. } | Placement::MappedBoot { .. } => Some(0),
                    }
                );
                Identity::image(image).overlay_base()
            }
        };
        Ok((path, image.digest(), expected_base))
    }
}

impl<T: Target> Code<T, Base> {
    /// Open a generation-scoped workspace bound to this base program.
    ///
    /// Only unmodified [`Program<T>`] (`Base`) values may open receipt-capable
    /// workspaces; patched [`Revision<T>`](crate::program::Revision) values are
    /// excluded at compile time so base receipts can never bind to patched code.
    pub fn with_workspace<R>(
        &self,
        opts: WorkspaceOptions,
        use_ws: impl FnOnce(&mut Workspace<'_, T>) -> Result<R>,
    ) -> Result<R> {
        if opts.project.is_some() && opts.summary_package.is_some() {
            return Err(SdkError::invalid_argument(
                "cannot specify both project and summary_package in WorkspaceOptions",
            ));
        }
        let input = match (opts.project.as_deref(), opts.summary_package.as_deref()) {
            (Some(dir), None) => Some(Package::Project(dir)),
            (None, Some(dir)) => Some(Package::Summary(dir)),
            (None, None) => None,
            (Some(_), Some(_)) => unreachable!("checked above"),
        };
        let open_opts = OpenOptions {
            capabilities: opts.capabilities,
            input,
            mxcsr: opts.mxcsr,
            index: opts.index,
            overlay: opts.overlay.as_deref(),
        };
        let image = self.base.admitted();
        let source = self.base.source().map(Arc::clone);
        let mut outcome: Option<Result<R>> = None;
        WorkspaceGeneration::open_shared(Some(image), source, open_opts, |generation, sessions| {
            let mut ws = Workspace {
                generation,
                sessions,
                _target: PhantomData,
            };
            outcome = Some(use_ws(&mut ws));
        })?;
        outcome.expect("workspace callback invoked")
    }
}
