use super::*;

impl<T: Target, B: LiveBackend> Session<T, B> {
    pub(super) fn record_checkpoint_handle(&mut self, id: CheckpointId) -> Result<Checkpoint> {
        let token = self.next_checkpoint_token;
        self.next_checkpoint_token = token
            .checked_add(1)
            .ok_or_else(|| SdkError::analysis("checkpoint token counter exhausted"))?;
        self.live_checkpoints.insert(id.0, token);
        self.checkpoint_revisions
            .insert(id.0, (self.active_revision, self.active_patches.clone()));
        Ok(Checkpoint {
            owner: self.owner_id,
            id,
            token,
        })
    }

    pub(super) fn validate_checkpoint(&self, ck: &Checkpoint) -> Result<Option<[u8; 32]>> {
        if ck.owner != self.owner_id {
            return Err(SdkError::invalid_argument(
                "checkpoint handle belongs to a different runtime session",
            ));
        }
        if self.live_checkpoints.get(&ck.id.0).copied() != Some(ck.token) {
            return Err(SdkError::invalid_argument(format!(
                "checkpoint {} handle is stale or already released",
                ck.id.0
            )));
        }
        self.journal
            .binding(ck.id)
            .map(|b| b.revision)
            .map_err(|e| SdkError::invalid_argument(e.to_string()))
    }

    pub(super) fn stage_checkpoint_image(
        &self,
        ck: &Checkpoint,
        saved_journal_revision: Option<[u8; 32]>,
    ) -> Result<Option<(AdmittedImage, RevisionId, PatchSet)>> {
        let Some((saved_rev, saved_patches)) = self.checkpoint_revisions.get(&ck.id.0) else {
            return Err(SdkError::analysis(format!(
                "checkpoint {} is missing saved revision metadata",
                ck.id.0
            )));
        };
        let expected_journal_rev = (!saved_rev.is_base()).then_some(*saved_rev.as_bytes());
        if expected_journal_rev != saved_journal_revision {
            return Err(SdkError::analysis(format!(
                "checkpoint {} revision metadata disagrees with journal binding",
                ck.id.0
            )));
        }
        if *saved_rev == self.active_revision {
            return Ok(None);
        }
        let rebuilt = self
            .base_image
            .with_patch_set(saved_patches.clone())
            .map_err(SdkError::Patch)?;
        if rebuilt.revision_id() != *saved_rev {
            return Err(SdkError::analysis(format!(
                "checkpoint {} revision id mismatch: expected {}, rebuilt {}",
                ck.id.0,
                saved_rev.short(),
                rebuilt.revision_id().short()
            )));
        }
        Ok(Some((
            rebuilt.into_admitted(),
            *saved_rev,
            saved_patches.clone(),
        )))
    }

    /// Capture an in-session reversible checkpoint on backends supporting rewind.
    ///
    /// Note that in-session checkpoints are ephemeral rollback handles distinct
    /// from GBA save RAM files and input emulator save-state files.
    pub fn checkpoint(&mut self) -> Result<Checkpoint> {
        #[cfg(not(unix))]
        {
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            self.drain(None)?;
            let ck = match self.process_mut()?.machine().checkpoint() {
                Ok(c) => c,
                Err(e) => {
                    if is_fatal_transport_error(&e) {
                        self.poison(format!("transport error checkpointing: {e}"));
                    }
                    return Err(SdkError::analysis(format!("checkpoint failed: {e}")));
                }
            };
            self.publish(|j| j.checkpoint(ck))?;
            self.record_checkpoint_handle(ck)
        }
    }

    /// Restore a previously captured in-session checkpoint.
    ///
    /// Rejects foreign, released, or missing checkpoint handles before issuing
    /// any backend RPC. When the checkpoint revision differs from the active
    /// revision, stages and validates the rebuilt admitted image before
    /// restoring backend state and installs `(image, active_revision,
    /// active_patches)` atomically only after restore and journal publication
    /// succeed. Code generation remains monotonic and evidence levels remain
    /// conservative.
    pub fn restore(&mut self, ck: &Checkpoint) -> Result<(BranchId, Sequence)> {
        #[cfg(not(unix))]
        {
            let _ = ck;
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            let saved_journal_rev = self.validate_checkpoint(ck)?;
            let staged = self.stage_checkpoint_image(ck, saved_journal_rev)?;
            self.drain_before_branch()?;
            if let Err(e) = self.process_mut()?.machine().restore_after_drain(ck.id) {
                if is_fatal_transport_error(&e) {
                    self.poison(format!("transport error restoring: {e}"));
                }
                return Err(SdkError::analysis(format!(
                    "could not restore checkpoint {}: {e}",
                    ck.id.0
                )));
            }
            self.retain(256, None)?;
            let cursor = self.publish(|j| j.restore(ck.id))?;
            if let Some((rebuilt_image, saved_rev, saved_patches)) = staged {
                self.image = rebuilt_image;
                self.active_revision = saved_rev;
                self.active_patches = saved_patches;
            }
            Ok((cursor.branch, cursor.sequence))
        }
    }

    /// Release a previously captured in-session checkpoint.
    ///
    /// Rejects foreign, released, or missing checkpoint handles before issuing
    /// any backend RPC.
    pub fn release_checkpoint(&mut self, ck: &Checkpoint) -> Result<()> {
        #[cfg(not(unix))]
        {
            let _ = ck;
            Err(SdkError::analysis("live runtime sessions require Unix"))
        }
        #[cfg(unix)]
        {
            self.validate_checkpoint(ck)?;
            self.drain(None)?;
            if let Err(e) = self.process_mut()?.machine().release_checkpoint(ck.id) {
                if is_fatal_transport_error(&e) {
                    self.poison(format!("transport error releasing checkpoint: {e}"));
                }
                return Err(SdkError::analysis(format!(
                    "could not release checkpoint {}: {e}",
                    ck.id.0
                )));
            }
            self.publish(|j| j.release(ck.id))?;
            self.live_checkpoints.remove(&ck.id.0);
            self.checkpoint_revisions.remove(&ck.id.0);
            Ok(())
        }
    }
}
