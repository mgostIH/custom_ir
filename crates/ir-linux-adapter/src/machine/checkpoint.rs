//! V9 local user-state checkpoints. Linux cannot roll back kernel effects:
//! reject restore after a syscall, signal delivery, or lost mapping history.
//! No shared writes, W+X or patched writable pages are admitted.
use ir_protocol::{CheckpointId, ReversibleMachine, RuntimeError};

use super::{LinuxPtraceMachine, Result, registers::Registers};
use crate::sys::Gp;

pub(super) struct Saved {
    kernel_generation: u64,
    gp: Gp,
    xstate: Vec<u8>,
    writable: Vec<(u64, Vec<u8>)>,
    consumed_exec: bool,
}

impl LinuxPtraceMachine {
    fn checkpoint_boundary(&mut self) -> Result<()> {
        self.stopped()?;
        let maps = self
            .memory
            .dynamic
            .as_mut()
            .ok_or(RuntimeError::UnsupportedCapability(
                ir_protocol::Capability::Reversible,
            ))?;
        maps.verify(&self.child, self.epoch)?;
        if self.pending_signal != 0 || !maps.complete() {
            return Err(RuntimeError::Trace(
                "checkpoint requires a single stopped thread and uninterrupted mapping history"
                    .into(),
            ));
        }
        Ok(())
    }

    fn restore_private(&mut self, id: CheckpointId) -> Result<()> {
        let saved = self.checkpoints.get(id)?;
        for (addr, bytes) in &saved.writable {
            if !self.child.write(*addr, bytes) {
                return Err(RuntimeError::RemoteIo);
            }
        }
        self.child.set_xstate(&saved.xstate)?;
        self.child.set_gp(&saved.gp)?;
        self.regs = Registers::load(&self.child)?;
        self.consumed_exec = saved.consumed_exec;
        self.return_goal = None;
        self.saved_slot = None;
        self.watches.refresh(&self.child, &self.memory)?;
        self.epoch.advance()?;
        self.memory
            .dynamic
            .as_mut()
            .expect("v9 checkpoint")
            .begin_branch(self.epoch)
    }
}

impl ReversibleMachine for LinuxPtraceMachine {
    fn checkpoint(&mut self) -> Result<CheckpointId> {
        self.checkpoint_boundary()?;
        let xstate = self
            .child
            .xstate()?
            .ok_or_else(|| RuntimeError::Trace("checkpoint requires NT_X86_XSTATE".into()))?;
        let vmas = self.memory.mappings(&self.child)?;
        let mut size = size_of::<Saved>() + xstate.len();
        for vma in vmas.iter().filter(|v| v.writable) {
            if !vma.private || vma.permissions().executable() || !vma.readable {
                return Err(RuntimeError::Trace(
                    "checkpoint requires private, readable, non-executable writable pages".into(),
                ));
            }
            size = size
                .saturating_add((vma.end - vma.start) as usize)
                .saturating_add(size_of::<(u64, Vec<u8>)>());
        }
        let budget = self.checkpoints.budget();
        if self.checkpoints.active_count() >= budget.max_checkpoints
            || size
                > budget
                    .max_total_bytes
                    .saturating_sub(self.checkpoints.active_bytes())
        {
            return Err(RuntimeError::CheckpointBudgetExceeded {
                limit_checkpoints: budget.max_checkpoints as u64,
                limit_bytes: budget.max_total_bytes as u64,
                active_checkpoints: self.checkpoints.active_count() as u64,
                active_bytes: self.checkpoints.active_bytes() as u64,
                requested_bytes: size as u64,
            });
        }
        let mut writable = Vec::new();
        for vma in vmas.iter().filter(|v| v.writable) {
            let mut bytes = vec![0; (vma.end - vma.start) as usize];
            if self.child.read(vma.start, &mut bytes) != bytes.len() {
                return Err(RuntimeError::MissingMemorySpan(ir_protocol::AddrSpan::new(
                    vma.start,
                    bytes.len() as u64,
                )?));
            }
            writable.push((vma.start, bytes));
        }
        self.checkpoints.insert(
            Saved {
                kernel_generation: self.kernel_generation,
                gp: self.regs.gp,
                xstate,
                writable,
                consumed_exec: self.consumed_exec,
            },
            size,
        )
    }

    fn restore(&mut self, id: CheckpointId) -> Result<()> {
        self.checkpoint_boundary()?;
        if self.checkpoints.get(id)?.kernel_generation != self.kernel_generation {
            return Err(RuntimeError::Trace(
                "cannot undo syscall or signal effects".into(),
            ));
        }
        self.restore_private(id).map_err(|error| self.poison(error))
    }

    fn release_checkpoint(&mut self, id: CheckpointId) -> Result<()> {
        self.checkpoints.remove(id).map(drop)
    }
}
