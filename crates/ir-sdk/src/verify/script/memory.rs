use super::{
    Error, Layout, MachineTarget, ProofPlan, Slice, Snapshot, Sort, Term, Terms, Universal, ast,
    expect, forall, label_ok,
};

/// `mem[dst + j] == src[j]` for `0 <= j < len`. Both reads carry their
/// slice guards. Reuse an entry snapshot for every copied-prefix invariant.
pub fn bytes_eq(
    s: &mut Terms,
    label: impl Into<String>,
    mem: Term,
    dst: Slice,
    src: Snapshot,
    len: Term,
) -> Result<Universal, Error> {
    let dst = dst.at(s, mem)?;
    let zero = s.bv_zero(s.width(dst.length()));
    forall(s, label, zero, len, |s, j| {
        let output = dst.read_byte(s, j)?;
        let input = src.read_byte(s, j)?;
        Ok(output.equals(s, input))
    })?
    .relative_to(s, dst.base())
}

/// Guarded constant fill over offsets `[lo, hi)` of `span` in the given RAM.
pub fn all_bytes(
    s: &mut Terms,
    label: impl Into<String>,
    mem: Term,
    span: Slice,
    lo: Term,
    hi: Term,
    value: Term,
) -> Result<Universal, Error> {
    expect(s, value, Sort::BitVec(8))?;
    let span = span.at(s, mem)?;
    forall(s, label, lo, hi, |s, j| {
        Ok(span.read_byte(s, j)?.check(s, |s, byte| s.eq(byte, value)))
    })?
    .relative_to(s, span.base())
}

/// Explicit extensional preservation, possibly stricter than the automatic
/// kernel frame. Physical `bv64` read hints cover even `u64::MAX`.
pub fn frame_outside(
    s: &mut Terms,
    label: impl Into<String>,
    before: Term,
    after: Term,
    modifies: &[Slice],
) -> Result<Universal, Error> {
    let ram = Sort::Array {
        index: 64,
        value: 8,
    };
    expect(s, before, ram)?;
    expect(s, after, ram)?;
    let label = label.into();
    label_ok(&label)?;
    Universal::physical(s, &label, |s, address| {
        let old = s.select(before, address);
        let new = s.select(after, address);
        let mut preserved = s.eq(old, new);
        for span in modifies {
            let allowed = span.contains(s, address)?;
            preserved = s.or2(allowed, preserved);
        }
        Ok(preserved)
    })
}

impl ProofPlan<'_> {
    /// A target-width interval in immutable entry RAM. Use [`Slice::at`] for
    /// another state or [`Slice::snapshot`] to retain the original bytes.
    pub fn slice(&self, s: &mut Terms, base: Term, len: Term) -> Result<Slice, Error> {
        Slice::new(s, self.target(), self.entry().ram(), base, len)
    }

    pub fn layout(&self) -> &Layout {
        &self.procedure.layout
    }

    pub fn reads(&mut self, span: Slice) -> &mut Self {
        self.procedure.layout.reads.push(span);
        self
    }

    pub fn modifies(&mut self, span: Slice) -> &mut Self {
        self.procedure.layout.modifies.push(span);
        self
    }

    fn validate_entry_spans(&self, s: &Terms, spans: &[Slice]) -> Result<(), Error> {
        let ram = self.entry().ram();
        for &span in spans {
            if span.ram() != ram {
                return Err(Error::InvalidTerm);
            }
            span.at(s, ram)?;
        }
        Ok(())
    }

    /// Require validity and all unordered pairs to be disjoint. Return the
    /// exact predicate for use in the caller's domain; grant no permissions.
    pub fn disjoint(&mut self, s: &mut Terms, spans: &[Slice]) -> Result<Term, Error> {
        self.validate_entry_spans(s, spans)?;
        let mut valid = s.tt();
        for (i, &a) in spans.iter().enumerate() {
            valid = s.and2(valid, a.valid());
            for &b in &spans[..i] {
                let separate = a.disjoint(s, b)?;
                valid = s.and2(valid, separate);
            }
        }
        for (i, &a) in spans.iter().enumerate() {
            self.procedure
                .layout
                .disjoint
                .extend(spans[..i].iter().map(|&b| (a, b)));
        }
        self.requires(s, valid)?;
        Ok(valid)
    }

    /// SysV entry congruence, non-wrapping stack reservation and representable
    /// post-RET SP. Separate every buffer from the stack; use [`Self::disjoint`]
    /// for buffer pairs. `frame_bytes` below RSP are readable and writable;
    /// the eight-byte return slot is readable only.
    pub fn sysv_layout(
        &mut self,
        s: &mut Terms,
        frame_bytes: u64,
        buffers: &[Slice],
    ) -> Result<Term, Error> {
        self.stack_layout(s, MachineTarget::X86_SYSV, frame_bytes, buffers)
    }

    /// As [`Self::sysv_layout`], with Win64's additional 32 readable and
    /// writable home bytes above the return slot.
    pub fn win64_layout(
        &mut self,
        s: &mut Terms,
        frame_bytes: u64,
        buffers: &[Slice],
    ) -> Result<Term, Error> {
        self.stack_layout(s, MachineTarget::X86_WIN64, frame_bytes, buffers)
    }

    fn stack_layout(
        &mut self,
        s: &mut Terms,
        target: MachineTarget,
        frame_bytes: u64,
        buffers: &[Slice],
    ) -> Result<Term, Error> {
        if self.target() != target {
            return Err(Error::AbiMismatch);
        }
        self.validate_entry_spans(s, buffers)?;
        let abi = target.abi();
        let home = u64::from(abi.call_stack_home);
        let reserved = frame_bytes
            .checked_add(8 + home)
            .ok_or(Error::InvalidTerm)?;
        let sp = self.entry().reg(abi.stack_pointer)?;
        let alignment = abi.entry_stack_congruence();
        let modulus = s.bv_u64(alignment.modulus.into(), 64);
        let residue = s.bv_u64(alignment.residue.into(), 64);
        let rem = s.bvurem(sp, modulus);
        let aligned = s.eq(rem, residue);
        let frame = s.bv_u64(frame_bytes, 64);
        let fits = s.bvuge(sp, frame);
        let start = s.bvsub(sp, frame);
        let size = s.bv_u64(reserved, 64);
        let stack = self.slice(s, start, size)?;
        // On SysV SP+8 is not occupied. Check it without granting access to it.
        let nine = s.bv_u64(9, 64);
        let pop = self.slice(s, sp, nine)?;
        let mut valid = s.and(&[aligned, fits, stack.valid(), pop.valid()]);
        for &buffer in buffers {
            let separate = stack.disjoint(s, buffer)?;
            valid = s.and2(valid, separate);
        }
        self.requires(s, valid)?.reads(stack);
        self.procedure
            .layout
            .disjoint
            .extend(buffers.iter().map(|&b| (stack, b)));
        if frame_bytes != 0 {
            self.modifies(self.slice(s, start, frame)?);
        }
        if home != 0 {
            let eight = s.bv_u64(8, 64);
            let after = s.bvadd(sp, eight);
            let len = s.bv_u64(home, 64);
            self.modifies(self.slice(s, after, len)?);
        }
        Ok(valid)
    }

    /// Entry predicate for lossless x86 near returns. A valid stack slot alone
    /// does not imply a canonical *value* in that slot. No permissions added.
    pub fn canonical_return_token(&self, s: &mut Terms) -> Result<Term, Error> {
        let abi = self
            .procedure
            .program()
            .stack_abi()
            .ok_or(Error::AbiMismatch)?;
        if abi.pointer_width != ast::Width::B64 {
            return Err(Error::AbiMismatch);
        }
        let sp = self.entry().reg(abi.stack_pointer)?;
        let eight = s.bv_u64(8, 64);
        let slot = self.slice(s, sp, eight)?;
        let mut token = s.select(slot.ram(), sp);
        for i in 1..8 {
            let offset = s.bv_u64(i, 64);
            let at = s.bvadd(sp, offset);
            let byte = s.select(slot.ram(), at);
            token = s.concat(byte, token);
        }
        let low = s.extract(token, 47, 0);
        let extended = s.sext(low, 16);
        let canonical = s.eq(token, extended);
        Ok(s.and2(slot.valid(), canonical))
    }
}
