use std::{collections::{BTreeMap, BTreeSet}, path::Path};

use arch_common::{Abi, image_sha1};
use ir_core::{ast::{Endian, Function, Op, Operand, RegId, Term}, provenance::Address};
use serde::{Deserialize, Serialize};

use super::{Manifest, label};
use crate::Pc;

/// A verification claim tied to a particular image, entry extent, spec and
/// projection. The seal detects drift, not forgery. Only issue a receipt after
/// verifying the claimed projection; applying an untrusted receipt is unsafe.
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct VerifiedSummary {
    pub entry: Pc,
    pub image_sha1: String,
    pub body_len: u64,
    pub body_sha1: String,
    pub spec: String,
    pub spec_sha1: String,
    pub contract: SummaryContract,
    pub verification: Verification,
    pub footprint: SummaryFootprint,
    /// Canonical image offsets, in footprint order, used by the verifier for
    /// this exact receipt. A receipt without these cannot erase public reads.
    #[serde(default, skip_serializing_if = "Vec::is_empty")]
    immutable_read_offsets: Vec<u64>,
    pub receipt_sha1: String,
}

/// Reported verification, not performed by the project reader. Differential
/// cases are samples, not proof; exact evidence is located and hash-checked,
/// not replayed. CNF and DRAT are stored under `facts/proofs/<sha1>.{cnf,drat}`.
/// The other exact kinds name a `sat-smt` certificate with no stored artifact: an
/// UNSAT answer, an exhaustive evaluation of `domain_size` inputs, or an inductive
/// proof of `queries` refuted obligations with termination (total correctness).
#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(tag = "kind", rename_all = "snake_case", deny_unknown_fields)]
pub enum Verification {
    ExactSatDrat { cnf_sha1: String, drat_sha1: String },
    ExactSmtUnsat,
    ExactExhaustive { domain_size: u64 },
    ExactInductive { queries: usize },
    CraneliftDifferential { cases: usize, seed: u64 },
}

impl Verification {
    /// An all-input proof (of any exact kind), as opposed to differential samples.
    pub const fn is_exact(&self) -> bool {
        match self {
            Self::ExactSatDrat { .. } | Self::ExactSmtUnsat | Self::ExactExhaustive { .. } | Self::ExactInductive { .. } => true,
            Self::CraneliftDifferential { .. } => false,
        }
    }
}

#[derive(Clone, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SummaryContract {
    /// User-facing description of the projected interface. Never used as a guard.
    pub domain: String,
    /// Exact harness scope including any anchors/narrower observations than the projection.
    pub test_domain: String,
    /// Ordered mappings of spec formal parameters and returns, respectively.
    pub parameters: Vec<RegisterBinding>,
    pub results: Vec<RegisterBinding>,
    pub preserved: Vec<u16>,
    /// Named may-clobbers (including flags); omission is not preservation.
    pub clobbers: Vec<u16>,
    pub preconditions: Vec<ValuePrecondition>,
    pub stack: SummaryStack,
    pub bus: SummaryBus,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RegisterBinding { pub register: u16, pub width: u16 }

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ValuePrecondition {
    pub register: u16,
    pub width: u16,
    pub constraint: ValueConstraint,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum ValueConstraint { NonZero, UnsignedRange { min: u64, max: u64 } }

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case", deny_unknown_fields)]
pub enum SummaryStack {
    None,
    /// Only applicable when the entire interval `[entry SP - below_sp, entry SP)`
    /// is ordinary, writable, unobserved, non-aliased ABI-private memory.
    AbiPrivate { below_sp: u64 },
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum SummaryBus { OrdinaryMemory, Gba }

/// May-effects of the projection. These are claimed bounds, not derived or
/// proved by the reader. Register writes describe effects visible at return,
/// not transient internal writes or writes to projected-out private stack.
#[derive(Clone, Debug, Default, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct SummaryFootprint {
    pub register_reads: Vec<u16>,
    pub register_writes: Vec<u16>,
    pub memory_reads: Vec<ByteRange>,
    pub memory_writes: Vec<ByteRange>,
    pub relative_reads: Vec<RelativeRange>,
    pub relative_writes: Vec<RelativeRange>,
    pub unknown_memory_read: bool,
    pub unknown_memory_write: bool,
    pub may_trap: bool,
}

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ByteRange { pub start: u64, pub end: u64 }

#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct RelativeRange {
    pub register: u16,
    /// Half-open byte offsets relative to the entry value of an ABI parameter.
    pub start: i64,
    pub end: i64,
}

#[derive(Clone, Debug)]
pub struct BoundSummary {
    pub record: VerifiedSummary,
    pub spec: Function,
    pub(crate) immutable_reads: bool,
    folded_spec: Result<Option<Function>, String>,
}

impl BoundSummary {
    /// Inspect a receipt without granting any immutable memory assumption.
    pub fn without_image(record: VerifiedSummary, spec: Function) -> Self {
        Self { record, spec, immutable_reads: false, folded_spec: Ok(None) }
    }

    pub(super) fn with_image(record: VerifiedSummary, spec: Function, image: &[u8], readonly: &ir_passes::ReadOnlyImage<'_>) -> Self {
        let immutable_reads = !record.immutable_read_offsets.is_empty() && record.verification.is_exact()
            && record.immutable_read_offsets.len() == record.footprint.memory_reads.len()
            && record.footprint.memory_reads.iter().zip(&record.immutable_read_offsets)
                .all(|(r, &offset)| mapped_offset(image, readonly, r) == Some(offset));
        Self::with_checked_reads(record, spec, immutable_reads, readonly)
    }

    fn with_checked_reads(record: VerifiedSummary, spec: Function, immutable_reads: bool, readonly: &ir_passes::ReadOnlyImage<'_>) -> Self {
        let folded_spec = if immutable_reads {
            fold_spec_reads(&spec, &record, readonly)
        } else {
            Ok(None)
        };
        Self { record, spec, immutable_reads, folded_spec }
    }

    pub(crate) fn scalar_spec(&self) -> Result<&Function, String> {
        self.folded_spec.as_ref().map(|folded| folded.as_ref().unwrap_or(&self.spec)).map_err(Clone::clone)
    }
}

/// Owned and read-only; a nonempty collection can only come from checked
/// project binding. No project files or image callbacks are needed to use it.
#[derive(Clone, Debug, Default)]
pub struct BoundSummaries(pub(super) BTreeMap<Address, BoundSummary>);

impl BoundSummaries {
    pub fn get(&self, address: &Address) -> Option<&BoundSummary> { self.0.get(address) }
    pub fn iter(&self) -> impl Iterator<Item = (&Address, &BoundSummary)> { self.0.iter() }
    pub fn len(&self) -> usize { self.0.len() }
    pub fn is_empty(&self) -> bool { self.0.is_empty() }

    /// Proof preparation may use this set only with the same physical image
    /// and the same mapping for every read discharged by substitution.
    pub fn check_proof_image(&self, image: &[u8], readonly: &ir_passes::ReadOnlyImage<'_>) -> Result<(), String> {
        if self.is_empty() { return Ok(()); }
        let digest = sha1(image);
        for (_, s) in self.iter() {
            if digest != s.record.image_sha1 { return Err("proof and receipt image SHA-1 mismatch".into()); }
            if s.immutable_reads {
                for (range, &offset) in s.record.footprint.memory_reads.iter().zip(&s.record.immutable_read_offsets) {
                    if mapped_offset(image, readonly, range) != Some(offset) {
                        return Err("proof and receipt immutable read mappings differ".into());
                    }
                }
            }
        }
        Ok(())
    }
}

fn mapped_offset(image: &[u8], readonly: &ir_passes::ReadOnlyImage<'_>, range: &ByteRange) -> Option<u64> {
    let spans = readonly.ranges();
    let n = spans.partition_point(|(start, _)| *start <= range.start).checked_sub(1)?;
    let (base, span) = spans[n];
    if range.start >= range.end || range.end - base > span.len() as u64 || !is_backed_by(image, span) { return None; }
    let offset = (span.as_ptr().addr() - image.as_ptr().addr()) as u64;
    offset.checked_add(range.start - base)
}

/// Remove only fixed, bus-independent spec reads wholly inside a sealed range.
/// We intentionally do not use general value facts or drop unresolved reads,
/// including unused loads: these might fault or select different bus bytes.
fn fold_spec_reads(spec: &Function, record: &VerifiedSummary, readonly: &ir_passes::ReadOnlyImage<'_>) -> Result<Option<Function>, String> {
    if !spec.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op, Op::ReadMem(_))) {
        return Ok(None);
    }
    let constants: BTreeMap<_, _> = spec.blocks.iter().flat_map(|b| &b.insts)
        .filter_map(|inst| if let Op::Const(bits) = &inst.op { Some((inst.results[0].id, bits)) } else { None })
        .collect();
    let mut folded = spec.clone();
    for inst in folded.blocks.iter_mut().flat_map(|b| &mut b.insts) {
        let Op::ReadMem(access) = inst.op else { continue };
        let bits = match &inst.args[0] {
            Operand::Imm(bits) => Some(bits),
            Operand::Value(id) => constants.get(id).copied(),
        }.filter(|bits| bits.width().bits() <= 64).ok_or("spec memory reads require fixed scalar addresses")?;
        let start = bits.low_u64();
        let width = access.width.bits();
        // A GBA export's spec can use either flat or GBA memory semantics.
        // Naturally aligned supported little-endian accesses agree on both.
        if !width.is_multiple_of(8) || (record.contract.bus == SummaryBus::Gba
            && (bits.width().bits() != 32 || access.endian != Endian::Little || !matches!(width, 8 | 16 | 32)
                || !(access.align == 1 || access.align == width / 8)))
        {
            return Err(format!("spec read at {start:#x} is not a supported immutable bus access"));
        }
        let end = start.checked_add(u64::from(width / 8)).ok_or("spec read wraps the address space")?;
        if !record.footprint.memory_reads.iter().any(|r| r.start <= start && end <= r.end) {
            return Err(format!("spec read [{start:#x},{end:#x}) is outside the sealed immutable read envelope"));
        }
        let value = readonly.read(start, access).ok_or_else(|| format!("spec read [{start:#x},{end:#x}) is unaligned or not mapped immutably"))?;
        inst.op = Op::Const(value);
        inst.args.clear();
    }
    Ok(Some(folded))
}

impl VerifiedSummary {
    /// Issue a receipt for a genuinely successful verification. This checks
    /// shape and hashes the supplied bytes, but does not perform verification.
    /// `body` must be the full entry extent in the same canonical image used
    /// by the verifier, not a copy, patched bytes, or a reachable-code scan.
    #[allow(clippy::too_many_arguments)]
    pub fn seal(
        entry: Pc, image: &[u8], body: &[u8], spec: String, spec_text: &str,
        contract: SummaryContract, verification: Verification, footprint: SummaryFootprint,
        abi: &Abi<'_>,
    ) -> Result<Self, String> {
        Self::seal_with_readonly(entry, image, body, spec, spec_text, contract, verification, footprint, abi, &ir_passes::ReadOnlyImage::new(&[])?)
            .map(|bound| bound.record)
    }

    /// Also records the verified immutable image offsets and prepares a local
    /// substitution assessment using precisely those bytes.
    #[allow(clippy::too_many_arguments)]
    pub fn seal_with_readonly(
        entry: Pc, image: &[u8], body: &[u8], spec: String, spec_text: &str,
        contract: SummaryContract, verification: Verification, footprint: SummaryFootprint,
        abi: &Abi<'_>, readonly: &ir_passes::ReadOnlyImage<'_>,
    ) -> Result<BoundSummary, String> {
        if !is_backed_by(image, body) { return Err("summary target is not a slice of the verified image".into()); }
        let mut receipt = Self {
            entry, image_sha1: sha1(image), body_len: body.len() as u64, body_sha1: sha1(body),
            spec, spec_sha1: sha1(spec_text.as_bytes()), contract, verification, footprint, immutable_read_offsets: Vec::new(),
            receipt_sha1: String::new(),
        };
        receipt.validate_fields()?;
        receipt.validate_abi(abi)?;
        let spec = receipt.parse_spec(spec_text)?;
        if receipt.verification.is_exact() && !receipt.footprint.memory_reads.is_empty() {
            receipt.immutable_read_offsets = receipt.footprint.memory_reads.iter()
                .map(|r| mapped_offset(image, readonly, r)).collect::<Option<_>>().unwrap_or_default();
        }
        let immutable_reads = !receipt.immutable_read_offsets.is_empty();
        receipt.receipt_sha1 = receipt.computed_seal()?;
        Ok(BoundSummary::with_checked_reads(receipt, spec, immutable_reads, readonly))
    }

    fn computed_seal(&self) -> Result<String, String> {
        // Serialize the typed record in field order, independent of JSON input
        // order/whitespace. The tag defines this seal's format and domain.
        let fields = (
            "ir-analysis-summary-v1", self.entry, &self.image_sha1, self.body_len,
            &self.body_sha1, &self.spec, &self.spec_sha1, &self.contract, &self.verification,
            &self.footprint,
        );
        if !self.immutable_read_offsets.is_empty() {
            let bound = ("ir-analysis-summary-immutable-v1", fields, &self.immutable_read_offsets);
            return serde_json::to_vec(&bound).map(|bytes| sha1(&bytes)).map_err(|error| error.to_string());
        }
        serde_json::to_vec(&fields).map(|bytes| sha1(&bytes)).map_err(|error| error.to_string())
    }

    /// The checks [`Project::load`](super::Project::load) applies to this receipt under
    /// `manifest`, so a writer can refuse a record its own project would reject.
    pub fn validate_for(&self, manifest: &Manifest) -> Result<Address, String> {
        self.validate_fields()?;
        check_digest(&self.receipt_sha1)?;
        if self.receipt_sha1 != self.computed_seal()? { return Err("summary receipt SHA-1 mismatch (seal)".into()); }
        if self.image_sha1 != manifest.sha1 { return Err("summary image SHA-1 mismatch with project manifest".into()); }
        let address = manifest.address(self.entry)?;
        if !self.body_len.is_multiple_of(manifest.alignment(self.entry.0)?) {
            return Err("summary target length does not match decode alignment".into());
        }
        manifest.memory_address(address.pc + (self.body_len - 1))?;
        if self.contract.bus == SummaryBus::Gba && manifest.isa != "gba" {
            return Err("GBA summary bus is incompatible with the project ISA".into());
        }
        for range in self.footprint.memory_reads.iter().chain(&self.footprint.memory_writes) {
            manifest.memory_address(range.end - 1)?;
        }
        Ok(address)
    }

    fn validate_fields(&self) -> Result<(), String> {
        if self.body_len == 0 || self.entry.1.checked_add(self.body_len).is_none() {
            return Err("empty or overflowing summary target extent".into());
        }
        for hash in [&self.image_sha1, &self.body_sha1, &self.spec_sha1] { check_digest(hash)?; }
        if !self.immutable_read_offsets.is_empty() && (!self.verification.is_exact()
            || self.immutable_read_offsets.len() != self.footprint.memory_reads.len()
            || self.immutable_read_offsets.iter().zip(&self.footprint.memory_reads)
                .any(|(&offset, r)| r.end.checked_sub(r.start).and_then(|len| offset.checked_add(len)).is_none()))
        {
            return Err("invalid immutable summary read binding".into());
        }
        let name = self.spec.strip_prefix("specs/").filter(|name| !name.contains(['/', '\\', ':']));
        if name.and_then(|name| Path::new(name).extension()).and_then(|ext| ext.to_str()) != Some("ir") {
            return Err(format!("expected a facts-relative specs/*.ir reference, got {:?}", self.spec));
        }
        match &self.verification {
            Verification::ExactSatDrat { cnf_sha1, drat_sha1 } => {
                check_digest(cnf_sha1)?;
                check_digest(drat_sha1)?;
            }
            Verification::ExactExhaustive { domain_size: 0 } => return Err("exhaustive summary evidence covers no input".into()),
            Verification::ExactInductive { queries: 0 } => return Err("inductive summary evidence has no obligation".into()),
            Verification::CraneliftDifferential { cases: 0, .. } => return Err("summary has no differential cases".into()),
            Verification::ExactSmtUnsat | Verification::ExactExhaustive { .. } | Verification::ExactInductive { .. }
            | Verification::CraneliftDifferential { .. } => {}
        }
        self.contract.validate(&self.footprint)
    }

    pub(super) fn validate_abi(&self, abi: &Abi<'_>) -> Result<(), String> {
        let c = &self.contract;
        // Parameters are ABI arguments. A result is an ABI result or argument register:
        // caller-saved and of the pointer width under every supported ABI.
        let result = |reg: RegId| abi.results.contains(&reg) || abi.args.contains(&reg);
        for binding in &c.parameters {
            if !abi.args.contains(&RegId(binding.register)) || binding.width > abi.pointer_width.bits() {
                return Err(format!("summary parameter has incompatible ABI register/width: {binding:?}"));
            }
        }
        for binding in &c.results {
            if !result(RegId(binding.register)) || binding.width > abi.pointer_width.bits() {
                return Err(format!("summary result has incompatible ABI register/width: {binding:?}"));
            }
        }
        for &reg in c.clobbers.iter().chain(&self.footprint.register_writes) {
            if reg == abi.stack_pointer.0 || abi.callee_saved.contains(&RegId(reg)) {
                return Err(format!("summary may clobber ABI-preserved register {reg}"));
            }
        }
        for range in self.footprint.relative_reads.iter().chain(&self.footprint.relative_writes) {
            if !c.parameters.iter().any(|b| b.register == range.register && b.width == abi.pointer_width.bits()) {
                return Err(format!("summary relative effect requires a pointer-width parameter in register {}", range.register));
            }
        }
        if let SummaryStack::AbiPrivate { below_sp } = c.stack
            && (!c.preserved.contains(&abi.stack_pointer.0) || below_sp > max_unsigned(abi.pointer_width.bits()))
        {
            return Err("summary private stack requires a valid byte extent and a preserved stack pointer".into());
        }
        Ok(())
    }

    pub(super) fn parse_spec(&self, text: &str) -> Result<Function, String> {
        if sha1(text.as_bytes()) != self.spec_sha1 { return Err(format!("summary spec SHA-1 mismatch: {:?}", self.spec)); }
        let spec = ir_core::text::parse(text).map_err(|error| format!("summary spec {:?}: {error}", self.spec))?;
        ir_core::verify::verify(&spec).map_err(|error| format!("invalid summary spec {:?}: {error}", self.spec))?;
        if spec.params.iter().map(|p| p.width.bits()).ne(self.contract.parameters.iter().map(|p| p.width))
            || spec.returns.iter().map(|p| p.bits()).ne(self.contract.results.iter().map(|p| p.width))
        {
            return Err("summary spec signature does not match the ordered parameter/result bindings".into());
        }
        let f = &self.footprint;
        let reads = f.unknown_memory_read || !f.memory_reads.is_empty() || !f.relative_reads.is_empty();
        let writes = f.unknown_memory_write || !f.memory_writes.is_empty() || !f.relative_writes.is_empty();
        for block in &spec.blocks {
            if !(matches!(block.term, Term::Jump(_) | Term::BranchIf { .. } | Term::Return(_))
                || (f.may_trap && matches!(block.term, Term::TrapExit(_))))
            {
                return Err("summary spec exit is outside the declared projection".into());
            }
            for inst in &block.insts {
                let op = &inst.op;
                if !(op.is_total_pure()
                    || (reads && matches!(op, Op::ReadMem(_)))
                    || (writes && matches!(op, Op::WriteMem(_)))
                    || (f.may_trap && matches!(op, Op::Trap(_) | Op::Fp(_))))
                {
                    return Err(format!("summary spec operation is outside the declared projection: {op:?}"));
                }
            }
        }
        Ok(spec)
    }

    pub(super) fn check_body(&self, image: &[u8], body: &[u8]) -> Result<(), String> {
        if body.len() as u64 != self.body_len {
            return Err(format!("summary target length mismatch: expected {}, got {}", self.body_len, body.len()));
        }
        if !is_backed_by(image, body) { return Err("summary target is not a slice of the bound image".into()); }
        if sha1(body) != self.body_sha1 { return Err("summary target SHA-1 mismatch".into()); }
        Ok(())
    }

    pub(super) fn proof_artifacts(&self) -> Option<[(&str, &str); 2]> {
        match &self.verification {
            Verification::ExactSatDrat { cnf_sha1, drat_sha1 } => Some([(cnf_sha1, "cnf"), (drat_sha1, "drat")]),
            Verification::ExactSmtUnsat | Verification::ExactExhaustive { .. } | Verification::ExactInductive { .. }
            | Verification::CraneliftDifferential { .. } => None,
        }
    }
}

impl SummaryContract {
    fn validate(&self, f: &SummaryFootprint) -> Result<(), String> {
        label(&self.domain)?;
        label(&self.test_domain)?;
        let parameters = bindings(&self.parameters)?;
        let results = bindings(&self.results)?;
        let preserved = registers(&self.preserved)?;
        let clobbers = registers(&self.clobbers)?;
        let reads = registers(&f.register_reads)?;
        let writes = registers(&f.register_writes)?;
        if !preserved.is_disjoint(&clobbers) || !preserved.is_disjoint(&writes) || results.keys().any(|r| preserved.contains(r)) {
            return Err("summary preserved register also declared as a result, write or clobber".into());
        }
        if parameters.keys().any(|r| !reads.contains(r)) || results.keys().any(|r| !writes.contains(r)) {
            return Err("summary footprint omits a parameter read or result write".into());
        }
        if writes.iter().any(|r| !results.contains_key(r) && !clobbers.contains(r)) {
            return Err("summary footprint writes an undeclared result or clobber register".into());
        }
        let mut guards = BTreeSet::new();
        for guard in &self.preconditions {
            if parameters.get(&guard.register) != Some(&guard.width) || !guards.insert(guard.register) {
                return Err(format!("summary precondition must match one unique parameter: {guard:?}"));
            }
            if let ValueConstraint::UnsignedRange { min, max } = guard.constraint
                && (min > max || max > max_unsigned(guard.width))
            {
                return Err(format!("invalid summary precondition range: {guard:?}"));
            }
        }
        if self.stack == (SummaryStack::AbiPrivate { below_sp: 0 }) {
            return Err("empty summary private-stack extent".into());
        }
        for spans in [&f.memory_reads, &f.memory_writes] {
            disjoint_spans(spans.iter().map(|r| ((), r.start, r.end)))?;
        }
        for spans in [&f.relative_reads, &f.relative_writes] {
            if spans.iter().any(|r| !parameters.contains_key(&r.register)) {
                return Err("summary relative effect must be based on a declared parameter".into());
            }
            disjoint_spans(spans.iter().map(|r| (r.register, r.start, r.end)))?;
        }
        Ok(())
    }
}

fn bindings(bindings: &[RegisterBinding]) -> Result<BTreeMap<u16, u16>, String> {
    let mut out = BTreeMap::new();
    for &RegisterBinding { register, width } in bindings {
        if !(1..=64).contains(&width) || out.insert(register, width).is_some() {
            return Err(format!("invalid or duplicate summary register binding: {register}/bv{width}"));
        }
    }
    Ok(out)
}

fn registers(regs: &[u16]) -> Result<BTreeSet<u16>, String> {
    let set: BTreeSet<_> = regs.iter().copied().collect();
    if set.len() != regs.len() { return Err("duplicate summary register".into()); }
    Ok(set)
}

fn max_unsigned(bits: u16) -> u64 { u64::MAX.checked_shr(64_u32.saturating_sub(u32::from(bits))).unwrap_or(0) }

fn disjoint_spans<K: Copy + Ord, T: Copy + Ord>(spans: impl Iterator<Item = (K, T, T)>) -> Result<(), String> {
    let mut spans: Vec<_> = spans.collect();
    spans.sort_unstable();
    let mut previous = None;
    for (base, start, end) in spans {
        if start >= end || previous.is_some_and(|(prev_base, prev_end)| prev_base == base && prev_end > start) {
            return Err("invalid or overlapping summary memory spans".into());
        }
        previous = Some((base, end));
    }
    Ok(())
}

pub(super) fn sha1(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut text = String::with_capacity(40);
    for byte in image_sha1(bytes) {
        text.push(char::from(HEX[usize::from(byte >> 4)]));
        text.push(char::from(HEX[usize::from(byte & 15)]));
    }
    text
}

fn check_digest(digest: &str) -> Result<(), String> {
    if digest.len() != 40 || !digest.bytes().all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b)) {
        return Err(format!("expected 40 lowercase hexadecimal digits for summary SHA-1, got {digest:?}"));
    }
    Ok(())
}

pub(crate) fn is_backed_by(image: &[u8], body: &[u8]) -> bool {
    let image = image.as_ptr_range();
    let body = body.as_ptr_range();
    !body.is_empty() && image.start.addr() <= body.start.addr() && body.end.addr() <= image.end.addr()
}

#[cfg(test)]
mod tests;
