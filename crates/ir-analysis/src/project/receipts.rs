use std::{borrow::Cow, collections::{BTreeMap, BTreeSet}, path::Path};

use arch_common::{Abi, CodePointer, PointerDisplacement, ReturnAddress, image_sha1};
use ir_core::{ast::{Access, Binary, Binding, Bits, Block, BlockId, Edge, Endian, Function, Inst, Op, Operand, RegId, Term, ValueId, Width}, provenance::Address};
use serde::{Deserialize, Serialize};

use super::{Manifest, label};
use crate::Pc;

mod stack;
use stack::StackReturnEvidence;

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
    /// Guarded relational proof, not an executable result model.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    pub guarded_return: Option<GuardedReturnBound>,
    /// Checked near return through the intact entry stack slot, advancing SP.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    stack_return: Option<StackReturnEvidence>,
    /// Full executable address-to-image mapping used by the verifier.
    #[serde(default, skip_serializing_if = "Option::is_none")]
    executable_map_sha1: Option<String>,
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

/// On normal return, `exit(result) <u entry(divisor)` if `entry(divisor) >=u min`.
/// The register width and all machine premises are inherited from the receipt.
#[derive(Clone, Copy, Debug, Deserialize, Eq, PartialEq, Serialize)]
#[serde(deny_unknown_fields)]
pub struct GuardedReturnBound { pub result: u16, pub divisor: u16, pub min: u64 }

impl GuardedReturnBound {
    fn width(self, contract: &SummaryContract) -> Option<Width> {
        let [result] = contract.results.as_slice() else { return None };
        let [guard] = contract.preconditions.as_slice() else { return None };
        let ValueConstraint::UnsignedRange { min, max } = guard.constraint else { return None };
        (self.result == result.register && self.divisor == guard.register && result.width == guard.width
            && self.min == min && min != 0 && max == max_unsigned(result.width))
            .then(|| Width::new(result.width)).flatten()
    }
}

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
    pub(crate) bus_matches: bool,
    pub(crate) immutable_reads: bool,
    folded_spec: Result<Option<Function>, String>,
    stack_return_replayed: bool,
    executable: Option<BoundExecutable>,
}

#[derive(Clone, Debug)]
struct BoundExecutable {
    offset: usize,
    abi: Vec<u8>,
    code_pointer: CodePointer,
}

fn executable_abi(abi: &Abi<'_>) -> Result<Vec<u8>, String> {
    let ret = match abi.return_address {
        ReturnAddress::None => ("none", None, None, None, &[][..]),
        ReturnAddress::Stack { context, endian } => ("stack", Some(context), Some(endian), None, &[][..]),
        ReturnAddress::Link { reg, contexts } => ("link", None, None, Some(reg), contexts),
        ReturnAddress::Interwork { reg } => ("interwork", None, None, Some(reg), &[][..]),
    };
    let fields = (
        abi.name, abi.stack_pointer, abi.program_counter, abi.stack_alignment,
        abi.call_return_stack_adjust, abi.call_stack_home, abi.pointer_width,
        matches!(abi.pointer_displacement, PointerDisplacement::SignExtended(_)),
        abi.pointer_displacement.word_width(abi.pointer_width), ret,
        abi.args, abi.results, abi.fp_args, abi.fp_results, abi.arg_banks as u8, abi.callee_saved,
    );
    serde_json::to_vec(&fields).map_err(|error| error.to_string())
}

impl BoundSummary {
    /// Inspect a receipt without granting any bus or immutable memory assumption.
    pub fn without_image(record: VerifiedSummary, spec: Function) -> Self {
        Self { record, spec, bus_matches: false, immutable_reads: false, folded_spec: Ok(None),
            stack_return_replayed: false, executable: None }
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
        Self { record, spec, bus_matches: true, immutable_reads, folded_spec, stack_return_replayed: false, executable: None }
    }

    pub(super) fn bind_executable(&mut self, image: &[u8], body: &[u8], abi: &Abi<'_>) -> Result<(), String> {
        self.executable = Some(BoundExecutable {
            offset: body.as_ptr().addr() - image.as_ptr().addr(),
            abi: executable_abi(abi)?,
            code_pointer: abi.code_pointer,
        });
        Ok(())
    }

    pub(super) fn replay_stack_return(&mut self, entry: Address, bytes: &[u8], abi: &Abi<'_>) -> Result<(), String> {
        if let Some(expected) = &self.record.stack_return {
            let checked = StackReturnEvidence::replay(entry, bytes, abi, self.record.contract.stack)?;
            if &checked != expected { return Err("stack-return frame judgment differs from the original body".into()); }
            self.stack_return_replayed = true;
        }
        Ok(())
    }

    pub(crate) fn require_stack_return_replay(&self) -> Result<(), String> {
        if self.record.stack_return.is_some() && !self.stack_return_replayed {
            return Err("stack-return frame judgment has not been replayed against the original image".into());
        }
        Ok(())
    }

    pub(crate) fn scalar_spec(&self) -> Result<&Function, String> {
        self.folded_spec.as_ref().map(|folded| folded.as_ref().unwrap_or(&self.spec)).map_err(Clone::clone)
    }

    /// Whether the receipt's machine claims may stand for the call where it
    /// is bound: proved under the image's own bus, or touching no memory at
    /// all, its private stack included. A flat proof address can name a
    /// device register or a mirror on the GBA bus, so a receipt proved for
    /// ordinary memory says nothing there about what its accesses do.
    pub(crate) fn bus_admits(&self) -> Result<(), String> {
        let f = &self.record.footprint;
        let touches = !matches!(self.record.contract.stack, SummaryStack::None) || f.unknown_memory_read || f.unknown_memory_write
            || !f.memory_reads.is_empty() || !f.memory_writes.is_empty() || !f.relative_reads.is_empty() || !f.relative_writes.is_empty();
        if self.bus_matches || !touches { return Ok(()); }
        Err("summary memory effects were proved under a different or unbound bus; keep executable call for L2".into())
    }

    /// Convert a validated scalar projection to an ABI-register body.
    pub(super) fn model_body(
        &self, entry: Address, abi: &Abi<'_>, widths: &BTreeMap<RegId, Width>,
    ) -> Result<Function, String> {
        let contract = &self.record.contract;
        let mut body = self.scalar_spec()?.clone();
        let width_of = |reg| widths.get(&reg).copied();
        for &reg in &contract.preserved {
            if width_of(RegId(reg)).is_none() {
                return Err(format!("unknown preserved register {reg}"));
            }
        }
        for binding in contract.parameters.iter().chain(&contract.results) {
            if width_of(RegId(binding.register)).map(Width::bits) != Some(binding.width) {
                return Err(format!("summary binding must match its physical register width: {binding:?}"));
            }
        }
        // The generic interworking proof harness fixes bit zero of the incoming
        // link token to one. Model that return mode, not a fully general BX.
        let fixed_link = match abi.return_address {
            arch_common::ReturnAddress::Interwork { reg } => {
                if abi.pointer_width != Width::B32 || (abi.code_pointer)(1).is_none_or(|a| a.context != entry.context) {
                    return Err("interworking receipt requires the proof's same-mode Thumb entry".into());
                }
                Some(reg)
            }
            arch_common::ReturnAddress::None | arch_common::ReturnAddress::Stack { .. }
            | arch_common::ReturnAddress::Link { .. } => None,
        };
        let mut next = body.params.iter().chain(body.blocks.iter().flat_map(|b|
            b.params.iter().chain(b.insts.iter().flat_map(|i| &i.results))))
            .map(|b| u64::from(b.id.0) + 1).max().unwrap_or(0);
        let mut fresh = |width| {
            let id = ValueId(u32::try_from(next).map_err(|_| "summary model exhausted SSA identifiers")?);
            next += 1;
            Ok::<_, String>(Binding { id, width })
        };
        let mut prologue = Vec::with_capacity(body.params.len() + 2 * usize::from(fixed_link.is_some()));
        for (binding, parameter) in std::mem::take(&mut body.params).into_iter().zip(&contract.parameters) {
            prologue.push(Inst { op: Op::ReadReg(RegId(parameter.register), binding.width), args: vec![], results: vec![binding] });
        }
        let return_term = if let Some(reg) = fixed_link {
            let raw = fresh(Width::B32)?;
            let target = fresh(Width::B32)?;
            prologue.push(Inst { op: Op::ReadReg(reg, Width::B32), args: vec![], results: vec![raw] });
            prologue.push(Inst { op: Op::Binary(Binary::And),
                args: vec![Operand::Value(raw.id), Operand::Imm(Bits::from_u64(Width::B32, u64::from(!1u32)))],
                results: vec![target] });
            Term::IndirectJump {
                context: Operand::Imm(Bits::from_u64(Width::B32, u64::from(entry.context.0))),
                target: Operand::Value(target.id),
            }
        } else {
            Term::Return(vec![])
        };
        prologue.append(&mut body.blocks[0].insts);
        body.blocks[0].insts = prologue;
        let havoc: Vec<_> = widths.iter().filter(|&(&reg, _)| Some(reg) != abi.program_counter
            && !(self.record.stack_return.is_some() && reg == abi.stack_pointer)
            && !contract.preserved.contains(&reg.0) && !contract.results.iter().any(|b| b.register == reg.0)).collect();
        // Omission from `preserved` is no proof of an overwrite either: such a
        // register may keep its entry value. A havoc branch either clobbers
        // every such register or leaves them all: a write on some path, never
        // a definite overwrite, and no read of the value one may keep.
        let exits = if havoc.is_empty() { None } else {
            let clobber = u32::try_from(body.blocks.len()).map_err(|_| "summary model exhausted block identifiers")?;
            Some((BlockId(clobber), BlockId(clobber.checked_add(1).ok_or("summary model exhausted block identifiers")?)))
        };
        for block in &mut body.blocks {
            let Term::Return(values) = &mut block.term else { continue };
            for (value, (binding, &width)) in std::mem::take(values).into_iter().zip(contract.results.iter().zip(&body.returns)) {
                block.insts.push(Inst { op: Op::WriteReg(RegId(binding.register), width), args: vec![value], results: vec![] });
            }
            if let Some(adjust) = self.record.stack_return_adjust() {
                let width = abi.pointer_width;
                let reg = abi.stack_pointer;
                let entry = fresh(width)?;
                let token = fresh(width)?;
                let arch_common::ReturnAddress::Stack { endian, .. } = abi.return_address else {
                    return Err("stack-return model requires a stack-based return ABI".into());
                };
                let exit = fresh(width)?;
                block.insts.extend([
                    Inst { op: Op::ReadReg(reg, width), args: vec![], results: vec![entry] },
                    Inst { op: Op::ReadMem(Access { width, endian, align: 1 }), args: vec![Operand::Value(entry.id)], results: vec![token] },
                    Inst { op: Op::Binary(Binary::Add),
                        args: vec![Operand::Value(entry.id), Operand::Imm(Bits::from_u64(width, adjust.into()))], results: vec![exit] },
                    Inst { op: Op::WriteReg(reg, width), args: vec![Operand::Value(exit.id)], results: vec![] },
                ]);
            }
            block.term = match exits {
                Some((clobber, keep)) => {
                    let which = fresh(Width::B1)?;
                    block.insts.push(Inst { op: Op::Havoc(Width::B1), args: vec![], results: vec![which] });
                    Term::BranchIf {
                        cond: Operand::Value(which.id),
                        yes: Edge { block: clobber, args: vec![] },
                        no: Edge { block: keep, args: vec![] },
                    }
                }
                None => return_term.clone(),
            };
        }
        if exits.is_some() {
            let mut insts = Vec::with_capacity(2 * havoc.len());
            for &(&reg, &width) in &havoc {
                let any = fresh(width)?;
                insts.push(Inst { op: Op::Havoc(width), args: vec![], results: vec![any] });
                insts.push(Inst { op: Op::WriteReg(reg, width), args: vec![Operand::Value(any.id)], results: vec![] });
            }
            body.blocks.push(Block { params: vec![], insts, term: return_term.clone() });
            body.blocks.push(Block { params: vec![], insts: vec![], term: return_term });
        }
        body.returns.clear();
        ir_core::verify::verify(&body).map_err(|error| format!("invalid receipt body: {error}"))?;
        Ok(body)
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

    /// Restrict an already validated receipt set, without rebinding or copying an unchanged set.
    pub fn filtered(&self, keep: impl Fn(&Address) -> bool) -> Cow<'_, Self> {
        if self.0.keys().all(&keep) { Cow::Borrowed(self) }
        else { Cow::Owned(Self(self.0.iter().filter(|(at, _)| keep(at)).map(|(&at, summary)| (at, summary.clone())).collect())) }
    }

    /// Guarded postconditions for same-mode linked calls outside the callee body.
    /// The caller must model the guard using the actual entry divisor and must
    /// not treat the postcondition as an executable computation or a witness.
    pub fn guarded_calls(
        &self, caller: &Function, provenance: &ir_core::provenance::Provenance,
        abi: &Abi<'_>, frame: crate::frame::FrameContract,
    ) -> Result<BTreeMap<BlockId, crate::value::RemainderClaim>, String> {
        use arch_common::ReturnAddress;
        use ir_core::provenance::Site;
        let ReturnAddress::Interwork { reg: lr } = abi.return_address else { return Ok(BTreeMap::new()); };
        let tokens = crate::extract::CallTokens::collect(caller, abi);
        let mut calls = BTreeMap::new();
        for (n, block) in caller.blocks.iter().enumerate() {
            let Some(entry) = crate::extract::destination(&block.term) else { continue };
            let Some(summary) = self.get(&entry) else { continue };
            let record = &summary.record;
            let Some(claim) = record.scoped_bound(Some(true)) else { continue };
            if !record.verification.is_exact()
                || crate::frame::is_tail_call(caller, &block.term)
                || tokens.bit(&block.term) != claim.scoped.scope.link_mode
                || !matches!(record.contract.stack, SummaryStack::None)
                    && frame != crate::frame::FrameContract::AbiPrivateLocals
            {
                continue;
            }
            let id = BlockId(n as u32);
            let Some(source) = provenance.get(&Site::Term(id)).and_then(|bundle| bundle.last()) else { continue };
            let continuation = source.address.pc.checked_add(source.bytes.len() as u64).ok_or("call link overflow")?;
            let body = entry.pc..entry.pc.saturating_add(record.body_len);
            if source.address.context != entry.context
                || (abi.code_pointer)(1).is_none_or(|a| a.context != entry.context)
                || body.contains(&source.address.pc)
                || body.contains(&continuation)
            {
                continue;
            }
            let link = continuation | 1;
            if block.insts.iter().rev().find(|i| matches!(i.op, Op::WriteReg(reg, _) if reg == lr))
                .is_none_or(|i| !matches!(i.args.as_slice(), [Operand::Imm(value)] if value.low_u64() == link))
            {
                continue;
            }
            record.check_call_return(abi)?;
            crate::l3::validate_scalar_projection(summary)?;
            calls.insert(id, claim);
        }
        Ok(calls)
    }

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

    /// Validate every receipt's code against the same immutable mapping used
    /// to decode the proof, and require the ABI used when binding the receipt.
    pub(crate) fn check_executable<'i>(
        &self, image: &'i [u8], abi: &Abi<'_>, executable_map_sha1: &str,
        matches_mapping: impl Fn(Address, &'i [u8]) -> bool,
    ) -> Result<(), String> {
        if self.is_empty() { return Ok(()); }
        let abi_key = executable_abi(abi)?;
        for (&entry, summary) in self.iter() {
            summary.record.check_executable_map(executable_map_sha1)?;
            let bound = summary.executable.as_ref().ok_or("receipt has no executable binding")?;
            if bound.abi != abi_key || !std::ptr::fn_addr_eq(bound.code_pointer, abi.code_pointer) {
                return Err(format!("receipt {entry:?} was bound to a different proof ABI"));
            }
            let len = usize::try_from(summary.record.body_len).map_err(|error| error.to_string())?;
            let original = image.get(bound.offset..).and_then(|bytes| bytes.get(..len));
            if !original.is_some_and(|bytes| matches_mapping(entry, bytes)) {
                return Err(format!("receipt {entry:?} was bound to a different executable mapping"));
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

/// Remove only bus-independent spec reads whose entire statically bounded
/// address set is in the sealed immutable mapping. Unused reads must also be
/// covered: the original access might fault.
fn fold_spec_reads(spec: &Function, record: &VerifiedSummary, readonly: &ir_passes::ReadOnlyImage<'_>) -> Result<Option<Function>, String> {
    if !spec.blocks.iter().flat_map(|b| &b.insts).any(|i| matches!(i.op, Op::ReadMem(_))) {
        return Ok(None);
    }
    let definitions: BTreeMap<_, _> = spec.blocks.iter().flat_map(|b| &b.insts)
        .flat_map(|inst| inst.results.iter().map(move |binding| (binding.id, (inst, binding.width))))
        .collect();
    let def = |operand: &Operand| match operand {
        Operand::Value(id) => definitions.get(id).copied(),
        Operand::Imm(_) => None,
    };
    let constant = |operand: &Operand| {
        let bits = match operand {
            Operand::Imm(bits) => bits,
            Operand::Value(_) => {
                let Op::Const(bits) = &def(operand)?.0.op else { return None };
                bits
            }
        };
        (bits.width().bits() <= 64).then(|| (bits.low_u64(), bits.width()))
    };
    let mut next = spec.params.iter().chain(spec.blocks.iter().flat_map(|b| &b.params))
        .map(|b| b.id).chain(definitions.keys().copied()).map(|id| u64::from(id.0) + 1).max().unwrap_or(0);
    let mut budget = 4096u64;
    let mut folded = Function {
        name: spec.name.clone(), params: spec.params.clone(), returns: spec.returns.clone(),
        blocks: Vec::with_capacity(spec.blocks.len()),
    };
    for block in &spec.blocks {
        let mut insts = Vec::with_capacity(block.insts.len());
        for inst in &block.insts {
            let Op::ReadMem(access) = inst.op else {
                insts.push(inst.clone());
                continue;
            };
            let address = &inst.args[0];
            let (base, stride, count, addr_width) = if let Some((at, width)) = constant(address) {
                (at, 0, 1, width)
            } else {
                let bounded = bounded_addresses(address, &def, &constant)
                    .ok_or("spec memory reads require fixed scalar addresses or bounded nonwrapping indexed addresses")?;
                budget = budget.checked_sub(bounded.2).ok_or("spec immutable indexed reads exceed the expansion budget")?;
                bounded
            };
            let width = access.width.bits();
            // Naturally aligned supported little-endian GBA accesses agree
            // with Flat, independent of which bus the original spec selected.
            if !width.is_multiple_of(8) || (record.contract.bus == SummaryBus::Gba
                && (addr_width != Width::B32 || access.endian != Endian::Little || !matches!(width, 8 | 16 | 32)
                    || !(access.align == 1 || access.align == width / 8)))
            {
                return Err(format!("spec read at {base:#x} is not a supported immutable bus access"));
            }
            let read = |start: u64| {
                let end = start.checked_add(u64::from(width / 8)).ok_or("spec read wraps the address space")?;
                if !record.footprint.memory_reads.iter().any(|r| r.start <= start && end <= r.end) {
                    return Err(format!("spec read [{start:#x},{end:#x}) is outside the sealed immutable read envelope"));
                }
                readonly.read(start, access).ok_or_else(|| format!("spec read [{start:#x},{end:#x}) is unaligned or not mapped immutably"))
            };
            if count == 1 {
                insts.push(Inst { results: inst.results.clone(), op: Op::Const(read(base)?), args: Vec::new() });
                continue;
            }
            let mut cases = Vec::new();
            for n in 0..count {
                let start = base + stride * n;
                let value = read(start)?;
                if cases.last().is_none_or(|(_, previous)| *previous != value) {
                    cases.push((start, value));
                }
            }
            if cases.len() == 1 {
                insts.push(Inst { results: inst.results.clone(), op: Op::Const(cases.pop().expect("single case").1), args: Vec::new() });
            } else {
                build_lookup(&cases, address, addr_width, access.width, Some(inst.results[0]), &mut next, &mut insts)?;
            }
        }
        folded.blocks.push(Block { params: block.params.clone(), insts, term: block.term.clone() });
    }
    Ok(Some(folded))
}

/// Match a nonnegative affine expression over a clamped unsigned index:
/// `(index <= last ? index : fallback) * stride + base`. The fallback must
/// also be in the enumerated domain. Only nonwrapping arithmetic is admitted.
fn bounded_addresses<'a>(
    address: &Operand, def: &impl Fn(&Operand) -> Option<(&'a Inst, Width)>,
    constant: &impl Fn(&Operand) -> Option<(u64, Width)>,
) -> Option<(u64, u64, u64, Width)> {
    let mut address = address;
    let width = def(address)?.1;
    if width.bits() > 64 { return None; }
    let (mut base, mut stride) = (0u64, 1u64);
    for _ in 0..32 {
        let (inst, _) = def(address)?;
        if let Op::Binary(op @ (Binary::Add | Binary::Mul)) = inst.op {
            let [a, b] = &inst.args[..] else { return None };
            let ((k, _), other) = constant(a).map(|k| (k, b)).or_else(|| constant(b).map(|k| (k, a)))?;
            if op == Binary::Add { base = base.checked_add(stride.checked_mul(k)?)?; }
            else if k != 0 { stride = stride.checked_mul(k)?; }
            else { return None; }
            address = other;
        } else if inst.op == Op::Select {
            let [cond, index, otherwise] = &inst.args[..] else { return None };
            let (test, _) = def(cond)?;
            let [value, bound] = &test.args[..] else { return None };
            let (bound, _) = constant(bound)?;
            let last = if test.op == Op::Binary(Binary::ULe) { bound }
                else if test.op == Op::Binary(Binary::ULt) { bound.checked_sub(1)? }
                else { return None };
            if value != index || constant(otherwise)?.0 > last || last >= 1024
                || base.checked_add(stride.checked_mul(last)?)? > max_unsigned(width.bits())
            {
                return None;
            }
            return Some((base, stride, last + 1, width));
        } else {
            return None;
        }
    }
    None
}

fn build_lookup(
    cases: &[(u64, Bits)], address: &Operand, addr_width: Width, width: Width, result: Option<Binding>,
    next: &mut u64, insts: &mut Vec<Inst>,
) -> Result<Operand, String> {
    if let [(_, value)] = cases {
        return Ok(Operand::Imm(value.clone()));
    }
    let (low, high) = cases.split_at(cases.len() / 2);
    let yes = build_lookup(low, address, addr_width, width, None, next, insts)?;
    let no = build_lookup(high, address, addr_width, width, None, next, insts)?;
    let mut emit = |op, width, args, result| {
        let result = match result {
            Some(binding) => binding,
            None => {
                let id = ValueId(u32::try_from(*next).map_err(|_| "spec immutable lookup exhausts the SSA identifier space")?);
                *next += 1;
                Binding { id, width }
            }
        };
        insts.push(Inst { results: vec![result], op, args });
        Ok::<_, String>(Operand::Value(result.id))
    };
    let test = emit(Op::Binary(Binary::ULt), Width::B1, vec![address.clone(), Operand::Imm(Bits::from_u64(addr_width, high[0].0))], None)?;
    emit(Op::Select, width, vec![test, yes, no], result)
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
        Self::seal_inner(entry, image, body, spec, spec_text, contract, verification, footprint, abi, readonly, None)
    }

    /// Issue a receipt after checking the actual stack return and proving the
    /// normalized computation. No absolute data-memory effects are projected.
    #[allow(clippy::too_many_arguments)]
    pub fn seal_stack_return(
        entry: Pc, image: &[u8], body: &[u8], spec: String, spec_text: &str,
        contract: SummaryContract, verification: Verification, footprint: SummaryFootprint, abi: &Abi<'_>,
    ) -> Result<BoundSummary, String> {
        let stack_return = StackReturnEvidence::replay(entry.into(), body, abi, contract.stack)?;
        let mut bound = Self::seal_inner(entry, image, body, spec, spec_text, contract, verification, footprint, abi,
            &ir_passes::ReadOnlyImage::new(&[])?, Some(stack_return))?;
        bound.stack_return_replayed = true;
        Ok(bound)
    }

    #[allow(clippy::too_many_arguments)]
    fn seal_inner(
        entry: Pc, image: &[u8], body: &[u8], spec: String, spec_text: &str,
        contract: SummaryContract, verification: Verification, footprint: SummaryFootprint,
        abi: &Abi<'_>, readonly: &ir_passes::ReadOnlyImage<'_>, stack_return: Option<StackReturnEvidence>,
    ) -> Result<BoundSummary, String> {
        if !is_backed_by(image, body) { return Err("summary target is not a slice of the verified image".into()); }
        let mut receipt = Self {
            entry, image_sha1: sha1(image), body_len: body.len() as u64, body_sha1: sha1(body),
            spec, spec_sha1: sha1(spec_text.as_bytes()), contract, verification, footprint, immutable_read_offsets: Vec::new(),
            guarded_return: None, stack_return, executable_map_sha1: None, receipt_sha1: String::new(),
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
        let mut bound = BoundSummary::with_checked_reads(receipt, spec, immutable_reads, readonly);
        bound.bind_executable(image, body, abi)?;
        Ok(bound)
    }

    /// Seal a successful exact check of the Boolean bound observation, not an
    /// equivalence against a callable scalar model.
    pub fn seal_guarded(mut bound: BoundSummary, claim: GuardedReturnBound) -> Result<BoundSummary, String> {
        bound.record.guarded_return = Some(claim);
        bound.record.validate_fields()?;
        check_bound_spec(&bound.spec)?;
        bound.record.receipt_sha1 = bound.record.computed_seal()?;
        Ok(bound)
    }

    /// Bind the complete map actually used to decode the verified binary.
    /// As with `seal`, the caller is responsible for issuing only proved claims.
    pub fn with_executable_map(mut self, fingerprint: String) -> Result<Self, String> {
        check_digest(&fingerprint)?;
        self.executable_map_sha1 = Some(fingerprint);
        self.receipt_sha1 = self.computed_seal()?;
        Ok(self)
    }

    pub(super) fn check_executable_map(&self, fingerprint: &str) -> Result<(), String> {
        match self.executable_map_sha1.as_deref() {
            Some(map) if map == fingerprint => Ok(()),
            Some(_) => Err(format!("receipt {} was proved under a different executable mapping", self.entry)),
            None => Err(format!("receipt {} does not bind the verifier's executable mapping; re-export it", self.entry)),
        }
    }

    pub fn stack_return_adjust(&self) -> Option<u16> { self.stack_return.as_ref().map(|frame| frame.adjust) }

    pub(crate) fn check_call_return(&self, abi: &Abi<'_>) -> Result<(), String> {
        if let Some(frame) = &self.stack_return {
            if !crate::frame::has_stack_return(abi) || frame.adjust != abi.call_return_stack_adjust
                || frame.abi_sha1 != StackReturnEvidence::abi_digest(abi)?
            {
                return Err("stack-return receipt and ABI disagree".into());
            }
            Ok(())
        } else {
            crate::frame::bare_return(abi)
        }
    }

    fn computed_seal(&self) -> Result<String, String> {
        // Serialize the typed record in field order, independent of JSON input
        // order/whitespace. The tag defines this seal's format and domain.
        let fields = (
            "ir-analysis-summary-v1", self.entry, &self.image_sha1, self.body_len,
            &self.body_sha1, &self.spec, &self.spec_sha1, &self.contract, &self.verification,
            &self.footprint,
        );
        if let Some(map) = &self.executable_map_sha1 {
            let bound = ("ir-analysis-summary-executable-map-v1", fields, &self.immutable_read_offsets,
                &self.stack_return, self.guarded_return, map);
            return serde_json::to_vec(&bound).map(|bytes| sha1(&bytes)).map_err(|error| error.to_string());
        }
        if let Some(frame) = &self.stack_return {
            let bound = ("ir-analysis-summary-stack-return-v2", fields, &self.immutable_read_offsets, frame);
            return serde_json::to_vec(&bound).map(|bytes| sha1(&bytes)).map_err(|error| error.to_string());
        }
        if let Some(claim) = self.guarded_return {
            let bound = ("ir-analysis-summary-guarded-return-v1", fields, &self.immutable_read_offsets, claim);
            return serde_json::to_vec(&bound).map(|bytes| sha1(&bytes)).map_err(|error| error.to_string());
        }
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
        if let Some(map) = &self.executable_map_sha1 { check_digest(map)?; }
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
        if let Some(claim) = self.guarded_return
            && (!self.verification.is_exact() || claim.width(&self.contract).is_none())
        {
            return Err("guarded return needs an exact proof and one matching lower-bounded parameter guard".into());
        }
        if self.stack_return.is_some() && (self.guarded_return.is_some() || !self.contract.preconditions.is_empty()
            || !matches!(self.verification, Verification::ExactSatDrat { .. }) || self.contract.bus != SummaryBus::OrdinaryMemory)
        {
            return Err("stack-return receipt needs ordinary memory, no value precondition, and exact DRAT evidence".into());
        }
        if let Some(frame) = &self.stack_return {
            check_digest(&frame.abi_sha1)?;
            check_digest(&frame.frame_sha1)?;
        }
        self.contract.validate(&self.footprint)
    }

    pub(super) fn validate_abi(&self, abi: &Abi<'_>) -> Result<(), String> {
        let c = &self.contract;
        if self.stack_return.is_some() {
            self.check_call_return(abi)?;
            if c.preserved.contains(&abi.stack_pointer.0)
                || abi.callee_saved.iter().any(|reg| *reg != abi.stack_pointer && !c.preserved.contains(&reg.0))
            {
                return Err("stack-return receipt advances SP and must preserve all ABI callee-saved registers".into());
            }
        }
        // Scalar receipts bind integer lanes only. In particular, relative
        // effects require pointer parameters, never FP/vector registers.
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
            && ((!c.preserved.contains(&abi.stack_pointer.0) && self.stack_return.is_none())
                || below_sp > max_unsigned(abi.pointer_width.bits()))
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
        if self.guarded_return.is_some() {
            check_bound_spec(&spec)?;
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

    pub(super) fn scoped_bound(&self, link_mode: Option<bool>) -> Option<crate::value::RemainderClaim> {
        use crate::value::*;
        let claim = self.guarded_return?;
        Some(RemainderClaim {
            register: claim.result, divisor: claim.divisor,
            scoped: ScopedRemainder {
                bits: claim.width(&self.contract)?.bits(),
                scope: RemainderScope { exits: RemainderExit::NormalReturn, link_mode },
                basis: RemainderBasis {
                    trust: RemainderTrust::ProvedReceipt,
                    evidence: if matches!(self.verification, Verification::ExactSatDrat { .. }) { RemainderEvidence::Drat }
                        else { RemainderEvidence::Exact },
                    transport: RemainderTransport::Local, depends_on_declarations: false,
                },
                obligations: RemainderObligations::EntryDivisorAtLeast { min: claim.min },
            },
        })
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

fn check_bound_spec(spec: &Function) -> Result<(), String> {
    if let [block] = spec.blocks.as_slice()
        && block.insts.is_empty()
        && let Term::Return(values) = &block.term
        && let [Operand::Imm(one)] = values.as_slice()
        && one.low_u64() == 1
    {
        Ok(())
    } else {
        Err("guarded return proof specification must return the true observation".into())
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

pub(crate) fn sha1(bytes: &[u8]) -> String {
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
