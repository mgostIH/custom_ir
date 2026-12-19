//! Exact scalar receipt for a stack-returning leaf. The frame checker discharges
//! the machine exit; the miter proves the payload with symbolic RSP and bytes.
use std::{collections::{BTreeMap, BTreeSet}, io::Write, path::Path};

use ir_analysis::{discover::{Limits, discover}, frame::check_stack_return, project::{
    RegisterBinding, SummaryBus, SummaryContract, SummaryFootprint, SummaryStack, Verification, VerifiedSummary,
}};
use ir_core::{ast::{Bits, BlockId, Function, Op, Operand, RegId, Term, Width}, provenance::Site};
use ir_sat::spec::{BinaryExit, Bus, Byte, Certificate, Contract, ExactLimits, Output, Region, RegionKind, Source, Verdict, WordInit, exact};

use crate::{elf, inspect::{executable::{elf_body_bytes, elf_decode, elf_symbol}, target::{Target, hex_digest}}};
use super::{Outcome, Result, cli::{Check, Options}, contract, evidence, export, load, proofs};

pub(super) struct Input<'a> {
    pub elf: &'a Path,
    pub symbol: &'a str,
    pub spec: &'a Path,
    pub contract: &'a Path,
}

pub(super) fn run(input: Input<'_>, options: &Options<'_>, out: &mut impl Write, record: &mut Option<serde_json::Value>,
    decision: &mut evidence::VerificationResult) -> Result<Outcome> {
    let Check::Exact { limits, proof_dir } = options.check else { return Err("stack return needs an exact proof".into()); };
    let proof_log = proof_dir.map(proofs::Proofs::begin).transpose()?;
    let dir = options.export_summary.ok_or("stack return needs a receipt destination")?;
    let spec_text = load::read_text(input.spec)?;
    let spec = ir_core::text::parse(&spec_text)?;
    let raw = load::read_elf(input.elf)?;
    let image = elf::Executable::load(&raw, None)?;
    let entry = elf_symbol(&image, input.symbol)?;
    let len = image.extent(entry).ok_or("stack-return receipt requires an executable function with an extent")?;
    let mappings = image.mappings();
    let bytes = elf_body_bytes(&image, &raw, &mappings, entry, len)?;
    let target = Target::X86;
    let abi = target.abi();
    let lifter = elf::analysis_lifter(false);
    // The target byte extent is a hard boundary; do not resolve or inline callees.
    let mut discovery = discover(&[entry], abi, &[], Limits {
        max_functions: 1, max_blocks_per_function: options.lift_budget, ..Limits::default()
    }, |at| elf_decode(&image, entry, at, &lifter), None)?;
    let mut binary = discovery.functions.remove(&entry).ok_or("missing lifted stack-return body")?;
    let mut contract = contract::read(input.contract, None, options.max_bytes, Some(abi))?;
    let (projection, footprint) = normalize(&mut binary, &spec, &mut contract, target, limits.max_bytes)?;
    if let Some(record) = record {
        record["contract"] = evidence::contract(&contract);
        record["contract_sha1"] = evidence::contract_sha1(&record["contract"]).into();
        record["guest_ir_sha1"] = digest(binary.to_string().as_bytes()).into();
        record["spec_ir_sha1"] = digest(spec.to_string().as_bytes()).into();
        record["stack_return_adjust"] = abi.call_return_stack_adjust.into();
    }
    let proof = match exact(&binary, &spec, &contract, ExactLimits { drat: true, ..limits })? {
        Verdict::ProvedEquivalent { certificate: Certificate::Drat(proof) } => proof,
        Verdict::Counterexample(counterexample) => {
            *decision = evidence::VerificationResult::Counterexample;
            writeln!(out, "{}: no stack-return receipt; guest {:?}, spec {:?}",
                decision.heading(), counterexample.binary_outputs, counterexample.spec_outputs)?;
            return Ok(Outcome::Counterexample);
        }
        Verdict::ProvedEquivalent { .. } | Verdict::ProvedPartial { .. } | Verdict::InvariantFailed(_)
        | Verdict::DifferentialPassed { .. } => return Err("stack-return scalar obligation needs an exact DRAT refutation".into()),
    };
    let verification = Verification::ExactSatDrat { cnf_sha1: digest(&proof.dimacs), drat_sha1: digest(&proof.drat) };
    let bound = VerifiedSummary::seal_stack_return(entry.into(), &raw, bytes, format!("specs/{:x}.ir", entry.pc), &spec_text,
        projection, verification, footprint, abi)?;
    ir_analysis::l3::substitutable(&bound, abi)?;
    if let Some(mut proofs) = proof_log {
        proofs.record("miter", &proof)?;
        let path = proofs.finish(&binary, &spec, &contract, &[(bound.record.entry, bound.record.receipt_sha1.clone())])?;
        if let Some(record) = record { record["artifacts"]["proof_manifest"] = serde_json::json!(path); }
    } else {
        proofs::check("miter", &proof)?;
    }
    let receipt = &bound.record;
    let (isa, abi_name) = target.identity();
    export::append(dir, (isa, abi_name), receipt, &spec_text, Some(&proof), |project| {
        project.bind_summaries(&raw, isa, abi_name, abi, |at, len| elf_body_bytes(&image, &raw, &mappings, at, len)).map(|_| ())
    })?;
    if let Some(record) = record {
        record["artifacts"]["receipt"] = serde_json::json!({"file":dir.join("facts/summaries.jsonl"), "entry":receipt.entry, "sha1":receipt.receipt_sha1});
    }
    *decision = evidence::VerificationResult::Total(evidence::CertificateKind::Drat);
    writeln!(out, "{}: normal stack return, intact return slot, exit SP = entry SP + {}", decision.heading(), abi.call_return_stack_adjust)?;
    writeln!(out, "Certificate: DRAT refutation (independently checked)\nSummary receipt: {} entry={} sha1={}",
        dir.display(), receipt.entry, receipt.receipt_sha1)?;
    Ok(Outcome::Success)
}

fn digest(bytes: &[u8]) -> String { hex_digest(arch_common::image_sha1(bytes)) }

/// Rebase only memory operands proved affine in SP. The physical SP used in
/// computations and the entry slot's *contents* stay independent symbolic
/// values. The aliases and relative alignment of every original access stay
/// the same under the mapped, contiguous ordinary-stack premise.
fn normalize(f: &mut Function, spec: &Function, contract: &mut Contract, target: Target, max_bytes: usize)
    -> Result<(SummaryContract, SummaryFootprint), String>
{
    let abi = target.abi();
    let adjust = i64::from(abi.call_return_stack_adjust);
    let frame = check_stack_return(f, abi)?;
    if contract.binary_exit != BinaryExit::Return || contract.binary_bus != Bus::Flat || contract.spec_bus != Bus::Flat
        || !contract.regions.is_empty() || !contract.binary_args.is_empty() || !contract.loops.is_empty()
    {
        return Err("stack-return receipts require a flat scalar contract with return exit and no explicit memory, loops or binary arguments".into());
    }
    let width_of = |reg| target.register_width(reg).ok_or_else(|| format!("unknown register {reg:?}"));
    for (&reg, init) in &contract.registers {
        if !matches!(init, WordInit::Range { width, lo: 0, hi } if *width == width_of(reg)?
            && width.bits() <= 64 && *hi == u64::MAX >> (64 - width.bits()))
        {
            return Err(format!("stack-return receipt needs an unrestricted entry domain for register {}", reg.0));
        }
    }
    contract.registers.entry(abi.stack_pointer).or_insert(WordInit::Range { width: Width::B64, lo: 0, hi: u64::MAX });
    let binding = |reg: RegId, bits: Width| {
        if width_of(reg)? != bits { return Err(format!("receipt binding width differs from register {}", reg.0)); }
        Ok(RegisterBinding { register: reg.0, width: bits.bits() })
    };
    if contract.spec_args.len() != spec.params.len() || contract.outputs.len() != spec.returns.len() {
        return Err("receipt needs one binding per spec argument and result".into());
    }
    let parameters = contract.spec_args.iter().zip(&spec.params).map(|(source, arg)| {
        let &Source::Register(reg) = source else { return Err("receipt inputs bind ABI argument registers".into()); };
        if !abi.args.contains(&reg) { return Err("receipt inputs bind ABI argument registers".into()); }
        binding(reg, arg.width)
    }).collect::<Result<Vec<_>, String>>()?;
    let mut results = vec![None; spec.returns.len()];
    for &(binary, value) in &contract.outputs {
        let (Output::Register(reg), Output::Return(index)) = (binary, value) else {
            return Err("receipt outputs bind ABI result registers".into());
        };
        if !abi.results.contains(&reg) { return Err("receipt outputs bind ABI result registers".into()); }
        let width = *spec.returns.get(index).ok_or("invalid receipt result index")?;
        if results[index].replace(binding(reg, width)?).is_some() { return Err("duplicate receipt result index".into()); }
    }
    let results: Vec<_> = results.into_iter().collect::<Option<_>>().ok_or("missing receipt result")?;
    let registers_written: BTreeSet<_> = f.blocks.iter().flat_map(|b| &b.insts).filter_map(|inst| {
        if let Op::WriteReg(reg, _) = inst.op { Some(reg) } else { None }
    }).collect();
    if contract.preserved.contains(&abi.stack_pointer) || abi.program_counter.is_some_and(|pc| contract.preserved.contains(&pc)) {
        return Err("a stack return does not preserve SP or the program counter".into());
    }
    for &reg in &contract.preserved {
        width_of(reg)?;
    }
    let preserved: BTreeSet<_> = abi.callee_saved.iter().copied().chain(contract.preserved.iter().copied())
        .filter(|&reg| reg != abi.stack_pointer).collect();
    // Untouched registers and exact ABI spill restorations were proved by the
    // frame check. The remaining preservation obligations go in the miter.
    contract.preserved = preserved.iter().copied().filter(|reg| registers_written.contains(reg)
        && !frame.preserved_registers.contains(reg)).collect();
    let clobbers: Vec<_> = registers_written.into_iter().filter(|&reg| reg != abi.stack_pointer
        && !preserved.contains(&reg) && !results.iter().any(|b| b.register == reg.0)).map(|r| r.0).collect();

    let mut offsets = BTreeMap::new();
    let mut lowest = 0;
    for slot in frame.slots.values() {
        let end = slot.offset.checked_add(i64::from(slot.width.bits().div_ceil(8))).ok_or("stack access overflows")?;
        if end > 0 && (slot.offset != 0 || end != adjust || !slot.writes.is_empty()) {
            return Err("access outside private locals or the read-only return-address slot".into());
        }
        lowest = lowest.min(slot.offset);
        offsets.extend(slot.reads.iter().chain(&slot.writes).map(|&site| (site, slot.offset)));
    }
    let below_sp = lowest.unsigned_abs();
    let size = usize::try_from(below_sp.checked_add(adjust as u64).ok_or("proof frame too large")?)
        .ok().filter(|&size| size <= max_bytes).ok_or("proof frame exceeds --max-bytes")?;
    let proof_sp = below_sp.next_multiple_of(u64::from(abi.stack_alignment));
    for (n, block) in f.blocks.iter_mut().enumerate() {
        let id = BlockId(n as u32);
        for (i, inst) in block.insts.iter_mut().enumerate() {
            if let Op::ReadMem(access) | Op::WriteMem(access) = inst.op {
                let offset = *offsets.get(&Site::Inst(id, i)).ok_or("memory access is not proved affine in entry SP")?;
                if !abi.stack_alignment.is_multiple_of(access.align) || offset.rem_euclid(i64::from(access.align)) != 0 {
                    return Err("stack access alignment is not implied by the ABI".into());
                }
                inst.args[0] = Operand::Imm(Bits::from_u64(Width::B64, proof_sp.checked_add_signed(offset).ok_or("invalid proof offset")?));
            }
        }
        if frame.machine_returns.contains_key(&id) { block.term = Term::Return(vec![]); }
    }
    contract.regions.push(Region { base: proof_sp - below_sp, bytes: vec![Byte::ANY; size], kind: RegionKind::Ram });
    let footprint = SummaryFootprint {
        register_reads: parameters.iter().map(|b| b.register).collect::<BTreeSet<_>>().into_iter().collect(),
        register_writes: results.iter().map(|b| b.register).chain(clobbers.iter().copied()).collect::<BTreeSet<_>>().into_iter().collect(),
        ..SummaryFootprint::default()
    };
    Ok((SummaryContract {
        domain: format!("normal return through the intact canonical call slot; aligned and mapped ordinary stack; {below_sp} private bytes below SP; result/preserved registers observed"),
        test_domain: format!("strict frame proof of SP + {adjust} and return-slot integrity; symbolic entry SP and arbitrary stack bytes; exact DRAT scalar proof"),
        parameters, results, preserved: preserved.into_iter().map(|reg| reg.0).collect(), clobbers,
        preconditions: vec![], stack: if below_sp == 0 { SummaryStack::None } else { SummaryStack::AbiPrivate { below_sp } },
        bus: SummaryBus::OrdinaryMemory,
    }, footprint))
}
