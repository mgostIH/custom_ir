//! One immutable admission session per image. All bodies, including the
//! root, are relifted from the same executable mapping, never from a proof.
use super::*;
use crate::verify::{self, evidence::{hex, node, refusal}};
use ir_sat::receipt::{self, Admission, MachineKind, Plan, Program, Refusal};
use ir_core::ast::Width;
use std::sync::Arc;

pub(crate) struct Session<'a> {
    plan: Arc<Plan>,
    raw: Option<&'a [u8]>,
    project: Option<&'a Project>,
}

// A v1 reference may narrow, never enlarge, the original executable mapping.
fn admit_program(program: Program, project: Option<&Project>) -> Result<Program, Refusal> {
    if let Some(project) = project {
        let ir_analysis::receipt::Origin::Machine(body) = program.origin() else { return Err(Refusal::BodyMismatch) };
        if project.contracts.contains_key(&body.entry) {
            return Err(Refusal::Invalid("a declared body shadows this receipt subject".into()));
        }
        if !project.manifest.code.is_empty() && body.extents.iter().any(|e| !project.admits_code(e.start, e.bytes.get())) {
            return Err(Refusal::MappingMismatch);
        }
    }
    Ok(program)
}

fn program(image: &Image, cart: Option<&ExecutableRom<'_, '_>>, raw: Option<&[u8]>, entry: Address, mxcsr: bool) -> Result<Program,Refusal> {
    let raw = || raw.ok_or(Refusal::ImageMismatch);
    let budget = 4096;
    let result = match image {
        Image::Real { .. } => return verify::gba_program(cart.ok_or(Refusal::MappingMismatch)?, entry, budget),
        Image::Elf(image) => {
            let raw = raw()?;
            let len = image.extent(entry).ok_or(Refusal::MappingMismatch)?;
            let bytes = executable::elf_body_bytes(image,raw,&image.mappings(),entry,len)?;
            let lifter = crate::elf::analysis_lifter(mxcsr);
            let windows = verify::windows(entry,budget,Width::B64,|at| executable::elf_decode(image,entry,at,&lifter))?;
            Program::mapped(MachineKind::X86SysVElf64,&arch_common::abi::SYSV,&lifter,entry.pc,(raw,image.base,bytes),entry,&windows)
        }
        Image::Pe(image) => {
            let raw = raw()?;
            let len = image.extent(entry).ok_or(Refusal::MappingMismatch)?;
            let bytes = executable::pe_body_bytes(image,raw,&image.mappings(),entry,len)?;
            let lifter = crate::pe::analysis_lifter(mxcsr);
            let windows = verify::windows(entry,budget,Width::B64,|at| image.decode_scoped(entry,at,&lifter))?;
            Program::mapped(MachineKind::X86Win64Pe32Plus,&arch_common::abi::WIN64,&lifter,entry.pc,(raw,image.base,bytes),entry,&windows)
        }
        Image::N64 { image, .. } => {
            let span = image.kernel_range();
            let start = crate::n64::image::BOOT_START;
            let bytes = &image.normalized[start..start + (span.end-span.start) as usize];
            let windows = verify::windows(entry,budget,Width::B64,|at| image.decode(at,None))?;
            Program::mapped(MachineKind::MipsO32N64,&O32,&Vr4300,span.start,(&image.normalized,span.start,bytes),entry,&windows)
        }
    };
    Ok(result?)
}

impl<'a> Session<'a> {
    pub(crate) fn load(dir: &Path, image: &Image, cart: Option<&ExecutableRom<'_, '_>>, raw: Option<&'a [u8]>,
        project: Option<&'a Project>) -> Result<Self,Refusal> {
        if project.is_some_and(|p| p.manifest.frame_contract() == Some(FrameContract::StrictFlatMemory)) {
            return Err(Refusal::Invalid("checked guest applications require the ABI-private frame contract".into()));
        }
        let plan = receipt::session(dir, |entry| admit_program(program(image,cart,raw,entry,false)?, project))?;
        Ok(Self { plan: Arc::new(plan), raw, project })
    }

    pub(crate) fn write_pseudo_notes(&self, out: &mut impl std::io::Write) -> std::io::Result<()> {
        let mut wrote_header = false;
        for (entry, admission) in self.plan.receipts() {
            if !std::mem::replace(&mut wrote_header, true) {
                writeln!(out, "  // Checked v3 receipts (re-verified under canonical lift mxcsr=false against current image):")?;
            }
            let (tag, premise_count) = match admission {
                Admission::Closed(_) => ("Proved (Closed)", 0),
                Admission::Conditional(c) => ("Proved (Conditional)", c.evidence().premises().len()),
            };
            let pc = ir_analysis::Pc::from(*entry);
            let root = hex(admission.root().bytes());
            if premise_count == 0 {
                writeln!(out, "  // {pc} [{tag}] root={root}")?;
            } else {
                writeln!(out, "  // {pc} [{tag}: {premise_count} premise(s)] root={root}")?;
            }
        }
        Ok(())
    }

    pub(crate) fn ram(&self, image: &Image, cart: Option<&ExecutableRom<'_, '_>>, entry: Address, host: receipt::RamHost<'_>) -> Result<(receipt::RamPlan,Value),Refusal> {
        let root = admit_program(program(image,cart,self.raw,entry,false)?, self.project)?;
        let calls = self.plan.ram_calls(&root,host)?;
        if calls.decisions().next().is_none() { return Err(Refusal::UnresolvedTarget); }
        let applications = calls.decisions().map(|d| {
            let admission = self.plan.receipt(d.target).expect("admitted callee");
            json!({"invocation":hex(d.invocation.bytes()),"entry":ir_analysis::Pc::from(d.target),
                "host":hex(calls.observation().host.id().bytes()),"observation":hex(calls.observation().id().bytes()),
                "projection":if d.applied.is_some() {"identical_executable"} else {"original_residual"},
                "complement":"original_body","proof":evidence(admission)})
        }).collect::<Vec<_>>();
        Ok((calls,applications.into()))
    }

    pub(super) fn bind(&self, image: &Image, cart: Option<&ExecutableRom<'_, '_>>, subject: &mut Subject<'_, '_>, mxcsr: bool, aligned: bool) -> Result<(),Refusal> {
        let entry = subject.entry.ok_or(Refusal::BodyMismatch)?;
        let root = admit_program(program(image,cart,self.raw,entry,mxcsr)?, self.project)?;
        let body = root.machine_body().ok_or(Refusal::BodyMismatch)?;
        let abi = match root.machine() {
            MachineKind::GbaAapcs => &AAPCS,
            MachineKind::X86SysVElf64 => &arch_common::abi::SYSV,
            MachineKind::X86Win64Pe32Plus => &arch_common::abi::WIN64,
            MachineKind::MipsO32N64 => &O32,
        };
        let (prepared,calls) = self.plan.path_subject(&root,subject.prepared.readonly(),abi)?;
        if calls.sites().next().is_none() { return Ok(()); }
        if aligned { return Err(Refusal::Invalid("checked applications do not discharge nested load alignment".into())); }
        subject.calls = Some(calls);
        subject.prepared = prepared;
        subject.provenance.clone_from(&body.provenance);
        subject.trampolines.clear();
        Ok(())
    }
}

fn evidence(admission: &Admission) -> Value {
    let (mut value,trust) = match admission {
        Admission::Closed(c) => (node(c.evidence()),"Closed"),
        Admission::Conditional(c) => (node(c.evidence()),"Conditional"),
    };
    // Induction can have hundreds of children. Encode the field names once
    // without dropping identities, sources, destinations or split cases.
    let obligations = value["obligations"].as_array_mut().expect("evidence obligations");
    for child in obligations {
        *child = Value::Array(["id","kind","source","destination","case"].map(|key|child[key].take()).into());
    }
    value["obligation_fields"] = json!(["id","kind","source","destination","case"]);
    value["trust"] = trust.into();
    value["subject"] = hex(admission.statement().subject().id().bytes()).into();
    value["claim"] = hex(admission.statement().id().bytes()).into();
    value
}

pub(crate) fn binding_report(subject: &Subject<'_, '_>, scope: &Scope<'_, '_>, open: Option<&str>, filter: Option<BlockId>) -> Result<Vec<Value>,String> {
    Ok(binding_rows(subject,scope,open,filter)?.into_iter().map(|(_,_,row)|row).collect())
}

/// Coordinates are from the relifted original, never the presentation CFG.
pub(crate) fn binding_rows(subject: &Subject<'_, '_>, scope: &Scope<'_, '_>, open: Option<&str>, filter: Option<BlockId>)
    -> Result<Vec<(Address, Address, Value)>,String> {
    let Some(calls) = &subject.calls else { return Ok(vec![]) };
    let mut rows = Vec::new();
    for (block,binding) in calls.sites().filter(|(id,_)| filter.is_none_or(|b| b==*id)) {
        let inv = binding.invocation();
        let key = inv.site();
        let proof = calls.plan().receipt(key.linked_target).expect("binding from admitted plan");
        let guards = binding.guards().iter().map(|(r,w,lo,hi)|json!({"register":r.0,"width":w.bits(),"unsigned":[lo,hi]})).collect::<Vec<_>>();
        let judgment = check::call_guard(scope, block)?;
        let dag = calls.proof_nodes(block).filter(|p|p.root()!=proof.root()).map(evidence).collect::<Vec<_>>();
        let post = binding.relation().map(|r| {
            let predicate = &r.statement().claim().predicate;
            json!({"arguments":predicate.arguments().iter().map(|a|format!("{a:?}")).collect::<Vec<_>>(),
                "body":predicate.body().function().to_string(),"claim":hex(r.statement().id().bytes()),"projection":node(r.evidence())})
        });
        rows.push((key.source, key.machine_target, json!({"block":block.0,"pc":ir_analysis::Pc::from(key.source),"entry":ir_analysis::Pc::from(key.linked_target),
            "machine_target":ir_analysis::Pc::from(key.machine_target),"resume":ir_analysis::Pc::from(key.resume),
            "invocation":hex(inv.id().bytes()),"host":hex(inv.contract().bytes()),"observation":hex(inv.observation().bytes()),
            "binding":if post.is_some(){"NormalReturns"}else{"Original"},"postcondition":post,
            "countermodel":if post.is_some(){"abstract_normal_return"}else{"candidate_requires_replay"},
            "witness_requirement":"original_body_replay",
            "control":format!("{:?}",binding.control()),"proof_scope":if open.is_some(){"lifted_cfg_only"}else{"closed_cfg"},"open_cfg_reason":open,
            "required_guards":guards,"discharge":judgment.discharge,"entry_values":judgment.constants,"zero_possible":judgment.zero_possible,
            "complement":if judgment.discharge=="proved"{"unreachable"}else{"original_body"},
            "refusal":binding.refusal().map(|e|refusal(Some(e),&e.to_string())),
            "receipt":evidence(proof),"proof_dag":{"root":hex(proof.root().bytes()),"dependencies":dag},"witness_provenance":"no_witness"})));
    }
    Ok(rows)
}
