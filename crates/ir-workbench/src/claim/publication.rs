//! Bind verification requests to original executable bytes. Only the common
//! v5 rechecker issues evidence; plans and stored requests never replace code.
use super::receipts;
use ir_core::{
    ast::{Function, Operand, RegId, Term},
    provenance::Address,
    verified::OwnedVerifiedFunction,
};
use ir_image::AdmittedImage;
use ir_index::MxcsrAssumption;
use ir_sat::spec::{Certificate, EliminationTelemetry, ProofScope};
use ir_sat::{
    receipt::{self, MachineKind, Moment, Plan, Predicate, Program, Refusal, Request, ValueSource},
    spec::{Contract, Output, WordInit},
};
use std::{path::Path, sync::Arc};

#[derive(Clone, Copy, Debug, Default)]
pub enum Callees {
    #[default]
    Verified,
    Original,
}

/// The verified dependencies and the original program are inseparable when binding calls.
pub struct Prepared {
    program: Program,
    dependencies: Vec<Request>,
    admitted: Option<Plan>,
}

impl Prepared {
    pub fn original(program: Program) -> Self {
        Self {
            program,
            dependencies: Vec::new(),
            admitted: None,
        }
    }

    pub fn program(&self) -> &Program {
        &self.program
    }
    pub fn dependencies(&self) -> Option<&Plan> {
        self.admitted.as_ref()
    }

    pub fn bind(&self, contract: &mut Contract, max_bytes: usize) -> Result<(), Refusal> {
        if contract.calls.is_some() || contract.machine.is_some() {
            return Err(Refusal::Invalid("expected an unbound contract".into()));
        }
        receipt::bind_machine(&self.program, contract, max_bytes)?;
        contract.regions.sort_by_key(|r| r.span);
        if let Some(plan) = &self.admitted {
            let calls = plan.calls(&self.program, contract)?;
            if calls.decisions().next().is_none() {
                return Err(Refusal::UnresolvedTarget);
            }
            contract.calls = Some(Arc::new(calls));
        }
        Ok(())
    }
}

/// Resolve both root and proposed dependencies using one live image resolver.
pub fn prepare(
    entry: Address,
    dir: Option<&Path>,
    mut lift: impl FnMut(Address) -> Result<Program, Refusal>,
) -> Result<Prepared, Refusal> {
    let program = lift(entry)?;
    if program.entry() != entry {
        return Err(Refusal::BodyMismatch);
    }
    let Some(dir) = dir else {
        return Ok(Prepared::original(program));
    };
    let dependencies = receipt::proposals(dir, &program, lift)?;
    let admitted = Some(receipt::admit(dir, &dependencies)?);
    Ok(Prepared {
        program,
        dependencies,
        admitted,
    })
}

/// Reacquire from the admitted base and its source bytes, just as a receipt session does.
pub fn reacquire(
    image: &AdmittedImage,
    source: Option<&[u8]>,
    entry: Address,
    policy: MxcsrAssumption,
    dependencies: Option<&Path>,
) -> Result<Prepared, Refusal> {
    receipts::with_originals(
        image,
        source,
        None,
        policy == MxcsrAssumption::DefaultControlsAtOpSites,
        true,
        |lift| prepare(entry, dependencies, lift),
    )
}

#[derive(Clone, Copy)]
pub struct GuardedReturn {
    pub result: u16,
    pub divisor: u16,
    pub min: u64,
}
/// A guarded return selects an observation, not an instruction rewrite. Its entry
/// requirement remains a typed register interval in the checked domain.
pub fn predicate(c: &mut Contract, spec: &Function, bound: GuardedReturn) -> Result<(), String> {
    let (result, input) = (RegId(bound.result), RegId(bound.divisor));
    let (width, lo, hi) = match c.registers.get(&input) {
        Some(WordInit::Range { lo, hi }) => (lo.width(), lo.low_u64(), hi.low_u64()),
        Some(WordInit::Fixed(value)) => (value.width(), value.low_u64(), value.low_u64()),
        Some(WordInit::Full(_)) | None => {
            return Err(format!(
                "--guarded-return requires an unsigned entry range for r{} from {} through the maximum value",
                bound.divisor, bound.min
            ));
        }
    };
    if width.bits() > 64
        || lo != bound.min
        || hi != u64::MAX >> (64 - width.bits())
        || !matches!(c.outputs.as_slice(),[(Output::Register(r),Output::Return(0))] if *r == result)
        || spec.blocks.len() != 1
        || !spec.blocks[0].insts.is_empty()
        || !matches!(&spec.blocks[0].term,Term::Return(v) if matches!(v.as_slice(),[Operand::Imm(k)] if k.low_u64()==1 && k.width()==width))
    {
        return Err("--guarded-return needs rIN in MIN..max (unsigned, at most 64 bits), only rOUT mapped to spec return 0 and a one-block spec returning literal 1 at the input width with no instructions".into());
    }
    let body = ir_core::text::parse(&format!(
        "fn @bound(%out:{width},%input:{width}) -> bv1 {{ entry:\n %ok:bv1 = ult %out,%input\n ret %ok }}"
    ))?;
    let body = Arc::new(OwnedVerifiedFunction::verify(body).map_err(|e| e.to_string())?);
    let args = Box::new([
        ValueSource::Register {
            when: Moment::Exit,
            reg: result,
        },
        ValueSource::Register {
            when: Moment::Entry,
            reg: input,
        },
    ]);
    c.postcondition = Some(Predicate::check(
        body,
        args,
        Moment::Exit,
        &[(result, width), (input, width)].into(),
        &[],
    )?);
    c.outputs.clear();
    Ok(())
}

// v5 cannot carry the invocation-specific site axiom plan.
fn check_publishable(contract: &Contract) -> Result<(), Refusal> {
    if contract.site_axioms.is_some() {
        return Err(Refusal::UnsupportedOperation);
    }
    Ok(())
}

pub fn package(
    prepared: Option<Prepared>,
    binary: &Function,
    spec: &Function,
    contract: &Contract,
    certificate: &Certificate,
) -> Result<Vec<Request>, Refusal> {
    check_publishable(contract)?;
    let (program, mut requests) = match prepared {
        Some(p) => (p.program, p.dependencies),
        None => (
            Program::supplied(
                Address {
                    context: arch_common::registers::gba::THUMB,
                    pc: 0,
                },
                MachineKind::GbaAapcs,
                &arch_common::abi::AAPCS,
                binary.clone(),
            )?,
            vec![],
        ),
    };
    requests.push(Request::verification(
        program,
        spec.clone(),
        contract.clone(),
        certificate.into(),
    )?);
    Ok(requests)
}

pub fn publish(
    dir: &Path,
    requests: &[Request],
    policy: Callees,
) -> Result<EliminationTelemetry, Refusal> {
    receipt::publish_with_options(dir, requests, matches!(policy, Callees::Original))
}
pub fn admit(
    dir: &Path,
    requests: &[Request],
    policy: Callees,
) -> Result<(Plan, EliminationTelemetry), Refusal> {
    receipt::admit_with_options(dir, requests, matches!(policy, Callees::Original))
}

/// Publication is not admission. Read the persisted package back against the original requests.
pub fn publish_checked(
    dir: &Path,
    requests: &[Request],
    policy: Callees,
) -> Result<(Plan, EliminationTelemetry), Refusal> {
    publish(dir, requests, policy)?;
    admit(dir, requests, policy)
}

/// Admission for one selected entry, not simply the first node in the DAG.
pub struct CheckedReceipt {
    plan: Plan,
    entry: Address,
    scope: ProofScope,
}
impl CheckedReceipt {
    pub fn plan(&self) -> &Plan {
        &self.plan
    }
    pub fn entry(&self) -> Address {
        self.entry
    }
    pub fn scope(&self) -> &ProofScope {
        &self.scope
    }
    pub fn admission(&self) -> &receipt::Admission {
        self.plan.receipt(self.entry).expect("entry was admitted")
    }
}

pub enum Operation {
    Publish,
    Admit,
}

impl Prepared {
    /// Both operations construct the *expected* claim from the caller's spec and
    /// contract. The stored claim is never used as the expected subject.
    pub fn check(
        self,
        operation: Operation,
        dir: &Path,
        spec: Function,
        mut contract: Contract,
        method: receipt::ExactMethod,
        policy: Callees,
    ) -> Result<CheckedReceipt, Refusal> {
        check_publishable(&contract)?;
        self.bind(
            &mut contract,
            ir_sat::spec::ExactLimits::default().max_bytes,
        )?;
        let entry = self.program.entry();
        let mut requests = self.dependencies;
        requests.push(Request::verification(self.program, spec, contract, method)?);
        let (plan, _) = match operation {
            Operation::Publish => publish_checked(dir, &requests, policy)?,
            Operation::Admit => admit(dir, &requests, policy)?,
        };
        let scope = ProofScope::admitted(&plan, entry)?;
        Ok(CheckedReceipt { plan, entry, scope })
    }
}
