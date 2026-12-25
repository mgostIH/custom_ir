//! Acquire original windows from the paired executable map. A package only
//! proposes roots: no stored function is accepted as machine code.
use super::cli::GuardedReturn;
use gba_image::ExecutableRom;
use ir_core::{
    ast::{Function, Operand, RegId, Term},
    provenance::Address,
    verified::OwnedVerifiedFunction,
};
use ir_sat::{
    receipt::{self, Moment, Plan, Predicate, Program, Refusal, Request, ValueSource},
    spec::{Contract, Output, WordInit},
};
use std::{
    path::Path,
    sync::Arc,
};

pub(super) struct Prepared {
    pub program: Program,
    pub dependencies: Vec<Request>,
    pub admitted: Option<Plan>,
}

pub use ir_workbench::claim::receipts::{gba_program, n64_program, pe_program, windows, x86_program};

pub(super) fn prepare(
    cart: &ExecutableRom<'_, '_>,
    entry: Address,
    dir: Option<&Path>,
    budget: usize,
) -> Result<Prepared, Refusal> {
    let lift = |at| gba_program(cart, at, budget);
    let program = lift(entry)?;
    let (dependencies, admitted) = if let Some(dir) = dir {
        let requests = receipt::proposals(dir, &program, lift)?;
        let plan = receipt::admit(dir, &requests)?;
        (requests, Some(plan))
    } else {
        (vec![], None)
    };
    Ok(Prepared {
        program,
        dependencies,
        admitted,
    })
}

/// The flag selects an observation, not an instruction rewrite. Its entry
/// requirement remains a typed register interval in the checked domain.
pub(super) fn predicate(c: &mut Contract, spec: &Function, bound: GuardedReturn) -> Result<(), String> {
    let (result, input) = (RegId(bound.result), RegId(bound.divisor));
    let (width, lo, hi) = match c.registers.get(&input) {
        Some(WordInit::Range { lo, hi }) => (lo.width(), lo.low_u64(), hi.low_u64()),
        Some(WordInit::Fixed(value)) => (value.width(), value.low_u64(), value.low_u64()),
        Some(WordInit::Full(_)) | None => return Err(format!("--guarded-return requires an unsigned entry range for r{} from {} through the maximum value", bound.divisor, bound.min)),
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

pub(super) fn prepare_x86(
    image: &ir_image::elf::Executable,
    raw: &[u8],
    entry: Address,
    dir: Option<&Path>,
    mxcsr: bool,
    budget: usize,
) -> Result<Prepared, Refusal> {
    let lift = |at| x86_program(image, raw, at, mxcsr, budget);
    let program = lift(entry)?;
    let (dependencies, admitted) = if let Some(dir) = dir {
        let requests = receipt::proposals(dir, &program, lift)?;
        let plan = receipt::admit(dir, &requests)?;
        (requests, Some(plan))
    } else {
        (vec![], None)
    };
    Ok(Prepared {
        program,
        dependencies,
        admitted,
    })
}

pub(super) fn prepare_pe(
    image: &ir_image::pe::Executable,
    raw: &[u8],
    entry: Address,
    dir: Option<&Path>,
    mxcsr: bool,
    budget: usize,
) -> Result<Prepared, Refusal> {
    let lift = |at| pe_program(image, raw, at, mxcsr, budget);
    let program = lift(entry)?;
    let (dependencies, admitted) = if let Some(dir) = dir {
        let requests = receipt::proposals(dir, &program, lift)?;
        let plan = receipt::admit(dir, &requests)?;
        (requests, Some(plan))
    } else {
        (vec![], None)
    };
    Ok(Prepared {
        program,
        dependencies,
        admitted,
    })
}

pub(super) fn prepare_n64(
    image: &ir_image::n64::Image,
    entry: Address,
    dir: Option<&Path>,
    budget: usize,
) -> Result<Prepared, Refusal> {
    let range = image.kernel_range();
    let lift = |at: Address| {
        n64_program(
            image,
            at,
            |site| {
                (site.context == arch_common::registers::mips::MIPS
                    && site.pc.is_multiple_of(4)
                    && range.contains(&site.pc))
                .then_some(range.end)
            },
            budget,
        )
    };
    let program = lift(entry)?;
    let (dependencies, admitted) = if let Some(dir) = dir {
        let requests = receipt::proposals(dir, &program, lift)?;
        let plan = receipt::admit(dir, &requests)?;
        (requests, Some(plan))
    } else {
        (vec![], None)
    };
    Ok(Prepared {
        program,
        dependencies,
        admitted,
    })
}
