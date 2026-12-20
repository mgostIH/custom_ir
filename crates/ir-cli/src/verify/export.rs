//! Acquire original windows from the paired executable map. A package only
//! proposes roots: no stored function is accepted as machine code.
use super::{cli::GuardedReturn, load};
use gba_image::ExecutableRom;
use ir_core::{
    ast::{Function, Operand, RegId, Term, Width},
    provenance::Address,
    verified::OwnedVerifiedFunction,
};
use ir_sat::{
    receipt::{self, MachineKind, Moment, Plan, Predicate, Program, Refusal, Request, ValueSource},
    spec::{Contract, Output, WordInit},
};
use std::{
    collections::{BTreeSet, VecDeque},
    path::Path,
    sync::Arc,
};

pub(super) struct Prepared {
    pub program: Program,
    pub dependencies: Vec<Request>,
    pub admitted: Option<Plan>,
}

pub(crate) fn windows(
    entry: Address,
    budget: usize,
    width: Width,
    mut decode: impl FnMut(Address) -> Result<Option<arch_common::Lifted>, String>,
) -> Result<Vec<Address>, String> {
    let mut pending = VecDeque::from([entry]);
    let mut seen = BTreeSet::from([entry]);
    let mut windows = Vec::new();
    while let Some(at) = pending.pop_front() {
        let mut unit = decode(at)?.ok_or_else(|| format!("unmapped machine window {at:?}"))?;
        if windows.len() == budget {
            return Err(format!("lift window budget exhausted at {at:?}"));
        }
        ir_analysis::view::attach_call(&mut unit, width)?;
        for (_, next) in ir_passes::cfg::window_exits(at, &unit)?.1 {
            if seen.insert(next) {
                pending.push_back(next);
            }
        }
        windows.push(at);
    }
    Ok(windows)
}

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
    let Some(WordInit::Range { width, lo, hi }) = c.registers.get(&input) else {
        return Err("missing entry range".into());
    };
    if *lo != bound.min
        || width.bits() > 64
        || *hi != u64::MAX >> (64 - width.bits())
        || !matches!(c.outputs.as_slice(),[(Output::Register(r),Output::Return(0))] if *r == result)
        || spec.blocks.len() != 1
        || !spec.blocks[0].insts.is_empty()
        || !matches!(&spec.blocks[0].term,Term::Return(v) if matches!(v.as_slice(),[Operand::Imm(k)] if k.low_u64()==1 && k.width()==*width))
    {
        return Err("guarded return needs the declared unsigned range, result mapping and a constant true spec".into());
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
        &[(result, *width), (input, *width)].into(),
        &[],
    )?);
    c.outputs.clear();
    Ok(())
}

/// Resolve a proof subject from the current paired ROM, preserving machine
/// calls and provenance for clients that bind cuts to ELF addresses.
pub fn gba_program(cart: &ExecutableRom<'_, '_>, at: Address, budget: usize) -> Result<Program, Refusal> {
    let code = load::executable_map(cart)?;
    let sites = windows(at, budget, Width::B32, |addr| code.decode(addr, &arch_gba::Gba))?;
    Ok(Program::linked(
        MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &arch_gba::Gba,
        gba_image::ROM,
        cart.image_bytes(),
        at,
        &sites,
    )?.restrict_code(cart.code_ranges())?)
}

/// Resolve an x86-64 SysV ELF64 proof subject from the immutable binary map.
pub fn x86_program(
    image: &ir_image::elf::Executable,
    raw: &[u8],
    at: Address,
    budget: usize,
) -> Result<Program, Refusal> {
    let len = image
        .extent(at)
        .ok_or_else(|| Refusal::Invalid(format!("x86-64 entry {at:#x?} has no executable function extent")))?;
    let mappings = image.mappings();
    let entry_mapping = mappings
        .iter()
        .find(|m| {
            m.guest.context == at.context
                && at.pc >= m.guest.pc
                && at.pc
                    .checked_add(len)
                    .zip(m.guest.pc.checked_add(m.len))
                    .is_some_and(|(ext_end, map_end)| ext_end <= map_end)
        })
        .ok_or_else(|| {
            Refusal::Invalid(format!("x86-64 entry {at:#x?} is not inside a file-backed executable mapping"))
        })?;
    let map_start = entry_mapping.guest.pc;
    let map_end = map_start
        .checked_add(entry_mapping.len)
        .ok_or_else(|| Refusal::Invalid("executable mapping overflows address space".into()))?;
    let lifter = ir_image::elf::analysis_lifter(false);
    let mut allowed: Vec<(Address, u64)> = vec![(at, len)];
    let sites = windows(at, budget, Width::B64, |addr| {
        if let Some(&(scope, _)) = allowed.iter().find(|&&(base, ext_len)| {
            addr.context == base.context
                && addr.pc >= base.pc
                && base.pc.checked_add(ext_len).is_some_and(|end| addr.pc < end)
        }) {
            return crate::inspect::executable::admitted_elf_decode(image, scope, addr, &lifter);
        }
        // Allow intra-image executable cold-split or tail-target extents (e.g.
        // GCC `.text.unlikely` `.cold` FDEs) that sit in the same file-backed
        // executable mapping and have an authenticated ELF function/unwind extent.
        if addr.context == at.context
            && let Some(ext_len) = image.extent(addr)
            && addr.pc >= map_start
            && addr.pc.checked_add(ext_len).is_some_and(|end| end <= map_end)
        {
            allowed.push((addr, ext_len));
            return crate::inspect::executable::admitted_elf_decode(image, addr, addr, &lifter);
        }
        Ok(None)
    })
    .map_err(Refusal::Invalid)?;
    if allowed.len() == 1 {
        let bytes = crate::inspect::executable::elf_body_bytes(image, raw, &mappings, at, len)
            .map_err(Refusal::Invalid)?;
        return Ok(Program::mapped(
            MachineKind::X86SysVElf64,
            &arch_common::abi::SYSV,
            &lifter,
            at.pc,
            (raw, image.base, bytes),
            at,
            &sites,
        )?);
    }
    // Multiple authenticated extents within the same contiguous file-backed mapping:
    // verify the entire mapping against `raw`, then restrict `Program` strictly to
    // the admitted half-open `[start, end)` extents.
    let map_len = usize::try_from(entry_mapping.len)
        .map_err(|_| Refusal::Invalid("executable mapping exceeds host address space".into()))?;
    let file_off = usize::try_from(entry_mapping.file_offset)
        .map_err(|_| Refusal::Invalid("executable mapping offset exceeds host address space".into()))?;
    let file_end = file_off
        .checked_add(map_len)
        .ok_or_else(|| Refusal::Invalid("executable mapping file range overflows".into()))?;
    let map_file = raw
        .get(file_off..file_end)
        .ok_or_else(|| Refusal::Invalid("executable mapping extends past file".into()))?;
    let map_loaded = image
        .bytes(map_start)
        .and_then(|b| b.get(..map_len))
        .ok_or_else(|| Refusal::Invalid("executable mapping not loaded".into()))?;
    if map_file != map_loaded {
        return Err(Refusal::Invalid("executable mapping bytes differ from file".into()));
    }
    let ranges: Vec<(Address, u64)> = allowed
        .into_iter()
        .map(|(start, ext_len)| {
            let end = start
                .pc
                .checked_add(ext_len)
                .ok_or_else(|| Refusal::Invalid("admitted code extent overflows".into()))?;
            Ok((start, end))
        })
        .collect::<Result<_, Refusal>>()?;
    Ok(Program::mapped(
        MachineKind::X86SysVElf64,
        &arch_common::abi::SYSV,
        &lifter,
        map_start,
        (raw, image.base, map_file),
        at,
        &sites,
    )?
    .restrict_code(ranges)?)
}

pub(super) fn prepare_x86(
    image: &ir_image::elf::Executable,
    raw: &[u8],
    entry: Address,
    dir: Option<&Path>,
    budget: usize,
) -> Result<Prepared, Refusal> {
    let lift = |at| x86_program(image, raw, at, budget);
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
