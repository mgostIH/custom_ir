//! Follow aligned big-endian handler pointers only from image-bound immutable N64 data.
use super::{Program, Table};
use crate::index_build::n64_boot_subranges;
use arch_common::abi::O32;
use arch_common::registers::mips::MIPS;
use ir_analysis::{discover::Limits, project::CodeRange};
use ir_core::{
    ast::{Access, Endian, Operand, Term, Width},
    provenance::Address,
};
use ir_passes::ReadOnlyImage;
use std::{
    collections::{BTreeMap, BTreeSet},
    path::Path,
};

fn code_end(code: &[CodeRange], addr: Address) -> Option<u64> {
    if addr.context != MIPS || !addr.pc.is_multiple_of(4) {
        return None;
    }
    let word_end = addr.pc.checked_add(4)?;
    let end =
        code.partition_point(|range| (range.context, range.start) <= (addr.context.0, addr.pc));
    let range = code.get(end.checked_sub(1)?)?;
    (range.context == addr.context.0 && word_end <= range.end).then_some(range.end)
}

/// Handler and helper fetch windows are write-protected during replay, not
/// immutable data grants. Each entry maps an instruction start to its length.
pub struct ProjectProgram {
    pub program: Program,
    pub decoded: BTreeMap<u64, usize>,
}

pub fn from_project(
    image: &ir_image::AdmittedImage,
    dir: &Path,
    table: &Table,
    assumed: &BTreeSet<u64>,
) -> Result<ProjectProgram, String> {
    let ir_image::ImageBytes::N64(rom) = image.bytes() else {
        return Err("a project handler table requires admitted N64 boot code".into());
    };
    let project = crate::workspace::Identity::target(
        image.digest(),
        arch_common::MachineTarget::MIPS_O32,
        ir_index::ImagePlacement::MappedBoot {
            entry: rom.entry.pc,
            memory: ir_index::BootMemory::Mutable,
        },
    )
    .load_project(dir)?;
    let spans = n64_boot_subranges(Some(&project), Some(rom))?
        .ok_or("the N64 action table requires immutable-boot-ranges in the project; declare its range only if the boot bytes never change")?;
    let readonly = ReadOnlyImage::new(&spans)?;
    let span = rom.kernel_range();
    if project.manifest.code.is_empty() {
        return Err("cannot follow N64 action table entries without explicit project code ranges for the handlers".into());
    }
    let code = project.intersect_code(&[CodeRange {
        context: MIPS.0,
        start: span.start,
        end: span.end,
    }]);
    let mut p = Program::default();
    let mut decoded = BTreeMap::<u64, usize>::new();
    if !(1..=64).contains(&table.count) {
        return Err(format!(
            "N64 action table count {} is outside 1..=64 entries",
            table.count
        ));
    }
    for i in 0..table.count {
        let at = table.address.checked_add(4 * i as u64).ok_or_else(|| {
            format!(
                "N64 action table at {:#x} overflows the address space at entry {i}",
                table.address
            )
        })?;
        let raw = readonly
            .read(
                at,
                Access {
                    width: Width::B32,
                    endian: Endian::Big,
                    align: 4,
                },
            )
            .ok_or_else(|| format!("cannot read N64 action table word at {at:#x}; check 4-byte alignment and the project's immutable boot ranges"))?;
        let at = ir_index::GuestCodePc::resolve(
            &O32,
            ir_index::overlay::PcSelector {
                pc: raw.low_u64(),
                context: None,
            },
        )?
        .address();
        let pc = at.pc;
        if code_end(&code, at).is_none() {
            return Err(format!(
                "N64 action table entry {i} points to handler {pc:#x} outside admitted code; check the table and project code ranges"
            ));
        }
        p.handlers.push(pc);
    }
    let mut pending = p.handlers.clone();
    let mut attempted = BTreeSet::new();
    while let Some(pc) = pending.pop() {
        if !attempted.insert(pc) {
            continue;
        }
        if attempted.len() > 128 {
            return Err(format!(
                "transitive helper body budget (128) exhausted lifting {pc:#x}; narrow code or explicitly classify open calls"
            ));
        }
        let root = Address { pc, context: MIPS };
        let decode = |a| match code_end(&code, a) {
            Some(end) => rom.decode(a, Some(end)),
            None => Ok(None),
        };
        let mut d = project.discover(
            &[root],
            &O32,
            &spans,
            Limits {
                max_functions: 1,
                ..Limits::default()
            },
            decode,
            None,
        )?;
        let Some(body) = d.bodies.remove(&root) else {
            if p.handlers.contains(&pc) {
                return Err(format!(
                    "could not lift N64 action handler {pc:#x}; check the table entry and mapped code"
                ));
            }
            // Let machine classification report this open helper with its peers.
            continue;
        };
        for &(at, last) in body.admitted_windows() {
            let len = (last - at.pc + 1) as usize;
            let size = decoded.entry(at.pc).or_default();
            *size = (*size).max(len);
        }
        let f = ir_analysis::CanonicalBody::unwrap_parts(body).0;
        for b in &f.blocks {
            if let Term::Call {
                context: Operand::Imm(c),
                target: Operand::Imm(v),
                ..
            } = &b.term
                && c.low_u64() == u64::from(MIPS.0)
                && !assumed.contains(&v.low_u64())
                && code_end(
                    &code,
                    Address {
                        context: MIPS,
                        pc: v.low_u64(),
                    },
                )
                .is_some()
            {
                pending.push(v.low_u64());
            }
        }
        p.bodies.insert(pc, f);
    }
    p.immutable = spans
        .into_iter()
        .map(|(base, data)| (base, data.to_vec()))
        .collect();
    Ok(ProjectProgram {
        program: p,
        decoded,
    })
}
