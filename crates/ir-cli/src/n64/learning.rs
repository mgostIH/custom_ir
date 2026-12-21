use super::{boot_subranges, code_end, dossier, image};
use crate::learn::{Program, Table};
use arch_common::registers::mips::MIPS;
use arch_common::abi::O32;
use ir_analysis::{
    discover::Limits,
    project::{CodeRange, Project},
};
use ir_core::{
    ast::{Access, Endian, Operand, Term, Width},
    provenance::Address,
};
use ir_passes::ReadOnlyImage;
use std::{collections::BTreeSet, path::Path};

pub(crate) fn load(
    path: &Path,
    dir: &Path,
    table: &Table,
    assumed: &BTreeSet<u64>,
) -> Result<Program, String> {
    let rom = image::Image::read(path)?;
    let project = Project::load(dir)?;
    project.check_image(&dossier::sha1_hex(rom.sha1), "mips", "o32")?;
    if project.manifest.memory_contract() == Some(ir_core::memory::MemoryContract::PreciseFaults) {
        return Err("precise-faults project unsupported for learning".into());
    }
    let spans = boot_subranges(Some(&project), Some(&rom))?
        .ok_or("action table requires immutable-boot-ranges")?;
    let readonly = ReadOnlyImage::new(&spans)?;
    let span = rom.kernel_range();
    if project.manifest.code.is_empty() {
        return Err("explicit code envelopes required to follow table words".into());
    }
    let code = project.intersect_code(&[CodeRange {
        context: MIPS.0,
        start: span.start,
        end: span.end,
    }]);
    let mut p = Program::default();
    if !(1..=64).contains(&table.count) {
        return Err("action table count outside 1..64".into());
    }
    for i in 0..table.count {
        let at = table
            .address
            .checked_add(4 * i as u64)
            .ok_or("table wraps")?;
        let raw = readonly
            .read(
                at,
                Access {
                    width: Width::B32,
                    endian: Endian::Big,
                    align: 4,
                },
            )
            .ok_or_else(|| format!("table word at {at:#x} not admitted"))?;
        let at = ir_index::GuestCodePc::resolve(&O32, ir_index::overlay::PcSelector { pc: raw.low_u64(), context: None })?.address();
        let pc = at.pc;
        if code_end(&code, at).is_none() {
            return Err(format!("handler {pc:#x} outside admitted code"));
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
        let Some(f) = d.bodies.remove(&root).map(|body| ir_analysis::CanonicalBody::unwrap_parts(body).0) else {
            if p.handlers.contains(&pc) {
                return Err(format!("missing handler {pc:#x}"));
            }
            // Let machine classification report this open helper with its peers.
            continue;
        };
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
    Ok(p)
}
