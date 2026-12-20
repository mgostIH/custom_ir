//! Checked Emerald instruction windows and independent machine, dispatch, and type views.
use crate::ROM;
use arch_common::{Lifted, Lifter, Window};
use arch_common::abi::AAPCS;
use arch_common::registers::gba::THUMB;
use arch_gba::Gba;
use ir_core::{
    ast::*,
    provenance::{Address, Provenance},
    verify::verify,
};
use ir_passes::{
    canonical_body, cfg, fold_readonly_memory_with_sites,
    saturate::{SaturationStats, saturate_profiled},
    simplify::simplify,
};
use object::{Object, ObjectSection, ObjectSymbol};
use std::collections::BTreeMap;

mod fixture;

type Units = BTreeMap<Address, Lifted>;
const ROM_SIZE: usize = 0x0200_0000;
const SIGNATURE: u32 = 0x0801_2025;
const LITERAL_VALUES: [u32; 5] = [4088, SIGNATURE, 4084, 4086, 4092];

pub(crate) struct Image {
    pub rom: Vec<u8>,
    pub checksum: u64,
    pub checksum_end: u64,
    pub validator_symbol: u64,
    pub validator: u64,
    pub resume: u64,
    pub stop: u64,
    pub gptr: u64,
    /// Address of the r7 setup literal, then the five loads in the predicate.
    pub literals: [u64; 6],
    call: u64,
}

pub(crate) struct LinkedL0 {
    pub function: Function,
    pub provenance: Provenance,
}

pub(crate) struct Pipeline {
    pub checksum: Function,
    pub validator: Function,
    pub analysis_validator: Function,
    pub checksum_l0: LinkedL0,
    /// Predicate entry through the actual BL, preserving its original exit.
    pub validator_l0: LinkedL0,
    /// The remaining predicate windows, separately rooted at the BL continuation.
    pub resume_l0: LinkedL0,
    pub metrics: Metrics,
}

pub(crate) struct Metrics {
    pub checksum_windows: usize,
    pub validator_windows: usize,
    pub checksum_bytes: usize,
    pub validator_bytes: usize,
    pub checksum_rom_folds: usize,
    pub validator_rom_folds: usize,
    pub analysis_rom_folds: usize,
    pub checksum_egglog: SaturationStats,
    pub validator_egglog: SaturationStats,
    pub analysis_egglog: SaturationStats,
}

impl Image {
    pub(crate) fn fixture() -> Result<Self, String> {
        fixture::build()
    }

    pub(crate) fn real(elf: &[u8], rom: Vec<u8>) -> Result<Self, String> {
        let file = object::File::parse(elf).map_err(|e| format!("Emerald ELF: {e}"))?;
        if file.format() != object::BinaryFormat::Elf
            || file.kind() != object::ObjectKind::Executable
            || file.architecture() != object::Architecture::Arm
            || !file.is_little_endian()
        {
            return Err("expected a linked little-endian ARM ELF".into());
        }
        if rom.len() > ROM_SIZE {
            return Err("ROM exceeds the primary Game Pak window".into());
        }
        let (checksum, calc_bytes) = text_symbol(&file, "CalculateChecksum")?;
        let (validator_symbol, valid_bytes) = text_symbol(&file, "GetSaveValidStatus")?;
        let (flash_read, _) = text_symbol(&file, "ReadFlashSector")?;
        let (gptr, size, section) = symbol(&file, "gReadWriteSector", object::SymbolKind::Data)?;
        let section = file.section_by_index(section).map_err(|e| e.to_string())?;
        if size != 4
            || !gptr.is_multiple_of(4)
            || ![0x0200_0000..=0x0203_fffc, 0x0300_0000..=0x0300_7ffc]
                .iter()
                .any(|r| r.contains(&gptr))
            || gptr
                .checked_sub(section.address())
                .and_then(|offset| offset.checked_add(size))
                .is_none_or(|end| end > section.size())
        {
            return Err("gReadWriteSector is not a mapped RAM pointer cell".into());
        }

        let image = Self {
            rom,
            checksum,
            checksum_end: checksum + calc_bytes.len() as u64,
            validator_symbol,
            validator: validator_symbol + 0x26,
            call: validator_symbol + 0x44,
            resume: validator_symbol + 0x48,
            stop: validator_symbol + 0x6c,
            gptr,
            literals: [0x8c, 0x90, 0x94, 0x98, 0x9c, 0xa0].map(|off| validator_symbol + off),
        };
        image.check_real_layout(calc_bytes, valid_bytes, flash_read)?;
        Ok(image)
    }

    fn check_real_layout(&self, calc: &[u8], valid: &[u8], flash_read: u64) -> Result<(), String> {
        // agbcc's complete CalculateChecksum, through pop {r1}; bx r1. In particular
        // the two loop edges and halfword truncations are part of the checked layout.
        const CALC: [u16; 22] = [
            0xb510, 0x1c04, 0x0409, 0x2200, 0x2300, 0x0c89, 0x428a, 0xd206, 0xcc01, 0x1812, 0x1c58,
            0x0400, 0x0c03, 0x428b, 0xd3f8, 0x0c10, 0x1880, 0x0400, 0x0c00, 0xbc10, 0xbc02, 0x4708,
        ];
        expect_words("CalculateChecksum", self.checksum, calc, &CALC)?;
        match_rom(&self.rom, self.checksum, calc)?;

        let base = self.validator_symbol;
        let [cell, sig_off, sig, id, check, counter] = self.literals;
        let [flash_hi, flash_lo] = thumb_bl(base + 0x22, flash_read)?;
        let [calc_hi, calc_lo] = thumb_bl(self.call, self.checksum)?;
        // Check the preceding pointer setup and ReadFlashSector BL, two reject
        // edges to +0x6c, checksum call and continuation, and first-slot r8/r6 update.
        let code = [
            ldr_literal(base + 0x1a, 7, cell)?,
            0x0620,
            0x0e00,
            0x6839,
            flash_hi,
            flash_lo,
            0x683a,
            ldr_literal(base + 0x28, 1, sig_off)?,
            0x1850,
            0x6801,
            ldr_literal(base + 0x2e, 0, sig)?,
            0x4281,
            bne(base + 0x32, self.stop)?,
            0x2501,
            ldr_literal(base + 0x36, 3, id)?,
            0x18d0,
            0x8800,
            0x00c0,
            0x4450,
            0x8881,
            0x1c10,
            calc_hi,
            calc_lo,
            0x0400,
            0x0c02,
            0x6839,
            ldr_literal(base + 0x4e, 3, check)?,
            0x18c8,
            0x8800,
            0x4290,
            bne(base + 0x56, self.stop)?,
            ldr_literal(base + 0x58, 2, counter)?,
            0x1888,
            0x6800,
            0x4680,
            0x3b02,
            0x18c9,
            0x1c28,
            0x8809,
            0x4088,
            0x4306,
            0x1c60, // Stop boundary: the flash loop counter update is not lifted.
        ];
        let code_bytes = valid
            .get(0x1a..0x6e)
            .ok_or("truncated GetSaveValidStatus code")?;
        expect_words(
            "GetSaveValidStatus first-slot predicate",
            base + 0x1a,
            code_bytes,
            &code,
        )?;
        match_rom(&self.rom, base + 0x1a, code_bytes)?;

        for (addr, value) in self
            .literals
            .into_iter()
            .zip(std::iter::once(self.gptr as u32).chain(LITERAL_VALUES))
        {
            let off = (addr - base) as usize;
            let elf_word = valid
                .get(off..off + 4)
                .ok_or("truncated GetSaveValidStatus literal pool")?;
            if elf_word != value.to_le_bytes() {
                return Err(format!(
                    "unrecognized GetSaveValidStatus literal at {addr:#010x}"
                ));
            }
            match_rom(&self.rom, addr, elf_word)?;
        }
        Ok(())
    }

    pub(crate) fn pipeline(&self) -> Result<Pipeline, String> {
        let mut calc = self.lift(self.checksum, self.checksum_end)?;
        let mut predicate = self.lift(self.validator, self.stop)?;
        let call = predicate
            .get(&at(self.call))
            .and_then(|u| u.exits.direct_call())
            .ok_or("predicate checksum BL did not lift as a direct call")?;
        if call.block != BlockId(0)
            || call.target != at(self.checksum)
            || call.resume != at(self.resume)
        {
            return Err("predicate BL target or resume did not match the checked layout".into());
        }
        let checksum_windows = calc.len();
        let validator_windows = predicate.len();
        let checksum_l0 = linked_l0(self.checksum, &calc)?;
        let resume_l0 = linked_l0(self.resume, &predicate)?;
        let validator_l0 = linked_l0(self.validator, &predicate)?;

        // The raw ARMv4T BL reads the LR written by its prefix, which the
        // static window linker does not resolve. Guard both linked transfers
        // without changing their effects or the original machine exits.
        let bl_addr = at(self.call);
        let mut guarded_bl = predicate[&bl_addr].clone();
        guard_transfer(&mut guarded_bl, call.target)?;
        let original_bl = predicate
            .insert(bl_addr, guarded_bl)
            .ok_or("missing checksum BL")?;
        let bx = calc
            .get_mut(&at(self.checksum_end - 2))
            .ok_or("missing checksum BX")?;
        guard_transfer(bx, call.resume)?;
        predicate.append(&mut calc);
        let dispatch = cfg::link(at(self.validator), &predicate)?;
        predicate.retain(|address, _| (self.validator..self.stop).contains(&address.pc));
        predicate.insert(bl_addr, original_bl);
        let analysis = ir_analysis::view::link_calls(at(self.validator), predicate, &AAPCS)?;

        let (checksum, checksum_rom_folds, checksum_egglog) =
            self.finish(canonical_body(&checksum_l0.function, &ir_passes::CANONICAL)?)?;
        let (validator, validator_rom_folds, validator_egglog) =
            self.finish(canonical_body(&dispatch, &ir_passes::CANONICAL)?)?;
        let (analysis_validator, analysis_rom_folds, analysis_egglog) = self.finish(analysis)?;
        Ok(Pipeline {
            checksum,
            validator,
            analysis_validator,
            checksum_l0,
            validator_l0,
            resume_l0,
            metrics: Metrics {
                checksum_windows,
                validator_windows,
                checksum_bytes: (self.checksum_end - self.checksum) as usize,
                validator_bytes: (self.stop - self.validator) as usize,
                checksum_rom_folds,
                validator_rom_folds,
                analysis_rom_folds,
                checksum_egglog,
                validator_egglog,
                analysis_egglog,
            },
        })
    }

    fn lift(&self, start: u64, end: u64) -> Result<Units, String> {
        let count = end.checked_sub(start).ok_or("invalid Thumb region")? as usize;
        let mut bytes = rom_slice(&self.rom, start, count)?;
        let mut units = Units::new();
        let mut address = at(start);
        while !bytes.is_empty() {
            let unit = Gba
                .lift(Window { address, bytes })
                .map_err(|e| format!("lifting {:#010x}: {e}", address.pc))?;
            if unit
                .function
                .blocks
                .iter()
                .any(|b| matches!(b.term, Term::TrapExit(_)))
            {
                return Err(format!(
                    "unsupported Thumb instruction at {:#010x}",
                    address.pc
                ));
            }
            bytes = &bytes[unit.len..];
            let len = unit.len as u64;
            units.insert(address, unit);
            address.pc += len;
        }
        Ok(units)
    }

    fn finish(&self, l1: Function) -> Result<(Function, usize, SaturationStats), String> {
        let (mut folded, sites) = fold_readonly_memory_with_sites(&l1, &[(ROM, &self.rom)])?;
        let egglog = saturate_profiled(&mut folded)?;
        simplify(&mut folded)?;
        verify(&folded)?;
        Ok((folded, sites.len(), egglog))
    }
}

fn at(pc: u64) -> Address {
    Address { pc, context: THUMB }
}

fn linked_l0(pc: u64, units: &Units) -> Result<LinkedL0, String> {
    let (function, provenance) = cfg::link_with_provenance(at(pc), units)?;
    Ok(LinkedL0 {
        function,
        provenance,
    })
}

fn guard_transfer(unit: &mut Lifted, expected: Address) -> Result<(), String> {
    // The checked BL and BX are unconditional one-block windows. Keep their
    // register effects and branch on the actual lifted context and target.
    let [block] = unit.function.blocks.as_mut_slice() else {
        return Err("unexpected Thumb transfer control-flow layout".into());
    };
    let Term::IndirectJump { context, target } = &block.term else {
        return Err("Thumb transfer has no machine exit".into());
    };
    let mut next = block
        .insts
        .iter()
        .flat_map(|i| &i.results)
        .map(|b| b.id.0)
        .max()
        .unwrap_or(0)
        + 1;
    let mut emit = |op, args| {
        let id = ValueId(next);
        next += 1;
        block.insts.push(Inst {
            results: vec![Binding {
                id,
                width: Width::B1,
            }],
            op: Op::Binary(op),
            args,
        });
        Operand::Value(id)
    };
    let context_matches = emit(
        Binary::Eq,
        vec![context.clone(), word(expected.context.0.into())],
    );
    let target_matches = emit(Binary::Eq, vec![target.clone(), word(expected.pc)]);
    let cond = emit(Binary::And, vec![context_matches, target_matches]);
    let original = std::mem::replace(
        &mut block.term,
        Term::BranchIf {
            cond,
            yes: edge(1),
            no: edge(2),
        },
    );
    unit.function.blocks.extend([
        Block {
            params: vec![],
            insts: vec![],
            term: Term::IndirectJump {
                context: word(expected.context.0.into()),
                target: word(expected.pc),
            },
        },
        Block {
            params: vec![],
            insts: vec![],
            term: original,
        },
    ]);
    Ok(())
}

fn edge(id: u32) -> Edge {
    Edge {
        block: BlockId(id),
        args: vec![],
    }
}

fn word(value: u64) -> Operand {
    Operand::Imm(Bits::from_u64(Width::B32, value))
}

fn symbol(
    file: &object::File<'_>,
    name: &str,
    kind: object::SymbolKind,
) -> Result<(u64, u64, object::SectionIndex), String> {
    let mut entries = file
        .symbols()
        .filter(|s| s.is_definition() && s.name().ok() == Some(name));
    let s = entries
        .next()
        .ok_or_else(|| format!("missing Emerald ELF symbol {name}"))?;
    if entries.next().is_some() || s.kind() != kind {
        return Err(format!("ambiguous or wrong-kind Emerald ELF symbol {name}"));
    }
    let section = s
        .section_index()
        .ok_or_else(|| format!("no ELF section for {name}"))?;
    Ok((s.address(), s.size(), section))
}

fn text_symbol<'a>(file: &object::File<'a>, name: &str) -> Result<(u64, &'a [u8]), String> {
    let (value, size, index) = symbol(file, name, object::SymbolKind::Text)?;
    let addr = value & !1;
    if value & 1 == 0
        || !(ROM..ROM + ROM_SIZE as u64).contains(&addr)
        || size == 0
        || size > ROM + ROM_SIZE as u64 - addr
    {
        return Err(format!("ELF symbol {name} is not a Thumb function in ROM"));
    }
    let section = file.section_by_index(index).map_err(|e| e.to_string())?;
    if section.kind() != object::SectionKind::Text {
        return Err(format!("ELF symbol {name} is not in an executable section"));
    }
    let bytes = section
        .data_range(addr, size)
        .map_err(|e| e.to_string())?
        .ok_or_else(|| format!("ELF symbol {name} is outside its section"))?;
    Ok((addr, bytes))
}

fn rom_slice(rom: &[u8], addr: u64, len: usize) -> Result<&[u8], String> {
    addr.checked_sub(ROM)
        .and_then(|offset| usize::try_from(offset).ok())
        .and_then(|offset| rom.get(offset..))
        .and_then(|suffix| suffix.get(..len))
        .ok_or_else(|| format!("ROM does not contain {len} bytes at {addr:#010x}"))
}

fn match_rom(rom: &[u8], addr: u64, elf: &[u8]) -> Result<(), String> {
    if let Some(i) = rom_slice(rom, addr, elf.len())?
        .iter()
        .zip(elf)
        .position(|(r, e)| r != e)
    {
        return Err(format!(
            "ROM/ELF byte mismatch at {:#010x}",
            addr + i as u64
        ));
    }
    Ok(())
}

fn expect_words(name: &str, addr: u64, bytes: &[u8], words: &[u16]) -> Result<(), String> {
    if bytes.len() != 2 * words.len() {
        return Err(format!("unrecognized {name} length"));
    }
    if let Some(i) = bytes
        .as_chunks::<2>()
        .0
        .iter()
        .zip(words)
        .position(|(b, w)| *b != w.to_le_bytes())
    {
        return Err(format!(
            "unrecognized {name} instruction layout at {:#010x}",
            addr + 2 * i as u64
        ));
    }
    Ok(())
}

fn ldr_literal(pc: u64, rd: u16, address: u64) -> Result<u16, String> {
    let delta = address
        .checked_sub((pc + 4) & !3)
        .filter(|d| d % 4 == 0 && *d <= 1020)
        .ok_or("literal outside Thumb LDR displacement")?;
    Ok(0x4800 | (rd << 8) | ((delta / 4) as u16))
}

fn bne(pc: u64, target: u64) -> Result<u16, String> {
    let delta = target as i64 - (pc + 4) as i64;
    if !(-256..=254).contains(&delta) || delta % 2 != 0 {
        return Err("reject edge outside Thumb BNE displacement".into());
    }
    Ok(0xd100 | (((delta / 2) as u16) & 0x00ff))
}

fn thumb_bl(pc: u64, target: u64) -> Result<[u16; 2], String> {
    let delta = target as i64 - (pc + 4) as i64;
    if !(-0x40_0000..=0x3f_fffe).contains(&delta) || delta % 2 != 0 {
        return Err("callee outside ARMv4T Thumb BL displacement".into());
    }
    Ok([
        0xf000 | (((delta >> 12) as u16) & 0x07ff),
        0xf800 | (((delta >> 1) as u16) & 0x07ff),
    ])
}

#[cfg(test)]
mod tests {
    use super::*;
    use arch_common::registers::gba::ARM;
    use ir_eval::{Executable, Exit, memory::Ram};
    use std::collections::BTreeSet;

    #[test]
    fn fixture_l0_provenance_covers_only_instruction_halfwords() -> Result<(), String> {
        let image = Image::fixture()?;
        let calc = image.lift(image.checksum, image.checksum_end)?;
        let validator = image.lift(image.validator, image.stop)?;
        for (start, end, units) in [
            (image.checksum, image.checksum_end, &calc),
            (image.validator, image.resume, &validator),
            (image.resume, image.stop, &validator),
        ] {
            let linked = linked_l0(start, units)?;
            let mut observed = BTreeSet::new();
            for source in linked.provenance.values().flat_map(|bundle| bundle.iter()) {
                assert_eq!(source.address.context, THUMB);
                assert_eq!(
                    source.bytes.as_ref(),
                    rom_slice(&image.rom, source.address.pc, 2)?,
                );
                observed.insert(source.address.pc);
            }
            assert!(observed.into_iter().eq((start..end).step_by(2)));
        }
        Ok(())
    }

    #[test]
    fn bx_dispatch_checks_context_and_address_without_changing_the_machine_exit()
    -> Result<(), String> {
        let bx = at(ROM);
        let resume = at(ROM + 8);
        let mut transfer = Gba.lift(Window {
            address: bx,
            bytes: &[0x08, 0x47],
        })?;
        guard_transfer(&mut transfer, resume)?;
        let continuation = Gba.lift(Window {
            address: resume,
            bytes: &[0x01, 0x20],
        })?;
        let dispatch = cfg::link(
            bx,
            &BTreeMap::from([(bx, transfer), (resume, continuation)]),
        )?;
        let executable = Executable::new(&dispatch)?;
        for (r1, exit, continued) in [
            (resume.pc | 1, at(resume.pc + 2), true),
            ((resume.pc + 4) | 1, at(resume.pc + 4), false),
            (
                resume.pc,
                Address {
                    context: ARM,
                    ..resume
                },
                false,
            ),
        ] {
            let mut ram = Ram::default();
            ram.regs.insert(RegId(1), Bits::from_u64(Width::B32, r1));
            let mut machine = executable.start(&[])?;
            assert_eq!(machine.run(&mut ram, 100)?, Exit::IndirectJump(exit));
            assert_eq!(ram.regs.contains_key(&RegId(0)), continued);
        }
        Ok(())
    }
}
