use std::{
    collections::{BTreeMap, BTreeSet, VecDeque},
    path::Path,
};

use arch_common::registers::gba::{ARM, THUMB};
use arch_common::{Lifted, Lifter, Window};
use arch_gba::{Gba, checked_assume_aligned_loads};
use gba_image::{ExecutableRom, HEADER_END, OVERLAY_START, ROM, ROM_END, parse_elf};
use ir_analysis::view::ExecutableMap;
use ir_core::{
    ast::{
        Binary, Binding, Bits, Block, BlockId, ContextId, Edge, Function, Inst, Op, Operand, Term,
        ValueId, Width,
    },
    provenance::Address,
};
use ir_passes::cfg::{link, window_exits};

use super::Guest;

const MAX_DATA_BYTES: usize = 16 * 1024 * 1024;
// Thumb adds r0, #1; bx lr. The padding is outside the fixture's executed code.
pub const FIXTURE_ENTRY: u64 = HEADER_END;
const FIXTURE_ROM: [u8; (HEADER_END - ROM) as usize + 4] = {
    let mut image = [0; (HEADER_END - ROM) as usize + 4];
    let offset = (HEADER_END - ROM) as usize;
    image[offset] = 0x01;
    image[offset + 1] = 0x30;
    image[offset + 2] = 0x70;
    image[offset + 3] = 0x47;
    image
};

#[derive(Clone, Copy)]
pub enum ElfEntry<'a> {
    Symbol(&'a str),
    Address(ir_index::GuestSite),
}

fn read(path: &Path, limit: usize) -> Result<Vec<u8>, String> {
    ir_core::io::read_file(path, limit).map_err(|error| format!("{}: {error}", path.display()))
}

pub(super) fn read_elf(path: &Path) -> Result<Vec<u8>, String> {
    read(path, gba_image::MAX_ELF_BYTES)
}
pub(super) fn read_rom(path: &Path) -> Result<Vec<u8>, String> {
    read(path, gba_image::MAX_ROM_BYTES)
}
pub(super) fn read_data(path: &Path) -> Result<Vec<u8>, String> {
    read(path, MAX_DATA_BYTES)
}

pub(super) fn read_text(path: &Path) -> Result<String, String> {
    String::from_utf8(read_data(path)?).map_err(|error| format!("{}: {error}", path.display()))
}

pub(super) fn ir(path: &Path) -> Result<Function, String> {
    crate::standalone::load(path).map(|(f, _)| f)
}

pub(super) fn guest(source: Guest<'_>, aligned: bool, budget: usize) -> Result<Function, String> {
    match source {
        Guest::Ir(path) => ir(path),
        Guest::Elf {
            elf,
            rom,
            entry,
            mode,
        } => {
            let elf_bytes = read_elf(elf)?;
            let elf = parse_elf(&elf_bytes)?;
            let image = read_rom(rom)?;
            let cartridge = ExecutableRom::new(&elf, &image)?;
            let code = executable_map(&cartridge)?;
            elf_guest(&code, elf_entry(&cartridge, entry, mode)?, aligned, budget)
        }
        Guest::Raw { rom, entry } => raw_guest(&read_rom(rom)?, entry, aligned, budget),
        Guest::Fixture => raw_guest(
            &FIXTURE_ROM,
            ir_index::GuestCodePc::resolve(
                &arch_common::abi::AAPCS,
                ir_index::overlay::PcSelector {
                    pc: FIXTURE_ENTRY,
                    context: Some(THUMB.0),
                },
            )?,
            aligned,
            budget,
        ),
        Guest::StackElf { .. } => {
            Err("x86-64 ELF leaf receipt requires the stack-return verifier".into())
        }
        Guest::Pe { .. } => Err("PE32+ verification uses the original-program builder".into()),
        Guest::N64 { .. } => Err("N64 verification uses the original-program builder".into()),
    }
}

pub(super) fn executable_map<'rom>(
    cartridge: &ExecutableRom<'_, 'rom>,
) -> Result<ExecutableMap<'rom>, String> {
    ExecutableMap::new(cartridge.image_bytes(), cartridge.code_windows())
}

pub(super) fn elf_entry(
    cartridge: &ExecutableRom<'_, '_>,
    entry: ElfEntry<'_>,
    mode: Option<ContextId>,
) -> Result<Address, String> {
    let selection = match entry {
        ElfEntry::Symbol(name) => cartridge.select(&[name.to_owned()], &[], mode)?,
        ElfEntry::Address(at) => cartridge.select(&[], &[at.code().address().pc], mode)?,
    };
    Ok(selection.roots[0])
}

pub(super) fn elf_guest(
    code: &ExecutableMap<'_>,
    entry: Address,
    aligned: bool,
    budget: usize,
) -> Result<Function, String> {
    // ROM bytes here establish the executable image only. A data read, even an
    // ELF literal, is evaluated from the bytes declared in the interface contract.
    lift(entry, aligned, budget, |address, lifter| {
        code.decode(address, lifter)
    })
}

fn raw_windows<'a>(
    bytes: &'a [u8],
    entry: Address,
) -> Result<impl Fn(Address) -> Option<Window<'a>>, String> {
    if bytes.len() as u64 > ROM_END - ROM {
        return Err("ROM exceeds the primary Game Pak window".into());
    }
    let mode = entry.context;
    let window = move |address: Address| {
        let width = if mode == THUMB { 2 } else { 4 };
        if address.context != mode || !address.pc.is_multiple_of(width) {
            return None;
        }
        let offset = usize::try_from(address.pc.checked_sub(ROM)?).ok()?;
        let data = if address.pc == ROM && mode == ARM {
            bytes.get(..(OVERLAY_START - ROM) as usize)?
        } else if address.pc >= HEADER_END {
            bytes.get(offset..)?
        } else {
            return None;
        };
        (data.len() >= width as usize).then_some(Window {
            address,
            bytes: data,
        })
    };
    if window(entry).is_none() {
        return Err(format!(
            "entry {:#010x} is not file-backed raw ROM code for the selected mode",
            entry.pc
        ));
    }
    Ok(window)
}

pub(super) fn raw_program(
    guest: Guest<'_>,
    budget: usize,
) -> Result<ir_sat::receipt::Program, String> {
    let raw;
    let (bytes, entry) = match guest {
        Guest::Raw { rom, entry } => {
            raw = read_rom(rom)?;
            (raw.as_slice(), entry.address())
        }
        Guest::Fixture => (
            &FIXTURE_ROM[..],
            Address {
                context: THUMB,
                pc: FIXTURE_ENTRY,
            },
        ),
        Guest::Elf { .. }
        | Guest::StackElf { .. }
        | Guest::Pe { .. }
        | Guest::N64 { .. }
        | Guest::Ir(_) => {
            return Err("expected raw ROM".into());
        }
    };
    let window = raw_windows(bytes, entry)?;
    let sites = ir_workbench::claim::receipts::windows(entry, budget, Width::B32, |at| {
        window(at).map(|w| Gba.lift(w)).transpose()
    })?;
    let ranges = [ROM, HEADER_END].into_iter().filter_map(|pc| {
        let address = Address { pc, ..entry };
        window(address).map(|w| (address, pc + w.bytes.len() as u64))
    });
    ir_sat::receipt::Program::linked(
        ir_sat::receipt::MachineKind::GbaAapcs,
        &arch_common::abi::AAPCS,
        &Gba,
        ROM,
        bytes,
        entry,
        &sites,
    )?
    .restrict_code(ranges)
}

fn raw_guest(
    bytes: &[u8],
    entry: ir_index::GuestCodePc,
    aligned: bool,
    budget: usize,
) -> Result<Function, String> {
    let entry = entry.address();
    let window = raw_windows(bytes, entry)?;
    // A raw ROM has no independent code map: only direct same-mode exits found
    // while lifting the explicitly declared entry can admit another window.
    lift(entry, aligned, budget, |address, lifter| {
        window(address)
            .map(|window| lifter.lift(window))
            .transpose()
    })
}

fn lift(
    entry: Address,
    aligned: bool,
    budget: usize,
    mut decode: impl FnMut(Address, &dyn Lifter) -> Result<Option<Lifted>, String>,
) -> Result<Function, String> {
    let alternate = checked_assume_aligned_loads();
    let lifter: &dyn Lifter = if aligned { &alternate } else { &Gba };
    let mut seen = BTreeSet::from([entry]);
    let mut pending = VecDeque::from([entry]);
    let mut units = BTreeMap::new();
    let mut resumes = BTreeSet::new();
    let mut dynamic = Vec::new();
    while let Some(address) = pending.pop_front() {
        let Some(unit) =
            decode(address, lifter).map_err(|error| format!("lift at {address:?}: {error}"))?
        else {
            continue;
        };
        if units.len() == budget {
            return Err(format!(
                "lift window budget exhausted at {address:?} (limit {budget})"
            ));
        }
        let (_, exits) = window_exits(address, &unit)?;
        if let Some(call) = unit.exits.direct_call() {
            resumes.insert((call.target, call.resume));
            for destination in [call.target, call.resume] {
                if seen.insert(destination) {
                    pending.push_back(destination);
                }
            }
        }
        for &(_, target) in &exits {
            if seen.insert(target) {
                pending.push_back(target);
            }
        }
        dynamic.extend(
            unit.function
                .blocks
                .iter()
                .enumerate()
                .filter_map(|(i, block)| {
                    let id = BlockId(i as u32);
                    (matches!(block.term, Term::IndirectJump { .. })
                        && !exits.iter().any(|&(b, _)| b == id))
                    .then_some((address, i))
                }),
        );
        units.insert(address, unit);
    }
    let resumes: BTreeSet<_> = resumes
        .into_iter()
        .filter_map(|(target, resume)| {
            (units.contains_key(&target) && units.contains_key(&resume)).then_some(resume)
        })
        .collect();
    for (address, block) in dynamic {
        let direct = units[&address]
            .exits
            .direct_call()
            .filter(|call| call.block.0 as usize == block);
        // Thumb BL's suffix reads the architectural LR written by the prefix.
        // Pure SSA alone cannot see through that read; use the decoded call's
        // direct destination only as a guard against the computed transfer.
        if let Some(call) = direct {
            if units.contains_key(&call.target) {
                guard_targets(
                    &mut units
                        .get_mut(&address)
                        .expect("decoded call window")
                        .function,
                    block,
                    [call.target],
                );
            }
        } else if !resumes.is_empty() {
            guard_targets(
                &mut units
                    .get_mut(&address)
                    .expect("decoded exit window")
                    .function,
                block,
                resumes.iter().copied(),
            );
        }
    }
    link(entry, &units)
}

// These are machine destinations, not ABI return guesses: a taken direct BL has
// already updated the architectural LR and transferred to decoded callee code.
// Route an indirect transfer to a decoded continuation only when both actual
// operands equal the recorded address. The CPU has no separate call stack, and
// every other indirect target (including the outer exit) remains an actual exit.
fn guard_targets(f: &mut Function, block: usize, destinations: impl IntoIterator<Item = Address>) {
    let fallback = f.blocks[block].term.clone();
    let Term::IndirectJump { context, target } = &fallback else {
        unreachable!()
    };
    let mut next = f
        .params
        .iter()
        .chain(f.blocks.iter().flat_map(|b| {
            b.params
                .iter()
                .chain(b.insts.iter().flat_map(|i| &i.results))
        }))
        .map(|b| b.id.0)
        .max()
        .map_or(0, |id| id + 1);
    let mut here = block;
    for destination in destinations {
        let context_value =
            Operand::Imm(Bits::from_u64(Width::B32, u64::from(destination.context.0)));
        let target_value = Operand::Imm(Bits::from_u64(Width::B32, destination.pc));
        let bb = &mut f.blocks[here];
        let mut emit = |op, a, b| {
            let id = ValueId(next);
            next += 1;
            bb.insts.push(Inst {
                results: vec![Binding {
                    id,
                    width: Width::B1,
                }],
                op: Op::Binary(op),
                args: vec![a, b],
            });
            Operand::Value(id)
        };
        let same_context = emit(Binary::Eq, context.clone(), context_value.clone());
        let same_target = emit(Binary::Eq, target.clone(), target_value.clone());
        let cond = emit(Binary::And, same_context, same_target);
        let yes = f.blocks.len();
        let no = yes + 1;
        f.blocks[here].term = Term::BranchIf {
            cond,
            yes: Edge {
                block: BlockId(yes as u32),
                args: Vec::new(),
            },
            no: Edge {
                block: BlockId(no as u32),
                args: Vec::new(),
            },
        };
        f.blocks.push(Block {
            params: Vec::new(),
            insts: Vec::new(),
            term: Term::IndirectJump {
                context: context_value,
                target: target_value,
            },
        });
        f.blocks.push(Block {
            params: Vec::new(),
            insts: Vec::new(),
            term: fallback.clone(),
        });
        here = no;
    }
}
