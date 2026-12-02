//! Line-oriented subprocess for tools/diff_gba.py; no instruction semantics here.
//!
//! Request: stop budget NZCV/T R0..R15 code-base code RAM-base RAM (hex).
//! Reply: OK/ERR NZCV/T R0..R15 RAM accesses [error]; one line in either direction.
//! `--fold-readonly` appends an executed literal-fold count before any error.
use arch_common::{Lifter, Window};
use arch_gba::{ARM, Gba, THUMB, bus::GbaBus, cpu::RegisterFile};
use ir_core::{
    ast::{Bits, Function, Op, Operand, RegId, Width},
    provenance::Address,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use ir_passes::{
    MemoryContract, canonicalize_with_contract, fold_readonly_memory, optimize_with_contract,
};
use std::io::{self, BufRead, Write};

const T_BIT: u32 = 1 << 5;
const FLAGS: u32 = 0xf000_0000 | T_BIT;
const SYSTEM_MODE: u32 = 0x1f;

#[derive(Clone, Copy)]
enum Pipeline {
    L0,
    L1,
    Egglog,
    FoldReadonly,
}

type AccessRecord = (char, u64, u16, u64);

struct Env {
    regs: RegisterFile,
    ram: Ram,
    code: Ram,
    accesses: Vec<AccessRecord>,
    folded_reads: usize,
}

impl MachineEnv for &mut Env {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        let in_code = |address: u64| {
            address
                .checked_sub(self.code.base)
                .is_some_and(|offset| offset < self.code.bytes.len() as u64)
        };
        match event {
            Event::ReadMem(address, access) => {
                let result = if in_code(address) {
                    self.code.load(address, access).map(Some)
                } else {
                    self.ram.event(event)
                }?;
                let value = result.as_ref().ok_or("memory read returned no value")?;
                self.accesses
                    .push(('r', address, access.width.bits() / 8, value.low_u64()));
                Ok(result)
            }
            Event::WriteMem(address, access, value) => {
                if in_code(address) {
                    return Err(format!("write to read-only code at {address:#x}"));
                }
                let result = self.ram.event(event)?;
                self.accesses
                    .push(('w', address, access.width.bits() / 8, value.low_u64()));
                Ok(result)
            }
            Event::ReadReg(id, _) => self.regs.read(id).map(Some),
            Event::WriteReg(id, value) => self.regs.write(id, value).map(|()| None),
            Event::Trap(..)
            | Event::Barrier(..)
            | Event::ReadInput(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => self.ram.event(event),
        }
    }
}

impl Env {
    fn gpr(&self, id: u16) -> u64 {
        self.regs.read(RegId(id)).expect("known GPR").low_u64()
    }

    fn address(&self) -> Address {
        Address {
            pc: self.gpr(15),
            context: if self.regs.cpsr() & T_BIT == 0 {
                ARM
            } else {
                THUMB
            },
        }
    }

    fn readonly_rom(&self) -> Option<(u64, &[u8])> {
        let start = self.code.base;
        let end = start.checked_add(self.code.bytes.len() as u64)?;
        // Only the primary Game Pak ROM window, not the EEPROM or save windows.
        // Decline spans that overlap the cartridge GPIO registers.
        ((0x0800_0000..0x0a00_0000).contains(&start)
            && end <= 0x0a00_0000
            && (end <= 0x0800_00c4 || start >= 0x0800_00ca))
            .then_some((start, self.code.bytes.as_slice()))
    }

    fn replay(&mut self, stop: u64, budget: u32, pipeline: Pipeline) -> Result<(), String> {
        // Error replies include the architectural state at the faulting memory access.
        let contract = MemoryContract::PreciseFaults;
        let mut functions = std::collections::BTreeMap::new();
        for step in 0..=budget {
            let address = self.address();
            if address.pc == stop {
                return Ok(());
            }
            if step == budget {
                return Err(format!("instruction budget exhausted at {address:?}"));
            }
            let bytes = address
                .pc
                .checked_sub(self.code.base)
                .and_then(|offset| usize::try_from(offset).ok())
                .and_then(|offset| self.code.bytes.get(offset..))
                .filter(|bytes| !bytes.is_empty())
                .ok_or_else(|| format!("fetch outside code image at {address:?}"))?;
            // Unicorn translates Thumb BL halves separately across a 4-KiB guest page.
            let bytes = if address.context == THUMB && address.pc & 0xfff == 0xffe {
                &bytes[..bytes.len().min(2)]
            } else {
                bytes
            };
            let failed_at = |error| format!("{address:?}: {error}");
            // Code is immutable for one request. Reuse lifted functions on real loop backedges.
            let (function, folded_literals) = match functions.entry(address) {
                std::collections::btree_map::Entry::Occupied(e) => e.into_mut(),
                std::collections::btree_map::Entry::Vacant(e) => {
                    let f = Gba
                        .lift(Window { address, bytes })
                        .map_err(failed_at)?
                        .function;
                    e.insert(match pipeline {
                        Pipeline::L0 => (f, Vec::new()),
                        Pipeline::L1 | Pipeline::FoldReadonly => {
                            let l1 = canonicalize_with_contract(&f, contract).map_err(failed_at)?;
                            if matches!(pipeline, Pipeline::FoldReadonly) {
                                let rom = self.readonly_rom();
                                let folded = fold_readonly_memory(&l1, rom.as_slice())
                                    .map_err(failed_at)?;
                                let literals = folded_literal_writes(&l1, &folded);
                                (folded, literals)
                            } else {
                                (l1, Vec::new())
                            }
                        }
                        Pipeline::Egglog => (
                            optimize_with_contract(&f, contract).map_err(failed_at)?,
                            Vec::new(),
                        ),
                    })
                }
            };
            let access_start = self.accesses.len();
            let machine = Executable::new(function).and_then(|code| code.start(&[]));
            let mut bus = GbaBus { inner: &mut *self };
            let exit = machine.and_then(|mut machine| machine.run(&mut bus, 1024));
            if !folded_literals.is_empty() {
                self.folded_reads += self.accesses[access_start..]
                    .iter()
                    .filter(|access| folded_literals.contains(access))
                    .count();
            }
            match exit.map_err(failed_at)? {
                Exit::IndirectJump(next) if next == self.address() => {}
                exit
                @ (Exit::IndirectJump(_) | Exit::Call(_) | Exit::Return(_) | Exit::Trap(_)) => {
                    return Err(format!(
                        "{address:?}: unexpected exit {exit:?}; PC/T are {:?}",
                        self.address()
                    ));
                }
            }
        }
        unreachable!()
    }

    fn respond(
        &self,
        out: &mut impl Write,
        result: Result<(), String>,
        pipeline: Pipeline,
    ) -> io::Result<()> {
        let flags = self.regs.cpsr() & FLAGS;
        write!(
            out,
            "{} {flags:08x}",
            if result.is_ok() { "OK" } else { "ERR" }
        )?;
        for reg in 0..16 {
            write!(out, " {:08x}", self.gpr(reg))?;
        }
        write!(out, " ")?;
        for byte in &self.ram.bytes {
            write!(out, "{byte:02x}")?;
        }
        write!(out, " ")?;
        if self.accesses.is_empty() {
            write!(out, "-")?;
        }
        for (index, (kind, addr, width, value)) in self.accesses.iter().enumerate() {
            if index != 0 {
                write!(out, ",")?;
            }
            write!(out, "{kind}{addr:08x}:{width}:{value:x}")?;
        }
        if matches!(pipeline, Pipeline::FoldReadonly) {
            write!(out, " {}", self.folded_reads)?;
        }
        if let Err(error) = result {
            write!(out, " {}", error.escape_default())?;
        }
        writeln!(out)
    }
}

/// Evidence for the literal-load fixtures: the original memory event survives,
/// but a register write consuming its result now consumes the literal instead.
fn folded_literal_writes(l1: &Function, folded: &Function) -> Vec<AccessRecord> {
    let before = l1.blocks.iter().flat_map(|block| &block.insts);
    let after = || folded.blocks.iter().flat_map(|block| &block.insts);
    before
        .clone()
        .filter_map(|read| {
            let (Op::ReadMem(access), [Operand::Imm(address)], [result]) =
                (&read.op, read.args.as_slice(), read.results.as_slice())
            else {
                return None;
            };
            if !after().any(|inst| inst == read) {
                return None;
            }
            before.clone().find_map(|write| {
                if !matches!(write.op, Op::WriteReg(..))
                    || write.args.as_slice() != [Operand::Value(result.id)]
                {
                    return None;
                }
                after().find_map(|inst| {
                    let [Operand::Imm(value)] = inst.args.as_slice() else {
                        return None;
                    };
                    (inst.op == write.op).then(|| {
                        ('r', address.low_u64(), access.width.bits() / 8, value.low_u64())
                    })
                })
            })
        })
        .collect()
}

fn parse(line: &str) -> Result<(Env, u64, u32), String> {
    let mut fields = line.split_whitespace();
    let mut next = || fields.next().ok_or("missing request field");
    let mut num = || u32::from_str_radix(next()?, 16).map_err(|_| "invalid hex integer");
    let stop = u64::from(num()?);
    let budget = num()?;
    let mut regs = RegisterFile::new((num()? & FLAGS) | SYSTEM_MODE)?;
    for id in 0..16 {
        regs.write(RegId(id), &Bits::from_u64(Width::B32, u64::from(num()?)))?;
    }
    let code_base = u64::from(num()?);
    let code_bytes = hex_bytes(next()?)?;
    let ram = Ram {
        base: u64::from(u32::from_str_radix(next()?, 16).map_err(|_| "invalid RAM base")?),
        bytes: hex_bytes(next()?)?,
        ..Ram::default()
    };
    if fields.next().is_some() {
        return Err("extra request field".into());
    }
    let code = Ram {
        base: code_base,
        bytes: code_bytes,
        ..Ram::default()
    };
    Ok((
        Env {
            regs,
            ram,
            code,
            accesses: Vec::new(),
            folded_reads: 0,
        },
        stop,
        budget,
    ))
}

fn hex_bytes(text: &str) -> Result<Vec<u8>, String> {
    if !text.len().is_multiple_of(2) || !text.is_ascii() {
        return Err("invalid hex byte string".into());
    }
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).map_err(|e| e.to_string()))
        .collect()
}

fn main() -> io::Result<()> {
    let pipeline = match std::env::args().skip(1).collect::<Vec<_>>().as_slice() {
        [] => Pipeline::L0,
        [arg] if arg == "--l1" => Pipeline::L1,
        [arg] if arg == "--egglog" => Pipeline::Egglog,
        [arg] if arg == "--fold-readonly" => Pipeline::FoldReadonly,
        _ => return Err(io::Error::other("usage: gba_runner [--l1|--egglog|--fold-readonly]")),
    };
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        match parse(&line?) {
            Ok((mut env, stop, budget)) => {
                let result = env.replay(stop, budget, pipeline);
                env.respond(&mut out, result, pipeline)?;
            }
            Err(error) => writeln!(out, "BAD {error}")?,
        }
        out.flush()?;
    }
    Ok(())
}
