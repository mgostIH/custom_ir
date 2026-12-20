//! Line-oriented subprocess for tools/diff_mips.py. All integers and bytes are hex.
//!
//! Request: entry stop RAM-base R0..R31 HI LO code RAM.
//! Reply per pipeline: OK status PC R0..R31 HI LO RAM bundle-PCs accesses (or ERR).
//! Access: bundle-index:kind:address:width:value. Bundle indices are zero-based.
use arch_common::{Lifter, Window};
use arch_common::registers::mips::{HI, LO, MIPS, PC};
use arch_mips::Vr4300;
use ir_analysis::value::optimize_with_rule_packs;
use ir_core::{
    ast::{Bits, Endian, Function, RegId, TrapReason, Width},
    provenance::Address,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use ir_passes::{MemoryContract};
use std::{
    collections::{BTreeMap, btree_map::Entry},
    io::{self, BufRead, Write},
};

const DATA_REGS: [RegId; 34] = {
    let mut regs = [RegId(0); 34];
    let mut i = 0;
    while i < 32 {
        regs[i] = RegId(i as u16);
        i += 1;
    }
    regs[32] = HI;
    regs[33] = LO;
    regs
};
const BUDGET: usize = 64;
const CONTRACT: MemoryContract = MemoryContract::PreciseFaults;

#[derive(Clone, Copy)]
enum Pipeline {
    L0,
    L1,
    Egglog,
}

struct Request {
    code: Vec<u8>,
    entry: u64,
    stop: u64,
    initial: Ram,
}

struct Env {
    ram: Ram,
    pcs: Vec<u64>,
    accesses: Vec<(usize, char, u64, u16, u64)>,
    trap: Option<TrapReason>,
}

impl MachineEnv for Env {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        if let Event::Trap(reason) = event {
            if self.trap.replace(reason).is_some() {
                return Err("multiple trap events".into());
            }
            return Ok(None);
        }
        if let Event::WriteReg(reg, value) = event
            && !self
                .ram
                .regs
                .get(&reg)
                .is_some_and(|bits| bits.width() == value.width())
        {
            return Err(format!("unexpected register write to {}", reg.0));
        }
        let result = self.ram.event(event)?;
        let (kind, addr, access, value) = match event {
            Event::ReadMem(addr, access) => (
                'r',
                addr,
                access,
                result.as_ref().ok_or("missing RAM read result")?,
            ),
            Event::WriteMem(addr, access, value) => ('w', addr, access, value),
            Event::ReadReg(..)
            | Event::WriteReg(..)
            | Event::ReadInput(..)
            | Event::Trap(..)
            | Event::Barrier(..)
            | Event::DeviceRead(..)
            | Event::DeviceWrite(..) => return Ok(result),
        };
        if access.width != Width::B8 && access.endian != Endian::Big {
            return Err(format!("non-big-endian access at {addr:#x}"));
        }
        let bundle = self
            .pcs
            .len()
            .checked_sub(1)
            .ok_or("memory access outside a bundle")?;
        self.accesses
            .push((bundle, kind, addr, access.width.bits() / 8, value.low_u64()));
        Ok(result)
    }
}

impl Env {
    fn reg(&self, id: RegId) -> u64 {
        self.ram.regs[&id].low_u64()
    }
}

impl Request {
    fn replay(
        &self,
        cache: &mut BTreeMap<u64, Function>,
        pipeline: Pipeline,
    ) -> Result<Env, String> {
        let mut env = Env {
            ram: self.initial.clone(),
            pcs: Vec::new(),
            accesses: Vec::new(),
            trap: None,
        };
        for step in 0..=BUDGET {
            let pc = env.reg(PC);
            if pc == self.stop {
                return Ok(env);
            }
            if step == BUDGET {
                return Err(format!("bundle budget exhausted at {pc:#x}"));
            }
            let at_pc = |err| format!("{pc:#x}: {err}");
            let l0 = match cache.entry(pc) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    let bytes = pc
                        .checked_sub(self.entry)
                        .and_then(|offset| usize::try_from(offset).ok())
                        .filter(|offset| offset.is_multiple_of(4))
                        .and_then(|offset| self.code.get(offset..))
                        .filter(|bytes| bytes.len() >= 4)
                        .ok_or_else(|| format!("invalid fetch at {pc:#x}"))?;
                    let address = Address { context: MIPS, pc };
                    let lifted = Vr4300.lift(Window { address, bytes }).map_err(at_pc)?;
                    if !matches!(lifted.len, 4 | 8) || lifted.len > bytes.len() {
                        return Err(format!("{pc:#x}: invalid lifted length {}", lifted.len));
                    }
                    entry.insert(lifted.function)
                }
            };
            let artifact;
            let function = match pipeline {
                Pipeline::L0 => l0,
                Pipeline::L1 => {
                    artifact = ir_passes::canonical_body(l0, &ir_passes::ObservationContract::canonical(CONTRACT, ir_passes::HostBus::GenericBus)).map_err(at_pc)?;
                    &artifact
                }
                Pipeline::Egglog => {
                    artifact = optimize_with_rule_packs(ir_passes::canonical_body(l0, &ir_passes::ObservationContract::canonical(CONTRACT, ir_passes::HostBus::GenericBus)).map_err(at_pc)?,
                        ir_passes::saturate::RulePacks::for_mips())
                        .map_err(at_pc)?;
                    &artifact
                }
            };
            let mut machine = Executable::new(function)
                .and_then(|executable| executable.start(&[]))
                .map_err(at_pc)?;
            env.pcs.push(pc);
            match machine.run(&mut env, 1024).map_err(at_pc)? {
                Exit::IndirectJump(next)
                    if env.trap.is_none() && next.context == MIPS && next.pc == env.reg(PC) => {}
                Exit::Trap(reason @ TrapReason::Arch(_)) if env.trap == Some(reason) => {
                    return Ok(env);
                }
                exit
                @ (Exit::IndirectJump(_) | Exit::Call(_) | Exit::Return(_) | Exit::Trap(_)) => {
                    return Err(format!("{pc:#x}: {exit:?}; PC is {:#x}", env.reg(PC)));
                }
            }
        }
        unreachable!()
    }
}

fn reply(out: &mut impl Write, outcome: Result<Env, String>) -> io::Result<()> {
    let env = match outcome {
        Ok(env) => env,
        Err(error) => return writeln!(out, "ERR {}", error.escape_default()),
    };
    if let Some(reason) = env.trap {
        write!(out, "OK {reason}")?;
    } else {
        write!(out, "OK -")?;
    }
    write!(out, " {:x}", env.reg(PC))?;
    for id in DATA_REGS {
        write!(out, " {:x}", env.reg(id))?;
    }
    write!(out, " ")?;
    for byte in env.ram.bytes {
        write!(out, "{byte:02x}")?;
    }
    write!(out, " ")?;
    for (i, pc) in env.pcs.iter().enumerate() {
        if i != 0 {
            write!(out, ",")?;
        }
        write!(out, "{pc:x}")?;
    }
    write!(out, " ")?;
    if env.accesses.is_empty() {
        write!(out, "-")?;
    }
    for (i, (bundle, kind, address, width, value)) in env.accesses.iter().enumerate() {
        if i != 0 {
            write!(out, ",")?;
        }
        write!(out, "{bundle:x}:{kind}:{address:x}:{width:x}:{value:x}")?;
    }
    writeln!(out)
}

fn hex_bytes(text: &str) -> Result<Vec<u8>, String> {
    if !text.len().is_multiple_of(2) || !text.is_ascii() {
        return Err("invalid hex byte string".into());
    }
    (0..text.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&text[i..i + 2], 16).map_err(|error| error.to_string()))
        .collect()
}

fn parse(line: &str) -> Result<Request, String> {
    let mut fields = line.split_whitespace();
    let mut next = || fields.next().ok_or("missing request field");
    let mut num = || u64::from_str_radix(next()?, 16).map_err(|_| "invalid hex integer");
    let entry = num()?;
    let stop = num()?;
    let mut initial = Ram {
        base: num()?,
        ..Ram::default()
    };
    initial.regs.insert(PC, Bits::from_u64(Width::B64, entry));
    for id in DATA_REGS {
        initial.regs.insert(id, Bits::from_u64(Width::B64, num()?));
    }
    let code = hex_bytes(next()?)?;
    initial.bytes = hex_bytes(next()?)?;
    if fields.next().is_some() {
        return Err("extra request field".into());
    }
    Ok(Request {
        code,
        entry,
        stop,
        initial,
    })
}

fn main() -> io::Result<()> {
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        match parse(&line?) {
            Ok(request) => {
                let mut cache = BTreeMap::new();
                for pipeline in [Pipeline::L0, Pipeline::L1, Pipeline::Egglog] {
                    reply(&mut out, request.replay(&mut cache, pipeline))?;
                }
            }
            Err(error) => writeln!(out, "BAD {error}")?,
        }
        out.flush()?;
    }
    Ok(())
}
