//! Persistent subprocess for tools/diff_x86.py. All integers and bytes on the wire are hex.
//!
//! Request: budget entry stop flag-probe-PC (0 for none) RAM-base RFLAGS MXCSR
//!          RAX..R15 XMM0..XMM15 code RAM.
//! Replies: one line each for L0 and optimized IR, or one BAD line for an invalid request.
//! Success: RIP RFLAGS MXCSR probed-RFLAGS (or "-") RAX..R15 XMM0..XMM15 RAM executed-PCs.
use arch_common::{Lifter, Window};
use arch_common::registers::x86::{AF, CF, LONG, MXCSR, OF, PF, RIP, SF, ZF};
use arch_x86::{UNDEFINED_FLAGS, X86};
use ir_core::{
    ast::{Bits, Function, RegId, Width},
    provenance::Address,
};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};
use std::{
    collections::{HashMap, hash_map::Entry},
    io::{self, BufRead, Write},
};

const FLAGS: [(RegId, u32); 6] = [(CF, 0), (PF, 2), (AF, 4), (ZF, 6), (SF, 7), (OF, 11)];
const XMMS: std::ops::Range<u16> = 32..48;
const MAX_INSN_BYTES: usize = 15;

struct Env<'a> {
    code: &'a Ram,
    ram: Ram,
    pcs: Vec<u64>,
    probed_flags: Option<u64>,
}

impl MachineEnv for Env<'_> {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        if let Event::ReadInput(UNDEFINED_FLAGS, Width::B16) = event {
            // Choose one repeatable value for the nonarchitectural part of RFLAGS.
            return Ok(Some(Bits::from_u64(Width::B16, 0)));
        }
        if let Event::WriteReg(reg, value) = event {
            let slot = self
                .ram
                .regs
                .get_mut(&reg)
                .filter(|bits| bits.width() == value.width())
                .ok_or_else(|| format!("undefined or wrong-width register {}", reg.0))?;
            *slot = value.clone();
            return Ok(None);
        }
        if let Event::ReadMem(addr, access) = event
            && addr
                .checked_sub(self.code.base)
                .is_some_and(|offset| offset < self.code.bytes.len() as u64)
        {
            return self.code.load(addr, access).map(Some);
        }
        self.ram.event(event)
    }
}

struct Request {
    budget: u64,
    entry: u64,
    stop: u64,
    flag_probe: Option<u64>,
    code: Ram,
}

#[derive(Eq, Hash, PartialEq)]
struct Key {
    pc: u64,
    len: usize,
    bytes: [u8; MAX_INSN_BYTES],
}

struct Cached {
    l0: Function,
    optimized: Option<Result<Function, String>>,
}

type Cache = HashMap<Key, Cached>;

impl Request {
    fn replay(&self, cache: &mut Cache, ram: Ram, optimized: bool) -> Result<Env<'_>, String> {
        let mut env = Env {
            code: &self.code,
            ram,
            pcs: Vec::new(),
            probed_flags: None,
        };
        let mut pc = self.entry;
        for step in 0..=self.budget {
            if pc == self.stop {
                return Ok(env);
            }
            if step == self.budget {
                return Err(format!("instruction budget exhausted at {pc:#x}"));
            }
            if self.flag_probe == Some(pc) {
                if env.probed_flags.is_some() {
                    return Err(format!("flag probe executed more than once at {pc:#x}"));
                }
                env.probed_flags = Some(flags(&env));
            }
            let bytes = pc
                .checked_sub(self.entry)
                .and_then(|offset| usize::try_from(offset).ok())
                .and_then(|offset| self.code.bytes.get(offset..))
                .filter(|bytes| !bytes.is_empty())
                .ok_or_else(|| format!("fetch outside code image at {pc:#x}"))?;
            let bytes = &bytes[..bytes.len().min(MAX_INSN_BYTES)];
            let mut key = Key {
                pc,
                len: bytes.len(),
                bytes: [0; MAX_INSN_BYTES],
            };
            key.bytes[..key.len].copy_from_slice(bytes);
            let address = Address { pc, context: LONG };
            let at_pc = |err| format!("{pc:#x}: {err}");
            let cached = match cache.entry(key) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    let lifted = X86.lift(Window { address, bytes }).map_err(at_pc)?;
                    if lifted.len == 0 || lifted.len > bytes.len() {
                        return Err(format!("{pc:#x}: invalid lifted length {}", lifted.len));
                    }
                    entry.insert(Cached {
                        l0: lifted.function,
                        optimized: None,
                    })
                }
            };
            // RIP-relative literals depend on the guest address. Reuse an optimized
            // function only for the same address and same complete decode window.
            let function = if optimized {
                cached
                    .optimized
                    .get_or_insert_with(|| {
                        let mut f = ir_passes::canonical_body(&cached.l0, &ir_passes::CANONICAL)?;
                        ir_passes::saturate::saturate_with_packs(&mut f, &HashMap::new(),
                            ir_passes::saturate::RulePacks::for_x86())?;
                        ir_passes::simplify::simplify(&mut f)?;
                        ir_core::verify::verify(&f)?;
                        Ok(f)
                    })
                    .as_ref()
                    .map_err(|error| format!("{pc:#x}: {error}"))?
            } else {
                &cached.l0
            };
            let mut machine = Executable::new(function)
                .and_then(|executable| executable.start(&[]))
                .map_err(at_pc)?;
            env.pcs.push(pc);
            let exit = machine.run(&mut env, 1024).map_err(at_pc)?;
            match exit {
                Exit::IndirectJump(next) if next.context == LONG && next.pc == reg(&env, RIP) => {
                    pc = next.pc;
                }
                exit
                @ (Exit::IndirectJump(_) | Exit::Call(_) | Exit::Return(_) | Exit::Trap(_)) => {
                    return Err(format!(
                        "{pc:#x}: unexpected {exit:?}; RIP is {:#x}",
                        reg(&env, RIP)
                    ));
                }
            }
        }
        unreachable!()
    }
}

fn reg(env: &Env, id: RegId) -> u64 {
    env.ram.regs[&id].low_u64()
}

fn flags(env: &Env) -> u64 {
    FLAGS
        .into_iter()
        .fold(0, |acc, (id, bit)| acc | (reg(env, id) << bit))
}

fn reply(out: &mut impl Write, outcome: Result<Env, String>) -> io::Result<()> {
    let env = match outcome {
        Ok(env) => env,
        Err(error) => return writeln!(out, "ERR {}", error.escape_default()),
    };
    let flags = flags(&env);
    write!(
        out,
        "OK {:016x} {flags:04x} {:08x}",
        reg(&env, RIP),
        reg(&env, MXCSR)
    )?;
    match env.probed_flags {
        Some(value) => write!(out, " {value:04x}")?,
        None => write!(out, " -")?,
    }
    for id in 0..16 {
        write!(out, " {:016x}", reg(&env, RegId(id)))?;
    }
    for id in XMMS {
        let number = env.ram.regs[&RegId(id)]
            .as_biguint()
            .ok_or_else(|| io::Error::other("XMM register is not wide"))?;
        write!(out, " {number:032x}")?;
    }
    write!(out, " ")?;
    for byte in env.ram.bytes {
        write!(out, "{byte:02x}")?;
    }
    if env.pcs.is_empty() {
        write!(out, " -")?;
    }
    for pc in env.pcs {
        write!(out, " {pc:016x}")?;
    }
    writeln!(out)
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

fn parse(line: &str) -> Result<(Request, Ram), String> {
    let mut fields = line.split_whitespace();
    let mut next = || fields.next().ok_or("missing request field");
    let mut num = || u64::from_str_radix(next()?, 16).map_err(|_| "invalid hex integer");
    let budget = num()?;
    let entry = num()?;
    let stop = num()?;
    let flag_probe = num()?;
    let base = num()?;
    let flags = num()?;
    let mxcsr = num()?;
    if flags
        & !FLAGS
            .into_iter()
            .fold(0, |mask, (_, bit)| mask | (1 << bit))
        != 0
        || mxcsr > u64::from(u32::MAX)
    {
        return Err("invalid RFLAGS or MXCSR".into());
    }
    let mut ram = Ram {
        base,
        ..Ram::default()
    };
    ram.regs.insert(RIP, Bits::from_u64(Width::B64, entry));
    ram.regs.insert(MXCSR, Bits::from_u64(Width::B32, mxcsr));
    for (id, bit) in FLAGS {
        ram.regs.insert(id, Bits::from_u64(Width::B1, flags >> bit));
    }
    for id in 0..16 {
        ram.regs
            .insert(RegId(id), Bits::from_u64(Width::B64, num()?));
    }
    let wide = Width::new(128).ok_or("invalid XMM width")?;
    for id in XMMS {
        let n = u128::from_str_radix(next()?, 16).map_err(|_| "invalid XMM value")?;
        ram.regs
            .insert(RegId(id), Bits::from_le_bytes(wide, &n.to_le_bytes()));
    }
    let mut image = hex_bytes(next()?)?;
    if image.len() > 4096 || entry & 4095 != 0 {
        return Err("expected one aligned code page".into());
    }
    image.resize(4096, 0);
    let code = Ram {
        bytes: image,
        base: entry,
        ..Ram::default()
    };
    ram.bytes = hex_bytes(next()?)?;
    if fields.next().is_some() {
        return Err("extra request field".into());
    }
    Ok((
        Request {
            budget,
            entry,
            stop,
            flag_probe: (flag_probe != 0).then_some(flag_probe),
            code,
        },
        ram,
    ))
}

fn main() -> io::Result<()> {
    let mut cache = Cache::new();
    let mut out = io::BufWriter::new(io::stdout().lock());
    for line in io::stdin().lock().lines() {
        match parse(&line?) {
            Ok((request, ram)) => {
                reply(&mut out, request.replay(&mut cache, ram.clone(), false))?;
                reply(&mut out, request.replay(&mut cache, ram, true))?;
            }
            Err(error) => writeln!(out, "BAD {error}")?,
        }
        out.flush()?;
    }
    Ok(())
}
