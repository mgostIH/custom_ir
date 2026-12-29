//! Independent, deterministic checks over the original lifted bodies. Keep
//! temporal access violations separate from final byte and register equality.
use super::{
    Body, CheckError, EDGES, Error, Family, Fixture, Register, Result, Solver, X86Reg, proof,
};
use ir_core::ast::{Bits, Width};
use ir_eval::{Event, Executable, Exit, MachineEnv, memory::Ram};

const LEN: usize = 640;
const SP: usize = 56;
const S: usize = 237;
const TOKEN: u64 = 0x1234;

struct Host {
    ram: Ram,
    src: u64,
    dst: u64,
    n: u64,
    forbidden_read: bool,
    forbidden_write: bool,
}

impl MachineEnv for Host {
    fn event(&mut self, event: Event<'_>) -> Result<Option<Bits>, String> {
        if let Event::WriteMem(addr, access, _) | Event::ReadMem(addr, access) = event {
            for i in 0..u64::from(access.width.bits() / 8) {
                let a = addr.checked_add(i).ok_or("access wraps")?;
                if matches!(event, Event::WriteMem(..)) {
                    self.forbidden_write |= a.wrapping_sub(self.dst) >= self.n;
                } else {
                    self.forbidden_read |= a.wrapping_sub(self.src) >= self.n
                        && a.wrapping_sub(self.ram.base + SP as u64) >= 8;
                }
            }
        }
        self.ram.event(event)
    }
}

#[derive(Default, Debug, Eq, PartialEq)]
struct Difference {
    first_bad_byte: Option<usize>,
    forbidden_read: bool,
    forbidden_write: bool,
    returned: bool,
    df: bool,
}

fn execute(
    exec: &Executable<'_>,
    base: u64,
    src: usize,
    dst: usize,
    n: usize,
) -> Result<Difference> {
    let mut ram = Ram {
        base,
        bytes: (0..LEN).map(|i| (i * 73 + 19) as u8).collect(),
        ..Ram::default()
    };
    ram.bytes[SP..SP + 8].copy_from_slice(&TOKEN.to_le_bytes());
    let mut expected = ram.bytes.clone();
    expected.copy_within(src..src + n, dst);
    let (src, dst, n) = (base + src as u64, base + dst as u64, n as u64);
    let sp = base + SP as u64;
    for (r, value) in [
        (X86Reg::RSI, src),
        (X86Reg::RDI, dst),
        (X86Reg::RDX, n),
        (X86Reg::RSP, sp),
        (X86Reg::DF, 0),
        (X86Reg::XMM0, 0),
    ] {
        ram.regs.insert(
            r.id(),
            Bits::from_u64(r.width().ok_or("register width")?, value),
        );
    }
    let mut host = Host {
        ram,
        src,
        dst,
        n,
        forbidden_read: false,
        forbidden_write: false,
    };
    let Exit::IndirectJump(target) = exec.start(&[])?.run(&mut host, 100_000)? else {
        return Err("expected near RET".into());
    };
    assert_eq!(target.pc, TOKEN);
    assert_eq!(
        host.ram.regs[&X86Reg::RSP.id()],
        Bits::from_u64(Width::B64, sp + 8)
    );
    Ok(Difference {
        first_bad_byte: host
            .ram
            .bytes
            .iter()
            .zip(expected)
            .position(|(a, b)| *a != b),
        forbidden_read: host.forbidden_read,
        forbidden_write: host.forbidden_write,
        returned: host.ram.regs[&X86Reg::RAX.id()].low_u64() != dst,
        df: host.ram.regs[&X86Reg::DF.id()].low_u64() != 0,
    })
}

pub(super) fn geometry(body: &Body, family: Family) -> Result<usize> {
    let exec = Executable::new(body.function())?;
    let mut cases = 0;
    for n in [0usize, 1, 2, 7, 8, 15, 16, 17, 31, 32, 33, 63, 64, 65] {
        if family == Family::Vector && n != 16 {
            continue;
        }
        let last = S + n.saturating_sub(1);
        for (src, dst) in [
            (S, S),
            (S, S + 1),
            (S + 1, S),
            (S, last),
            (last, S),
            (S, S + n),
            (S + n, S),
            (S, S + 131),
            (S + 131, S),
        ] {
            assert_eq!(
                execute(&exec, 0x1000, src, dst, n)?,
                Difference::default(),
                "src={src} dst={dst} n={n}"
            );
            cases += 1;
        }
        if n == 0 {
            continue;
        }
        // Both canonical halves: the low exclusive end is noncanonical;
        // the high one wraps to zero. Never form either as an address.
        for end in [0x7fff_ffff_ffffu64, u64::MAX] {
            let base = end - (LEN as u64 - 1);
            let at = LEN - n;
            for (src, dst) in [(at, at - 1), (at - 1, at)] {
                assert_eq!(
                    execute(&exec, base, src, dst, n)?,
                    Difference::default(),
                    "end={end:#x} src={src} dst={dst} n={n}"
                );
                cases += 1;
            }
        }
    }
    Ok(cases)
}

pub(super) fn negatives(obj: &object::File<'_>) -> Result<()> {
    use Family::{Byte, Rep, Vector};
    let wrong_byte = |at| Difference {
        first_bad_byte: Some(at),
        ..Difference::default()
    };
    let forbidden = |at| Difference {
        forbidden_write: true,
        ..wrong_byte(at)
    };
    for (name, family, dst, n, clause, expected) in [
        (
            "wrong_direction",
            Byte,
            S + 1,
            17,
            "direction selection",
            wrong_byte(S + 2),
        ),
        (
            "store_first",
            Vector,
            S - 1,
            16,
            "loaded lane 0",
            wrong_byte(S - 1),
        ),
        (
            "wrong_lane",
            Vector,
            S - 1,
            16,
            "reads byte +15",
            Difference {
                forbidden_read: true,
                ..wrong_byte(S - 1)
            },
        ),
        (
            "wrong_decrement",
            Byte,
            S + 1,
            2,
            "copied range",
            wrong_byte(S + 2),
        ),
        (
            "extra_store",
            Byte,
            S + 1,
            17,
            "modifies byte +0",
            forbidden(S + 18),
        ),
        ("outside", Byte, S + 1, 17, "modifies byte +0", forbidden(S)),
        (
            "write_restore",
            Byte,
            S + 1,
            17,
            "modifies byte +0",
            Difference {
                forbidden_write: true,
                ..Difference::default()
            },
        ),
        (
            "wrong_return",
            Byte,
            S + 1,
            17,
            "return destination",
            Difference {
                returned: true,
                ..Difference::default()
            },
        ),
        (
            "leave_df",
            Rep,
            S + 1,
            17,
            "DF clear",
            Difference {
                df: true,
                ..Difference::default()
            },
        ),
        (
            "stack_write",
            Byte,
            S + 1,
            17,
            "modifies byte +0",
            forbidden(SP - 8),
        ),
    ] {
        let fixture = Fixture::lift(obj, name)?;
        let exec = Executable::new(fixture.body.function())?;
        let observed = execute(&exec, 0x1000, S, dst, n)?;
        assert_eq!(observed, expected, "{name}");
        let mut s = Solver::new();
        s.set_tick_limit(Some(super::TICKS));
        let (plan, mut domain) = proof(&mut s, &fixture, family)?;
        // Keep both cut directions inhabited. Safe, concrete machine
        // addresses expose permission failures rather than unrelated traps
        // at the boundary of the canonical address space.
        let entry = plan.entry();
        for (reg, value) in [
            (X86Reg::RSI, 0x1000 + S),
            (X86Reg::RSP, 0x1000 + SP),
            (X86Reg::RDX, n),
        ] {
            let at = s.bv_u64(value as u64, 64);
            let fixed = s.eq(entry.reg(reg.id())?, at);
            domain = s.and2(domain, fixed);
        }
        let to = entry.reg(X86Reg::RDI.id())?;
        let left = s.bv_u64((0x1000 + S - 1) as u64, 64);
        let right = s.bv_u64((0x1000 + S + 1) as u64, 64);
        let up = s.eq(to, left);
        let down = s.eq(to, right);
        let either = s.or2(up, down);
        domain = s.and2(domain, either);
        let error = plan
            .check(&mut s, domain, EDGES)
            .expect_err("mutant accepted");
        let CheckError::Kernel(Error::Diagnostic(d)) = error else {
            return Err(format!("{name}: expected refuted VC, got {error}").into());
        };
        assert_eq!(d.clause, clause, "{name}");
        if name == "wrong_decrement" {
            // The N=2 step from RCX=2 reaches RCX=0 without copying j=1.
            // Match the quantified VC witness to the concrete skipped lane.
            let index = d
                .index
                .as_deref()
                .and_then(|i| i.strip_prefix("0x"))
                .ok_or("missing copied-range witness")?;
            let j = usize::from_str_radix(index, 16)?;
            assert_eq!(observed.first_bad_byte, Some(dst + j));
        }
        println!(
            "{name}: rejected ({}); original body: {observed:?}",
            d.clause
        );
    }
    Ok(())
}
