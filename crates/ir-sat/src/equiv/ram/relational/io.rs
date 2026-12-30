//! Total SysV entry domain and guarded transfers. Domain predicates mention
//! only entry state; invalid accesses/returns are failed goals, never premises.
use super::*;
use crate::compare::{DisjointIoDomain, IoPlacement};
use arch_common::{abi::SYSV, registers::x86};

#[derive(Clone, Copy, Debug)]
pub(crate) struct Layout {
    pub domain: DisjointIoDomain,
    pub input: Term,
    pub length: Term,
    pub output: Term,
    pub sp: Term,
    pub return_pc: Term,
}

#[derive(Clone, Copy)]
struct Span {
    first: Term,
    last: Term,
}

impl Span {
    fn valid(self, s: &mut Terms) -> Term {
        let ordered = s.bvule(self.first, self.last);
        let canonical = canonical_interval(s, self.first, self.last);
        s.and2(ordered, canonical)
    }

    fn disjoint(self, s: &mut Terms, other: Self) -> Term {
        let before = s.bvult(self.last, other.first);
        let after = s.bvult(other.last, self.first);
        s.or2(before, after)
    }
}

fn contains(s: &mut Terms, base: Term, size: u64, address: Term, bytes: u64) -> Term {
    let Some(max) = size.checked_sub(bytes) else {
        return s.ff();
    };
    let offset = s.bvsub(address, base);
    let limit = s.bv_u64(max, 64);
    s.bvule(offset, limit)
}

impl Layout {
    fn stack(self, s: &mut Terms) -> Span {
        let frame = s.bv_u64(self.domain.stack_bytes(), 64);
        let seven = s.bv_u64(7, 64);
        Span {
            first: s.bvsub(self.sp, frame),
            last: s.bvadd(self.sp, seven),
        }
    }

    /// Empty input owns no byte, even when its cursor is inside another object.
    /// A continuation supplies remaining length, not necessarily entry length.
    pub(crate) fn guard(self, s: &mut Terms, images: impl Iterator<Item = (u64, u64)>) -> Term {
        let zero = s.bv_zero(64);
        let empty = s.eq(self.length, zero);
        let one = s.bv_u64(1, 64);
        let tail = s.bvsub(self.length, one);
        let input = Span {
            first: self.input,
            last: s.bvadd(self.input, tail),
        };
        let tail = s.bv_u64(u64::from(DisjointIoDomain::OUTPUT_CAPACITY) - 1, 64);
        let output = Span {
            first: self.output,
            last: s.bvadd(self.output, tail),
        };
        let stack = self.stack(s);
        let input_valid = input.valid(s);
        let input_out = input.disjoint(s, output);
        let input_stack = input.disjoint(s, stack);
        let occupied = s.and(&[input_valid, input_out, input_stack]);
        let input_ok = s.or2(empty, occupied);
        let output_ok = output.valid(s);
        let stack_ok = stack.valid(s);
        let separate = output.disjoint(s, stack);
        let eight = s.bv_u64(8, 64);
        let after = s.bvadd(self.sp, eight);
        let room = s.bvugt(after, self.sp);
        let aligned = s.aligned(after, 16);
        let token = canonical_interval(s, self.return_pc, self.return_pc);
        let mut valid = s.and(&[
            input_ok, output_ok, stack_ok, separate, room, aligned, token,
        ]);
        for (lo, hi) in images {
            let image = Span {
                first: s.bv_u64(lo, 64),
                last: s.bv_u64(hi, 64),
            };
            let outside = input.disjoint(s, image);
            let read = s.or2(empty, outside);
            let write = output.disjoint(s, image);
            let frame = stack.disjoint(s, image);
            valid = s.and(&[valid, read, write, frame]);
        }
        valid
    }

    /// Whole-transfer permissions, not just membership of the first byte.
    /// Each admitted object is itself nonwrapping and in one canonical half.
    pub(crate) fn permits(
        self,
        s: &mut Terms,
        address: Term,
        bytes: u64,
        write: bool,
        side: &Side<'_>,
    ) -> Term {
        let out = contains(
            s,
            self.output,
            DisjointIoDomain::OUTPUT_CAPACITY.into(),
            address,
            bytes,
        );
        let stack = self.stack(s);
        let frame = contains(
            s,
            stack.first,
            self.domain.stack_bytes() + if write { 0 } else { 8 },
            address,
            bytes,
        );
        if write {
            return s.or2(out, frame);
        }
        let count = s.bv_u64(bytes, 64);
        let enough = s.bvuge(self.length, count);
        let limit = s.bvsub(self.length, count);
        let offset = s.bvsub(address, self.input);
        let within = s.bvule(offset, limit);
        let input = s.and2(enough, within);
        let mut allowed = s.or(&[out, frame, input]);
        for (base, last) in side.ranges() {
            let start = s.bv_u64(base, 64);
            let image = contains(s, start, last - base + 1, address, bytes);
            allowed = s.or2(allowed, image);
        }
        allowed
    }

    pub(crate) fn returned(self, s: &mut Terms, sp: Term, context: Term, target: Term) -> Term {
        let mode = s.bv_u64(x86::LONG.0.into(), 32);
        let mode = s.eq(context, mode);
        let token = s.eq(target, self.return_pc);
        let eight = s.bv_u64(8, 64);
        let after = s.bvadd(self.sp, eight);
        let popped = s.eq(sp, after);
        s.and(&[mode, token, popped])
    }

    pub(crate) fn output_bytes(self, s: &mut Terms, memory: Term, count: u8) -> Vec<Term> {
        (0..count)
            .map(|i| {
                let i = s.bv_u64(i.into(), 64);
                let address = s.bvadd(self.output, i);
                s.select(memory, address)
            })
            .collect()
    }

    pub(super) fn suffix(self, s: &mut Terms, ptr: Term, n: Term) -> Term {
        let remaining = s.bvule(n, self.length);
        let consumed = s.bvsub(self.length, n);
        let expected = s.bvadd(self.input, consumed);
        let cursor = s.eq(ptr, expected);
        s.and2(remaining, cursor)
    }
}

// Only MXCSR[15:6] is callee-saved. Exception status is volatile.
const MXCSR_CONTROLS: u64 = 0xffc0;

pub(crate) fn preserved(reg: RegId) -> bool {
    (SYSV.callee_saved.contains(&reg) && reg != SYSV.stack_pointer)
        || matches!(reg, x86::DF | x86::MXCSR)
}

pub(crate) fn restored(s: &mut Terms, reg: RegId, before: Term, after: Term) -> Term {
    if reg != x86::MXCSR {
        return s.eq(before, after);
    }
    let mask = s.bv_u64(MXCSR_CONTROLS, 32);
    let before = s.bvand(before, mask);
    let after = s.bvand(after, mask);
    s.eq(before, after)
}

/// A fresh induction cut inherits only the bits checked on incoming edges.
pub(super) fn at_cut(s: &mut Terms, reg: RegId, entry: Term, fresh: Term) -> Term {
    if reg != x86::MXCSR {
        return entry;
    }
    let mask = s.bv_u64(MXCSR_CONTROLS, 32);
    let controls = s.bvand(entry, mask);
    let volatile = s.bvnot(mask);
    let other = s.bvand(fresh, volatile);
    s.bvor(controls, other)
}

pub(super) fn plan(
    fs: [&Function; 2],
    c: &Contract,
    domain: DisjointIoDomain,
    bank: &mut BTreeMap<RegId, Width>,
) -> Result<(), String> {
    if c.observe != Observe::Return
        || !c.registers.is_empty()
        || c.private_stack.is_some()
        || c.canonical_48
        || c.canonical_stack
        || !c.zero_extend.is_empty()
        || c.entry_stack_residue != 0
        || fs
            .iter()
            .any(|f| !f.params.is_empty() || !f.returns.is_empty())
    {
        return Err(
            "disjoint I/O requires unmodified register-machine entry and its own projection".into(),
        );
    }
    for side in &c.sides {
        side.validate_io()?;
    }
    for f in fs {
        for b in &f.blocks {
            if matches!(b.term, ast::Term::Call { .. })
                || b.insts.iter().any(|i| {
                    !i.op.is_total_pure()
                        && !matches!(
                            i.op,
                            Op::ReadReg(..)
                                | Op::WriteReg(..)
                                | Op::ReadMem(_)
                                | Op::WriteMem(_)
                                | Op::ReadInput(0, Width::B16)
                                | Op::Trap(_)
                        )
                })
            {
                return Err("unsupported disjoint I/O host effect or call".into());
            }
        }
    }
    if bank
        .iter()
        .any(|(&reg, &width)| x86::BANK.width(reg) != Some(width))
    {
        return Err("non-ABI register width in disjoint I/O".into());
    }
    for id in [
        domain.input_pointer(),
        domain.input_length(),
        domain.output_pointer(),
        domain.stack_pointer(),
        domain.observation().result,
    ] {
        bank.insert(id, Width::B64);
    }
    Ok(())
}

pub(super) fn admit(
    e: &mut Engine<'_>,
    c: &Contract,
    domain: DisjointIoDomain,
) -> Result<(), RamError> {
    if c.sides.iter().map(Side::span_count).sum::<usize>() > SEGMENT_WORK {
        return Err(RamFailure::DomainBudget.error("I/O disjointness work budget exhausted"));
    }
    let s = &mut e.s;
    let length = e.initial[&domain.input_length()];
    let min = s.bv_u64(domain.min_len(), 64);
    let mut valid = s.bvuge(length, min);
    if let Some(max) = domain.max_len() {
        let max = s.bv_u64(max, 64);
        let bounded = s.bvule(length, max);
        valid = s.and2(valid, bounded);
    }
    if let Some(&df) = e.initial.get(&x86::DF) {
        let clear = s.bv_zero(1);
        let forward = s.eq(df, clear);
        valid = s.and2(valid, forward);
    }
    // Distinct, disjoint locations in one arbitrary byte array model fully
    // independent initial stack contents. Each side can access only its own.
    let stacks = [
        e.initial[&domain.stack_pointer()],
        s.declare_bv("right_sp", 64),
    ];
    let pair = stacks.map(|sp| {
        let mut return_pc = s.select(e.memory, sp);
        for i in 1..8 {
            let offset = s.bv_u64(i, 64);
            let at = s.bvadd(sp, offset);
            let byte = s.select(e.memory, at);
            return_pc = s.concat(byte, return_pc);
        }
        let layout = Layout {
            domain,
            input: e.initial[&domain.input_pointer()],
            length,
            output: e.initial[&domain.output_pointer()],
            sp,
            return_pc,
        };
        let guard = layout.guard(s, c.sides.iter().flat_map(Side::ranges));
        valid = s.and2(valid, guard);
        layout
    });
    let [a, b] = pair.map(|layout| layout.stack(s));
    let separate = a.disjoint(s, b);
    e.domain = s.and(&[e.domain, valid, separate]);
    if solve(s, &[e.domain])?.is_none() {
        return Err(RamFailure::Contract.error("empty disjoint I/O domain"));
    }
    e.io = Some(pair);
    Ok(())
}

/// Valid returns alone count toward coverage. In particular two identical
/// faults, or two identically corrupted saved registers, cannot prove totality.
pub(super) fn project(e: &mut Engine<'_>, layout: Layout, out: &mut Summary) {
    let s = &mut e.s;
    let domain = layout.domain;
    let jump = s.bv_u64(JUMP, 2);
    let transfer = s.eq(out.kind, jump);
    let mut valid = s.and2(out.covered, transfer);
    let mut result = None;
    for ((&reg, &initial), &final_value) in e.initial.iter().zip(&out.registers) {
        if reg == domain.stack_pointer() {
            let returned = layout.returned(s, final_value, out.context, out.target);
            valid = s.and2(valid, returned);
        } else if preserved(reg) {
            let same = restored(s, reg, initial, final_value);
            valid = s.and2(valid, same);
        } else if reg == domain.observation().result {
            result = Some(final_value);
        }
    }
    for (present, _) in out.events.drain(..) {
        let silent = s.not(present);
        valid = s.and2(valid, silent);
    }
    out.covered = valid;
    out.registers.clear();
    out.registers.push(result.expect("planned result"));
    out.registers
        .extend(layout.output_bytes(s, out.memory, domain.observation().output_bytes));
    out.kind = jump;
    out.context = s.bv_zero(32);
    out.target = s.bv_zero(64);
    out.memory = e.memory;
}

#[derive(Clone, Copy)]
pub(in crate::equiv::ram) struct Concrete {
    pub domain: DisjointIoDomain,
    pub placement: IoPlacement,
    pub len: u64,
    pub side: usize,
}

impl Concrete {
    pub(in crate::equiv::ram) fn permits(
        self,
        address: u64,
        count: u64,
        write: bool,
        image: &Side<'_>,
    ) -> bool {
        let within = |base: u64, len: u64| {
            address
                .checked_sub(base)
                .is_some_and(|offset| count <= len && offset <= len - count)
        };
        let p = self.placement;
        let frame = self.domain.stack_bytes();
        within(p.output, DisjointIoDomain::OUTPUT_CAPACITY.into())
            || within(
                p.stack_pointer[self.side] - frame,
                frame + if write { 0 } else { 8 },
            )
            || (!write
                && (within(p.input, self.len)
                    || image
                        .ranges()
                        .any(|(base, last)| within(base, last - base + 1))))
    }

    pub(in crate::equiv::ram) fn check_return(
        self,
        exit: &Exit,
        initial: &BTreeMap<RegId, Bits>,
        host: &Host<'_>,
    ) -> Result<(), String> {
        let p = self.placement;
        let target = Address {
            context: x86::LONG,
            pc: p.return_pc[self.side],
        };
        if *exit != Exit::IndirectJump(target)
            || host.registers[&self.domain.stack_pointer()].low_u64()
                != p.stack_pointer[self.side] + 8
            || initial.iter().any(|(&reg, before)| {
                if reg == x86::MXCSR {
                    let after = host.registers[&reg].low_u64();
                    (before.low_u64() ^ after) & MXCSR_CONTROLS != 0
                } else {
                    preserved(reg) && host.registers.get(&reg) != Some(before)
                }
            })
            || !host.events.is_empty()
        {
            return Err("invalid ABI return, restoration or host effect".into());
        }
        Ok(())
    }
}
