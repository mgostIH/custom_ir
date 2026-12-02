use crate::build::{Builder, Val, word};
use ir_core::ast::{Access, Binary, Endian, Op, Width};
use unarm::{
    AddrLdrStr, AddrLdrStrPost, AddrMiscLoad, Ins, LdmStmMode, LdrStrOffset, MiscLoadOffset, Reg,
    RegList, ShiftOp,
};

// The instruction families are dispatched separately; all other families belong to their own lifters.
#[allow(clippy::wildcard_enum_match_arm)]
pub(crate) fn lift(b: &mut Builder, ins: &Ins) -> bool {
    match *ins {
        Ins::Ldr { rd, addr, .. } => single(b, true, Data::Word, rd, addr.into()),
        Ins::Ldrb { rd, addr, .. } => single(b, true, Data::Byte, rd, addr.into()),
        Ins::Ldrh { rd, addr, .. } => single(b, true, Data::Half, rd, addr.into()),
        Ins::Ldrsb { rd, addr, .. } => single(b, true, Data::SignedByte, rd, addr.into()),
        Ins::Ldrsh { rd, addr, .. } => single(b, true, Data::SignedHalf, rd, addr.into()),
        Ins::Str { rd, addr, .. } => single(b, false, Data::Word, rd, addr.into()),
        Ins::Strb { rd, addr, .. } => single(b, false, Data::Byte, rd, addr.into()),
        Ins::Strh { rd, addr, .. } => single(b, false, Data::Half, rd, addr.into()),
        // Translation forms drive the bus with unprivileged access. L0 has no such access attribute.
        Ins::Ldrt { .. } | Ins::Ldrbt { .. } | Ins::Strt { .. } | Ins::Strbt { .. } => {
            b.unimplemented()
        }
        Ins::Ldm {
            mode,
            rn,
            writeback,
            regs,
            user_mode,
            ..
        }
        | Ins::Stm {
            mode,
            rn,
            writeback,
            regs,
            user_mode,
            ..
        } => {
            multiple(
                b,
                matches!(ins, Ins::Ldm { .. }),
                mode,
                rn,
                writeback,
                regs,
                user_mode,
            );
        }
        // ARM aliases are disabled in the decoder. In Thumb these are always block transfers.
        Ins::Pop { regs, .. } => multiple(b, true, LdmStmMode::Ia, Reg::Sp, true, regs, false),
        Ins::Push { regs, .. } => multiple(b, false, LdmStmMode::Db, Reg::Sp, true, regs, false),
        Ins::Swp { rd, rd2, rn, .. } => swap(b, Data::Word, rd, rd2, rn),
        Ins::Swpb { rd, rd2, rn, .. } => swap(b, Data::Byte, rd, rd2, rn),
        Ins::Illegal => return empty_list(b),
        _ => return false,
    }
    true
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Data {
    Word,
    Byte,
    Half,
    SignedByte,
    SignedHalf,
}

impl Data {
    fn width(self) -> Width {
        match self {
            Self::Word => Width::B32,
            Self::Byte | Self::SignedByte => Width::B8,
            Self::Half | Self::SignedHalf => Width::B16,
        }
    }
}

struct Index {
    rn: Reg,
    offset: LdrStrOffset,
    pre: bool,
    writeback: bool,
}

impl From<AddrLdrStr> for Index {
    fn from(addr: AddrLdrStr) -> Self {
        match addr {
            AddrLdrStr::Pre {
                rn,
                offset,
                writeback,
            } => Self {
                rn,
                offset,
                pre: true,
                writeback,
            },
            AddrLdrStr::Post(AddrLdrStrPost { rn, offset }) => Self {
                rn,
                offset,
                pre: false,
                writeback: true,
            },
        }
    }
}

impl From<AddrMiscLoad> for Index {
    fn from(addr: AddrMiscLoad) -> Self {
        let (rn, offset, pre, writeback) = match addr {
            AddrMiscLoad::Pre {
                rn,
                offset,
                writeback,
            } => (rn, offset, true, writeback),
            AddrMiscLoad::Post { rn, offset } => (rn, offset, false, true),
        };
        let offset = match offset {
            MiscLoadOffset::Imm(n) => LdrStrOffset::Imm(n),
            MiscLoadOffset::Reg { rm, subtract } => LdrStrOffset::Reg {
                rm,
                subtract,
                shift_op: ShiftOp::Lsl,
                imm: 0,
            },
        };
        Self {
            rn,
            offset,
            pre,
            writeback,
        }
    }
}

fn single(b: &mut Builder, load: bool, data: Data, rd: Reg, index: Index) {
    let rn = index.rn;
    if matches!(index.offset, LdrStrOffset::Reg { rm, .. } if rm == Reg::Pc || (index.writeback && rm == rn))
        || (index.writeback && (rn == Reg::Pc || rn == rd))
        || (load && rd == Reg::Pc && data != Data::Word)
    {
        b.unimplemented();
        return;
    }

    let base = if b.thumb && rn == Reg::Pc {
        // A Thumb literal uses Align(PC+4, 4), not the ordinary pipeline PC value.
        word(b.pc.wrapping_add(4) & !3)
    } else {
        b.read(rn)
    };
    let updated = match index.offset {
        LdrStrOffset::Imm(n) => add(b, base, n as u32),
        LdrStrOffset::Reg {
            rm,
            subtract,
            shift_op,
            imm,
        } => {
            let value = if rm == rn { base } else { b.read(rm) };
            let (offset, _) = b.shift_imm(shift_op, value, imm, false);
            b.bin(
                if subtract { Binary::Sub } else { Binary::Add },
                base,
                offset,
            )
        }
    };
    let address = if index.pre { updated } else { base };
    if load {
        let value = read(b, address, data);
        if index.writeback {
            b.write(rn, updated);
        }
        b.write(rd, value);
    } else {
        let value = if rn == rd && rn != Reg::Pc {
            base
        } else {
            store_reg(b, rd)
        };
        store(b, address, data.width(), value);
        if index.writeback {
            b.write(rn, updated);
        }
    }
}

fn add(b: &mut Builder, base: Val, offset: u32) -> Val {
    match base {
        Val::Lit(_, n) => word((n as u32).wrapping_add(offset)),
        Val::Ssa(_) if offset == 0 => base,
        Val::Ssa(_) => b.bin(Binary::Add, base, word(offset)),
    }
}

fn access(width: Width) -> Access {
    Access {
        width,
        endian: Endian::Little,
        align: width.bits() / 8,
    }
}

fn align_down(b: &mut Builder, addr: Val, mask: u32) -> Val {
    match addr {
        Val::Lit(_, n) => word(n as u32 & !mask),
        Val::Ssa(_) => b.bin(Binary::And, addr, word(!mask)),
    }
}

fn read_mem(b: &mut Builder, address: Val, width: Width) -> Val {
    b.emit(Op::ReadMem(access(width)), width, &[address])
}

// Game Pak save has an 8-bit bus, including its 0x0F mirror. Alignment is applied by the
// destination, not before region selection: the save chip sees the original low address bits.
fn bus_arms<const K: usize>(
    b: &mut Builder,
    address: Val,
    widths: [Width; K],
    save: impl FnOnce(&mut Builder) -> [Val; K],
    normal: impl FnOnce(&mut Builder) -> [Val; K],
) -> [Val; K] {
    if let Val::Lit(_, n) = address {
        return if crate::bus::region(n as u32) == crate::bus::Region::GamePakSave {
            save(b)
        } else {
            normal(b)
        };
    }
    let window = b.bin(Binary::And, address, word(0xfe00_0000));
    let is_save = b.bin(Binary::Eq, window, word(0x0e00_0000));
    b.fork(is_save, widths, save, normal)
}

fn bus_read(b: &mut Builder, address: Val, width: Width) -> Val {
    if width == Width::B8 {
        return read_mem(b, address, width);
    }
    let [v] = bus_arms(
        b,
        address,
        [width],
        |b| {
            let byte = read_mem(b, address, Width::B8);
            let byte = b.emit(Op::ZExt(width), width, &[byte]);
            let repeated = if width == Width::B16 {
                0x101
            } else {
                0x0101_0101
            };
            [b.bin(Binary::Mul, byte, crate::build::lit(width, repeated))]
        },
        |b| {
            let aligned = align_down(b, address, u32::from(width.bits() / 8 - 1));
            [read_mem(b, aligned, width)]
        },
    );
    v
}

fn extend(b: &mut Builder, value: Val, signed: bool) -> Val {
    let width = Width::B32;
    b.emit(
        if signed {
            Op::SExt(width)
        } else {
            Op::ZExt(width)
        },
        width,
        &[value],
    )
}

fn read(b: &mut Builder, address: Val, data: Data) -> Val {
    let width = data.width();
    match data {
        Data::Byte | Data::SignedByte => {
            let value = read_mem(b, address, width);
            extend(b, value, data == Data::SignedByte)
        }
        Data::SignedHalf => {
            // Exactly one bus read: GBA LDRSH at an odd address behaves as LDRSB.
            let signed_read = |b: &mut Builder, width| {
                let value = bus_read(b, address, width);
                extend(b, value, true)
            };
            match address {
                Val::Lit(_, n) => signed_read(b, if n & 1 == 0 { Width::B16 } else { Width::B8 }),
                Val::Ssa(_) => {
                    let odd = b.bit(address, 0);
                    b.choose(
                        odd,
                        Width::B32,
                        |b| signed_read(b, Width::B8),
                        |b| signed_read(b, Width::B16),
                    )
                }
            }
        }
        Data::Word | Data::Half => read_rotated(b, address, width),
    }
}

// LDR and LDRH rotate a zero-extended aligned fetch, not the address or a narrow value.
fn read_rotated(b: &mut Builder, address: Val, width: Width) -> Val {
    let mask = u32::from(width.bits() / 8 - 1);
    let mut value = bus_read(b, address, width);
    if width == Width::B16 {
        value = extend(b, value, false);
    }
    let rotate = match address {
        Val::Lit(_, n) => {
            let bits = (n as u32 & mask) * 8;
            if bits == 0 {
                return value;
            }
            word(bits)
        }
        Val::Ssa(_) => {
            let low = b.bin(Binary::And, address, word(mask));
            b.bin(Binary::Shl, low, word(3))
        }
    };
    b.bin(Binary::Ror, value, rotate)
}

fn write_mem(b: &mut Builder, address: Val, width: Width, value: Val) {
    let value = if width == Width::B32 {
        value
    } else {
        b.emit(Op::Trunc(width), width, &[value])
    };
    b.effect(Op::WriteMem(access(width)), &[address, value]);
}

fn store(b: &mut Builder, address: Val, width: Width, value: Val) {
    let mask = u32::from(width.bits() / 8 - 1);
    if mask == 0 {
        write_mem(b, address, width, value);
        return;
    }
    bus_arms(
        b,
        address,
        [],
        |b| {
            let lane = b.bin(Binary::And, address, word(mask));
            let shift = b.bin(Binary::Shl, lane, word(3));
            let selected = b.bin(Binary::LShr, value, shift);
            write_mem(b, address, Width::B8, selected);
            []
        },
        |b| {
            let aligned = align_down(b, address, mask);
            write_mem(b, aligned, width, value);
            []
        },
    );
}

fn store_reg(b: &mut Builder, reg: Reg) -> Val {
    if reg == Reg::Pc {
        word(b.pc.wrapping_add(if b.thumb { 6 } else { 12 }))
    } else {
        b.read(reg)
    }
}

fn multiple(
    b: &mut Builder,
    load: bool,
    mode: LdmStmMode,
    rn: Reg,
    writeback: bool,
    mut regs: RegList,
    user_mode: bool,
) {
    // The ^ forms either select the user register bank or restore CPSR from SPSR.
    if rn == Reg::Pc || user_mode {
        b.unimplemented();
        return;
    }
    let count = regs.len();
    let bytes = if count == 0 {
        // Only PC is transferred, but the address adder counts a full 16 registers.
        regs = RegList::of(&[Reg::Pc]);
        64
    } else {
        count * 4
    };
    let descending = matches!(mode, LdmStmMode::Da | LdmStmMode::Db);
    let base = b.read(rn);
    let updated = if descending {
        add(b, base, 0_u32.wrapping_sub(bytes))
    } else if writeback {
        add(b, base, bytes)
    } else {
        base
    };
    let start = match mode {
        LdmStmMode::Ia => base,
        LdmStmMode::Ib => add(b, base, 4),
        LdmStmMode::Da => add(b, updated, 4),
        LdmStmMode::Db => updated,
    };
    for (i, reg) in regs.iter().enumerate() {
        let address = add(b, start, i as u32 * 4);
        if load {
            // Unlike LDR, LDM reads an aligned word without rotation.
            let value = bus_read(b, address, Width::B32);
            // ARM LDM writes back after the first read; a subsequent load of Rn wins.
            // Thumb LDM encodes no writeback when Rn is in the list (as decoded).
            if i == 0 && writeback {
                b.write(rn, updated);
            }
            b.write(reg, value);
        } else {
            let value = if reg == rn {
                // STM's first transfer precedes writeback; later transfers see the new base.
                if i == 0 || !writeback { base } else { updated }
            } else {
                store_reg(b, reg)
            };
            store(b, address, Width::B32, value);
            if i == 0 && writeback {
                b.write(rn, updated);
            }
        }
    }
}

/// The decoder marks empty lists illegal, but these exact opcodes have GBA-specific behavior.
fn empty_list(b: &mut Builder) -> bool {
    const REGS: [Reg; 16] = [
        Reg::R0,
        Reg::R1,
        Reg::R2,
        Reg::R3,
        Reg::R4,
        Reg::R5,
        Reg::R6,
        Reg::R7,
        Reg::R8,
        Reg::R9,
        Reg::R10,
        Reg::R11,
        Reg::R12,
        Reg::Sp,
        Reg::Lr,
        Reg::Pc,
    ];
    let raw = b.raw;
    let load = |bit: u32| raw & bit != 0;
    let (load, mode, rn, writeback) = if b.thumb {
        match raw {
            0xb400 => (false, LdmStmMode::Db, Reg::Sp, true),
            0xbc00 => (true, LdmStmMode::Ia, Reg::Sp, true),
            _ if raw & 0xf0ff == 0xc000 => (
                load(1 << 11),
                LdmStmMode::Ia,
                REGS[(raw as usize >> 8) & 7],
                true,
            ),
            _ => return false,
        }
    } else if raw & 0x0e40_ffff == 0x0800_0000 && raw >> 28 != 15 {
        let mode = [
            LdmStmMode::Da,
            LdmStmMode::Ia,
            LdmStmMode::Db,
            LdmStmMode::Ib,
        ][(raw as usize >> 23) & 3];
        (
            load(1 << 20),
            mode,
            REGS[(raw as usize >> 16) & 15],
            load(1 << 21),
        )
    } else {
        return false;
    };
    multiple(b, load, mode, rn, writeback, RegList::parse(0), false);
    true
}

fn swap(b: &mut Builder, data: Data, rd: Reg, rm: Reg, rn: Reg) {
    if [rd, rm, rn].contains(&Reg::Pc) || rd == rn {
        b.unimplemented();
        return;
    }
    let address = b.read(rn);
    let source = if rm == rn { address } else { b.read(rm) };
    // Single-threaded replay runs both memory effects within the same instruction, in bus order.
    let width = data.width();
    let previous = read(b, address, data);
    store(b, address, width, source);
    b.write(rd, previous);
}
