use std::mem::{offset_of, size_of};

use cranelift_codegen::{
    ir::{
        Block, Endianness, InstBuilder, MemFlagsData, Type, Value,
        condcodes::IntCC,
        types::{I8, I16, I32, I64},
    },
    isa::TargetIsa,
};
use cranelift_frontend::FunctionBuilder;
use ir_core::ast::{Endian, Function, Op};

use crate::{
    MAX_FAST_REGIONS,
    memory::{Descriptor, NATURAL, WRITABLE},
};

const WIDTH_CLASSES: usize = 6; // 8, 16, 32, 64, 128, 256 bits

#[derive(Clone, Copy)]
pub(super) struct FastAccess {
    ty: Type,
    bytes: u32,
    pub(super) limbs: usize,
    align: u16,
    endian: Endianness,
    pub(super) write: bool,
}

impl FastAccess {
    pub(super) fn of(op: &Op) -> Option<Self> {
        let (access, write) = if let Op::ReadMem(access) = op {
            (access, false)
        } else if let Op::WriteMem(access) = op {
            (access, true)
        } else {
            return None;
        };
        let (ty, bytes, limbs) = match access.width.bits() {
            8 => (I8, 1, 1),
            16 => (I16, 2, 1),
            32 => (I32, 4, 1),
            64 => (I64, 8, 1),
            128 => (I64, 16, 2),
            256 => (I64, 32, 4),
            _ => return None,
        };
        let endian = match access.endian {
            Endian::Little => Endianness::Little,
            Endian::Big => Endianness::Big,
        };
        Some(Self {
            ty,
            bytes,
            limbs,
            align: access.align,
            endian,
            write,
        })
    }

    fn width_index(self) -> usize {
        self.bytes.trailing_zeros() as usize
    }

    fn needs_natural_check(self) -> bool {
        u32::from(self.align) < self.bytes
    }
}

#[derive(Clone, Copy)]
struct Region {
    guest_base: Value,
    host_ptr: Value,
    limits: [Option<Value>; WIDTH_CLASSES],
    writable: Option<Value>,
    allow_unnatural: Option<Value>,
}

pub(super) struct FastMemory {
    pointer: Type,
    endian: Endianness,
    regions: [Option<Region>; MAX_FAST_REGIONS],
}

impl FastMemory {
    pub(super) fn load(
        b: &mut FunctionBuilder<'_>,
        f: &Function,
        isa: &dyn TargetIsa,
        descriptors: Value,
        count: usize,
    ) -> Option<Self> {
        let mut widths = [false; WIDTH_CLASSES];
        let mut has_writes = false;
        let mut needs_natural = false;
        for access in f
            .blocks
            .iter()
            .flat_map(|block| &block.insts)
            .filter_map(|inst| FastAccess::of(&inst.op))
        {
            widths[access.width_index()] = true;
            has_writes |= access.write;
            needs_natural |= access.needs_natural_check();
        }
        if !widths.contains(&true) {
            return None;
        }

        let pointer = isa.pointer_type();
        let mut regions = [None; MAX_FAST_REGIONS];
        let mem = MemFlagsData::new().with_notrap().with_readonly(true);
        for (index, region) in regions[..count].iter_mut().enumerate() {
            // Validated, immutable descriptors are shared across all entry paths.
            let start = index * size_of::<Descriptor>();
            let mut field =
                |ty, offset| b.ins().load(ty, mem, descriptors, (start + offset) as i32);
            let guest_base = field(I64, offset_of!(Descriptor, guest_base));
            let byte_len = field(I64, offset_of!(Descriptor, byte_len));
            let host_ptr = field(pointer, offset_of!(Descriptor, host_ptr));
            let flags =
                (has_writes || needs_natural).then(|| field(I32, offset_of!(Descriptor, flags)));
            let writable = flags.filter(|_| has_writes).map(|flags| {
                let mask = b.ins().band_imm_s(flags, i64::from(WRITABLE));
                b.ins().icmp_imm_u(IntCC::NotEqual, mask, 0)
            });
            let allow_unnatural = flags.filter(|_| needs_natural).map(|flags| {
                let mask = b.ins().band_imm_s(flags, i64::from(NATURAL));
                b.ins().icmp_imm_u(IntCC::Equal, mask, 0)
            });
            let limits = std::array::from_fn(|i| {
                widths[i].then(|| {
                    let extra = (1_i64 << i) - 1;
                    if extra == 0 {
                        byte_len
                    } else {
                        // Saturate byte_len - (N - 1) so short windows never match
                        // and whole 16/32-byte spans are validated before touching memory.
                        let enough =
                            b.ins()
                                .icmp_imm_u(IntCC::UnsignedGreaterThanOrEqual, byte_len, extra);
                        let reduced = b.ins().iadd_imm_s(byte_len, -extra);
                        let zero = b.ins().iconst(I64, 0);
                        b.ins().select(enough, reduced, zero)
                    }
                })
            });
            *region = Some(Region {
                guest_base,
                host_ptr,
                limits,
                writable,
                allow_unnatural,
            });
        }
        Some(Self {
            pointer,
            endian: isa.endianness(),
            regions,
        })
    }

    pub(super) fn guard(
        &self,
        b: &mut FunctionBuilder<'_>,
        access: FastAccess,
        address: Value,
        miss: Block,
    ) -> Value {
        if access.align > 1 {
            let aligned = aligned(b, address, i64::from(access.align));
            let check = b.create_block();
            b.ins().brif(aligned, check, &[], miss, &[]);
            b.switch_to_block(check);
        }
        let natural = access
            .needs_natural_check()
            .then(|| aligned(b, address, i64::from(access.bytes)));
        let hit = b.create_block();
        let host_ptr = b.append_block_param(hit, self.pointer);
        let hit_offset = b.append_block_param(hit, I64);
        let mut regions = self.regions.iter().flatten().peekable();
        while let Some(region) = regions.next() {
            let offset = b.ins().isub(address, region.guest_base);
            let limit = region.limits[access.width_index()].expect("access width was collected");
            // A wrapped offset for address < base cannot match a nonwrapping window.
            let mut valid = b.ins().icmp(IntCC::UnsignedLessThan, offset, limit);
            if let Some(natural) = natural {
                let allow_unnatural = region
                    .allow_unnatural
                    .expect("natural policy was collected");
                let alignment_ok = b.ins().bor(natural, allow_unnatural);
                valid = b.ins().band(valid, alignment_ok);
            }
            if access.write {
                valid = b
                    .ins()
                    .band(valid, region.writable.expect("write policy was collected"));
            }
            let next = if regions.peek().is_some() {
                b.create_block()
            } else {
                miss
            };
            b.ins().brif(
                valid,
                hit,
                &[region.host_ptr.into(), offset.into()],
                next,
                &[],
            );
            if next != miss {
                b.switch_to_block(next);
            }
        }
        b.switch_to_block(hit);
        let hit_offset = if self.pointer == I64 {
            hit_offset
        } else {
            b.ins().ireduce(self.pointer, hit_offset)
        };
        b.ins().iadd(host_ptr, hit_offset)
    }

    pub(super) fn read(
        &self,
        b: &mut FunctionBuilder<'_>,
        access: FastAccess,
        addr: Value,
        out: &mut Vec<Value>,
    ) {
        let flags = MemFlagsData::new().with_notrap();
        if access.bytes <= 8 {
            // Guest alignment does not imply host pointer alignment.
            let value = b.ins().load(access.ty, flags, addr, 0);
            let value = self.convert_endian(b, access, value);
            let value = if access.ty == I64 {
                value
            } else {
                b.ins().uextend(I64, value)
            };
            out.push(value);
            return;
        }
        for limb in 0..access.limbs {
            let slot = if access.endian == Endianness::Big {
                access.limbs - 1 - limb
            } else {
                limb
            };
            let word = b.ins().load(I64, flags, addr, (slot * 8) as i32);
            let word = if access.endian != self.endian {
                b.ins().bswap(word)
            } else {
                word
            };
            out.push(word);
        }
    }

    pub(super) fn write(
        &self,
        b: &mut FunctionBuilder<'_>,
        access: FastAccess,
        addr: Value,
        values: &[Value],
    ) {
        let flags = MemFlagsData::new().with_notrap();
        if access.bytes <= 8 {
            let value = if access.ty == I64 {
                values[0]
            } else {
                b.ins().ireduce(access.ty, values[0])
            };
            let value = self.convert_endian(b, access, value);
            b.ins().store(flags, value, addr, 0);
            return;
        }
        debug_assert_eq!(values.len(), access.limbs);
        for (limb, &raw) in values.iter().enumerate() {
            let slot = if access.endian == Endianness::Big {
                access.limbs - 1 - limb
            } else {
                limb
            };
            let word = if access.endian != self.endian {
                b.ins().bswap(raw)
            } else {
                raw
            };
            b.ins().store(flags, word, addr, (slot * 8) as i32);
        }
    }

    fn convert_endian(
        &self,
        b: &mut FunctionBuilder<'_>,
        access: FastAccess,
        value: Value,
    ) -> Value {
        if access.ty != I8 && access.endian != self.endian {
            b.ins().bswap(value)
        } else {
            value
        }
    }
}

fn aligned(b: &mut FunctionBuilder<'_>, address: Value, alignment: i64) -> Value {
    let low = b.ins().band_imm_s(address, alignment - 1);
    b.ins().icmp_imm_u(IntCC::Equal, low, 0)
}
