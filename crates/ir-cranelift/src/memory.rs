//! Runtime mappings are borrowed for one native invocation, never stored in generated code.
use std::{cell::Cell, marker::PhantomData, ptr};

use ir_eval::MachineEnv;

pub const MAX_FAST_REGIONS: usize = 4;

#[derive(Clone, Copy, Debug, Default)]
pub struct CompileOptions {
    /// Number of descriptor slots in the generated code. Zero keeps the legacy C ABI.
    pub fast_regions: usize,
}

impl CompileOptions {
    pub(crate) fn validate(self) -> Result<(), String> {
        if self.fast_regions > MAX_FAST_REGIONS {
            Err(format!(
                "at most {MAX_FAST_REGIONS} fast memory regions are supported"
            ))
        } else {
            Ok(())
        }
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum FastAlignment {
    /// The host implements true byte-spanning accesses at addresses meeting the IR alignment.
    AccessAlign,
    /// Unaligned accesses require bus translation, even when the IR would permit them.
    NaturalOnly,
}

#[derive(Clone, Copy)]
enum Bytes<'mem> {
    Readonly(&'mem [u8]),
    Writable(&'mem [Cell<u8>]),
}

/// One nonwrapping guest window. Its storage is independent of the mutable
/// callback context. Writable memory is shared *only* through interior mutability.
#[derive(Clone, Copy)]
pub struct FastRegion<'mem> {
    base: u64,
    bytes: Bytes<'mem>,
    alignment: FastAlignment,
}

impl<'mem> FastRegion<'mem> {
    pub fn writable(base: u64, bytes: &'mem [Cell<u8>], alignment: FastAlignment) -> Self {
        Self {
            base,
            bytes: Bytes::Writable(bytes),
            alignment,
        }
    }

    pub fn readonly(base: u64, bytes: &'mem [u8], alignment: FastAlignment) -> Self {
        Self {
            base,
            bytes: Bytes::Readonly(bytes),
            alignment,
        }
    }
}

/// Explicit host contract for bypassing memory callbacks. Only expose ranges
/// where matching reads and writes have exactly the semantics of accessing the
/// supplied bytes, AND where `MachineEnv::memory_address` is the identity map
/// on every guest address matching those windows (fast hits bypass
/// `memory_address`, so non-identity translation such as MIPS sign-extension
/// must not expose fast regions). They must use the same backing on slow paths.
/// Do not expose MMIO, save buses, watchpoints, logging, protected pages, or
/// device overlays. Return no regions while recording; `Machine::run` always
/// disables windows. The descriptors may change *between* invocations, not
/// within an invocation. A shorter slice leaves the remaining compiled slots
/// disabled.
pub trait FastMemoryEnv<'mem>: MachineEnv {
    fn fast_regions(&self) -> &[FastRegion<'mem>];
}

pub(crate) const WRITABLE: u32 = 1;
pub(crate) const NATURAL: u32 = 2;

// Layout is also part of compile_object_with's C ABI. Lowering uses offset_of!
// and size_of!, not assumed pointer width or trailing padding.
#[derive(Clone, Copy)]
#[repr(C)]
pub(crate) struct Descriptor {
    pub guest_base: u64,
    pub byte_len: u64,
    pub host_ptr: *const u8,
    pub flags: u32,
}

impl Descriptor {
    const EMPTY: Self = Self {
        guest_base: 0,
        byte_len: 0,
        host_ptr: ptr::null(),
        flags: 0,
    };
}

pub(crate) struct Windows<'mem> {
    slots: [Descriptor; MAX_FAST_REGIONS],
    _borrow: PhantomData<&'mem Cell<u8>>,
}

impl<'mem> Windows<'mem> {
    pub const EMPTY: Self = Self {
        slots: [Descriptor::EMPTY; MAX_FAST_REGIONS],
        _borrow: PhantomData,
    };

    pub fn new(regions: &[FastRegion<'mem>], capacity: usize) -> Result<Self, String> {
        if regions.len() > capacity {
            return Err(format!(
                "{} runtime regions exceed {capacity} compiled slots",
                regions.len()
            ));
        }
        let mut result = Self::EMPTY;
        for (i, region) in regions.iter().enumerate() {
            let (len, data, mut flags) = match region.bytes {
                Bytes::Readonly(bytes) => (bytes.len(), bytes.as_ptr(), 0),
                Bytes::Writable(bytes) => (bytes.len(), bytes.as_ptr().cast::<u8>(), WRITABLE),
            };
            if len == 0 {
                continue;
            }
            if len > isize::MAX as usize {
                return Err("fast memory exceeds host pointer range".into());
            }
            let byte_len =
                u64::try_from(len).map_err(|_| "fast memory exceeds guest address space")?;
            // Inclusive endpoints allow a nonempty window ending exactly at u64::MAX.
            let last = region
                .base
                .checked_add(byte_len - 1)
                .ok_or("wrapping fast memory window")?;
            for previous in &result.slots[..i] {
                if previous.byte_len != 0
                    && previous.guest_base <= last
                    && region.base <= previous.guest_base + (previous.byte_len - 1)
                {
                    return Err("overlapping fast memory windows".into());
                }
            }
            if region.alignment == FastAlignment::NaturalOnly {
                flags |= NATURAL;
            }
            result.slots[i] = Descriptor {
                guest_base: region.base,
                byte_len,
                host_ptr: data,
                flags,
            };
        }
        Ok(result)
    }

    pub fn as_ptr(&self) -> *const Descriptor {
        self.slots.as_ptr()
    }
}
