//! Localized FFI boundary to `c/mgba_shim.c`.
//! All memory ownership, error conversion, and safety invariants are encapsulated
//! behind the safe `MgbaCore` RAII wrapper.

#[cfg(has_mgba)]
use std::ffi::CStr;
#[cfg(has_mgba)]
use std::os::raw::{c_char, c_int};
#[cfg(has_mgba)]
use std::ptr::NonNull;

use ir_protocol::RuntimeError;

pub const MAX_WATCHES: usize = 32;
pub const MAX_WATCH_EVENTS: usize = 256;
pub const STEP_IRQ: u32 = 1;
pub const STEP_SWI: u32 = 2;
pub const STEP_POST_IRQ: u32 = 4;

pub const ROM_MUT_GPIO: i32 = 1;
pub const ROM_MUT_BYTES: i32 = 2;

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RawCpuState {
    pub gprs: [u32; 16],
    pub cpsr: u32,
    pub spsr: u32,
    pub thumb: u32,
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RawWatchSpec {
    pub start: u32,
    pub len: u32,
    pub access: u8,
    pub pad: [u8; 3],
}

#[repr(C)]
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RawWatchEvent {
    pub watch_index: u32,
    pub addr: u32,
    pub width: u32,
    pub is_write: u8,
    pub is_dma: u8,
    pub pad: [u8; 2],
    pub old_bytes: [u8; 4],
    pub new_bytes: [u8; 4],
}

pub const fn is_available() -> bool {
    cfg!(has_mgba)
}

/// Whether the linked shim has a wide enough `time_t` for the pinned clock.
pub fn supports_pinned_rtc() -> bool {
    #[cfg(has_mgba)]
    // SAFETY: the C query only compares compile-time type sizes.
    unsafe { mgba_shim_supports_pinned_rtc() != 0 }
    #[cfg(not(has_mgba))]
    { false }
}

#[cfg(has_mgba)]
enum MgbaShim {}

#[cfg(has_mgba)]
unsafe extern "C" {
    fn mgba_shim_supports_pinned_rtc() -> c_int;
    fn mgba_shim_open_buffer(
        rom_data: *const u8,
        rom_len: usize,
        save_data: *const u8,
        save_len: usize,
        has_save: c_int,
        state_data: *const u8,
        state_len: usize,
        has_state: c_int,
        skip_bios: c_int,
        rtc_epoch: i64,
        out: *mut *mut MgbaShim,
        err: *mut c_char,
        err_cap: usize,
    ) -> c_int;
    fn mgba_shim_close(shim: *mut MgbaShim);
    fn mgba_shim_rom_mutated(shim: *const MgbaShim) -> c_int;
    fn mgba_shim_read_cpu(shim: *const MgbaShim, out: *mut RawCpuState);
    fn mgba_shim_write_cpu(shim: *mut MgbaShim, input: *const RawCpuState) -> c_int;
    fn mgba_shim_rom_size(shim: *const MgbaShim) -> usize;
    fn mgba_shim_has_gpio(shim: *const MgbaShim) -> c_int;
    fn mgba_shim_read_mem(shim: *const MgbaShim, addr: u32, out: *mut u8, len: usize) -> c_int;
    fn mgba_shim_write_mem(shim: *mut MgbaShim, addr: u32, data: *const u8, len: usize) -> c_int;
    fn mgba_shim_set_keys(shim: *mut MgbaShim, keys: u32);
    fn mgba_shim_get_keys(shim: *const MgbaShim) -> u32;
    fn mgba_shim_step(shim: *mut MgbaShim, suppress_swi: c_int) -> u32;
    fn mgba_shim_post_inst_cpu(shim: *const MgbaShim, out: *mut RawCpuState) -> c_int;
    fn mgba_shim_run_frame(shim: *mut MgbaShim);
    fn mgba_shim_track_wram(shim: *mut MgbaShim);
    fn mgba_shim_take_dirty(shim: *mut MgbaShim, out: *mut u64);
    fn mgba_shim_record_frame(shim: *mut MgbaShim, pcs: *mut u32, cap: usize) -> usize;
    fn mgba_shim_is_halted(shim: *const MgbaShim) -> c_int;
    fn mgba_shim_frame_counter(shim: *const MgbaShim) -> u32;
    fn mgba_shim_state_size(shim: *const MgbaShim) -> usize;
    fn mgba_shim_save_state(shim: *mut MgbaShim, out: *mut std::ffi::c_void, len: usize) -> c_int;
    fn mgba_shim_save_state_named(
        shim: *mut MgbaShim,
        out: *mut *mut u8,
        out_len: *mut usize,
        max_bytes: usize,
    ) -> c_int;
    fn mgba_shim_load_state(shim: *mut MgbaShim, data: *const std::ffi::c_void, len: usize) -> c_int;
    fn mgba_shim_savedata_clone(shim: *mut MgbaShim, out: *mut *mut u8, out_len: *mut usize) -> c_int;
    fn mgba_shim_free_savedata(ptr: *mut u8);
    fn mgba_shim_savedata_restore(shim: *mut MgbaShim, data: *const u8, len: usize) -> c_int;
    fn mgba_shim_set_watches(shim: *mut MgbaShim, specs: *const RawWatchSpec, count: usize);
    fn mgba_shim_drain_watch_events(
        shim: *mut MgbaShim,
        out: *mut RawWatchEvent,
        cap: usize,
        dropped: *mut u32,
    ) -> usize;
}

#[cfg(has_mgba)]
pub struct MgbaCore {
    ptr: NonNull<MgbaShim>,
}

#[cfg(has_mgba)]
impl Drop for MgbaCore {
    fn drop(&mut self) {
        // SAFETY: `self.ptr` was uniquely returned by `mgba_shim_open_buffer` and is
        // never aliased or freed elsewhere.
        unsafe { mgba_shim_close(self.ptr.as_ptr()) };
    }
}

#[cfg(has_mgba)]
impl MgbaCore {
    /// Open an mGBA core directly from already-read, immutable ROM, save, and
    /// savestate buffers (copied into emulator-owned/const memory VFiles) so no
    /// caller path is reopened or mutated on disk.
    pub fn open_buffer(
        rom_data: &[u8],
        save_data: Option<&[u8]>,
        state_data: Option<&[u8]>,
        skip_bios: bool,
        rtc_epoch: Option<i64>,
    ) -> Result<Self, RuntimeError> {
        if rom_data.is_empty() {
            return Err(RuntimeError::Trace("ROM buffer is empty".into()));
        }
        let (has_save, save_ptr, save_len) = match save_data {
            Some(bytes) => (1, if bytes.is_empty() { std::ptr::null() } else { bytes.as_ptr() }, bytes.len()),
            None => (0, std::ptr::null(), 0),
        };
        let (has_state, state_ptr, state_len) = match state_data {
            Some(bytes) => (1, if bytes.is_empty() { std::ptr::null() } else { bytes.as_ptr() }, bytes.len()),
            None => (0, std::ptr::null(), 0),
        };
        let mut raw: *mut MgbaShim = std::ptr::null_mut();
        let mut err_buf = [0 as c_char; 512];
        // SAFETY: `rom_data`, `save_data`, and `state_data` stay live for the
        // entire call (the C shim closes `state_vf` before returning), and
        // `raw`/`err_buf` match their declared sizes.
        let rc = unsafe {
            mgba_shim_open_buffer(
                rom_data.as_ptr(),
                rom_data.len(),
                save_ptr,
                save_len,
                has_save,
                state_ptr,
                state_len,
                has_state,
                c_int::from(skip_bios),
                rtc_epoch.unwrap_or(0),
                &mut raw,
                err_buf.as_mut_ptr(),
                err_buf.len(),
            )
        };
        if rc != 0 || raw.is_null() {
            // SAFETY: `vsnprintf` always NUL-terminates `err_buf` when cap > 0.
            let msg = unsafe { CStr::from_ptr(err_buf.as_ptr()) }
                .to_string_lossy()
                .into_owned();
            return Err(RuntimeError::Trace(if msg.is_empty() {
                "mgba_shim_open_buffer failed".into()
            } else {
                msg
            }));
        }
        let ptr = NonNull::new(raw).ok_or_else(|| RuntimeError::Trace("null mGBA handle".into()))?;
        Ok(Self { ptr })
    }

    pub fn read_cpu(&self) -> RawCpuState {
        let mut out = RawCpuState::default();
        // SAFETY: `self.ptr` is live and `out` is valid for writes.
        unsafe { mgba_shim_read_cpu(self.ptr.as_ptr(), &mut out) };
        out
    }

    pub fn write_cpu(&mut self, state: &RawCpuState) -> Result<(), RuntimeError> {
        // SAFETY: `self.ptr` is uniquely borrowed and `state` is valid for reads.
        let rc = unsafe { mgba_shim_write_cpu(self.ptr.as_ptr(), state) };
        if rc == 0 { Ok(()) } else { Err(RuntimeError::RemoteIo) }
    }

    pub fn rom_size(&self) -> usize {
        // SAFETY: `self.ptr` is live.
        unsafe { mgba_shim_rom_size(self.ptr.as_ptr()) }
    }

    pub fn has_gpio(&self) -> bool {
        // SAFETY: `self.ptr` is live.
        unsafe { mgba_shim_has_gpio(self.ptr.as_ptr()) != 0 }
    }

    pub fn read_mem(&self, addr: u32, out: &mut [u8]) -> Result<(), RuntimeError> {
        if out.is_empty() {
            return Ok(());
        }
        // SAFETY: `self.ptr` is live and `out` is valid for `out.len()` bytes.
        let rc = unsafe { mgba_shim_read_mem(self.ptr.as_ptr(), addr, out.as_mut_ptr(), out.len()) };
        if rc == 0 { Ok(()) } else { Err(RuntimeError::RemoteIo) }
    }

    pub fn write_mem(&mut self, addr: u32, data: &[u8]) -> Result<(), RuntimeError> {
        if data.is_empty() {
            return Ok(());
        }
        // SAFETY: `self.ptr` is uniquely borrowed and `data` is valid for `data.len()` bytes.
        let rc = unsafe { mgba_shim_write_mem(self.ptr.as_ptr(), addr, data.as_ptr(), data.len()) };
        if rc == 0 { Ok(()) } else { Err(RuntimeError::RemoteIo) }
    }

    pub fn set_keys(&mut self, keys: u32) {
        // SAFETY: `self.ptr` is uniquely borrowed.
        unsafe { mgba_shim_set_keys(self.ptr.as_ptr(), keys) };
    }

    pub fn get_keys(&self) -> u32 {
        // SAFETY: `self.ptr` is live.
        unsafe { mgba_shim_get_keys(self.ptr.as_ptr()) }
    }

    pub fn step(&mut self, suppress_swi: bool) -> u32 {
        // SAFETY: `self.ptr` is uniquely borrowed.
        unsafe { mgba_shim_step(self.ptr.as_ptr(), c_int::from(suppress_swi)) }
    }

    pub fn post_inst_cpu(&self) -> Option<RawCpuState> {
        let mut out = RawCpuState::default();
        // SAFETY: `self.ptr` is live and `out` is valid for writes.
        let ok = unsafe { mgba_shim_post_inst_cpu(self.ptr.as_ptr(), &mut out) };
        (ok != 0).then_some(out)
    }

    pub fn track_wram(&mut self) {
        // SAFETY: the unique live core owns the hooks until deinitialization.
        unsafe { mgba_shim_track_wram(self.ptr.as_ptr()) };
    }

    pub fn take_dirty(&mut self) -> [u64; 2] {
        let mut masks = [0; 2];
        // SAFETY: the shim copies exactly two uint64_t masks into `masks`.
        unsafe { mgba_shim_take_dirty(self.ptr.as_ptr(), masks.as_mut_ptr()) };
        masks
    }

    pub fn record_frame(&mut self, entries: &mut Vec<u32>) -> bool {
        let len = entries.len();
        let spare = entries.spare_capacity_mut();
        // SAFETY: the shim writes at most `spare.len()` words and retains no
        // pointer. An overflow reports cap+1; only expose initialized words.
        let n = unsafe { mgba_shim_record_frame(self.ptr.as_ptr(), spare.as_mut_ptr().cast(), spare.len()) };
        if n > spare.len() { return false; }
        // SAFETY: the C loop initialized exactly n additional u32 entries.
        unsafe { entries.set_len(len + n) };
        true
    }

    pub fn run_frame(&mut self) {
        // SAFETY: `self.ptr` is uniquely borrowed.
        unsafe { mgba_shim_run_frame(self.ptr.as_ptr()) };
    }

    pub fn is_halted(&self) -> bool {
        // SAFETY: `self.ptr` is live.
        unsafe { mgba_shim_is_halted(self.ptr.as_ptr()) != 0 }
    }

    pub fn frame_counter(&self) -> u32 {
        // SAFETY: `self.ptr` is live.
        unsafe { mgba_shim_frame_counter(self.ptr.as_ptr()) }
    }

    pub fn state_size(&self) -> usize {
        // SAFETY: `self.ptr` is live.
        unsafe { mgba_shim_state_size(self.ptr.as_ptr()) }
    }

    /// Save state into an 8-byte-aligned buffer (`Vec<u64>`) matching C struct alignment.
    pub fn save_state_aligned(&mut self) -> Result<(Vec<u64>, usize), RuntimeError> {
        let size = self.state_size();
        let words = size.div_ceil(size_of::<u64>());
        let mut buf = vec![0u64; words];
        // SAFETY: `buf` is 8-byte aligned and holds at least `size` writable bytes.
        let rc = unsafe {
            mgba_shim_save_state(self.ptr.as_ptr(), buf.as_mut_ptr().cast(), size)
        };
        if rc == 0 { Ok((buf, size)) } else { Err(RuntimeError::RemoteIo) }
    }

    pub fn save_state_named(&mut self, max_bytes: usize) -> Result<Vec<u8>, RuntimeError> {
        let mut ptr: *mut u8 = std::ptr::null_mut();
        let mut len: usize = 0;
        // SAFETY: `self.ptr` is uniquely borrowed, `ptr`/`len` are valid for writes,
        // and any returned buffer was allocated with `malloc` (freed via `mgba_shim_free_savedata`).
        let rc = unsafe {
            mgba_shim_save_state_named(self.ptr.as_ptr(), &mut ptr, &mut len, max_bytes)
        };
        if rc != 0 || ptr.is_null() || len == 0 {
            if !ptr.is_null() {
                // SAFETY: `ptr` was allocated by `malloc` in `mgba_shim_save_state_named`.
                unsafe { mgba_shim_free_savedata(ptr) };
            }
            return Err(RuntimeError::RemoteIo);
        }
        // SAFETY: `mgba_shim_save_state_named` returned `len` initialized bytes owned by us.
        let copy = unsafe { std::slice::from_raw_parts(ptr, len) }.to_vec();
        // SAFETY: `ptr` was allocated by `malloc` and is not used afterwards.
        unsafe { mgba_shim_free_savedata(ptr) };
        Ok(copy)
    }

    pub fn load_state_aligned(&mut self, data: &[u64], size: usize) -> Result<(), RuntimeError> {
        if data.len().saturating_mul(size_of::<u64>()) < size {
            return Err(RuntimeError::RemoteIo);
        }
        // SAFETY: `data` is 8-byte aligned and holds at least `size` readable bytes.
        let rc = unsafe {
            mgba_shim_load_state(self.ptr.as_ptr(), data.as_ptr().cast(), size)
        };
        if rc == 0 { Ok(()) } else { Err(RuntimeError::RemoteIo) }
    }

    pub fn rom_mutated_flags(&self) -> i32 {
        // SAFETY: `self.ptr` is live.
        unsafe { mgba_shim_rom_mutated(self.ptr.as_ptr()) }
    }

    pub fn savedata_clone(&mut self) -> Result<Vec<u8>, RuntimeError> {
        let mut ptr: *mut u8 = std::ptr::null_mut();
        let mut len: usize = 0;
        // SAFETY: `ptr` and `len` are valid for writes; returned pointer is freed with `mgba_shim_free_savedata`.
        let rc = unsafe { mgba_shim_savedata_clone(self.ptr.as_ptr(), &mut ptr, &mut len) };
        if rc != 0 {
            return Err(RuntimeError::RemoteIo);
        }
        if len == 0 || ptr.is_null() {
            return Ok(Vec::new());
        }
        // SAFETY: `mgba_shim_savedata_clone` returned `len` initialized bytes owned by us.
        let copy = unsafe { std::slice::from_raw_parts(ptr, len) }.to_vec();
        // SAFETY: `ptr` was allocated by mGBA's `savedataClone` and not used afterwards.
        unsafe { mgba_shim_free_savedata(ptr) };
        Ok(copy)
    }

    pub fn savedata_restore(&mut self, data: &[u8]) -> Result<(), RuntimeError> {
        if data.is_empty() {
            return Ok(());
        }
        // SAFETY: `self.ptr` is uniquely borrowed and `data` is valid for `data.len()` bytes.
        let rc = unsafe { mgba_shim_savedata_restore(self.ptr.as_ptr(), data.as_ptr(), data.len()) };
        if rc == 0 { Ok(()) } else { Err(RuntimeError::RemoteIo) }
    }

    pub fn set_watches(&mut self, specs: &[RawWatchSpec]) {
        let count = specs.len().min(MAX_WATCHES);
        // SAFETY: `self.ptr` is uniquely borrowed and `specs` has at least `count` items.
        unsafe { mgba_shim_set_watches(self.ptr.as_ptr(), specs.as_ptr(), count) };
    }

    pub fn drain_watch_events(&mut self, out: &mut [RawWatchEvent]) -> (usize, u32) {
        let mut dropped = 0u32;
        // SAFETY: `self.ptr` is uniquely borrowed, `out` and `dropped` are valid writable buffers.
        let n = unsafe {
            mgba_shim_drain_watch_events(self.ptr.as_ptr(), out.as_mut_ptr(), out.len(), &mut dropped)
        };
        (n, dropped)
    }
}

#[cfg(not(has_mgba))]
pub struct MgbaCore;

#[cfg(not(has_mgba))]
impl MgbaCore {
    pub fn open_buffer(
        _rom_data: &[u8],
        _save_data: Option<&[u8]>,
        _state_data: Option<&[u8]>,
        _skip_bios: bool,
        _rtc_epoch: Option<i64>,
    ) -> Result<Self, RuntimeError> {
        Err(RuntimeError::Trace(
            "ir-mgba-adapter was built without libmgba (set MGBA_BUILD_DIR). Point that variable at the mGBA CMake build directory and rebuild ir-mgba-adapter.".into(),
        ))
    }

    pub fn read_cpu(&self) -> RawCpuState { RawCpuState::default() }
    pub fn write_cpu(&mut self, _state: &RawCpuState) -> Result<(), RuntimeError> { Err(RuntimeError::RemoteIo) }
    pub fn rom_size(&self) -> usize { 0 }
    pub fn has_gpio(&self) -> bool { false }
    pub fn read_mem(&self, _addr: u32, _out: &mut [u8]) -> Result<(), RuntimeError> { Err(RuntimeError::RemoteIo) }
    pub fn write_mem(&mut self, _addr: u32, _data: &[u8]) -> Result<(), RuntimeError> { Err(RuntimeError::RemoteIo) }
    pub fn set_keys(&mut self, _keys: u32) {}
    pub fn get_keys(&self) -> u32 { 0 }
    pub fn step(&mut self, _suppress_swi: bool) -> u32 { 0 }
    pub fn post_inst_cpu(&self) -> Option<RawCpuState> { None }
    pub fn run_frame(&mut self) {}
    pub fn track_wram(&mut self) { unreachable!("stub cannot open a core") }
    pub fn take_dirty(&mut self) -> [u64; 2] { unreachable!("stub cannot open a core") }
    pub fn record_frame(&mut self, _: &mut Vec<u32>) -> bool { unreachable!("stub cannot open a core") }
    pub fn is_halted(&self) -> bool { false }
    pub fn frame_counter(&self) -> u32 { 0 }
    pub fn save_state_aligned(&mut self) -> Result<(Vec<u64>, usize), RuntimeError> { Err(RuntimeError::RemoteIo) }
    pub fn save_state_named(&mut self, _max_bytes: usize) -> Result<Vec<u8>, RuntimeError> { Err(RuntimeError::RemoteIo) }
    pub fn load_state_aligned(&mut self, _data: &[u64], _size: usize) -> Result<(), RuntimeError> { Err(RuntimeError::RemoteIo) }
    pub fn rom_mutated_flags(&self) -> i32 { 0 }
    pub fn savedata_clone(&mut self) -> Result<Vec<u8>, RuntimeError> { Ok(Vec::new()) }
    pub fn savedata_restore(&mut self, _data: &[u8]) -> Result<(), RuntimeError> { Err(RuntimeError::RemoteIo) }
    pub fn set_watches(&mut self, _specs: &[RawWatchSpec]) {}
    pub fn drain_watch_events(&mut self, _out: &mut [RawWatchEvent]) -> (usize, u32) { (0, 0) }
}

#[cfg(all(test, has_mgba))]
#[test]
fn timer_irq_waking_a_halted_core_is_not_post_instruction() -> Result<(), RuntimeError> {
    let mut rom = [0; 0x200];
    rom[..4].copy_from_slice(&0xeaff_fffe_u32.to_le_bytes()); // ARM b .
    rom[0xb2] = 0x96;
    let mut core = MgbaCore::open_buffer(&rom, None, None, true, None)?;
    core.track_wram();
    core.step(false);

    // GBA serialized state: miscFlags.Halted at 0x31c, bit 0. Restore
    // between deadlines, rather than at the event already due after SWI Halt.
    let (mut state, size) = core.save_state_aligned()?;
    state[0x31c / 8] |= (1_u64 << 32).to_le();
    core.load_state_aligned(&state, size)?;
    core.write_mem(0x0400_0200, &8_u16.to_le_bytes())?; // IE: timer 0
    core.write_mem(0x0400_0208, &1_u16.to_le_bytes())?; // IME
    core.write_mem(0x0400_0100, &0x00c0_ff00_u32.to_le_bytes())?; // enable timer + IRQ
    let (before, _) = core.save_state_aligned()?;
    let timing = u64::from_le(before[0x68 / 8]); // cycles, nextEvent
    assert!(core.is_halted() && (timing as i32) < (timing >> 32) as i32);
    assert_eq!(core.step(false), STEP_IRQ);
    assert!(!core.is_halted());
    assert_eq!(core.post_inst_cpu(), None);
    Ok(())
}
