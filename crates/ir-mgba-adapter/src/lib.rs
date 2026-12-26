#![deny(unsafe_code)]

pub mod decode;
#[allow(unsafe_code)]
mod ffi;
pub mod machine;

pub use ffi::is_available;
pub use machine::{
    CompiledKeySchedule, GBA_BIOS_BASE, GBA_EWRAM_BASE, GBA_EWRAM_SIZE, GBA_IO_BASE,
    GBA_IWRAM_BASE, GBA_IWRAM_SIZE, GBA_KEY_MASK, GBA_OAM_BASE, GBA_PAL_BASE, GBA_ROM_BASE,
    GBA_VRAM_BASE, KeyEvent, MAX_GBA_STATE_BYTES, MAX_KEY_SCHEDULE_FILE_BYTES, MgbaConfig,
    MgbaMachine, keys_at_frame, parse_key_mask, parse_key_schedule, parse_key_schedule_file,
};
