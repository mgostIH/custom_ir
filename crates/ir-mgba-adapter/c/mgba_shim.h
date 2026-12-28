#ifndef IR_MGBA_SHIM_H
#define IR_MGBA_SHIM_H

#include <stddef.h>
#include <stdint.h>

#ifdef __cplusplus
extern "C" {
#endif

typedef struct MgbaShim MgbaShim;

#define MGBA_SHIM_MAX_WATCHES 32
#define MGBA_SHIM_MAX_WATCH_EVENTS 256

typedef struct MgbaWatchSpec {
	uint32_t start;
	uint32_t len;
	uint8_t access; /* 0 = read, 1 = write, 2 = read-write */
	uint8_t pad[3];
} MgbaWatchSpec;

typedef struct MgbaWatchEvent {
	uint32_t watch_index;
	uint32_t addr;
	uint32_t width;
	uint8_t is_write;
	uint8_t is_dma;
	uint8_t pad[2];
	uint8_t old_bytes[4];
	uint8_t new_bytes[4];
} MgbaWatchEvent;

typedef struct MgbaCpuState {
	uint32_t gprs[16]; /* gprs[15] is the architectural next-instruction PC (pipeline adjusted). */
	uint32_t cpsr;
	uint32_t spsr;
	uint32_t thumb; /* 0 = ARM, 1 = Thumb */
} MgbaCpuState;

int mgba_shim_supports_pinned_rtc(void);

/* rtc_epoch: 0 for mGBA's normal clock, otherwise a validated UTC epoch
 * (seconds since 1970) with room for UINT32_MAX / 60 seconds before 2100. */
int mgba_shim_open_buffer(
	const uint8_t* rom_data,
	size_t rom_len,
	const uint8_t* save_data,
	size_t save_len,
	int has_save,
	const uint8_t* state_data,
	size_t state_len,
	int has_state,
	int skip_bios,
	int64_t rtc_epoch,
	MgbaShim** out,
	char* err,
	size_t err_cap
);
void mgba_shim_close(MgbaShim* shim);

/* Bitmask returned by mgba_shim_rom_mutated:
 *   MGBA_ROM_MUT_GPIO  (1): volatile ROM-mapped GPIO readWrite active (bytes unchanged).
 *   MGBA_ROM_MUT_BYTES (2): confirmed ROM backing byte divergence or AGBPrint mutation.
 */
#define MGBA_ROM_MUT_GPIO  1
#define MGBA_ROM_MUT_BYTES 2
int mgba_shim_rom_mutated(const MgbaShim* shim);

void mgba_shim_read_cpu(const MgbaShim* shim, MgbaCpuState* out);
int mgba_shim_write_cpu(MgbaShim* shim, const MgbaCpuState* in);

size_t mgba_shim_rom_size(const MgbaShim* shim);
/* Returns 1 if the loaded cartridge maps a 6-byte GPIO window at [0xC4, 0xCA), else 0. */
int mgba_shim_has_gpio(const MgbaShim* shim);
int mgba_shim_read_mem(const MgbaShim* shim, uint32_t addr, uint8_t* out, size_t len);
int mgba_shim_write_mem(MgbaShim* shim, uint32_t addr, const uint8_t* data, size_t len);

void mgba_shim_set_keys(MgbaShim* shim, uint32_t keys);
uint32_t mgba_shim_get_keys(const MgbaShim* shim);

#define MGBA_STEP_IRQ      1u /* Pre-instruction IRQ/FIQ preemption */
#define MGBA_STEP_SWI      2u
#define MGBA_STEP_POST_IRQ 4u /* Post-instruction IRQ/FIQ after current instruction retired */

uint32_t mgba_shim_step(MgbaShim* shim, int suppress_swi);
/* Returns 1 and writes the full retired post-instruction CPU state when a
 * post-instruction IRQ fired during the last `mgba_shim_step`, else 0. */
int mgba_shim_post_inst_cpu(const MgbaShim* shim, MgbaCpuState* out);
void mgba_shim_run_frame(MgbaShim* shim);
void mgba_shim_track_wram(MgbaShim* shim);
void mgba_shim_take_dirty(MgbaShim* shim, uint64_t out[2]);
/* Packed entry addresses (bit zero = Thumb). Returns cap+1 on overflow. */
size_t mgba_shim_record_frame(MgbaShim* shim, uint32_t* pcs, size_t cap);
int mgba_shim_is_halted(const MgbaShim* shim);
uint32_t mgba_shim_frame_counter(const MgbaShim* shim);

size_t mgba_shim_state_size(const MgbaShim* shim);
int mgba_shim_save_state(MgbaShim* shim, void* out, size_t len);
int mgba_shim_save_state_named(MgbaShim* shim, uint8_t** out, size_t* out_len, size_t max_bytes);
int mgba_shim_load_state(MgbaShim* shim, const void* data, size_t len);

/* Returns 0 on success (with *out_len == 0 when no savedata is active), -1 on clone failure. */
int mgba_shim_savedata_clone(MgbaShim* shim, uint8_t** out, size_t* out_len);
void mgba_shim_free_savedata(uint8_t* ptr);
int mgba_shim_savedata_restore(MgbaShim* shim, const uint8_t* data, size_t len);

void mgba_shim_set_watches(MgbaShim* shim, const MgbaWatchSpec* specs, size_t count);
size_t mgba_shim_drain_watch_events(
	MgbaShim* shim,
	MgbaWatchEvent* out,
	size_t cap,
	uint32_t* dropped
);

#ifdef __cplusplus
}
#endif

#endif
