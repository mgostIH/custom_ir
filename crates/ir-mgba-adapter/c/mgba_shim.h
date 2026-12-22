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
	uint8_t pad[3];
	uint8_t old_bytes[4];
	uint8_t new_bytes[4];
} MgbaWatchEvent;

typedef struct MgbaCpuState {
	uint32_t gprs[16]; /* gprs[15] is the architectural next-instruction PC (pipeline adjusted). */
	uint32_t cpsr;
	uint32_t spsr;
	uint32_t thumb; /* 0 = ARM, 1 = Thumb */
} MgbaCpuState;

int mgba_shim_open(
	const char* rom_path,
	const char* save_path,
	const char* state_path,
	int skip_bios,
	MgbaShim** out,
	char* err,
	size_t err_cap
);
int mgba_shim_open_buffer(
	const uint8_t* rom_data,
	size_t rom_len,
	const char* save_path,
	const char* state_path,
	int skip_bios,
	MgbaShim** out,
	char* err,
	size_t err_cap
);
void mgba_shim_close(MgbaShim* shim);

void mgba_shim_read_cpu(const MgbaShim* shim, MgbaCpuState* out);
int mgba_shim_write_cpu(MgbaShim* shim, const MgbaCpuState* in);

size_t mgba_shim_rom_size(const MgbaShim* shim);
int mgba_shim_read_mem(const MgbaShim* shim, uint32_t addr, uint8_t* out, size_t len);
int mgba_shim_write_mem(MgbaShim* shim, uint32_t addr, const uint8_t* data, size_t len);

void mgba_shim_set_keys(MgbaShim* shim, uint32_t keys);
uint32_t mgba_shim_get_keys(const MgbaShim* shim);

#define MGBA_STEP_IRQ 1u
#define MGBA_STEP_SWI 2u

uint32_t mgba_shim_step(MgbaShim* shim, int suppress_swi);
void mgba_shim_run_frame(MgbaShim* shim);
int mgba_shim_is_halted(const MgbaShim* shim);
uint32_t mgba_shim_frame_counter(const MgbaShim* shim);

size_t mgba_shim_state_size(const MgbaShim* shim);
int mgba_shim_save_state(MgbaShim* shim, void* out, size_t len);
int mgba_shim_load_state(MgbaShim* shim, const void* data, size_t len);

/* Returns malloc'd copy of cartridge savedata (SRAM/Flash/EEPROM); caller frees via mgba_shim_free_savedata. */
size_t mgba_shim_savedata_clone(MgbaShim* shim, uint8_t** out);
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
