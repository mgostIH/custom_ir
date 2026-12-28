/*
 * Minimal C bridge isolating mGBA's compile-flag-sensitive internal struct
 * layouts (struct mCore, struct GBA, struct ARMCore) from safe Rust.
 * All protocol framing, reversibility leases, probe logic, and ARM/Thumb
 * decoding live in safe Rust.
 */
#include "mgba_shim.h"

#include <mgba/core/core.h>
#include <mgba/core/log.h>
#include <mgba/core/serialize.h>
#include <mgba/core/timing.h>
#include <mgba/gba/core.h>
#include <mgba/internal/arm/arm.h>
#include <mgba/internal/arm/isa-inlines.h>
#include <mgba/internal/arm/macros.h>
#include <mgba/internal/gba/gba.h>
#include <mgba/internal/gba/video.h>
#include <mgba-util/vfs.h>

#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

struct MgbaShim {
	/* First member: the callback can recover the owning shim. mCoreSetRTC
	 * borrows it until core->deinit(), before the shim allocation is freed. */
	struct mRTCSource rtc;
	int64_t rtc_epoch;
	struct mCore* core;
	struct GBA* gba;
	struct ARMCore* cpu;
	uint8_t* rom_buf;
	size_t rom_len;
	int rom_mut_flags;
	struct ARMMemory orig_mem;
	bool hooks_installed;
	bool track_wram;
	uint64_t dirty[2];
	struct ARMInterruptHandler orig_irqh;
	bool irqh_installed;
	int32_t last_event_cycles;
	int32_t deferred_event;
	bool yielded;
	bool inst_retired;
	MgbaCpuState post_inst_cpu;
	bool has_post_inst;
	uint32_t step_flags;
	bool suppress_swi;

	MgbaWatchSpec watches[MGBA_SHIM_MAX_WATCHES];
	size_t watch_count;

	MgbaWatchEvent events[MGBA_SHIM_MAX_WATCH_EVENTS];
	size_t event_count;
	uint32_t dropped;
};

static _Thread_local MgbaShim* g_active_shim = NULL;

static void silent_log(
	struct mLogger* logger,
	int category,
	enum mLogLevel level,
	const char* format,
	va_list args
) {
	(void) logger;
	(void) category;
	(void) level;
	(void) format;
	(void) args;
}

static struct mLogger g_silent_logger = { .log = silent_log, .filter = NULL };

static void set_err(char* err, size_t err_cap, const char* fmt, ...) {
	if (!err || err_cap == 0) {
		return;
	}
	va_list args;
	va_start(args, fmt);
	vsnprintf(err, err_cap, fmt, args);
	va_end(args);
}

static bool spans_intersect(uint32_t a_start, uint32_t a_len, uint32_t b_start, uint32_t b_len) {
	uint64_t a_end = (uint64_t) a_start + (uint64_t) a_len;
	uint64_t b_end = (uint64_t) b_start + (uint64_t) b_len;
	return (uint64_t) a_start < b_end && (uint64_t) b_start < a_end;
}

static void record_watch_event(
	MgbaShim* shim,
	uint32_t addr,
	uint32_t width,
	bool is_write,
	const uint8_t old_bytes[4],
	const uint8_t new_bytes[4]
) {
	for (size_t i = 0; i < shim->watch_count; ++i) {
		const MgbaWatchSpec* w = &shim->watches[i];
		if (!spans_intersect(addr, width, w->start, w->len)) {
			continue;
		}
		if (is_write && w->access == 0) {
			continue;
		}
		if (!is_write && w->access == 1) {
			continue;
		}
		if (shim->event_count >= MGBA_SHIM_MAX_WATCH_EVENTS) {
			shim->dropped += 1;
			continue;
		}
		MgbaWatchEvent* ev = &shim->events[shim->event_count++];
		memset(ev, 0, sizeof(*ev));
		ev->watch_index = (uint32_t) i;
		ev->addr = addr;
		ev->width = width;
		ev->is_write = is_write ? 1 : 0;
		ev->is_dma = (shim->cpu->memory.accessSource == mACCESS_DMA || shim->gba->performingDMA != 0) ? 1 : 0;
		memcpy(ev->old_bytes, old_bytes, width);
		memcpy(ev->new_bytes, new_bytes, width);
	}
}

static void read_le_bytes(struct mCore* core, uint32_t addr, uint32_t width, uint8_t out[4]) {
	memset(out, 0, 4);
	for (uint32_t i = 0; i < width; ++i) {
		out[i] = (uint8_t) core->rawRead8(core, addr + i, -1);
	}
}

/* Bus mirrors fold onto the same physical 4 KiB page. This is independent
 * of the bounded watch ring: even a DMA burst of repeated values counts. */
static void mark_store(MgbaShim* shim, uint32_t addr) {
	if (!shim || !shim->track_wram) {
		return;
	}
	switch (addr >> 24) {
	case 2: shim->dirty[0] |= UINT64_C(1) << ((addr >> 12) & 63); break;
	case 3: shim->dirty[1] |= UINT64_C(1) << ((addr >> 12) & 7); break;
	}
}

static void hooked_store8(struct ARMCore* cpu, uint32_t addr, int8_t value, int* cycles) {
	MgbaShim* shim = g_active_shim;
	mark_store(shim, addr);
	if (!shim || shim->watch_count == 0) {
		if (shim) {
			shim->orig_mem.store8(cpu, addr, value, cycles);
		}
		return;
	}
	uint8_t old_b[4] = { 0 };
	uint8_t new_b[4] = { (uint8_t) value, 0, 0, 0 };
	read_le_bytes(shim->core, addr, 1, old_b);
	shim->orig_mem.store8(cpu, addr, value, cycles);
	read_le_bytes(shim->core, addr, 1, new_b);
	record_watch_event(shim, addr, 1, true, old_b, new_b);
}

static void hooked_store16(struct ARMCore* cpu, uint32_t addr, int16_t value, int* cycles) {
	MgbaShim* shim = g_active_shim;
	uint32_t aligned = addr & ~1u;
	mark_store(shim, aligned);
	if (!shim || shim->watch_count == 0) {
		if (shim) {
			shim->orig_mem.store16(cpu, addr, value, cycles);
		}
		return;
	}
	uint8_t old_b[4] = { 0 };
	uint8_t new_b[4] = { 0 };
	read_le_bytes(shim->core, aligned, 2, old_b);
	shim->orig_mem.store16(cpu, addr, value, cycles);
	read_le_bytes(shim->core, aligned, 2, new_b);
	record_watch_event(shim, aligned, 2, true, old_b, new_b);
}

static void hooked_store32(struct ARMCore* cpu, uint32_t addr, int32_t value, int* cycles) {
	MgbaShim* shim = g_active_shim;
	uint32_t aligned = addr & ~3u;
	mark_store(shim, aligned);
	if (!shim || shim->watch_count == 0) {
		if (shim) {
			shim->orig_mem.store32(cpu, addr, value, cycles);
		}
		return;
	}
	uint8_t old_b[4] = { 0 };
	uint8_t new_b[4] = { 0 };
	read_le_bytes(shim->core, aligned, 4, old_b);
	shim->orig_mem.store32(cpu, addr, value, cycles);
	read_le_bytes(shim->core, aligned, 4, new_b);
	record_watch_event(shim, aligned, 4, true, old_b, new_b);
}

/* GBAStoreMultiple chooses the region once, after adjusting the base for
 * direction, then masks each word into that same bank. */
static uint32_t stm_slot(const MgbaShim* shim, uint32_t start, uint32_t i) {
	uint32_t addr = start + i * 4u;
	if (!shim->track_wram) {
		return addr;
	}
	switch (start >> BASE_OFFSET) {
	case GBA_REGION_EWRAM: return GBA_BASE_EWRAM | (addr & (GBA_SIZE_EWRAM - 4));
	case GBA_REGION_IWRAM: return GBA_BASE_IWRAM | (addr & (GBA_SIZE_IWRAM - 4));
	default: return (start & ~OFFSET_MASK) | (addr & OFFSET_MASK);
	}
}

static uint32_t hooked_store_multiple(
	struct ARMCore* cpu,
	uint32_t base_addr,
	int mask,
	enum LSMDirection dir,
	int* cycles
) {
	MgbaShim* shim = g_active_shim;
	if (!shim || (!shim->track_wram && shim->watch_count == 0)) {
		return shim ? shim->orig_mem.storeMultiple(cpu, base_addr, mask, dir, cycles) : base_addr;
	}
	/* Compute effective ascending slot addresses matching ARM7TDMI LDM/STM. */
	uint32_t count = 0;
	for (int r = 0; r < 16; ++r) {
		if (mask & (1 << r)) {
			count += 1;
		}
	}
	uint32_t aligned_base = base_addr & ~3u;
	uint32_t start = aligned_base;
	switch (dir) {
	case LSM_IA: start = aligned_base; break;
	case LSM_IB: start = aligned_base + 4u; break;
	case LSM_DA: start = aligned_base - count * 4u + 4u; break;
	case LSM_DB: start = aligned_base - count * 4u; break;
	}
	if (shim->track_wram) {
		mark_store(shim, start);
		if (count > 1) {
			mark_store(shim, stm_slot(shim, start, count - 1));
		}
	}
	if (!shim->watch_count) {
		return shim->orig_mem.storeMultiple(cpu, base_addr, mask, dir, cycles);
	}
	uint8_t old_words[16][4];
	memset(old_words, 0, sizeof(old_words));
	for (uint32_t i = 0; i < count; ++i) {
		read_le_bytes(shim->core, stm_slot(shim, start, i), 4, old_words[i]);
	}
	uint32_t ret = shim->orig_mem.storeMultiple(cpu, base_addr, mask, dir, cycles);
	for (uint32_t i = 0; i < count; ++i) {
		uint8_t new_b[4] = { 0 };
		uint32_t eff = start + i * 4u;
		uint32_t phys = stm_slot(shim, start, i);
		read_le_bytes(shim->core, phys, 4, new_b);
		record_watch_event(shim, eff, 4, true, old_words[i], new_b);
	}
	return ret;
}

static uint32_t hooked_load8(struct ARMCore* cpu, uint32_t addr, int* cycles) {
	MgbaShim* shim = g_active_shim;
	if (!shim) {
		return 0;
	}
	uint32_t val = shim->orig_mem.load8(cpu, addr, cycles);
	if (shim->watch_count > 0) {
		uint8_t b[4] = { (uint8_t) val, 0, 0, 0 };
		record_watch_event(shim, addr, 1, false, b, b);
	}
	return val;
}

static uint32_t hooked_load16(struct ARMCore* cpu, uint32_t addr, int* cycles) {
	MgbaShim* shim = g_active_shim;
	if (!shim) {
		return 0;
	}
	uint32_t val = shim->orig_mem.load16(cpu, addr, cycles);
	if (shim->watch_count > 0) {
		uint32_t aligned = addr & ~1u;
		uint8_t b[4] = { 0 };
		read_le_bytes(shim->core, aligned, 2, b);
		record_watch_event(shim, aligned, 2, false, b, b);
	}
	return val;
}

static uint32_t hooked_load32(struct ARMCore* cpu, uint32_t addr, int* cycles) {
	MgbaShim* shim = g_active_shim;
	if (!shim) {
		return 0;
	}
	uint32_t val = shim->orig_mem.load32(cpu, addr, cycles);
	if (shim->watch_count > 0) {
		uint32_t aligned = addr & ~3u;
		uint8_t b[4] = { 0 };
		read_le_bytes(shim->core, aligned, 4, b);
		record_watch_event(shim, aligned, 4, false, b, b);
	}
	return val;
}

static uint32_t hooked_load_multiple(
	struct ARMCore* cpu,
	uint32_t base_addr,
	int mask,
	enum LSMDirection dir,
	int* cycles
) {
	MgbaShim* shim = g_active_shim;
	uint32_t ret = shim->orig_mem.loadMultiple(cpu, base_addr, mask, dir, cycles);
	if (!shim || shim->watch_count == 0) {
		return ret;
	}
	uint32_t count = 0;
	for (int r = 0; r < 16; ++r) {
		if (mask & (1 << r)) {
			count += 1;
		}
	}
	uint32_t aligned_base = base_addr & ~3u;
	uint32_t start = aligned_base;
	switch (dir) {
	case LSM_IA: start = aligned_base; break;
	case LSM_IB: start = aligned_base + 4u; break;
	case LSM_DA: start = aligned_base - count * 4u + 4u; break;
	case LSM_DB: start = aligned_base - count * 4u; break;
	}
	for (uint32_t i = 0; i < count; ++i) {
		uint8_t b[4] = { 0 };
		uint32_t a = start + i * 4u;
		read_le_bytes(shim->core, a, 4, b);
		record_watch_event(shim, a, 4, false, b, b);
	}
	return ret;
}

static void install_hooks(MgbaShim* shim) {
	if (shim->hooks_installed) {
		return;
	}
	shim->orig_mem = shim->cpu->memory;
	shim->cpu->memory.store8 = hooked_store8;
	shim->cpu->memory.store16 = hooked_store16;
	shim->cpu->memory.store32 = hooked_store32;
	shim->cpu->memory.storeMultiple = hooked_store_multiple;
	shim->cpu->memory.load8 = hooked_load8;
	shim->cpu->memory.load16 = hooked_load16;
	shim->cpu->memory.load32 = hooked_load32;
	shim->cpu->memory.loadMultiple = hooked_load_multiple;
	shim->hooks_installed = true;
}

static void remove_hooks(MgbaShim* shim) {
	if (!shim->hooks_installed) {
		return;
	}
	shim->cpu->memory.store8 = shim->orig_mem.store8;
	shim->cpu->memory.store16 = shim->orig_mem.store16;
	shim->cpu->memory.store32 = shim->orig_mem.store32;
	shim->cpu->memory.storeMultiple = shim->orig_mem.storeMultiple;
	shim->cpu->memory.load8 = shim->orig_mem.load8;
	shim->cpu->memory.load16 = shim->orig_mem.load16;
	shim->cpu->memory.load32 = shim->orig_mem.load32;
	shim->cpu->memory.loadMultiple = shim->orig_mem.loadMultiple;
	shim->hooks_installed = false;
}

static void snapshot_cpu_state(const struct ARMCore* cpu, MgbaCpuState* out) {
	for (int i = 0; i < 16; ++i) {
		out->gprs[i] = (uint32_t) cpu->gprs[i];
	}
	uint32_t thumb = cpu->executionMode == MODE_THUMB ? 1u : 0u;
	out->thumb = thumb;
	out->cpsr = (uint32_t) cpu->cpsr.packed;
	out->spsr = (uint32_t) cpu->spsr.packed;
	uint32_t pipe = thumb ? WORD_SIZE_THUMB : WORD_SIZE_ARM;
	out->gprs[ARM_PC] = (uint32_t) cpu->gprs[ARM_PC] - pipe;
}

static void hooked_process_events(struct ARMCore* cpu) {
	MgbaShim* shim = g_active_shim;
	if (!shim || !shim->orig_irqh.processEvents) {
		return;
	}
	if (cpu->cycles != shim->last_event_cycles) {
		shim->inst_retired = true;
	}
	enum PrivilegeMode before_mode = (enum PrivilegeMode) cpu->cpsr.priv;
	uint32_t before_pc = (uint32_t) cpu->gprs[ARM_PC];
	MgbaCpuState before_cpu;
	snapshot_cpu_state(cpu, &before_cpu);
	shim->orig_irqh.processEvents(cpu);
	shim->last_event_cycles = cpu->cycles;
	/* ARMRun repeats processEvents while due. GBAProcessEvents can return
	 * still due after HALT or a frame-ending DMA. Yield from the post-step
	 * loop just as ARMRunLoop does; restore the real deadline before returning. */
	if (shim->track_wram && (shim->inst_retired || cpu->halted) && cpu->cycles >= cpu->nextEvent) {
		shim->deferred_event = cpu->nextEvent;
		shim->yielded = true;
		cpu->nextEvent = INT32_MAX;
	}
	enum PrivilegeMode after_mode = (enum PrivilegeMode) cpu->cpsr.priv;
	uint32_t after_pc = (uint32_t) cpu->gprs[ARM_PC];
	if ((after_mode == MODE_IRQ && after_pc == BASE_IRQ + WORD_SIZE_ARM
			&& (before_mode != MODE_IRQ || before_pc != BASE_IRQ + WORD_SIZE_ARM))
		|| (after_mode == MODE_FIQ && after_pc == BASE_FIQ + WORD_SIZE_ARM
			&& (before_mode != MODE_FIQ || before_pc != BASE_FIQ + WORD_SIZE_ARM))) {
		if (!shim->inst_retired) {
			shim->step_flags |= MGBA_STEP_IRQ;
		} else {
			shim->step_flags |= MGBA_STEP_POST_IRQ;
			if (!shim->has_post_inst) {
				shim->post_inst_cpu = before_cpu;
				shim->has_post_inst = true;
			}
		}
	}
}

static void hooked_swi16(struct ARMCore* cpu, int immediate) {
	MgbaShim* shim = g_active_shim;
	if (shim) {
		shim->step_flags |= MGBA_STEP_SWI;
		if (shim->suppress_swi) {
			return;
		}
		if (shim->orig_irqh.swi16) {
			shim->orig_irqh.swi16(cpu, immediate);
		}
	}
}

static void hooked_swi32(struct ARMCore* cpu, int immediate) {
	MgbaShim* shim = g_active_shim;
	if (shim) {
		shim->step_flags |= MGBA_STEP_SWI;
		if (shim->suppress_swi) {
			return;
		}
		if (shim->orig_irqh.swi32) {
			shim->orig_irqh.swi32(cpu, immediate);
		}
	}
}

static void hooked_hit_illegal(struct ARMCore* cpu, uint32_t opcode) {
	MgbaShim* shim = g_active_shim;
	if (shim) {
		shim->step_flags |= MGBA_STEP_SWI;
		if (shim->suppress_swi) {
			return;
		}
		if (shim->orig_irqh.hitIllegal) {
			shim->orig_irqh.hitIllegal(cpu, opcode);
		}
	}
}

static void install_irq_hooks(MgbaShim* shim) {
	if (shim->irqh_installed) {
		return;
	}
	shim->orig_irqh = shim->cpu->irqh;
	shim->cpu->irqh.processEvents = hooked_process_events;
	shim->cpu->irqh.swi16 = hooked_swi16;
	shim->cpu->irqh.swi32 = hooked_swi32;
	shim->cpu->irqh.hitIllegal = hooked_hit_illegal;
	shim->irqh_installed = true;
}

static void remove_irq_hooks(MgbaShim* shim) {
	if (!shim->irqh_installed) {
		return;
	}
	shim->cpu->irqh = shim->orig_irqh;
	shim->irqh_installed = false;
}

static int check_rom_mutated_fast(const MgbaShim* shim) {
	if (!shim || !shim->gba) {
		return 0;
	}
	int flags = 0;
	const struct GBAMemory* mem = &shim->gba->memory;
	if (mem->agbPrintBuffer != NULL || mem->agbPrintProtect != 0) {
		flags |= MGBA_ROM_MUT_BYTES;
	}
	if (mem->hw.readWrite != 0) {
		flags |= MGBA_ROM_MUT_GPIO;
	}
	return flags;
}

static int check_rom_mutated_now(const MgbaShim* shim) {
	int flags = check_rom_mutated_fast(shim);
	if (!shim || !shim->gba) {
		return flags;
	}
	const struct GBAMemory* mem = &shim->gba->memory;
	if (shim->rom_buf && shim->rom_len > 0 && mem->rom) {
		if (mem->romSize < shim->rom_len) {
			flags |= MGBA_ROM_MUT_BYTES;
			return flags;
		}
		const uint8_t* rom = (const uint8_t*) mem->rom;
		/* mGBA maps cartridge GPIO registers (RTC/solar/rumble) directly into
		 * the 6-byte ROM MMIO window [0xC4, 0xCA) when mem->hw.gpioBase is set.
		 * Treat changes strictly inside [0xC4, 0xCA) on a GPIO-enabled cart as
		 * MGBA_ROM_MUT_GPIO (VerifiedAtStop), and any mutation outside that
		 * window (or anywhere when GPIO is absent) as MGBA_ROM_MUT_BYTES (Diverged). */
		if (mem->hw.gpioBase != NULL && shim->rom_len >= 0xCA) {
			if (memcmp(rom, shim->rom_buf, 0xC4) != 0 ||
			    memcmp(rom + 0xCA, shim->rom_buf + 0xCA, shim->rom_len - 0xCA) != 0) {
				flags |= MGBA_ROM_MUT_BYTES;
			}
			if (memcmp(rom + 0xC4, shim->rom_buf + 0xC4, 6) != 0) {
				flags |= MGBA_ROM_MUT_GPIO;
			}
		} else if (memcmp(rom, shim->rom_buf, shim->rom_len) != 0) {
			flags |= MGBA_ROM_MUT_BYTES;
		}
	}
	return flags;
}

static void clear_rtc_offset(MgbaShim* shim) {
	if (shim->rtc_epoch) {
		/* A save trailer can contribute a wall-clock offset. Do not disturb
		 * the serial transaction or the seven BCD bytes already latched. */
		shim->gba->memory.hw.rtc.offset = 0;
	}
}

static time_t frame_time(struct mRTCSource* source) {
	MgbaShim* shim = (MgbaShim*) source;
	clear_rtc_offset(shim);
	return (time_t) (shim->rtc_epoch + shim->core->frameCounter(shim->core) / 60);
}

static int state_flags(const MgbaShim* shim) {
	/* EXTDATA_RTC selects the generic clock override. In pinned sessions
	 * only the hardware state (including frame and GPIO latch) may rewind. */
	return SAVESTATE_SAVEDATA | (shim->rtc_epoch ? 0 : SAVESTATE_RTC);
}

int mgba_shim_supports_pinned_rtc(void) {
	return sizeof(time_t) >= sizeof(int64_t);
}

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
) {
	if (!rom_data || rom_len == 0 || !out) {
		set_err(err, err_cap, "missing or empty ROM buffer");
		return -1;
	}
	*out = NULL;
	if (rtc_epoch && !mgba_shim_supports_pinned_rtc()) {
		set_err(err, err_cap, "--rtc-epoch requires 64-bit time_t");
		return -1;
	}
	size_t alloc_len = rom_len < 0x200 ? 0x200 : rom_len;
	uint8_t* rom_buf = calloc(alloc_len, 1);
	if (!rom_buf) {
		set_err(err, err_cap, "out of memory copying ROM buffer");
		return -1;
	}
	memcpy(rom_buf, rom_data, rom_len);
	struct VFile* rom_vf = VFileFromConstMemory(rom_buf, rom_len);
	if (!rom_vf) {
		free(rom_buf);
		set_err(err, err_cap, "VFileFromConstMemory failed");
		return -1;
	}
	mLogSetDefaultLogger(&g_silent_logger);

	MgbaShim* shim = calloc(1, sizeof(*shim));
	if (!shim) {
		rom_vf->close(rom_vf);
		free(rom_buf);
		set_err(err, err_cap, "out of memory");
		return -1;
	}
	shim->rom_buf = rom_buf;
	shim->rom_len = rom_len;

	struct mCore* core = mCoreCreate(mPLATFORM_GBA);
	if (!core) {
		rom_vf->close(rom_vf);
		free(shim->rom_buf);
		free(shim);
		set_err(err, err_cap, "mCoreCreate(mPLATFORM_GBA) failed");
		return -1;
	}
	if (!core->init(core)) {
		/* _GBACoreInit may fail before initializing core->cpu / core->board; do not call deinit. */
		rom_vf->close(rom_vf);
		free(core);
		free(shim->rom_buf);
		free(shim);
		set_err(err, err_cap, "mCore init failed");
		return -1;
	}
	mCoreInitConfig(core, NULL);
	core->opts.skipBios = skip_bios ? true : false;
	core->opts.audioBuffers = 0;
	core->loadConfig(core, &core->config);

	if (!core->loadROM(core, rom_vf)) {
		rom_vf->close(rom_vf);
		core->deinit(core);
		free(shim->rom_buf);
		free(shim);
		set_err(err, err_cap, "mCore loadROM rejected: <memory>");
		return -1;
	}

	if (has_save) {
		/* Load save data exclusively into a private, emulator-owned writable
		 * memory VFile so the caller's `--save` path is never opened R/W or mutated. */
		struct VFile* save_vf = VFileMemChunk(save_data, save_len);
		if (!save_vf) {
			core->deinit(core);
			free(shim->rom_buf);
			free(shim);
			set_err(err, err_cap, "VFileMemChunk failed for save data");
			return -1;
		}
		if (!core->loadSave(core, save_vf)) {
			save_vf->close(save_vf);
			core->deinit(core);
			free(shim->rom_buf);
			free(shim);
			set_err(err, err_cap, "mCore loadSave rejected in-memory save data");
			return -1;
		}
	}

	shim->core = core;
	shim->gba = (struct GBA*) core->board;
	shim->cpu = (struct ARMCore*) core->cpu;
	if (rtc_epoch) {
		shim->rtc_epoch = rtc_epoch;
		shim->rtc = (struct mRTCSource) { .unixTime = frame_time };
		mCoreSetRTC(core, &shim->rtc);
		clear_rtc_offset(shim);
	}
	/* Never skip instructions during deterministic stepping or watchpoints. */
	shim->gba->idleOptimization = IDLE_LOOP_IGNORE;
	core->reset(core);
	clear_rtc_offset(shim);

	if (has_state) {
		if (!state_data || state_len == 0) {
			core->deinit(core);
			free(shim->rom_buf);
			free(shim);
			set_err(err, err_cap, "empty or missing savestate buffer");
			return -1;
		}
		/* Load savestate exclusively from the bounded, caller-owned memory buffer
		 * so the C shim never reopens `state_path` via VFileOpen (no TOCTOU/FIFO). */
		struct VFile* state_vf = VFileFromConstMemory(state_data, state_len);
		if (!state_vf) {
			core->deinit(core);
			free(shim->rom_buf);
			free(shim);
			set_err(err, err_cap, "VFileFromConstMemory failed for savestate data");
			return -1;
		}
		bool ok = mCoreLoadStateNamed(core, state_vf, state_flags(shim));
		state_vf->close(state_vf);
		clear_rtc_offset(shim);
		if (!ok) {
			core->deinit(core);
			free(shim->rom_buf);
			free(shim);
			set_err(err, err_cap, "mCoreLoadStateNamed failed on in-memory savestate buffer");
			return -1;
		}
	}

	shim->rom_mut_flags |= check_rom_mutated_now(shim);

	*out = shim;
	return 0;
}

int mgba_shim_rom_mutated(const MgbaShim* shim) {
	if (!shim) {
		return 0;
	}
	return shim->rom_mut_flags | check_rom_mutated_now(shim);
}

void mgba_shim_close(MgbaShim* shim) {
	if (!shim) {
		return;
	}
	remove_hooks(shim);
	remove_irq_hooks(shim);
	if (shim->core) {
		shim->core->deinit(shim->core);
	}
	free(shim->rom_buf);
	free(shim);
}

void mgba_shim_read_cpu(const MgbaShim* shim, MgbaCpuState* out) {
	const struct ARMCore* cpu = shim->cpu;
	for (int i = 0; i < ARM_PC; ++i) {
		out->gprs[i] = (uint32_t) cpu->gprs[i];
	}
	uint32_t width = cpu->executionMode == MODE_THUMB ? WORD_SIZE_THUMB : WORD_SIZE_ARM;
	out->gprs[ARM_PC] = (uint32_t) cpu->gprs[ARM_PC] - width;
	out->cpsr = (uint32_t) cpu->cpsr.packed;
	out->spsr = (uint32_t) cpu->spsr.packed;
	out->thumb = cpu->executionMode == MODE_THUMB ? 1u : 0u;
}

int mgba_shim_write_cpu(MgbaShim* shim, const MgbaCpuState* in) {
	struct ARMCore* cpu = shim->cpu;
	bool want_thumb = in->thumb != 0;
	uint32_t new_pc = in->gprs[ARM_PC] & (want_thumb ? ~1u : ~3u);
	uint32_t new_cpsr = in->cpsr & 0xF00000FFu;
	if (want_thumb) {
		new_cpsr |= 0x20u;
	} else {
		new_cpsr &= ~0x20u;
	}
	for (int i = 0; i < ARM_PC; ++i) {
		cpu->gprs[i] = (int32_t) in->gprs[i];
	}
	cpu->cpsr.packed = (int32_t) new_cpsr;
	if (cpu->irqh.readCPSR) {
		cpu->irqh.readCPSR(cpu);
	}
	cpu->executionMode = want_thumb ? MODE_THUMB : MODE_ARM;
	cpu->gprs[ARM_PC] = (int32_t) new_pc;
	if (want_thumb) {
		ThumbWritePC(cpu);
	} else {
		ARMWritePC(cpu);
	}
	return 0;
}

size_t mgba_shim_rom_size(const MgbaShim* shim) {
	return shim->core->romSize(shim->core);
}

int mgba_shim_has_gpio(const MgbaShim* shim) {
	if (!shim || !shim->gba) {
		return 0;
	}
	return (shim->gba->memory.hw.gpioBase != NULL && shim->rom_len >= 0xCA) ? 1 : 0;
}

int mgba_shim_read_mem(const MgbaShim* shim, uint32_t addr, uint8_t* out, size_t len) {
	if (!out && len > 0) {
		return -1;
	}
	if ((uint64_t) addr + (uint64_t) len > (uint64_t) UINT32_MAX + 1u) {
		return -1;
	}
	for (size_t i = 0; i < len; ++i) {
		out[i] = (uint8_t) shim->core->rawRead8(shim->core, addr + (uint32_t) i, -1);
	}
	return 0;
}

int mgba_shim_write_mem(MgbaShim* shim, uint32_t addr, const uint8_t* data, size_t len) {
	if (!data && len > 0) {
		return -1;
	}
	if ((uint64_t) addr + (uint64_t) len > (uint64_t) UINT32_MAX + 1u) {
		return -1;
	}
	const struct ARMMemory* mem = shim->hooks_installed ? &shim->orig_mem : &shim->cpu->memory;
	int dummy_cycles = 0;
	size_t i = 0;
	while (i < len) {
		uint32_t cur = addr + (uint32_t) i;
		if (cur >= 0x04000000u && cur < 0x04000400u) {
			/* Bypass watch hooks so host `apply()` never drops writes when
			 * `g_active_shim == NULL`, and keep aligned 16/32-bit IO writes
			 * atomic to preserve write-one-to-clear registers like REG_IF. */
			if ((cur & 3u) == 0 && i + 4 <= len) {
				uint32_t val = (uint32_t) data[i]
					| ((uint32_t) data[i + 1] << 8)
					| ((uint32_t) data[i + 2] << 16)
					| ((uint32_t) data[i + 3] << 24);
				mem->store32(shim->cpu, cur, (int32_t) val, &dummy_cycles);
				i += 4;
			} else if ((cur & 1u) == 0 && i + 2 <= len) {
				uint16_t val = (uint16_t) data[i] | ((uint16_t) data[i + 1] << 8);
				mem->store16(shim->cpu, cur, (int16_t) val, &dummy_cycles);
				i += 2;
			} else {
				mem->store8(shim->cpu, cur, (int8_t) data[i], &dummy_cycles);
				i += 1;
			}
		} else {
			shim->core->rawWrite8(shim->core, cur, -1, data[i]);
			i += 1;
		}
	}
	return 0;
}

void mgba_shim_set_keys(MgbaShim* shim, uint32_t keys) {
	shim->core->setKeys(shim->core, keys & 0x3FFu);
}

uint32_t mgba_shim_get_keys(const MgbaShim* shim) {
	return shim->core->getKeys(shim->core) & 0x3FFu;
}

uint32_t mgba_shim_step(MgbaShim* shim, int suppress_swi) {
	install_irq_hooks(shim);
	if (shim->watch_count > 0) {
		install_hooks(shim);
	}
	shim->step_flags = 0;
	shim->inst_retired = false;
	shim->has_post_inst = false;
	memset(&shim->post_inst_cpu, 0, sizeof(shim->post_inst_cpu));
	shim->last_event_cycles = shim->cpu->cycles;
	shim->suppress_swi = suppress_swi != 0;
	g_active_shim = shim;
	if (shim->track_wram && shim->cpu->halted) {
		/* Do not enter ARMRun's pre-instruction event loop while halted. */
		if (shim->cpu->cycles < shim->cpu->nextEvent) {
			shim->cpu->cycles = shim->cpu->nextEvent;
			/* Waiting for an IRQ did not retire an instruction. */
			shim->last_event_cycles = shim->cpu->cycles;
		}
		hooked_process_events(shim->cpu);
	} else {
		shim->core->step(shim->core);
	}
	if (shim->yielded) {
		shim->cpu->nextEvent = shim->deferred_event;
		shim->yielded = false;
	}
	g_active_shim = NULL;
	shim->suppress_swi = false;
	shim->rom_mut_flags |= check_rom_mutated_fast(shim);
	return shim->step_flags;
}

int mgba_shim_post_inst_cpu(const MgbaShim* shim, MgbaCpuState* out) {
	if (!shim || !shim->has_post_inst || !out) {
		return 0;
	}
	*out = shim->post_inst_cpu;
	return 1;
}

void mgba_shim_track_wram(MgbaShim* shim) {
	shim->track_wram = true;
	install_hooks(shim);
}

void mgba_shim_take_dirty(MgbaShim* shim, uint64_t out[2]) {
	memcpy(out, shim->dirty, sizeof(shim->dirty));
	memset(shim->dirty, 0, sizeof(shim->dirty));
}

/* mCore::runFrame doesn't expose instruction entries. Keep the loop in C
 * for v9, with the same IRQ classification and HALT exclusion as step().
 * Bulk playback never queues per-probe events. The v8 path below is intact. */
size_t mgba_shim_record_frame(MgbaShim* shim, uint32_t* pcs, size_t cap) {
	uint32_t start = shim->core->frameCounter(shim->core);
	uint32_t start_cycle = mTimingCurrentTime(&shim->gba->timing);
	size_t watches = shim->watch_count;
	shim->watch_count = 0;
	size_t count = 0;
	install_irq_hooks(shim);
	/* Match _GBACoreRunFrame's unsigned elapsed-time bound, including wrap. */
	while (shim->core->frameCounter(shim->core) == start &&
			(uint32_t) mTimingCurrentTime(&shim->gba->timing) - start_cycle < VIDEO_TOTAL_LENGTH + VIDEO_HORIZONTAL_LENGTH) {
		if (shim->cpu->cycles >= shim->cpu->nextEvent) {
			g_active_shim = shim;
			shim->orig_irqh.processEvents(shim->cpu);
			g_active_shim = NULL;
			continue;
		}
		bool halted = shim->cpu->halted != 0;
		bool thumb = shim->cpu->executionMode == MODE_THUMB;
		uint32_t pc = (uint32_t) shim->cpu->gprs[ARM_PC] - (thumb ? WORD_SIZE_THUMB : WORD_SIZE_ARM);
		uint32_t flags = mgba_shim_step(shim, 0);
		if (!halted && !(flags & MGBA_STEP_IRQ)) {
			if (count < cap) {
				pcs[count++] = thumb ? (pc | 1u) : (pc & ~3u);
			} else {
				count = cap + 1;
			}
		}
	}
	shim->watch_count = watches;
	shim->rom_mut_flags |= check_rom_mutated_now(shim);
	return count;
}

void mgba_shim_run_frame(MgbaShim* shim) {
	if (shim->watch_count > 0) {
		remove_hooks(shim);
	}
	remove_irq_hooks(shim);
	shim->core->runFrame(shim->core);
	shim->rom_mut_flags |= check_rom_mutated_now(shim);
}

int mgba_shim_is_halted(const MgbaShim* shim) {
	return shim->cpu->halted != 0 ? 1 : 0;
}

uint32_t mgba_shim_frame_counter(const MgbaShim* shim) {
	return shim->core->frameCounter(shim->core);
}

size_t mgba_shim_state_size(const MgbaShim* shim) {
	return shim->core->stateSize(shim->core);
}

int mgba_shim_save_state(MgbaShim* shim, void* out, size_t len) {
	if (!out || len < shim->core->stateSize(shim->core)) {
		return -1;
	}
	return shim->core->saveState(shim->core, out) ? 0 : -1;
}

int mgba_shim_save_state_named(MgbaShim* shim, uint8_t** out, size_t* out_len, size_t max_bytes) {
	if (!shim || !shim->core || !out || !out_len || max_bytes == 0) {
		return -1;
	}
	*out = NULL;
	*out_len = 0;
	struct VFile* vf = VFileMemChunk(NULL, 0);
	if (!vf) {
		return -1;
	}
	bool ok = mCoreSaveStateNamed(shim->core, vf, state_flags(shim));
	if (!ok) {
		vf->close(vf);
		return -1;
	}
	ssize_t sz = vf->size(vf);
	if (sz <= 0 || (size_t) sz > max_bytes) {
		vf->close(vf);
		return -1;
	}
	uint8_t* buf = malloc((size_t) sz);
	if (!buf) {
		vf->close(vf);
		return -1;
	}
	vf->seek(vf, 0, SEEK_SET);
	ssize_t got = vf->read(vf, buf, (size_t) sz);
	vf->close(vf);
	if (got != sz) {
		free(buf);
		return -1;
	}
	*out = buf;
	*out_len = (size_t) sz;
	return 0;
}

int mgba_shim_load_state(MgbaShim* shim, const void* data, size_t len) {
	if (!data || len < shim->core->stateSize(shim->core)) {
		return -1;
	}
	bool ok = shim->core->loadState(shim->core, data);
	clear_rtc_offset(shim);
	/* Keep idle loop optimization disabled after restoring any state. */
	shim->gba->idleOptimization = IDLE_LOOP_IGNORE;
	return ok ? 0 : -1;
}

int mgba_shim_savedata_clone(MgbaShim* shim, uint8_t** out, size_t* out_len) {
	if (!shim || !out || !out_len) {
		return -1;
	}
	*out = NULL;
	*out_len = 0;
	if (!shim->core || !shim->gba) {
		return -1;
	}
	size_t expected = GBASavedataSize(&shim->gba->memory.savedata);
	if (expected == 0) {
		return 0;
	}
	if (!shim->core->savedataClone) {
		return -1;
	}
	void* buf = NULL;
	size_t n = shim->core->savedataClone(shim->core, &buf);
	if (n == 0 || !buf) {
		if (buf) {
			free(buf);
		}
		return -1;
	}
	*out = (uint8_t*) buf;
	*out_len = n;
	return 0;
}

void mgba_shim_free_savedata(uint8_t* ptr) {
	free(ptr);
}

int mgba_shim_savedata_restore(MgbaShim* shim, const uint8_t* data, size_t len) {
	if (len == 0) {
		return 0;
	}
	if (!data || !shim->core->savedataRestore) {
		return -1;
	}
	bool ok = shim->core->savedataRestore(shim->core, data, len, false);
	clear_rtc_offset(shim);
	return ok ? 0 : -1;
}

void mgba_shim_set_watches(MgbaShim* shim, const MgbaWatchSpec* specs, size_t count) {
	if (count > MGBA_SHIM_MAX_WATCHES) {
		count = MGBA_SHIM_MAX_WATCHES;
	}
	shim->watch_count = count;
	if (count > 0 && specs) {
		memcpy(shim->watches, specs, count * sizeof(MgbaWatchSpec));
	}
	if (count || shim->track_wram) {
		install_hooks(shim);
	} else {
		remove_hooks(shim);
	}
}

size_t mgba_shim_drain_watch_events(
	MgbaShim* shim,
	MgbaWatchEvent* out,
	size_t cap,
	uint32_t* dropped
) {
	size_t n = shim->event_count < cap ? shim->event_count : cap;
	if (n > 0 && out) {
		memcpy(out, shim->events, n * sizeof(MgbaWatchEvent));
	}
	if (dropped) {
		*dropped = shim->dropped;
	}
	shim->event_count = 0;
	shim->dropped = 0;
	return n;
}
