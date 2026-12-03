/* Headless GBA trace v1. Build with capture_mgba.py against mGBA's actual C_DEFINES. */
#include <mgba/core/core.h>
#include <mgba/core/log.h>
#include <mgba/core/version.h>
#include <mgba/gba/core.h>
#include <mgba/internal/gba/gba.h>
#include <mgba-util/vfs.h>

#include <errno.h>
#include <fcntl.h>
#include <inttypes.h>
#include <signal.h>
#include <stdarg.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/stat.h>
#include <unistd.h>

#if __BYTE_ORDER__ != __ORDER_LITTLE_ENDIAN__
#error "The trace snapshots require a little-endian mGBA host"
#endif

/* Bound ROM execution, trace size, and output even if the core never returns. */
enum {
	MAX_FRAME = 3600,
	MAX_WAIT = 200000,
	MAX_STEPS = 65536,
	MAX_RECORDS = 1000000,
	MAX_DRAINS = 4096,
	MAX_KEYS = 0x3ff,
	UNSET = UINT16_MAX,
	TIME_LIMIT = 90,
};

struct Options {
	const char* rom;
	const char* output;
	uint32_t frame;
	uint32_t pc;
	uint32_t skip;
	uint32_t steps;
	uint16_t override;
	bool hasPC;
	bool pulseA;
	uint16_t keys[MAX_FRAME + 1];
};

struct Cpu {
	uint32_t cpsr;
	uint32_t regs[16];
};

struct Snapshot {
	uint32_t base;
	const void* data;
	size_t size;
};

enum Phase { PRE, INSTRUCTION, POST };
enum BLPredecessor { BL_UNKNOWN, BL_NOT_PREFIX, BL_EXECUTED_PREFIX };
typedef void (*TimingCallback)(struct mTiming*, void*, uint32_t);

/* The core's callbacks have no user-data parameter. This process runs one core. */
static struct {
	FILE* out;
	struct GBA* gba;
	struct ARMMemory memory;
	void (*process)(struct ARMCore*);
	TimingCallback dma;
	TimingCallback irq;
	enum Phase phase;
	bool processing;
	unsigned drains;
	unsigned memoryDepth;
	unsigned refills;
	unsigned records;
	int channel;
	unsigned dmaWidth;
	unsigned dmaRead;
	unsigned dmaWrite;
	uint32_t dmaSource;
	uint32_t dmaDest;
	bool dmaPrime;
	struct Cpu before;
	struct Cpu boundary;
	uint32_t opcode;
	enum BLPredecessor blPredecessor;
	bool inWindow;
} trace;

static _Noreturn void fail(const char* fmt, ...) {
	va_list args;
	va_start(args, fmt);
	fputs("mgba_trace: ", stderr);
	vfprintf(stderr, fmt, args);
	fputc('\n', stderr);
	va_end(args);
	exit(EXIT_FAILURE);
}

static void deadline(int sig) {
	(void) sig;
	static const char message[] = "mgba_trace: core execution exceeded wall-clock limit\n";
	(void) write(STDERR_FILENO, message, sizeof(message) - 1);
	_Exit(EXIT_FAILURE);
}

static void usage(FILE* out) {
	fprintf(out, "Usage: mgba_trace --rom FILE --output FILE --frame N --steps N\n"
		"       [--pc HEX] [--skip-steps N] [--pulse-a]\n"
		"       [--keys FIRST[:LAST]=HEX]... [--override-keys HEX]\n"
		"Frames are zero-based; decimal ranges are inclusive and nonoverlapping.\n"
		"Keys are active-high masks; ranges replace the default (no keys or A when frame%%30==1).\n"
		"Skip instructions in the selected frame, then look for PC within that frame.\n"
		"Capture holds that frame's keys (or override) for the entire window.\n"
		"Limits: frame <= %d, skip/search <= %d, steps 1..%d. Output must not exist.\n",
		MAX_FRAME, MAX_WAIT, MAX_STEPS);
}

static uint32_t number(const char* s, const char* end, unsigned radix, uint32_t max) {
	if (radix == 16 && end - s >= 2 && s[0] == '0' && (s[1] == 'x' || s[1] == 'X')) {
		s += 2;
	}
	if (s == end) {
		fail("missing number in '%s'", s);
	}
	uint32_t value = 0;
	for (; s < end; ++s) {
		int c = (unsigned char) *s;
		unsigned digit = radix;
		if (c >= '0' && c <= '9') {
			digit = c - '0';
		} else if ((c | 32) >= 'a' && (c | 32) <= 'f') {
			digit = (c | 32) - 'a' + 10;
		}
		if (digit >= radix || digit > max || value > (max - digit) / radix) {
			fail("invalid or out-of-range number near '%s'", s);
		}
		value = value * radix + digit;
	}
	return value;
}

static void parse_keys(struct Options* opt, const char* s) {
	const char* equal = strchr(s, '=');
	if (!equal) {
		fail("expected --keys FIRST[:LAST]=HEX, got '%s'", s);
	}
	const char* colon = memchr(s, ':', equal - s);
	uint32_t first = number(s, colon ? colon : equal, 10, MAX_FRAME);
	uint32_t last = colon ? number(colon + 1, equal, 10, MAX_FRAME) : first;
	uint16_t keys = number(equal + 1, s + strlen(s), 16, MAX_KEYS);
	if (first > last) {
		fail("reversed frame range '%s'", s);
	}
	for (uint32_t i = first; i <= last; ++i) {
		if (opt->keys[i] != UNSET) {
			fail("overlapping key ranges at frame %" PRIu32, i);
		}
		opt->keys[i] = keys;
	}
}

static struct Options parse_options(int argc, char** argv) {
	struct Options opt = { .frame = UINT32_MAX, .override = UNSET };
	for (size_t i = 0; i <= MAX_FRAME; ++i) {
		opt.keys[i] = UNSET;
	}
	for (int i = 1; i < argc; ++i) {
		const char* key = argv[i];
		if (!strcmp(key, "--help")) {
			usage(stdout);
			exit(EXIT_SUCCESS);
		}
		if (!strcmp(key, "--pulse-a")) {
			opt.pulseA = true;
			continue;
		}
		if (++i == argc) {
			fail("missing value for %s", key);
		}
		const char* val = argv[i];
		const char* end = val + strlen(val);
		if (!strcmp(key, "--rom")) {
			opt.rom = val;
		} else if (!strcmp(key, "--output")) {
			opt.output = val;
		} else if (!strcmp(key, "--frame")) {
			opt.frame = number(val, end, 10, MAX_FRAME);
		} else if (!strcmp(key, "--pc")) {
			opt.pc = number(val, end, 16, UINT32_MAX);
			opt.hasPC = true;
			if (opt.pc & 1) {
				fail("--pc is an instruction address, not a Thumb function pointer");
			}
		} else if (!strcmp(key, "--skip-steps")) {
			opt.skip = number(val, end, 10, MAX_WAIT);
		} else if (!strcmp(key, "--steps")) {
			opt.steps = number(val, end, 10, MAX_STEPS);
		} else if (!strcmp(key, "--override-keys")) {
			opt.override = number(val, end, 16, MAX_KEYS);
		} else if (!strcmp(key, "--keys")) {
			parse_keys(&opt, val);
		} else {
			fail("unknown option %s", key);
		}
	}
	if (!opt.rom || !opt.output || opt.frame == UINT32_MAX || !opt.steps) {
		usage(stderr);
		exit(EXIT_FAILURE);
	}
	return opt;
}

static uint32_t frame_keys(const struct Options* opt, unsigned frame) {
	if (opt->keys[frame] != UNSET) {
		return opt->keys[frame];
	}
	return opt->pulseA && frame % 30 == 1;
}

static unsigned instruction_width(const struct ARMCore* cpu) {
	return cpu->executionMode == MODE_THUMB ? WORD_SIZE_THUMB : WORD_SIZE_ARM;
}

static uint32_t next_pc(const struct ARMCore* cpu) {
	return (uint32_t) cpu->gprs[ARM_PC] - instruction_width(cpu);
}

static struct Cpu cpu_state(const struct ARMCore* cpu) {
	struct Cpu state = { .cpsr = (uint32_t) cpu->cpsr.packed };
	for (int i = 0; i < ARM_PC; ++i) {
		state.regs[i] = (uint32_t) cpu->gprs[i];
	}
	state.regs[ARM_PC] = next_pc(cpu);
	unsigned width = instruction_width(cpu);
	if ((state.regs[ARM_PC] & (width - 1)) || !!(state.cpsr & 0x20) != (width == 2)) {
		fail("invalid CPU mode or instruction address %08" PRIx32, state.regs[ARM_PC]);
	}
	return state;
}

static bool same_cpu(const struct Cpu* a, const struct Cpu* b) {
	return a->cpsr == b->cpsr && !memcmp(a->regs, b->regs, sizeof(a->regs));
}

static char mode_of(uint32_t cpsr) {
	return cpsr & 0x20 ? 't' : 'a';
}

static void write_state(const char* tag, struct Cpu state) {
	fprintf(trace.out, "%s %08" PRIx32, tag, state.cpsr);
	for (int i = 0; i < 16; ++i) {
		fprintf(trace.out, " %08" PRIx32, state.regs[i]);
	}
	fputc('\n', trace.out);
}

static void snapshots(const char* tag, const struct Snapshot* ranges, size_t count) {
	static const char hex[] = "0123456789abcdef";
	char line[8192];
	for (size_t i = 0; i < count; ++i) {
		const uint8_t* data = ranges[i].data;
		if (!data) {
			fail("missing backing for snapshot %08" PRIx32, ranges[i].base);
		}
		fprintf(trace.out, "%s %08" PRIx32 " ", tag, ranges[i].base);
		for (size_t offset = 0; offset < ranges[i].size;) {
			size_t n = ranges[i].size - offset;
			if (n > sizeof(line) / 2) {
				n = sizeof(line) / 2;
			}
			for (size_t j = 0; j < n; ++j) {
				uint8_t b = data[offset + j];
				line[2 * j] = hex[b >> 4];
				line[2 * j + 1] = hex[b & 15];
			}
			fwrite(line, 2, n, trace.out);
			offset += n;
		}
		fputc('\n', trace.out);
	}
}

static void record(void) {
	if (++trace.records > MAX_RECORDS) {
		fail("trace access/boundary record limit exceeded");
	}
}

static bool save_bus(uint32_t address) {
	return (address >> BASE_OFFSET) == GBA_REGION_SRAM || (address >> BASE_OFFSET) == GBA_REGION_SRAM_MIRROR;
}

static bool eeprom(const struct GBASavedata* save) {
	return save->type == GBA_SAVEDATA_EEPROM || save->type == GBA_SAVEDATA_EEPROM512;
}

static unsigned plain_save_size(const struct GBASavedata* save) {
	switch (save->type) {
	case GBA_SAVEDATA_SRAM: return GBA_SIZE_SRAM;
	case GBA_SAVEDATA_SRAM512: return GBA_SIZE_SRAM512;
	default: return 0;
	}
}

static uint32_t width_mask(unsigned bytes) {
	return UINT32_MAX >> (32 - bytes * 8);
}

static void check_access(bool write, unsigned bytes, uint32_t address) {
	if (trace.memoryDepth) {
		fail("nested data bus callback at %08" PRIx32, address);
	}
	struct GBAMemory* memory = &trace.gba->memory;
	const unsigned region = address >> BASE_OFFSET;
	if (save_bus(address)) {
		if (memory->savedata.type == GBA_SAVEDATA_AUTODETECT ||
		    (write && !plain_save_size(&memory->savedata)) ||
		    (memory->hw.devices & (HW_TILT | HW_EREADER)) || memory->unl.type) {
			fail("unsupported save-device access at %08" PRIx32, address);
		}
	} else if (region == GBA_REGION_ROM2_EX && (eeprom(&memory->savedata) || write)) {
		fail("unsupported EEPROM or cartridge access at %08" PRIx32, address);
	} else if (write && (region < GBA_REGION_EWRAM || region > GBA_REGION_OAM)) {
		fail("unsupported write outside writable bus regions at %08" PRIx32, address);
	} else if (write && region == GBA_REGION_IO && address - GBA_BASE_IO >= GBA_SIZE_IO) {
		fail("unsupported extended I/O write at %08" PRIx32, address);
	} else if (write && bytes == 1 && region >= GBA_REGION_PALETTE_RAM) {
		fail("video byte write has unsupported replication/ignore semantics at %08" PRIx32, address);
	} else if (region == GBA_REGION_VRAM && (address & 0x1c000) == 0x18000 && (memory->io[0] & 7) >= 3) {
		fail("inaccessible bitmap VRAM mirror at %08" PRIx32, address);
	}
}

/* Original effective addresses select the save lane. Elsewhere the wire
 * contains a single aligned data transaction per architectural CPU access. */
static void bus(struct ARMCore* cpu, bool write, unsigned bytes, uint32_t address, uint32_t value) {
	const bool dma = cpu->memory.accessSource == mACCESS_DMA;
	if (dma) {
		if (!trace.processing || trace.channel < 0 ||
		    trace.gba->performingDMA != (1 | (trace.channel << 1))) {
			fail("unbracketed DMA bus access");
		}
		if (!write && trace.dmaPrime) {
			/* GBADMAService preloads the emulated latch with a host word
			 * lookup before the actual first 16-bit source transfer. */
			if (bytes != 4 || address != trace.dmaSource) {
				fail("unexpected DMA halfword latch initialization");
			}
			trace.dmaPrime = false;
			return;
		}
		if (bytes != trace.dmaWidth || address != (write ? trace.dmaDest : trace.dmaSource) ||
		    (write ? trace.dmaWrite++ : trace.dmaRead++) != 0) {
			fail("unexpected DMA transfer shape/channel");
		}
	} else if (trace.phase != INSTRUCTION || trace.processing ||
	           (cpu->memory.accessSource != mACCESS_PROGRAM &&
	            !(cpu->memory.accessSource == mACCESS_SYSTEM && trace.before.regs[ARM_PC] < GBA_SIZE_BIOS))) {
		fail("unexpected CPU data access outside a guest instruction");
	}
	if (save_bus(address)) {
		if (write) {
			value >>= (address & (bytes - 1)) * 8;
		}
		bytes = 1;
	} else {
		address &= ~(bytes - 1);
	}
	value &= width_mask(bytes);
	record();
	if (dma) {
		fprintf(trace.out, "dma %x %c %u %08" PRIx32 " %08" PRIx32 "\n", trace.channel, write ? 'w' : 'r', bytes, address, value);
	} else {
		fprintf(trace.out, "%s %u %08" PRIx32 " %08" PRIx32 "\n", write ? "write" : "read", bytes, address, value);
	}
}

static uint32_t unrotate(uint32_t value, uint32_t address, unsigned bytes) {
	const unsigned shift = (address & (bytes - 1)) * 8;
	return shift ? (value << shift) | (value >> (32 - shift)) : value;
}

#define HOOK_SCALAR(BITS, TYPE) \
static uint32_t load##BITS(struct ARMCore* cpu, uint32_t address, int* cycles) { \
	check_access(false, BITS / 8, address); \
	++trace.memoryDepth; \
	uint32_t value = trace.memory.load##BITS(cpu, address, cycles); \
	--trace.memoryDepth; \
	bus(cpu, false, BITS / 8, address, unrotate(value, address, BITS / 8)); \
	return value; \
} \
static void store##BITS(struct ARMCore* cpu, uint32_t address, TYPE value, int* cycles) { \
	check_access(true, BITS / 8, address); \
	++trace.memoryDepth; \
	trace.memory.store##BITS(cpu, address, value, cycles); \
	--trace.memoryDepth; \
	bus(cpu, true, BITS / 8, address, (uint32_t) value); \
}
HOOK_SCALAR(8, int8_t)
HOOK_SCALAR(16, int16_t)
HOOK_SCALAR(32, int32_t)
#undef HOOK_SCALAR

static uint32_t multiple_address(uint32_t address, unsigned mask, enum LSMDirection direction, bool write) {
	const unsigned count = __builtin_popcount(mask);
	if (!count || mask > UINT16_MAX || trace.phase != INSTRUCTION || trace.processing) {
		fail("unsupported empty register list or unbracketed multiple transfer");
	}
	if (direction & LSM_D) {
		address -= (count - 1) * 4;
	}
	if (direction & LSM_B) {
		address += (direction & LSM_D) ? -4u : 4u;
	}
	/* mGBA chooses a region once for the block. Reject when the ordered
	 * addresses would instead cross a region or wrap the address space. */
	if ((address >> BASE_OFFSET) != ((address + (count - 1) * 4) >> BASE_OFFSET)) {
		fail("multiple transfer crosses bus regions at %08" PRIx32, address);
	}
	for (unsigned j = 0; j < count; ++j) {
		check_access(write, 4, address + 4 * j);
	}
	return address;
}

static uint32_t load_multiple(struct ARMCore* cpu, uint32_t base, int mask, enum LSMDirection direction, int* cycles) {
	uint32_t address = multiple_address(base, mask, direction, false);
	++trace.memoryDepth;
	uint32_t result = trace.memory.loadMultiple(cpu, base, mask, direction, cycles);
	--trace.memoryDepth;
	/* Inspect the values the core actually put in the registers, including
	 * PC, before the ISA handler's pipeline refill and base writeback. */
	for (unsigned i = 0; i < 16; ++i) {
		if (mask & (1u << i)) {
			bus(cpu, false, 4, address, (uint32_t) cpu->gprs[i]);
			address += 4;
		}
	}
	return result;
}

static uint32_t store_multiple(struct ARMCore* cpu, uint32_t base, int mask, enum LSMDirection direction, int* cycles) {
	uint32_t address = multiple_address(base, mask, direction, true);
	/* At this point the ISA handler already selected the correct register
	 * bank and performed any base-register adjustment before the store. */
	for (unsigned i = 0; i < 16; ++i) {
		if (mask & (1u << i)) {
			uint32_t value = (uint32_t) cpu->gprs[i];
			bus(cpu, true, 4, address, value + (i == ARM_PC ? WORD_SIZE_ARM : 0));
			address += 4;
		}
	}
	++trace.memoryDepth;
	uint32_t result = trace.memory.storeMultiple(cpu, base, mask, direction, cycles);
	--trace.memoryDepth;
	return result;
}

static void refill(struct ARMCore* cpu, uint32_t address) {
	if (trace.phase == INSTRUCTION && !trace.processing) {
		++trace.refills;
	}
	trace.memory.setActiveRegion(cpu, address);
}

static bool static_branch(void) {
	const uint32_t op = trace.opcode;
	if (mode_of(trace.before.cpsr) == 'a') {
		if ((op & 0x0e000000) == 0x0a000000 || (op & 0x0fffffff) == 0x012fff1f) {
			return true; /* B/BL immediate or BX PC */
		}
		/* Non-flag-setting data-processing PC write with only PC/immediate
		 * inputs. ADC/SBC/RSC and RRX additionally use the dynamic C flag. */
		const unsigned alu = (op >> 21) & 15;
		if ((op & 0x0c10f000) != 0x0000f000 || (alu >= 5 && alu <= 11) ||
		    (alu != 13 && alu != 15 && ((op >> 16) & 15) != ARM_PC)) {
			return false;
		}
		if (op & 0x02000000) {
			return true;
		}
		if ((op & 15) != ARM_PC) {
			return false;
		}
		return (op & 16) ? (op & 0xf80) == 0xf00 : (op & 0xfe0) != 0x60;
	}
	return (op & 0xf800) == 0xe000 || /* B immediate */
	       ((op & 0xf000) == 0xd000 && (op & 0x0f00) < 0x0e00) || /* Bcc */
	       ((op & 0xf800) == 0xf800 && trace.blPredecessor == BL_EXECUTED_PREFIX) ||
	       op == 0x4778 || op == 0x44ff || op == 0x46ff; /* PC-only BX/ADD/MOV */
}

static void end_instruction(struct ARMCore* cpu) {
	struct Cpu state = cpu_state(cpu);
	uint32_t pc = trace.before.regs[ARM_PC];
	char mode = mode_of(trace.before.cpsr);
	unsigned width = mode == 't' ? 2 : 4;
	if (trace.refills > 1 || (!trace.refills &&
	    (state.regs[ARM_PC] != pc + width || mode_of(state.cpsr) != mode))) {
		fail("unobservable control transfer at %08" PRIx32, pc);
	}
	/* A guest CPSR/SPSR write, bank switch, or exception return changes this
	 * instruction's state. It is not an asynchronous IRQ boundary, even if a
	 * downstream lifter cannot yet replay the privileged opcode. */
	write_state("state", state);
	/* A refill takes place only when the instruction actually writes PC.
	 * Unlike comparing PCs, it also witnesses same-target indirect edges. */
	/* Do not claim a standalone BL suffix when the preceding instruction
	 * was outside our instruction-stepped window and could have been BL1. */
	bool unknownSuffix = mode == 't' && (trace.opcode & 0xf800) == 0xf800 &&
	                     trace.blPredecessor == BL_UNKNOWN;
	if (trace.refills && !unknownSuffix && !static_branch()) {
		fprintf(trace.out, "edge %08" PRIx32 " %c %08" PRIx32 " %c\n", pc, mode, state.regs[ARM_PC], mode_of(state.cpsr));
	}
	trace.blPredecessor = mode == 't' && (trace.opcode & 0xf800) == 0xf000 && !trace.refills ?
	                      BL_EXECUTED_PREFIX : BL_NOT_PREFIX;
	trace.boundary = state;
	trace.phase = POST;
}

static void process_events(struct ARMCore* cpu) {
	if (trace.processing || trace.memoryDepth || ++trace.drains > MAX_DRAINS) {
		fail("nested or unbounded processEvents");
	}
	if (trace.phase == INSTRUCTION) {
		end_instruction(cpu);
	}
	struct Cpu before = cpu_state(cpu);
	if (!same_cpu(&before, &trace.boundary)) {
		fail("CPU state changed outside a recorded boundary");
	}
	trace.processing = true;
	trace.process(cpu);
	trace.processing = false;
	struct Cpu after = cpu_state(cpu);
	if (!same_cpu(&after, &trace.boundary)) {
		fail("unobserved CPU change in processEvents");
	}
}

static void dma_event(struct mTiming* timing, void* context, uint32_t late) {
	if (!trace.processing || trace.channel >= 0) {
		fail("DMA serviced outside an observable instruction boundary");
	}
	struct GBA* gba = context;
	int channel = gba->memory.activeDMA;
	if (channel < 0 || channel > 3) {
		fail("invalid active DMA channel");
	}
	const struct GBADMA* d = &gba->memory.dma[channel];
	if (!(d->nextCount & 0xfffff)) {
		trace.dma(timing, context, late); /* completion, no additional bus transfer */
		return;
	}
	trace.channel = channel;
	trace.dmaSource = d->nextSource;
	trace.dmaDest = d->nextDest;
	trace.dmaWidth = 2u << GBADMARegisterGetWidth(d->reg);
	trace.dmaRead = trace.dmaWrite = 0;
	trace.dmaPrime = trace.dmaWidth == 2 && d->nextCount == d->count && d->nextSource >= GBA_BASE_EWRAM;
	if ((trace.dmaWidth == 2 && (d->nextDest >> BASE_OFFSET == GBA_REGION_ROM2_EX ||
	     (d->nextSource >> BASE_OFFSET == GBA_REGION_ROM2_EX && eeprom(&gba->memory.savedata)))) ||
	    (trace.dmaPrime && (d->nextSource >> BASE_OFFSET == GBA_REGION_IO || save_bus(d->nextSource)))) {
		fail("unobservable EEPROM DMA or side-effectful DMA latch preload on channel %d", channel);
	}
	const bool reads = d->nextSource >= GBA_BASE_EWRAM; /* Otherwise mGBA reuses the DMA latch. */
	trace.dma(timing, context, late);
	if (trace.dmaRead != (unsigned) reads || trace.dmaWrite != 1 || trace.dmaPrime) {
		fail("unobserved bus transaction on DMA channel %d", channel);
	}
	trace.channel = -1;
}

static void irq_event(struct mTiming* timing, void* context, uint32_t late) {
	if (!trace.processing || trace.channel >= 0) {
		fail("IRQ delivered outside an observable instruction boundary");
	}
	struct GBA* gba = context;
	trace.irq(timing, context, late);
	/* Only the timing callback writes irq records. An executed instruction
	 * that leaves IRQ mode is represented by step/state, never by irq exit. */
	struct Cpu state = cpu_state(gba->cpu);
	if (!same_cpu(&trace.boundary, &state)) {
		const unsigned oldMode = trace.boundary.cpsr & 31;
		const unsigned newMode = state.cpsr & 31;
		const uint32_t cpsr = trace.boundary.cpsr;
		if (!(cpsr & 0x80) && state.cpsr == ((cpsr & ~UINT32_C(0x3f)) | 0x92) &&
		    state.regs[ARM_PC] == BASE_IRQ && state.regs[ARM_LR] == trace.boundary.regs[ARM_PC] + 4 &&
		    !memcmp(state.regs, trace.boundary.regs, (oldMode == MODE_FIQ ? 8 : 13) * sizeof(uint32_t))) {
			record();
			write_state("irq enter", state);
		} else if (oldMode == MODE_IRQ && newMode != MODE_IRQ) {
			record();
			write_state("irq exit", state);
		} else {
			fail("unrecognized asynchronous CPU transition");
		}
		trace.blPredecessor = BL_NOT_PREFIX;
		trace.boundary = state;
	}
}

static void unsupported_swi(struct ARMCore* cpu, int imm) {
	fail("BIOS SWI 0x%x at %08" PRIx32 " may bypass the data hooks", imm, next_pc(cpu) - instruction_width(cpu));
}

static void unsupported_instruction(struct ARMCore* cpu, uint32_t opcode) {
	fail("illegal or unimplemented instruction %08" PRIx32 " near %08" PRIx32, opcode, next_pc(cpu));
}

static void unsupported_breakpoint(struct ARMCore* cpu, int imm) {
	fail("breakpoint 0x%x near %08" PRIx32 " may bypass the instruction hooks", imm, next_pc(cpu));
}

static void install_hooks(struct GBA* gba) {
	struct ARMCore* cpu = gba->cpu;
	trace.gba = gba;
	trace.channel = -1;
	trace.memory = cpu->memory;
	trace.process = cpu->irqh.processEvents;
	trace.irq = gba->irqEvent.callback;
	trace.dma = gba->memory.dmaEvent.callback;
	cpu->memory.load8 = load8;
	cpu->memory.load16 = load16;
	cpu->memory.load32 = load32;
	cpu->memory.store8 = store8;
	cpu->memory.store16 = store16;
	cpu->memory.store32 = store32;
	cpu->memory.loadMultiple = load_multiple;
	cpu->memory.storeMultiple = store_multiple;
	cpu->memory.setActiveRegion = refill;
	cpu->irqh.processEvents = process_events;
	cpu->irqh.swi16 = cpu->irqh.swi32 = unsupported_swi;
	cpu->irqh.hitIllegal = cpu->irqh.hitStub = unsupported_instruction;
	cpu->irqh.bkpt16 = cpu->irqh.bkpt32 = unsupported_breakpoint;
	gba->irqEvent.callback = irq_event;
	gba->memory.dmaEvent.callback = dma_event;
}

static void settle(struct ARMCore* cpu) {
	for (unsigned i = 0; cpu->cycles >= cpu->nextEvent; ++i) {
		if (i == MAX_DRAINS) {
			fail("no instruction boundary after %d event drains", MAX_DRAINS);
		}
		cpu->irqh.processEvents(cpu);
	}
	if (cpu->halted) {
		fail("CPU remains halted at instruction boundary");
	}
}

static void seek_step(struct mCore* core) {
	struct ARMCore* cpu = core->cpu;
	settle(cpu);
	const bool prefix = cpu->executionMode == MODE_THUMB && (cpu->prefetch[0] & 0xf800) == 0xf000;
	const uint32_t pc = next_pc(cpu);
	core->step(core);
	trace.blPredecessor = prefix && cpu->executionMode == MODE_THUMB && next_pc(cpu) == pc + 2 ?
	                      BL_EXECUTED_PREFIX : BL_NOT_PREFIX;
}

static void capture_step(struct mCore* core) {
	struct ARMCore* cpu = core->cpu;
	trace.phase = PRE;
	trace.drains = 0;
	settle(cpu);
	trace.before = cpu_state(cpu);
	if (!same_cpu(&trace.before, &trace.boundary)) {
		fail("CPU state changed outside a recorded boundary");
	}
	trace.opcode = cpu->prefetch[0];
	trace.refills = 0;
	uint32_t pc = trace.before.regs[ARM_PC];
	if (mode_of(trace.before.cpsr) == 't' && trace.opcode > UINT16_MAX) {
		fail("invalid Thumb opcode at %08" PRIx32, pc);
	}
	fprintf(trace.out, "step %08" PRIx32 " %c %08" PRIx32 "\n", pc, mode_of(trace.before.cpsr), trace.opcode);
	trace.phase = INSTRUCTION;
	/* No pre-events are pending after settle. ARMRun's first processEvents
	 * call, if any, is the post-instruction point where state must be saved. */
	core->step(core);
	if (trace.phase == INSTRUCTION) {
		end_instruction(cpu);
	}
}

static void core_log(struct mLogger* logger, int category, enum mLogLevel level, const char* fmt, va_list args) {
	(void) logger;
	if (level == mLOG_FATAL || (trace.inWindow && level == mLOG_STUB)) {
		fprintf(stderr, "mGBA %s: ", mLogCategoryName(category));
		vfprintf(stderr, fmt, args);
		fputc('\n', stderr);
		fail("unimplemented or fatal mGBA operation");
	}
}

static void emit_file(const char* path) {
	if (fflush(trace.out) || ferror(trace.out) || fseek(trace.out, 0, SEEK_SET)) {
		fail("could not spool trace: %s", strerror(errno));
	}
	/* Do not overwrite any file, including the ROM or a cartridge save. */
	FILE* out = fopen(path, "wbx");
	if (!out) {
		fail("cannot create '%s': %s", path, strerror(errno));
	}
	char buf[16384];
	size_t n;
	bool ok = true;
	while ((n = fread(buf, 1, sizeof(buf), trace.out))) {
		if (fwrite(buf, 1, n, out) != n) {
			ok = false;
			break;
		}
	}
	if (ferror(trace.out)) {
		ok = false;
	}
	if (fclose(out) || !ok) {
		unlink(path);
		fail("could not write trace '%s'", path);
	}
}

int main(int argc, char** argv) {
	const struct Options opt = parse_options(argc, argv);
	struct sigaction timeout = { .sa_handler = deadline };
	if (sigemptyset(&timeout.sa_mask) || sigaction(SIGALRM, &timeout, NULL)) {
		fail("could not set execution deadline: %s", strerror(errno));
	}
	alarm(TIME_LIMIT);
	struct stat romInfo;
	if (stat(opt.rom, &romInfo) || !S_ISREG(romInfo.st_mode) || romInfo.st_size < 0xc0 || romInfo.st_size > GBA_SIZE_ROM0) {
		fail("--rom must be a regular GBA ROM image (0xc0..0x%x bytes)", GBA_SIZE_ROM0);
	}
	struct mLogger logger = { .log = core_log };
	mLogSetDefaultLogger(&logger);
	struct mCore* core = GBACoreCreate();
	if (!core || !core->init(core)) {
		fail("could not initialize GBA core");
	}
	mCoreInitConfig(core, NULL);
	core->rtc.override = RTC_FIXED;
	core->rtc.value = 0;
	core->opts.useBios = false;
	struct VFile* rom = VFileOpen(opt.rom, O_RDONLY);
	if (!rom || !core->isROM(rom) || !core->loadROM(core, rom)) {
		fail("could not load GBA ROM '%s'", opt.rom);
	}
	/* Never autoload a save, BIOS or frontend config; save storage stays in memory. */
	core->reset(core);
	struct ARMCore* cpu = core->cpu;
	struct GBA* gba = core->board;
	for (uint32_t frame = 0; frame < opt.frame; ++frame) {
		core->setKeys(core, frame_keys(&opt, frame));
		const uint32_t counter = core->frameCounter(core);
		core->runFrame(core);
		if (core->frameCounter(core) != counter + 1) {
			fail("core did not advance one video frame at frame %" PRIu32, frame);
		}
	}
	uint32_t keys = frame_keys(&opt, opt.frame);
	const uint32_t counter = core->frameCounter(core);
	core->setKeys(core, keys);
	for (uint32_t i = 0; i < opt.skip; ++i) {
		seek_step(core);
		if (core->frameCounter(core) != counter) {
			fail("--skip-steps leaves selected frame at step %" PRIu32, i + 1);
		}
	}
	if (opt.hasPC) {
		settle(cpu);
		for (uint32_t i = opt.skip; next_pc(cpu) != opt.pc; ++i) {
			if (i >= MAX_WAIT || core->frameCounter(core) != counter) {
				fail("PC %08" PRIx32 " not reached in frame %" PRIu32 " after skip %" PRIu32, opt.pc, opt.frame, opt.skip);
			}
			seek_step(core);
		}
		if (core->frameCounter(core) != counter) {
			fail("PC %08" PRIx32 " was reached only after the selected frame", opt.pc);
		}
	}
	trace.out = tmpfile();
	if (!trace.out) {
		fail("could not open trace spool: %s", strerror(errno));
	}
	uint8_t sha1[20];
	core->checksum(core, sha1, mCHECKSUM_SHA1);
	if (!projectVersion || !*projectVersion || strpbrk(projectVersion, " \t\r\n\v\f")) {
		fail("mGBA version is not a trace token");
	}
	if (opt.override != UNSET) {
		keys = opt.override;
	}
	fprintf(trace.out, "mgba-trace 1 gba-le\nmeta %s ", projectVersion);
	for (size_t i = 0; i < sizeof(sha1); ++i) {
		fprintf(trace.out, "%02x", sha1[i]);
	}
	fprintf(trace.out, " %" PRIx32 " %" PRIx32 "\n", opt.frame, keys);
	const struct GBASavedata* save = &gba->memory.savedata;
	const enum GBASavedataType saveType = save->type;
	const struct Snapshot ranges[] = {
		{ GBA_BASE_EWRAM, gba->memory.wram, GBA_SIZE_EWRAM },
		{ GBA_BASE_IWRAM, gba->memory.iwram, GBA_SIZE_IWRAM },
		{ GBA_BASE_PALETTE_RAM, gba->video.palette, GBA_SIZE_PALETTE_RAM },
		{ GBA_BASE_VRAM, gba->video.vram, GBA_SIZE_VRAM },
		{ GBA_BASE_OAM, gba->video.oam.raw, GBA_SIZE_OAM },
		{ GBA_BASE_SRAM, save->data, plain_save_size(save) },
	};
	const size_t count = sizeof(ranges) / sizeof(*ranges) - !plain_save_size(save);
	trace.boundary = cpu_state(cpu);
	write_state("initial", trace.boundary);
	snapshots("ram", ranges, count);
	install_hooks(gba);
	trace.inWindow = true;
	/* Updating the actual key device after the trigger may schedule a keypad
	 * IRQ, which belongs to the initial boundary, not the pre-trigger boot. */
	if (opt.override != UNSET) {
		core->setKeys(core, keys);
	}
	for (uint32_t i = 0; i < opt.steps; ++i) {
		capture_step(core);
	}
	if (save->type != saveType || (plain_save_size(save) && save->data != ranges[count - 1].data)) {
		fail("save backing changed during capture");
	}
	write_state("final", cpu_state(cpu));
	snapshots("endram", ranges, count);
	fputs("end\n", trace.out);
	trace.inWindow = false;
	core->unloadROM(core);
	mCoreConfigDeinit(&core->config);
	core->deinit(core);
	alarm(0);
	emit_file(opt.output);
	fclose(trace.out);
	return EXIT_SUCCESS;
}
