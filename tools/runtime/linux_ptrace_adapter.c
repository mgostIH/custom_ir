#define _GNU_SOURCE
#include <elf.h>
#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdbool.h>
#include <stddef.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/prctl.h>
#include <sys/ptrace.h>
#include <sys/signalfd.h>
#include <sys/stat.h>
#include <sys/uio.h>
#include <sys/user.h>
#include <sys/wait.h>
#include <unistd.h>

/* IRPB v1, Linux x86-64. The traced process never inherits protocol pipes.
 * Discriminants mirror ir-runtime/src/transport/protocol.rs. */
enum Limits {
    FRAME = 16 << 20,
    SNAP = 4 << 20,
    QUEUE = 4 << 20,
    ROWS = 4096,
    PROBES = 4096,
    EVENTS = 8192,
    STEPS = 1000000,
    PROJECTIONS = 32,
    SLICE_BYTES = 64 << 10,
    DRAIN_ROWS = 256,
    WATCH_SLOTS = 4
};

enum Header {
    IRPB_VERSION = 1,
    HEADER_BYTES = 12,
    VERSION_OFFSET = 4,
    TAG_OFFSET = 5,
    FLAGS_OFFSET = 6,
    LENGTH_OFFSET = 8,
    SHA1_BYTES = 20
};

enum Message {
    HELLO = 0x01,
    SNAPSHOT = 0x02,
    INSTALL = 0x03,
    REMOVE = 0x04,
    RUN = 0x05,
    DRAIN = 0x06,
    APPLY = 0x07,
    CHECKPOINT = 0x08,
    RESTORE = 0x09,
    RELEASE = 0x0a,
    RESPONSE_BIT = 0x80,
    ERROR_RESPONSE = 0xff
};

enum Arch { X86_64 = 1, GBA = 2, MIPS_O32 = 3 };

enum X86Context { LONG_MODE = 0 };

enum Capability { OBSERVE = 0, MUTATE = 1, REVERSIBLE = 2, HARDWARE_WATCHPOINT = 3 };

enum CapabilityMask {
    CAP_OBSERVE = 1 << OBSERVE,
    CAP_MUTATE = 1 << MUTATE,
    CAP_REVERSIBLE = 1 << REVERSIBLE,
    CAP_HW_WATCHPOINT = 1 << HARDWARE_WATCHPOINT
};

enum Presence { ABSENT = 0, PRESENT = 1 };

enum Endian { LITTLE = 0, BIG = 1 };

enum Location { MODULE = 0, EXTERNAL = 1 };

enum MemSpanQuery { ABSOLUTE = 0, REG_RELATIVE = 1, POINTER_CHASE = 2 };

enum ChaseMode { REQUIRED = 0, READABLE_PREFIX = 1 };

enum ChaseEnd { CHASE_NULL = 0, DEPTH_LIMIT = 1, UNAVAILABLE = 2 };

enum Trigger { EXEC = 0, TRANSFER = 1, WATCH = 2, CALL = 3 };

enum TransferKind { NOT_TRANSFER = -1, INDIRECT_CALL = 0, INDIRECT_JUMP = 1, DIRECT_CALL = 2 };

enum AccessKind { ACCESS_READ = 0, ACCESS_WRITE = 1, ACCESS_READ_WRITE = 2 };

enum Projection {
    COUNT = 0,
    REGISTERS = 1,
    TRANSFER_TARGET = 2,
    RECEIVER_VPTR = 3,
    MEM_SLICE = 4,
    WRITE_DELTA = 5
};

enum ProbeMode { STREAM = 0, BREAK = 1 };

enum ProjectionFailure {
    MISSING_REGISTER = 0,
    MISSING_MEMORY_SPAN = 1,
    INVALID_ADDRESS = 2,
    CAPTURE_TOO_LARGE = 3
};

enum EventPayload {
    HIT = 0,
    EDGE = 1,
    ACCESS = 2,
    SAMPLE = 3,
    VPTR = 4,
    CAPTURE = 5,
    STOP_EVENT = 6,
    OMITTED = 7,
    REG_CAPTURE = 8,
    WATCH_HIT = 9
};

enum RunUntil { RUN_STEPS = 0, RUN_TRIGGER = 1, RUN_RETURN = 2, RUN_EXIT = 3 };

enum ReturnBoundary { STACK_SLOT = 0, LINK_REGISTER = 1, ADDRESS = 2 };

enum StopReason {
    RUNNING = -1,
    LIMIT = 0,
    FIRED = 1,
    RETURNED = 2,
    EXITED = 3,
    FAULT = 4,
    EXTERNAL_BOUNDARY = 5,
    MISSING = 6
};

enum FaultKind {
    FAULT_SYSCALL = 0,
    FAULT_UNMODELED_OP = 1,
    FAULT_TRAP = 2,
    FAULT_MISSING_REGISTER = 3,
    FAULT_REGISTER_WIDTH = 4,
    FAULT_READ_ONLY = 5,
    FAULT_MISALIGNED = 6,
    FAULT_INVALID_ADDRESS = 7,
    FAULT_RETURN_MISMATCH = 8
};

enum TrapReason {
    UNIMPLEMENTED = 0,
    FP_SUBNORMAL = 1,
    FP_ROUNDING_MODE = 2,
    FP_CONTROL_STATE = 3,
    ARCH_TRAP = 4
};

enum ProtocolError {
    WRONG_MAGIC = 0,
    WRONG_VERSION = 1,
    UNKNOWN_MESSAGE = 2,
    INVALID_FLAGS = 3,
    OVERSIZED = 4,
    TRUNCATED = 5,
    TRAILING_BYTES = 6,
    INVALID_VALUE = 7,
    INVALID_UTF8 = 8,
    UNEXPECTED_RESPONSE = 9,
    CLOSED = 10
};

enum WireError {
    INVALID_DIGEST = 0,
    ARCH_MISMATCH = 1,
    DIGEST_MISMATCH = 2,
    STATIC_MISMATCH = 3,
    RUNTIME_MISMATCH = 4,
    BAD_SPAN = 5,
    BAD_ADDR = 6,
    NO_MEMORY = 7,
    READ_ONLY = 8,
    ALIGNMENT = 9,
    BOUNDARY = 10,
    NO_REG = 11,
    REG_WIDTH = 12,
    UNKNOWN_REG = 13,
    NO_PROBE = 14,
    NO_CHECKPOINT = 15,
    UNSUPPORTED = 16,
    BAD_PROBE = 17,
    BAD_EPOCH = 18,
    BAD_ID = 19,
    INVALID_PROGRAM = 20,
    TRACE_ERROR = 21,
    PROTOCOL = 22,
    REMOTE_IO = 23,
    BAD_FLAGS = 24,
    UNEXPORTABLE = 25,
    TOO_LARGE = 26,
    STEP_BUDGET = 27,
    INCONSISTENT_POSITION = 28,
    QUEUE_FULL = 29,
    DRAIN_PAGE_LIMIT = 30
};

/* Register masks use dense indices in ascending wire order. Extended wire IDs
 * carry the IR number tagged with the high bit; error payloads use raw IDs. */
enum Register {
    R_RAX,
    R_RBX,
    R_RCX,
    R_RDX,
    R_RSI,
    R_RDI,
    R_RBP,
    R_RSP,
    R_R8,
    R_R9,
    R_R10,
    R_R11,
    R_R12,
    R_R13,
    R_R14,
    R_R15,
    R_RIP,
    R_RFLAGS,
    R_CF,
    R_PF,
    R_AF,
    R_ZF,
    R_SF,
    R_OF,
    R_MXCSR,
    R_DF,
    R_FS_BASE,
    R_GS_BASE,
    R_XMM0,
    R_XMM1,
    R_XMM2,
    R_XMM3,
    R_XMM4,
    R_XMM5,
    R_XMM6,
    R_XMM7,
    R_XMM8,
    R_XMM9,
    R_XMM10,
    R_XMM11,
    R_XMM12,
    R_XMM13,
    R_XMM14,
    R_XMM15,
    REGS
};

enum IrRegister {
    IR_RAX,
    IR_RCX,
    IR_RDX,
    IR_RBX,
    IR_RSP,
    IR_RBP,
    IR_RSI,
    IR_RDI,
    IR_R8,
    IR_R9,
    IR_R10,
    IR_R11,
    IR_R12,
    IR_R13,
    IR_R14,
    IR_R15,
    IR_RIP,
    IR_CF,
    IR_PF,
    IR_AF,
    IR_ZF,
    IR_SF,
    IR_OF,
    IR_MXCSR,
    IR_DF,
    IR_FS_BASE,
    IR_GS_BASE,
    IR_XMM0 = 32,
    IR_XMM15 = 47,
    IR_RFLAGS = UINT16_MAX
};

enum WireRegister {
    WIRE_EXTENDED = 0x8000,
    WIRE_CF = WIRE_EXTENDED | IR_CF,
    WIRE_GS_BASE = WIRE_EXTENDED | IR_GS_BASE,
    WIRE_XMM0 = WIRE_EXTENDED | IR_XMM0,
    WIRE_XMM15 = WIRE_EXTENDED | IR_XMM15
};

enum FlagBit { CF_BIT = 0, PF_BIT = 2, AF_BIT = 4, ZF_BIT = 6, SF_BIT = 7, DF_BIT = 10, OF_BIT = 11 };

enum DebugRegister { DR_STATUS = 6, DR_CONTROL = 7 };

enum WatchControl {
    DR_WRITE = 1,
    DR_READ_WRITE = 3,
    DR_BYTE = 0,
    DR_WORD = 1,
    DR_DWORD = 3,
    DR_QWORD = 2,
    DR_LENGTH_SHIFT = 2,
    DR_CONFIG_SHIFT = 16,
    DR_CONFIG_BITS = 4,
    DR_ENABLE_BITS = 2,
    DR_FIRED = (1 << WATCH_SLOTS) - 1
};

enum X86Opcode { INT3 = 0xcc, CALL_REL = 0xe8, GROUP_FF = 0xff, CALL_RM = 2, JMP_RM = 4 };

typedef struct {
    unsigned char *data;
    size_t len, cap;
    bool bad;
} Bytes;

typedef struct {
    uint64_t start, end;
} Span;

typedef struct {
    uint64_t lo, hi, off, inode;
    char perms[5];
} Map;

typedef struct {
    uint64_t addr;
    unsigned refs;
    unsigned char byte;
} Breakpoint;

typedef struct {
    uint64_t id, addr, regs;
    enum Trigger type;
    enum TransferKind transfer;
    enum AccessKind access;
    enum ProbeMode mode;
    int hw;
    unsigned size;
    bool vptr, slot, target, delta;
    unsigned receiver;
    int64_t offset, vptr_offset;

    struct {
        unsigned reg, len;
        int64_t offset;
    } slices[PROJECTIONS];

    unsigned nslices;
    unsigned char old[8];
} Probe;

typedef struct {
    struct user_regs_struct gp;
    struct user_fpregs_struct fp;
    bool have_fp;
} Registers;

static unsigned char request[FRAME], response[FRAME], event[SNAP], queue[QUEUE];
static size_t queue_len, queue_cost, event_count, event_sizes[EVENTS], event_limit = EVENTS;
static size_t causal_len, causal_cost, causal_count;
static bool capped, session_poisoned;

/* The encoded ReturnBoundary is its own stable key across observer breaks. */
typedef struct {
    unsigned char key[14]; /* stack slot: tag, register, offset, width, endian */
    size_t len;
    uint64_t addr, min_sp;
    unsigned spreg;
    bool check_sp;
} ReturnGoal;

static ReturnGoal return_goal;
static Bytes out, err;
static unsigned char error[64];

static struct {
    uint64_t start, end;
    bool executable;
} loads[ROWS];

static unsigned nloads, npoints, nprobes;
static uint64_t base, epoch, next_id = 1, last_pc;
static unsigned char digest[SHA1_BYTES];
static Probe probes[PROBES];
static Breakpoint points[PROBES + 1];
static unsigned hw[WATCH_SLOTS]; /* one-based probe array indices */
static pid_t child;
static int wake_fd = -1, terminal_code;
static enum StopReason terminal = RUNNING;
static bool peer_closed, consumed_exec;
static int pending_signal;

/* Bounded byte cursors and framed protocol I/O. */
static uint64_t decode(const unsigned char *p, unsigned n, bool big) {
    uint64_t v = 0;
    for (unsigned i = 0; i < n; ++i) {
        v |= (uint64_t)p[big ? n - 1 - i : i] << (8 * i);
    }
    return v;
}

static unsigned char *take(Bytes *b, size_t n) {
    if (n > b->cap - b->len) {
        b->bad = true;
        return NULL;
    }
    unsigned char *p = b->data + b->len;
    b->len += n;
    return p;
}

static uint64_t get(Bytes *b, unsigned n) {
    const unsigned char *p = take(b, n);
    return p ? decode(p, n, false) : 0;
}

static void put(Bytes *b, uint64_t x, unsigned n) {
    unsigned char *p = take(b, n);
    if (p) {
        for (unsigned i = 0; i < n; ++i) {
            p[i] = (unsigned char)(x >> (8 * i));
        }
    }
}

static void raw(Bytes *b, const void *p, size_t n) {
    void *d = take(b, n);
    if (d && n) {
        memcpy(d, p, n);
    }
}

static void number_at(Bytes *b, size_t at, uint64_t x) {
    Bytes field = {b->data + at, 0, 4, false};
    put(&field, x, 4);
}

static void blob(Bytes *b, const void *p, unsigned n) {
    put(b, n, 4);
    raw(b, p, n);
}

static bool signal_abort(void) {
    struct signalfd_siginfo info;
    if (read(wake_fd, &info, sizeof info) == (ssize_t)sizeof info && info.ssi_signo != SIGCHLD) {
        peer_closed = true;
    }
    return peer_closed;
}

static bool full_io(int fd, void *p, size_t n, bool writing) {
    unsigned char *data = p;
    while (n) {
        if (!writing && wake_fd >= 0) {
            struct pollfd fds[2] = {{fd, POLLIN, 0}, {wake_fd, POLLIN, 0}};
            if (poll(fds, 2, -1) < 0) {
                if (errno == EINTR) {
                    continue;
                }
                return false;
            }
            if (fds[1].revents && signal_abort()) {
                return false;
            }
            if (!fds[0].revents) {
                continue;
            }
        }
        ssize_t got = writing ? write(fd, data, n) : read(fd, data, n);
        if (got < 0 && errno == EINTR) {
            continue;
        }
        if (got <= 0) {
            return false;
        }
        data += got;
        n -= (size_t)got;
    }
    return true;
}

static bool frame(unsigned tag, Bytes b) {
    unsigned char h[HEADER_BYTES] = {'I', 'R', 'P', 'B', IRPB_VERSION, (unsigned char)tag};
    Bytes field = {h, LENGTH_OFFSET, sizeof h, false};
    put(&field, b.len, 4);
    return !b.bad && full_io(STDOUT_FILENO, h, sizeof h, true) &&
           full_io(STDOUT_FILENO, b.data, b.len, true);
}

static bool failure(unsigned tag) {
    put(&err, tag, 1);
    return false;
}

static bool value_error(unsigned tag, uint64_t value, unsigned n) {
    failure(tag);
    put(&err, value, n);
    return false;
}

static bool span_error(unsigned tag, uint64_t addr, uint64_t len) {
    value_error(tag, addr, 8);
    put(&err, len, 8);
    return false;
}

static bool valid_span(uint64_t a, uint64_t n) {
    return n && n <= UINT64_MAX - a;
}

static bool relative(uint64_t b, int64_t d, uint64_t *a) {
    *a = b + (uint64_t)d;
    return d < 0 ? *a <= b : *a >= b;
}

static bool complete(Bytes b) {
    return !b.bad && b.len == b.cap;
}

static bool module(uint64_t addr) {
    for (unsigned i = 0; i < nloads; ++i) {
        if (addr >= loads[i].start && addr < loads[i].end) {
            return true;
        }
    }
    return false;
}

static void coord(Bytes *b, uint64_t pc) {
    put(b, LONG_MODE, 4);
    put(b, pc - base, 8);
}

static void location(Bytes *b, uint64_t pc) {
    bool external = !module(pc);
    put(b, external ? EXTERNAL : MODULE, 1);
    put(b, LONG_MODE, 4);
    put(b, external ? pc : pc - base, 8);
}

/* RFC 3174: stream full blocks, then one or two padding blocks. */
static uint32_t rol(uint32_t x, unsigned n) {
    return (x << n) | (x >> (32 - n));
}

static void sha_block(uint32_t h[5], const unsigned char p[64]) {
    uint32_t w[80];
    for (unsigned i = 0; i < 16; ++i) {
        w[i] = (uint32_t)decode(p + 4 * i, 4, true);
    }
    for (unsigned i = 16; i < 80; ++i) {
        w[i] = rol(w[i - 3] ^ w[i - 8] ^ w[i - 14] ^ w[i - 16], 1);
    }
    uint32_t a = h[0], b = h[1], c = h[2], d = h[3], e = h[4];
    for (unsigned i = 0; i < 80; ++i) {
        uint32_t f, k;
        if (i < 20) {
            f = (b & c) | (~b & d);
            k = 0x5a827999;
        } else if (i < 40) {
            f = b ^ c ^ d;
            k = 0x6ed9eba1;
        } else if (i < 60) {
            f = (b & c) | (b & d) | (c & d);
            k = 0x8f1bbcdc;
        } else {
            f = b ^ c ^ d;
            k = 0xca62c1d6;
        }
        uint32_t t = rol(a, 5) + f + e + k + w[i];
        e = d;
        d = c;
        c = rol(b, 30);
        b = a;
        a = t;
    }
    h[0] += a;
    h[1] += b;
    h[2] += c;
    h[3] += d;
    h[4] += e;
}

static bool sha_file(int fd) {
    uint32_t h[5] = {0x67452301, 0xefcdab89, 0x98badcfe, 0x10325476, 0xc3d2e1f0};
    unsigned char block[32768];
    uint64_t total = 0;
    size_t tail = 0;
    for (;;) {
        ssize_t got = read(fd, block + tail, sizeof block - tail);
        if (got < 0 && errno == EINTR) {
            continue;
        }
        if (got < 0) {
            return false;
        }
        if (!got) {
            break;
        }
        total += (uint64_t)got;
        size_t used = tail + (size_t)got, complete_bytes = used & ~(size_t)63;
        for (size_t i = 0; i < complete_bytes; i += 64) {
            sha_block(h, block + i);
        }
        tail = used - complete_bytes;
        memmove(block, block + complete_bytes, tail);
    }
    block[tail++] = 0x80;
    if (tail > 56) {
        memset(block + tail, 0, 64 - tail);
        sha_block(h, block);
        tail = 0;
    }
    memset(block + tail, 0, 56 - tail);
    for (unsigned i = 0; i < 8; ++i) {
        block[63 - i] = (unsigned char)((total * 8) >> (8 * i));
    }
    sha_block(h, block);
    for (unsigned i = 0; i < 20; ++i) {
        digest[i] = (unsigned char)(h[i / 4] >> (24 - 8 * (i % 4)));
    }
    return true;
}

/* Tracee lifetime, file identity, and load placement. */
static FILE *proc(const char *file) {
    char path[64];
    snprintf(path, sizeof path, "/proc/%ld/%s", (long)child, file);
    return fopen(path, "re");
}

static bool next_map(FILE *f, Map *m) {
    char line[256];
    unsigned long long lo, hi, off, ino;
    if (!fgets(line, sizeof line, f) ||
        sscanf(line, "%llx-%llx %4s %llx %*x:%*x %llu", &lo, &hi, m->perms, &off, &ino) != 5) {
        return false;
    }
    if (!strchr(line, '\n')) {
        int c;
        do {
            c = fgetc(f);
        } while (c != EOF && c != '\n');
    }
    m->lo = lo;
    m->hi = hi;
    m->off = off;
    m->inode = ino;
    return true;
}

static bool wait_child(int *status) {
    for (;;) {
        pid_t pid = waitpid(child, status, __WALL | WNOHANG);
        if (pid > 0) {
            return true;
        }
        if (pid < 0 && errno == EINTR) {
            continue;
        }
        if (pid < 0) {
            return false;
        }
        struct pollfd fds[2] = {{STDIN_FILENO, POLLRDHUP, 0}, {wake_fd, POLLIN, 0}};
        if (poll(fds, 2, -1) < 0) {
            if (errno == EINTR) {
                continue;
            }
            return false;
        }
        if (fds[0].revents) {
            peer_closed = true;
            return false;
        }
        if (fds[1].revents && signal_abort()) {
            return false;
        }
    }
}

static void cleanup(void) {
    if (child > 0) {
        kill(child, SIGKILL);
    }
    int status;
    for (;;) {
        pid_t pid = waitpid(-1, &status, __WALL);
        if (pid < 0 && errno == EINTR) {
            continue;
        }
        if (pid < 0) {
            break;
        }
        if (WIFSTOPPED(status)) {
            kill(pid, SIGKILL);
            ptrace(PTRACE_CONT, pid, 0, 0);
        }
    }
}

static bool verify_placement(uint64_t ph_vaddr, uint64_t ph_offset, bool pie, ino_t inode) {
    FILE *f = proc("auxv");
    if (!f) {
        perror("runtime target auxv");
        return false;
    }
    Elf64_auxv_t aux;
    uint64_t ph = 0;
    while (fread(&aux, sizeof aux, 1, f) == 1 && aux.a_type != AT_NULL) {
        if (aux.a_type == AT_PHDR) {
            ph = aux.a_un.a_val;
        }
    }
    fclose(f);
    if (!ph || ph < ph_vaddr || (!pie && ph != ph_vaddr)) {
        fprintf(stderr,
                "runtime target: AT_PHDR %#llx does not match ELF %#llx\n",
                (unsigned long long)ph,
                (unsigned long long)ph_vaddr);
        return false;
    }
    base = ph - ph_vaddr;
    f = proc("maps");
    if (!f) {
        perror("runtime target maps");
        return false;
    }
    Map map;
    bool match = false;
    while (next_map(f, &map)) {
        if (map.lo <= ph && ph < map.hi) {
            /* Overlay filesystems may report the backing device in maps. The
             * executable is already fixed by fexecve of the verified descriptor. */
            match = map.inode == inode && map.off + ph - map.lo == ph_offset;
            break;
        }
    }
    fclose(f);
    if (!match) {
        fprintf(stderr,
                "runtime target: AT_PHDR mapping does not match the executable file offset and inode\n");
        return false;
    }
    for (unsigned i = 0; i < nloads; ++i) {
        if (loads[i].end > UINT64_MAX - base) {
            return false;
        }
        loads[i].start += base;
        loads[i].end += base;
    }
    return true;
}

static bool launch(int fd, char **argv, uint64_t ph_vaddr, uint64_t ph_offset, bool pie) {
    struct stat st;
    if (fstat(fd, &st) < 0) {
        return false;
    }
    sigset_t mask, oldmask;
    sigemptyset(&mask);
    sigaddset(&mask, SIGCHLD);
    sigaddset(&mask, SIGTERM);
    sigaddset(&mask, SIGINT);
    if (sigprocmask(SIG_BLOCK, &mask, &oldmask) < 0 ||
        (wake_fd = signalfd(-1, &mask, SFD_CLOEXEC | SFD_NONBLOCK)) < 0) {
        return false;
    }
#ifdef PR_SET_CHILD_SUBREAPER
    if (prctl(PR_SET_CHILD_SUBREAPER, 1, 0, 0, 0) < 0 && errno != EINVAL) {
        return false;
    }
#endif
    pid_t parent = getpid();
    child = fork();
    if (child == 0) {
        if (prctl(PR_SET_PDEATHSIG, SIGKILL) < 0 || getppid() != parent) {
            _exit(126);
        }
        int null = open("/dev/null", O_RDWR | O_CLOEXEC);
        if (null < 0 || dup2(null, STDIN_FILENO) < 0 || dup2(STDERR_FILENO, STDOUT_FILENO) < 0 ||
            sigprocmask(SIG_SETMASK, &oldmask, NULL) < 0) {
            _exit(126);
        }
        close(null);
        signal(SIGPIPE, SIG_DFL);
        if (ptrace(PTRACE_TRACEME, 0, 0, 0) < 0) {
            perror("runtime target ptrace");
            _exit(126);
        }
        extern char **environ;
        fexecve(fd, argv, environ);
        perror("runtime target exec");
        _exit(126);
    }
    int status;
    if (child < 0 || !wait_child(&status)) {
        if (!peer_closed) {
            perror("runtime target wait");
        }
        return false;
    }
    if (!WIFSTOPPED(status)) {
        fprintf(stderr, "runtime target: exited before initial stop (status %#x)\n", status);
        child = 0;
        return false;
    }
    unsigned options = PTRACE_O_EXITKILL | PTRACE_O_TRACEFORK | PTRACE_O_TRACEVFORK |
                       PTRACE_O_TRACECLONE | PTRACE_O_TRACEEXEC;
    if (ptrace(PTRACE_SETOPTIONS, child, 0, (void *)(uintptr_t)options) < 0) {
        perror("runtime target ptrace options");
        return false;
    }
    return verify_placement(ph_vaddr, ph_offset, pie, st.st_ino);
}

static bool image(int fd, char **argv) {
    Elf64_Ehdr h;
    Elf64_Phdr p;
    if (pread(fd, &h, sizeof h, 0) != (ssize_t)sizeof h || memcmp(h.e_ident, ELFMAG, SELFMAG) ||
        h.e_ident[EI_CLASS] != ELFCLASS64 || h.e_ident[EI_DATA] != ELFDATA2LSB ||
        h.e_machine != EM_X86_64 || (h.e_type != ET_DYN && h.e_type != ET_EXEC) || !h.e_phnum ||
        h.e_phnum > ROWS || h.e_phentsize != sizeof p ||
        h.e_phoff > INT64_MAX - (uint64_t)h.e_phnum * sizeof p) {
        return false;
    }
    uint64_t ph = 0, derived = 0, phlen = (uint64_t)h.e_phnum * sizeof p;
    bool have_ph = false, have_derived = false;
    for (unsigned i = 0; i < h.e_phnum; ++i) {
        if (pread(fd, &p, sizeof p, (off_t)(h.e_phoff + i * sizeof p)) != (ssize_t)sizeof p) {
            return false;
        }
        if (p.p_type == PT_PHDR) {
            ph = p.p_vaddr;
            have_ph = true;
        }
        if (p.p_type != PT_LOAD || !p.p_memsz) {
            continue;
        }
        if (!valid_span(p.p_vaddr, p.p_memsz) || p.p_filesz > p.p_memsz) {
            return false;
        }
        loads[nloads].start = p.p_vaddr;
        loads[nloads].end = p.p_vaddr + p.p_memsz;
        loads[nloads++].executable = (p.p_flags & PF_X) != 0;
        if (h.e_phoff >= p.p_offset && phlen <= p.p_filesz &&
            h.e_phoff - p.p_offset <= p.p_filesz - phlen) {
            derived = p.p_vaddr + (h.e_phoff - p.p_offset);
            have_derived = true;
        }
    }
    return nloads && (have_ph || have_derived) && (!have_ph || !have_derived || ph == derived) &&
           launch(fd, argv, have_ph ? ph : derived, h.e_phoff, h.e_type == ET_DYN);
}

/* Remote memory and reference-counted software breakpoints. */
static long peek(enum __ptrace_request op, uint64_t a) {
    errno = 0;
    return ptrace(op, child, (void *)(uintptr_t)a, 0);
}

static bool poke(enum __ptrace_request op, uint64_t a, unsigned long word) {
    return ptrace(op, child, (void *)(uintptr_t)a, (void *)(uintptr_t)word) == 0;
}

static size_t memory(uint64_t addr, void *buf, size_t n, bool writing) {
    struct iovec local = {buf, n}, remote = {(void *)(uintptr_t)addr, n};
    ssize_t done = writing ? process_vm_writev(child, &local, 1, &remote, 1, 0)
                           : process_vm_readv(child, &local, 1, &remote, 1, 0);
    size_t i = done > 0 ? (size_t)done : 0;
    while (i < n) {
        uint64_t p = addr + i, aligned = p & ~(uint64_t)(sizeof(long) - 1);
        size_t off = (size_t)(p - aligned), count = sizeof(long) - off;
        if (count > n - i) {
            count = n - i;
        }
        long word = 0;
        if (!writing || count != sizeof word) {
            word = peek(PTRACE_PEEKDATA, aligned);
            if (errno) {
                break;
            }
        }
        if (writing) {
            memcpy((unsigned char *)&word + off, (unsigned char *)buf + i, count);
            if (!poke(PTRACE_POKEDATA, aligned, (unsigned long)word)) {
                break;
            }
        } else {
            memcpy((unsigned char *)buf + i, (unsigned char *)&word + off, count);
        }
        i += count;
    }
    return i;
}

static bool byte_at(uint64_t a, unsigned char v) {
    return memory(a, &v, 1, true) == 1;
}

static Breakpoint *find_point(uint64_t addr) {
    for (unsigned i = 0; i < npoints; ++i) {
        if (points[i].refs && points[i].addr == addr) {
            return &points[i];
        }
    }
    return NULL;
}

/* Internal continuations may be external; user probes must additionally
 * pass parse_address. A data mapping is never an instruction patch site. */
static bool executable(uint64_t addr) {
    for (unsigned i = 0; i < nloads; ++i) {
        if (addr >= loads[i].start && addr < loads[i].end && !loads[i].executable) {
            return false;
        }
    }
    FILE *f = proc("maps");
    if (!f) {
        return false;
    }
    Map m;
    bool ok = false;
    while (next_map(f, &m)) {
        if (m.hi > addr) {
            ok = addr >= m.lo && m.perms[2] == 'x';
            break;
        }
    }
    fclose(f);
    return ok;
}

static Breakpoint *add_point(uint64_t addr) {
    if (!executable(addr)) {
        return NULL;
    }
    Breakpoint *p = find_point(addr);
    if (p) {
        ++p->refs;
        return p;
    }
    unsigned i = 0;
    while (i < npoints && points[i].refs) {
        ++i;
    }
    unsigned char byte;
    if (i > PROBES || memory(addr, &byte, 1, false) != 1 || byte == INT3 || !byte_at(addr, INT3)) {
        return NULL;
    }
    if (i == npoints) {
        ++npoints;
    }
    points[i] = (Breakpoint){addr, 1, byte};
    return &points[i];
}

static bool remove_point(Breakpoint *p) {
    if (p->refs == 1 && child && terminal == RUNNING && !byte_at(p->addr, p->byte)) {
        return false;
    }
    --p->refs;
    while (npoints && !points[npoints - 1].refs) {
        --npoints;
    }
    return true;
}

static size_t read_mem(uint64_t addr, unsigned char *data, size_t len) {
    size_t n = memory(addr, data, len, false);
    for (unsigned i = 0; i < npoints; ++i) {
        if (points[i].refs && points[i].addr >= addr && points[i].addr - addr < n) {
            data[points[i].addr - addr] = points[i].byte;
        }
    }
    return n;
}

/* Decode the trap-free instruction bytes, not any armed INT3 overlays. */
static enum TransferKind transfer_kind(uint64_t at) {
    unsigned char opcode[15];
    size_t n = read_mem(at, opcode, sizeof opcode);
    unsigned i = 0;
    for (; i < n; ++i) {
        unsigned b = opcode[i];
        if ((b < 0x40 || b > 0x4f) && b != 0x66 && b != 0x67 && b != 0xf2 && b != 0xf3 && b != 0x26 &&
            b != 0x2e && b != 0x36 && b != 0x3e && b != 0x64 && b != 0x65) {
            break;
        }
    }
    if (i == n) {
        return NOT_TRANSFER;
    }
    if (opcode[i] == CALL_REL && n - i >= 5) {
        return DIRECT_CALL;
    }
    if (opcode[i] != GROUP_FF || n - i < 2) {
        return NOT_TRANSFER;
    }
    switch ((opcode[i + 1] >> 3) & 7) {
    case CALL_RM:
        return INDIRECT_CALL;
    case JMP_RM:
        return INDIRECT_JUMP;
    default:
        return NOT_TRANSFER;
    }
}

/* Register translation and lazy FP capture. */
static const size_t gp_offsets[] = {
#define REG(id, field) [id] = offsetof(struct user_regs_struct, field)
    REG(R_RAX, rax),         REG(R_RBX, rbx),        REG(R_RCX, rcx),
    REG(R_RDX, rdx),         REG(R_RSI, rsi),        REG(R_RDI, rdi),
    REG(R_RBP, rbp),         REG(R_RSP, rsp),        REG(R_R8, r8),
    REG(R_R9, r9),           REG(R_R10, r10),        REG(R_R11, r11),
    REG(R_R12, r12),         REG(R_R13, r13),        REG(R_R14, r14),
    REG(R_R15, r15),         REG(R_RIP, rip),        REG(R_RFLAGS, eflags),
    REG(R_FS_BASE, fs_base), REG(R_GS_BASE, gs_base)
#undef REG
};
static const unsigned flags[] = {[R_CF] = CF_BIT,
                                 [R_PF] = PF_BIT,
                                 [R_AF] = AF_BIT,
                                 [R_ZF] = ZF_BIT,
                                 [R_SF] = SF_BIT,
                                 [R_OF] = OF_BIT,
                                 [R_DF] = DF_BIT};

static uint64_t reg_bit(unsigned reg) {
    return UINT64_C(1) << reg;
}

static bool is_flag(unsigned reg) {
    return (reg >= R_CF && reg <= R_OF) || reg == R_DF;
}

static bool needs_fp(uint64_t mask) {
    return (mask & reg_bit(R_MXCSR)) || (mask >> R_XMM0);
}

static unsigned reg_index(unsigned wire) {
    if (wire <= R_RFLAGS) {
        return wire;
    }
    if (wire >= WIRE_CF && wire <= WIRE_GS_BASE) {
        return R_CF + (wire - WIRE_CF);
    }
    if (wire >= WIRE_XMM0 && wire <= WIRE_XMM15) {
        return R_XMM0 + (wire - WIRE_XMM0);
    }
    return REGS;
}

static unsigned raw_reg(unsigned reg) {
    static const unsigned native[] = {IR_RAX,
                                      IR_RBX,
                                      IR_RCX,
                                      IR_RDX,
                                      IR_RSI,
                                      IR_RDI,
                                      IR_RBP,
                                      IR_RSP,
                                      IR_R8,
                                      IR_R9,
                                      IR_R10,
                                      IR_R11,
                                      IR_R12,
                                      IR_R13,
                                      IR_R14,
                                      IR_R15,
                                      IR_RIP,
                                      IR_RFLAGS};
    if (reg <= R_RFLAGS) {
        return native[reg];
    }
    if (reg < R_XMM0) {
        return IR_CF + (reg - R_CF);
    }
    return IR_XMM0 + (reg - R_XMM0);
}

static unsigned reg_wire(unsigned reg) {
    return reg <= R_RFLAGS ? reg : WIRE_EXTENDED | raw_reg(reg);
}

static unsigned reg_width(unsigned reg) {
    if (is_flag(reg)) {
        return 1;
    }
    if (reg == R_MXCSR) {
        return 32;
    }
    return reg < R_XMM0 ? 64 : 128;
}

static unsigned reg_arg(Bytes *in) {
    unsigned reg = reg_index((unsigned)get(in, 2));
    if (reg == REGS) {
        in->bad = true;
    }
    return reg;
}

static void reg_value(const Registers *regs, unsigned reg, unsigned char value[16]) {
    if (is_flag(reg)) {
        value[0] = (unsigned char)((regs->gp.eflags >> flags[reg]) & 1);
    } else if (reg == R_MXCSR) {
        memcpy(value, &regs->fp.mxcsr, 4);
    } else if (reg >= R_XMM0) {
        memcpy(value, &regs->fp.xmm_space[4 * (reg - R_XMM0)], 16);
    } else {
        memcpy(value, (const unsigned char *)&regs->gp + gp_offsets[reg], 8);
    }
}

static uint64_t word(const Registers *regs, unsigned reg) {
    unsigned char value[16] = {0};
    reg_value(regs, reg, value);
    return decode(value, 8, false);
}

static void set_reg(Registers *regs, unsigned reg, const unsigned char *value) {
    if (is_flag(reg)) {
        uint64_t mask = UINT64_C(1) << flags[reg];
        regs->gp.eflags = (regs->gp.eflags & ~mask) | (*value ? mask : 0);
    } else if (reg == R_MXCSR) {
        memcpy(&regs->fp.mxcsr, value, 4);
    } else if (reg >= R_XMM0) {
        memcpy(&regs->fp.xmm_space[4 * (reg - R_XMM0)], value, 16);
    } else {
        memcpy((unsigned char *)&regs->gp + gp_offsets[reg], value, 8);
    }
}

static bool get_regs(Registers *regs, uint64_t mask) {
    if (child <= 0 || terminal != RUNNING || ptrace(PTRACE_GETREGS, child, 0, &regs->gp) < 0) {
        return failure(REMOTE_IO);
    }
    regs->have_fp = needs_fp(mask);
    if (regs->have_fp && ptrace(PTRACE_GETFPREGS, child, 0, &regs->fp) < 0) {
        return failure(REMOTE_IO);
    }
    return true;
}

static bool extra_regs(Registers *regs, uint64_t mask) {
    if (!needs_fp(mask) || regs->have_fp) {
        return true;
    }
    regs->have_fp = ptrace(PTRACE_GETFPREGS, child, 0, &regs->fp) == 0;
    return regs->have_fp || failure(REMOTE_IO);
}

static void reg_map(Bytes *out, const Registers *regs, uint64_t mask, bool bits) {
    put(out, (unsigned)__builtin_popcountll(mask), 4);
    for (unsigned reg = 0; reg < REGS; ++reg) {
        if (!(mask & reg_bit(reg))) {
            continue;
        }
        unsigned char value[16] = {0};
        reg_value(regs, reg, value);
        put(out, reg_wire(reg), 2);
        if (bits) {
            unsigned width = reg_width(reg);
            put(out, width, 2);
            raw(out, value, (width + 7) / 8);
        } else {
            raw(out, value, 8);
        }
    }
}

static uint64_t reg_list(Bytes *in) {
    size_t count = (size_t)get(in, 4);
    uint64_t mask = 0;
    if (count > ROWS) {
        in->bad = true;
        return 0;
    }
    for (size_t i = 0; i < count && !in->bad; ++i) {
        unsigned reg = reg_arg(in);
        if (reg < REGS) {
            mask |= reg_bit(reg);
        }
    }
    return mask;
}

/* Snapshot coordinates and memory queries. */
static bool parse_address(Bytes *in, uint64_t *addr) {
    uint64_t context = get(in, 4), pc = get(in, 8);
    *addr = pc + base;
    return !in->bad && context == LONG_MODE && *addr >= pc && module(*addr);
}

static bool read_pointer(uint64_t addr, unsigned width, unsigned endian, uint64_t *pointer) {
    unsigned char buf[8];
    if (!valid_span(addr, width)) {
        return span_error(BAD_SPAN, addr, width);
    }
    if (read_mem(addr, buf, width) != width) {
        return span_error(NO_MEMORY, addr, width);
    }
    *pointer = decode(buf, width, endian == BIG);
    return true;
}

static int span_order(const void *a, const void *b) {
    const Span *x = a, *y = b;
    return (x->start > y->start) - (x->start < y->start);
}

static bool add_span(Span spans[ROWS], unsigned *n, uint64_t a, uint64_t len, uint64_t *bytes) {
    if (!valid_span(a, len)) {
        return span_error(BAD_SPAN, a, len);
    }
    if (len > SNAP - *bytes) {
        return value_error(TOO_LARGE, len > UINT64_MAX - *bytes ? UINT64_MAX : *bytes + len, 8);
    }
    if (*n == ROWS) {
        return value_error(TOO_LARGE, *n + 1, 8);
    }
    *bytes += len;
    spans[(*n)++] = (Span){a, a + len};
    return true;
}

static bool capture(Bytes *out, const Span *spans, unsigned n) {
    size_t count_at = out->len;
    put(out, 0, 4);
    unsigned rows = 0;
    FILE *f = n ? proc("maps") : NULL;
    if (n && !f) {
        return failure(REMOTE_IO);
    }
    Map m = {0};
    bool ok = true, writable = false;
    uint64_t end = 0;
    size_t len_at = 0;
    for (unsigned i = 0; i < n && ok; ++i) {
        uint64_t addr = spans[i].start < end ? end : spans[i].start;
        while (addr < spans[i].end) {
            while (m.hi <= addr && next_map(f, &m)) {
            }
            uint64_t limit = spans[i].end < m.hi ? spans[i].end : m.hi;
            if (addr < m.lo || addr >= m.hi || m.perms[0] != 'r') {
                uint64_t stop = addr < m.lo && m.lo < spans[i].end ? m.lo
                                : m.hi > addr                      ? limit
                                                                   : spans[i].end;
                ok = span_error(NO_MEMORY, addr, stop - addr);
                break;
            }
            bool w = m.perms[1] == 'w';
            if (!rows || addr != end || w != writable) {
                if (++rows > ROWS) {
                    ok = failure(REMOTE_IO);
                    break;
                }
                put(out, addr, 8);
                put(out, w, 1);
                len_at = out->len;
                put(out, 0, 4);
                writable = w;
            }
            unsigned len = (unsigned)(limit - addr);
            uint64_t previous = decode(out->data + len_at, 4, false);
            unsigned char *data = take(out, len);
            if (!data || read_mem(addr, data, len) != len) {
                ok = span_error(NO_MEMORY, addr, len);
                break;
            }
            number_at(out, len_at, previous + len);
            addr = end = limit;
        }
    }
    if (f) {
        fclose(f);
    }
    number_at(out, count_at, rows);
    return ok;
}

/* A candidate link is not a request to read through a permission boundary.
 * Check map coverage before accepting the node into a speculative prefix. */
static bool readable_node(uint64_t addr, uint64_t len, bool *mapped) {
    *mapped = false;
    if (!valid_span(addr, len)) {
        return true;
    }
    FILE *f = proc("maps");
    if (!f) {
        return failure(REMOTE_IO);
    }
    Map m;
    uint64_t end = addr + len;
    while (next_map(f, &m)) {
        if (m.hi <= addr) {
            continue;
        }
        if (m.lo > addr || m.perms[0] != 'r') {
            break;
        }
        if (m.hi >= end) {
            *mapped = true;
            break;
        }
        addr = m.hi;
    }
    bool ok = !ferror(f);
    fclose(f);
    return ok || failure(REMOTE_IO);
}

typedef struct {
    Span spans[ROWS];
    unsigned count, chases;
    uint64_t size;
    Bytes endings;
} Snapshot;

static bool chase(Bytes *in, Snapshot *snapshot, uint64_t addr) {
    unsigned steps = (unsigned)get(in, 4);
    if (steps > ROWS) {
        return false;
    }
    const unsigned char *offsets = take(in, steps * 8);
    enum ChaseMode mode = get(in, 1);
    unsigned node_len = (unsigned)get(in, 4);
    unsigned width = (unsigned)get(in, 2);
    enum Endian endian = get(in, 1);
    int64_t final_offset = (int64_t)get(in, 8);
    unsigned len = (unsigned)get(in, 4);
    if (in->bad || mode > READABLE_PREFIX || !width || width > 64 || width % 8 || endian > BIG || !len) {
        return false;
    }
    unsigned pointer_bytes = width / 8;
    if (node_len < pointer_bytes) {
        node_len = pointer_bytes;
    }
    ++snapshot->chases;
    for (unsigned j = 0;; ++j) {
        if (!addr) {
            put(&snapshot->endings, CHASE_NULL, 1);
            return true;
        }
        bool final = j == steps;
        int64_t offset = final ? final_offset : (int64_t)decode(offsets + 8 * j, 8, false);
        uint64_t cell;
        unsigned bytes = final ? len : node_len;
        if (!relative(addr, offset, &cell)) {
            return value_error(BAD_ADDR, addr, 8);
        }
        if (mode == READABLE_PREFIX && bytes <= SNAP - snapshot->size) {
            bool mapped;
            if (!readable_node(cell, bytes, &mapped)) {
                return false;
            }
            /* A readable mapping can extend beyond its backing file.
             * Admit the complete node, including a final slice, or none. */
            if (!mapped || read_mem(cell, event, bytes) != bytes) {
                put(&snapshot->endings, UNAVAILABLE, 1);
                put(&snapshot->endings, cell, 8);
                return true;
            }
        }
        if (!add_span(snapshot->spans, &snapshot->count, cell, bytes, &snapshot->size)) {
            return false;
        }
        if (final) {
            put(&snapshot->endings, DEPTH_LIMIT, 1);
            return true;
        }
        if (mode == READABLE_PREFIX) {
            addr = decode(event, pointer_bytes, endian == BIG);
        } else if (!read_pointer(cell, pointer_bytes, endian, &addr)) {
            return false;
        }
    }
}

static bool snapshot_query(Bytes *in, Snapshot *snapshot, Registers *regs) {
    enum MemSpanQuery kind = get(in, 1);
    uint64_t addr, len;
    if (kind == ABSOLUTE) {
        addr = get(in, 8);
        len = get(in, 8);
    } else if (kind == REG_RELATIVE || kind == POINTER_CHASE) {
        unsigned reg = reg_arg(in);
        if (in->bad) {
            return false;
        }
        if (reg_width(reg) > 64) {
            value_error(REG_WIDTH, raw_reg(reg), 2);
            put(&err, 64, 2);
            put(&err, reg_width(reg), 2);
            return false;
        }
        if (!extra_regs(regs, reg_bit(reg))) {
            return false;
        }
        uint64_t start = word(regs, reg);
        if (kind == POINTER_CHASE) {
            return chase(in, snapshot, start);
        }
        int64_t offset = (int64_t)get(in, 8);
        len = get(in, 4);
        if (!relative(start, offset, &addr)) {
            return value_error(BAD_ADDR, start, 8);
        }
    } else {
        return false;
    }
    return !in->bad && add_span(snapshot->spans, &snapshot->count, addr, len, &snapshot->size);
}

static bool snapshot(Bytes *in) {
    uint64_t mask = reg_list(in);
    unsigned count = (unsigned)get(in, 4);
    Registers regs;
    if (in->bad || count > ROWS || !get_regs(&regs, mask)) {
        return false;
    }
    unsigned char endings[ROWS * 9]; /* one tag and at most one address per chase */
    Snapshot view;
    view.count = 0;
    view.chases = 0;
    view.size = 0;
    view.endings = (Bytes){endings, 0, sizeof endings, false};
    for (unsigned i = 0; i < count; ++i) {
        if (!snapshot_query(in, &view, &regs)) {
            return false;
        }
    }
    if (!complete(*in)) {
        return false;
    }
    qsort(view.spans, view.count, sizeof *view.spans, span_order);
    location(&out, regs.gp.rip);
    reg_map(&out, &regs, mask, true);
    if (!capture(&out, view.spans, view.count)) {
        return false;
    }
    put(&out, epoch, 8);
    put(&out, view.chases, 4);
    raw(&out, view.endings.data, view.endings.len);
    return !view.endings.bad;
}

/* State mutation has no debugger override: establish readable, writable
 * coverage and reject overlap with an armed instruction before committing. */
static bool preflight(uint64_t addr, uint64_t len) {
    if (!valid_span(addr, len)) {
        return span_error(BAD_SPAN, addr, len);
    }
    for (unsigned i = 0; i < npoints; ++i) {
        if (points[i].refs && points[i].addr >= addr && points[i].addr - addr < len) {
            return span_error(READ_ONLY, points[i].addr, 1);
        }
    }
    FILE *f = proc("maps");
    if (!f) {
        return failure(REMOTE_IO);
    }
    uint64_t end = addr + len;
    Map m;
    bool ok = true;
    while (addr < end) {
        if (!next_map(f, &m)) {
            ok = span_error(NO_MEMORY, addr, end - addr);
            break;
        }
        if (m.hi <= addr) {
            continue;
        }
        uint64_t limit = m.hi < end ? m.hi : end;
        if (m.lo > addr || m.perms[0] != 'r') {
            ok = span_error(NO_MEMORY, addr, limit - addr);
            break;
        }
        if (m.perms[1] != 'w') {
            ok = span_error(READ_ONLY, addr, limit - addr);
            break;
        }
        while (addr < limit) {
            size_t n = limit - addr > sizeof event ? sizeof event : (size_t)(limit - addr);
            if (read_mem(addr, event, n) != n) {
                ok = span_error(NO_MEMORY, addr, n);
                break;
            }
            addr += n;
        }
        if (!ok) {
            break;
        }
    }
    fclose(f);
    return ok;
}

static bool parse_register_delta(Bytes *in, const unsigned char *values[REGS], uint64_t *mask) {
    unsigned count = (unsigned)get(in, 4);
    if (in->bad || count > REGS) {
        return false;
    }
    unsigned previous = 0;
    for (unsigned i = 0; i < count; ++i) {
        unsigned wire = (unsigned)get(in, 2);
        unsigned reg = reg_index(wire);
        unsigned width = (unsigned)get(in, 2);
        if (in->bad || (i && previous >= wire) || reg == REGS || width != reg_width(reg)) {
            return false;
        }
        values[reg] = take(in, (width + 7) / 8);
        if (!values[reg] || (width == 1 && *values[reg] > 1)) {
            return false;
        }
        *mask |= reg_bit(reg);
        previous = wire;
    }
    return true;
}

static bool stage_registers(Registers *regs, const unsigned char *values[REGS], uint64_t mask) {
    if (!get_regs(regs, mask)) {
        return false;
    }
    /* The aggregate RFLAGS precedes its individual flag rows on the wire. */
    for (unsigned reg = 0; reg < REGS; ++reg) {
        if (!values[reg]) {
            continue;
        }
        if (is_flag(reg) && values[R_RFLAGS] && word(regs, reg) != *values[reg]) {
            return value_error(BAD_FLAGS, raw_reg(reg), 2);
        }
        set_reg(regs, reg, values[reg]);
    }
    return true;
}

static bool apply(Bytes *in) {
    if (epoch == UINT64_MAX) {
        return failure(BAD_EPOCH);
    }
    Registers regs;
    uint64_t mask = 0;
    const unsigned char *values[REGS] = {0};
    if (!parse_register_delta(in, values, &mask)) {
        return false;
    }
    unsigned count = (unsigned)get(in, 4);
    if (count > ROWS) {
        return false;
    }
    Bytes mem = *in;
    for (unsigned i = 0; i < count && !in->bad; ++i) {
        uint64_t addr = get(in, 8);
        unsigned len = (unsigned)get(in, 4);
        if (!take(in, len) || !preflight(addr, len)) {
            return false;
        }
    }
    if (!complete(*in) || !stage_registers(&regs, values, mask)) {
        return false;
    }
    /* Any failure past this point may leave architectural state changed. */
    session_poisoned = true;
    for (unsigned i = 0; i < count; ++i) {
        uint64_t addr = get(&mem, 8);
        unsigned len = (unsigned)get(&mem, 4);
        unsigned char *data = take(&mem, len);
        struct iovec local = {data, len}, remote = {(void *)(uintptr_t)addr, len};
        if (process_vm_writev(child, &local, 1, &remote, 1, 0) != (ssize_t)len) {
            return span_error(NO_MEMORY, addr, len);
        }
    }
    if ((mask & reg_bit(R_RIP)) && regs.gp.rip != last_pc) {
        consumed_exec = false;
    }
    last_pc = regs.gp.rip;
    if (regs.have_fp && ptrace(PTRACE_SETFPREGS, child, 0, &regs.fp) < 0) {
        return failure(REMOTE_IO);
    }
    uint64_t gp_mask = (reg_bit(R_XMM0) - 1) & ~reg_bit(R_MXCSR);
    if ((mask & gp_mask) && ptrace(PTRACE_SETREGS, child, 0, &regs.gp) < 0) {
        return failure(REMOTE_IO);
    }
    if (count) {
        for (unsigned i = 0; i < WATCH_SLOTS; ++i) {
            if (!hw[i]) {
                continue;
            }
            Probe *p = &probes[hw[i] - 1];
            if (read_mem(p->addr, p->old, p->size) != p->size) {
                return span_error(NO_MEMORY, p->addr, p->size);
            }
        }
    }
    /* A redirected frame owns a new return token, unlike an observer pause. */
    if (mask & (reg_bit(R_RIP) | reg_bit(R_RSP))) {
        return_goal.len = 0;
    }
    session_poisoned = false;
    ++epoch;
    return true;
}

/* Hardware watch configuration and probe installation. */
static uint64_t debug_offset(unsigned n) {
    return offsetof(struct user, u_debugreg) + (uint64_t)n * sizeof(long);
}

static bool set_watch(void) {
    unsigned long control = 0;
    for (unsigned i = 0; i < WATCH_SLOTS; ++i) {
        if (!hw[i]) {
            continue;
        }
        const Probe *p = &probes[hw[i] - 1];
        unsigned length;
        switch (p->size) {
        case 1:
            length = DR_BYTE;
            break;
        case 2:
            length = DR_WORD;
            break;
        case 4:
            length = DR_DWORD;
            break;
        case 8:
            length = DR_QWORD;
            break;
        default:
            return failure(BAD_PROBE);
        }
        if (!poke(PTRACE_POKEUSER, debug_offset(i), p->addr)) {
            return failure(REMOTE_IO);
        }
        unsigned access = p->access == ACCESS_WRITE ? DR_WRITE : DR_READ_WRITE;
        unsigned long config = access | (length << DR_LENGTH_SHIFT);
        control |= 1UL << (DR_ENABLE_BITS * i);
        control |= config << (DR_CONFIG_SHIFT + DR_CONFIG_BITS * i);
    }
    if (!poke(PTRACE_POKEUSER, debug_offset(DR_STATUS), 0) ||
        !poke(PTRACE_POKEUSER, debug_offset(DR_CONTROL), control)) {
        return failure(REMOTE_IO);
    }
    return true;
}

static Probe *probe(uint64_t id) {
    if (!id) {
        return NULL;
    }
    for (unsigned i = 0; i < nprobes; ++i) {
        if (probes[i].id == id) {
            return &probes[i];
        }
    }
    return NULL;
}

static bool parse_trigger(Bytes *in, Probe *p) {
    p->type = get(in, 1);
    switch (p->type) {
    case WATCH: {
        p->addr = get(in, 8);
        uint64_t len = get(in, 8);
        p->access = get(in, 1);
        if (len != 1 && len != 2 && len != 4 && len != 8) {
            return failure(BAD_PROBE);
        }
        if (!valid_span(p->addr, len)) {
            return span_error(BAD_SPAN, p->addr, len);
        }
        if (p->addr % len) {
            return span_error(ALIGNMENT, p->addr, len);
        }
        if (p->access != ACCESS_WRITE && p->access != ACCESS_READ_WRITE) {
            return failure(BAD_PROBE);
        }
        p->size = (unsigned)len;
        return true;
    }
    case EXEC:
    case TRANSFER:
    case CALL:
        if (!parse_address(in, &p->addr)) {
            return failure(BAD_PROBE);
        }
        if (p->type == TRANSFER) {
            p->transfer = get(in, 1);
            if (p->transfer > DIRECT_CALL) {
                return false;
            }
        }
        return true;
    default:
        return false;
    }
}

static bool parse_projections(Bytes *in, Probe *p) {
    unsigned count = (unsigned)get(in, 4);
    if (count > PROJECTIONS) {
        return false;
    }
    bool seen_count = false;
    for (unsigned i = 0; i < count && !in->bad; ++i) {
        switch (get(in, 1)) {
        case COUNT:
            if (seen_count) {
                return false;
            }
            seen_count = true;
            break;
        case REGISTERS:
            p->regs |= reg_list(in);
            break;
        case TRANSFER_TARGET:
            if (p->type != TRANSFER && p->type != CALL) {
                return false;
            }
            p->target = true;
            break;
        case RECEIVER_VPTR: {
            if (p->vptr || p->type == WATCH) {
                return false;
            }
            p->vptr = true;
            p->receiver = reg_arg(in);
            p->offset = (int64_t)get(in, 8);
            unsigned slot = (unsigned)get(in, 1);
            if (slot > PRESENT || p->receiver > R_R15) {
                return false;
            }
            p->slot = slot == PRESENT;
            if (p->slot) {
                p->vptr_offset = (int64_t)get(in, 8);
            }
            break;
        }
        case MEM_SLICE: {
            unsigned reg = reg_arg(in);
            int64_t offset = (int64_t)get(in, 8);
            unsigned len = (unsigned)get(in, 4);
            if (reg > R_R15 || !len || len > SLICE_BYTES) {
                return false;
            }
            p->slices[p->nslices].reg = reg;
            p->slices[p->nslices].offset = offset;
            p->slices[p->nslices].len = len;
            ++p->nslices;
            break;
        }
        case WRITE_DELTA:
            if (p->type != WATCH) {
                return false;
            }
            p->delta = true;
            break;
        default:
            return false;
        }
    }
    p->mode = get(in, 1);
    if (!complete(*in) || p->mode > BREAK) {
        return false;
    }
    /* CallSample carries u64 values, not arbitrary width Bits. */
    return p->type != CALL || !(p->regs >> R_XMM0);
}

static bool install_watch(Probe *p, unsigned index) {
    unsigned slot = 0;
    while (slot < WATCH_SLOTS && hw[slot]) {
        ++slot;
    }
    if (slot == WATCH_SLOTS) {
        return failure(BAD_PROBE);
    }
    if (read_mem(p->addr, p->old, p->size) != p->size) {
        return span_error(NO_MEMORY, p->addr, p->size);
    }
    p->hw = (int)slot;
    probes[index] = *p;
    hw[slot] = index + 1;
    if (!set_watch()) {
        probes[index].id = 0;
        hw[slot] = 0;
        return false;
    }
    return true;
}

static bool install(Bytes *in) {
    Probe p = {.hw = -1};
    if (!parse_trigger(in, &p) || !parse_projections(in, &p)) {
        return false;
    }
    if (!child || terminal != RUNNING) {
        return failure(REMOTE_IO);
    }
    if (p.type == TRANSFER && transfer_kind(p.addr) != p.transfer) {
        return failure(BAD_PROBE);
    }
    if (p.type == CALL) {
        p.transfer = transfer_kind(p.addr);
        if (p.transfer != INDIRECT_CALL && p.transfer != DIRECT_CALL) {
            return failure(BAD_PROBE);
        }
    }
    unsigned index = 0;
    while (index < nprobes && probes[index].id) {
        ++index;
    }
    if (index == PROBES) {
        return failure(BAD_PROBE);
    }
    if (next_id == UINT64_MAX) {
        return failure(BAD_ID);
    }
    p.id = next_id;
    if (p.type == WATCH) {
        if (!install_watch(&p, index)) {
            return false;
        }
    } else {
        if (!add_point(p.addr)) {
            return failure(BAD_PROBE);
        }
        probes[index] = p;
    }
    if (index == nprobes) {
        ++nprobes;
    }
    put(&out, next_id, 8);
    ++next_id;
    return true;
}

static bool remove_probe(Bytes *in) {
    uint64_t id = get(in, 8);
    if (!complete(*in)) {
        return false;
    }
    Probe *p = probe(id);
    if (!p) {
        return value_error(NO_PROBE, id, 8);
    }
    if (p->hw >= 0) {
        hw[p->hw] = 0;
        if (child && terminal == RUNNING && !set_watch()) {
            hw[p->hw] = (unsigned)(p - probes) + 1;
            return false;
        }
    } else if (!remove_point(find_point(p->addr))) {
        return failure(REMOTE_IO);
    }
    p->id = 0;
    while (nprobes && !probes[nprobes - 1].id) {
        --nprobes;
    }
    return true;
}

/* Observation encoding. Keep each causal occurrence atomic on overflow. */
static Bytes emit(const Probe *p, enum EventPayload kind, uint64_t pc) {
    Bytes b = {event, 0, sizeof event, false};
    put(&b, epoch, 8);
    put(&b, p->id, 8);
    put(&b, kind, 1);
    if (kind == WATCH_HIT || kind == OMITTED || kind == REG_CAPTURE) {
        location(&b, pc);
    } else {
        coord(&b, pc);
    }
    return b;
}

static void rollback_occurrence(void) {
    queue_len = causal_len;
    queue_cost = causal_cost;
    event_count = causal_count;
}

static bool enqueue(Bytes b) {
    if (capped) {
        return true;
    }
    if (event_count == event_limit && event_limit < EVENTS) {
        rollback_occurrence();
        capped = true;
        return true;
    }
    /* Budget includes per-event and register-map storage on the Rust side. */
    size_t cost = b.len * 4 + 768;
    if (b.bad || event_count == EVENTS || cost > QUEUE - queue_cost) {
        rollback_occurrence();
        return failure(QUEUE_FULL);
    }
    event_sizes[event_count++] = b.len;
    memcpy(queue + queue_len, b.data, b.len);
    queue_len += b.len;
    queue_cost += cost;
    return true;
}

static bool omission(const Probe *p, uint64_t pc, enum ProjectionFailure kind, uint64_t addr,
                     unsigned len) {
    Bytes b = emit(p, OMITTED, pc);
    put(&b, kind, 1);
    put(&b, addr, 8);
    if (kind == MISSING_MEMORY_SPAN) {
        put(&b, len, 8);
    }
    return enqueue(b);
}

static bool slices(const Probe *p, Registers *r, uint64_t pc) {
    for (unsigned i = 0; i < p->nslices; ++i) {
        unsigned len = p->slices[i].len;
        uint64_t addr, v = word(r, p->slices[i].reg);
        if (!relative(v, p->slices[i].offset, &addr) || !valid_span(addr, len)) {
            if (!omission(p, pc, INVALID_ADDRESS, v, 0)) {
                return false;
            }
            continue;
        }
        /* A memory projection is a partial-state sample with no register rows. */
        Bytes b = {event, 0, sizeof event, false};
        put(&b, epoch, 8);
        put(&b, p->id, 8);
        put(&b, CAPTURE, 1);
        char id[64];
        int chars = snprintf(
            id, sizeof id, "probe_%llu_%llu_%u", (unsigned long long)epoch, (unsigned long long)p->id, i);
        if (chars < 0 || (size_t)chars >= sizeof id) {
            return failure(BAD_ID);
        }
        blob(&b, id, (unsigned)chars);
        location(&b, pc);
        put(&b, 0, 4);
        Span span = {addr, addr + len};
        if (!capture(&b, &span, 1)) {
            if (err.data[0] != NO_MEMORY) {
                return false;
            }
            err.len = 0;
            if (!omission(p, pc, MISSING_MEMORY_SPAN, addr, len)) {
                return false;
            }
            continue;
        }
        put(&b, epoch, 8);
        put(&b, 0, 4);
        put(&b, ABSENT, 1);
        if (!enqueue(b)) {
            return false;
        }
    }
    return true;
}

typedef struct {
    uint64_t receiver, value, missing;
    enum ProjectionFailure failure;
    bool valid;
} Receiver;

static Receiver receiver(const Probe *p, Registers *r) {
    Receiver s = {0};
    uint64_t slot;
    unsigned char buf[8];
    if (!p->vptr) {
        return s;
    }
    uint64_t reg = word(r, p->receiver);
    if (!relative(reg, p->offset, &s.receiver)) {
        s.failure = INVALID_ADDRESS;
        s.missing = reg;
    } else if (!relative(s.receiver, p->vptr_offset, &slot) || !valid_span(slot, 8)) {
        s.failure = INVALID_ADDRESS;
        s.missing = s.receiver;
    } else if (read_mem(slot, buf, 8) != 8) {
        s.failure = MISSING_MEMORY_SPAN;
        s.missing = slot;
    } else {
        s.valid = true;
        s.value = decode(buf, 8, false);
    }
    return s;
}

static bool observe(const Probe *p, Registers *r, uint64_t pc, uint64_t dst, Receiver s) {
    bool external = s.valid && !module(s.value);
    uint64_t value = external ? s.value : s.value - base;
    Bytes b;
    if (p->type == TRANSFER || (p->type == CALL && (p->target || !p->regs))) {
        b = emit(p, EDGE, pc);
        location(&b, dst);
        put(&b, p->transfer, 1);
        put(&b, s.valid, 1);
        if (s.valid) {
            put(&b, external ? EXTERNAL : MODULE, 1);
            put(&b, value, 8);
        }
        put(&b, s.valid && p->slot, 1);
        if (s.valid && p->slot) {
            put(&b, (uint64_t)p->vptr_offset, 8);
        }
        put(&b, ABSENT, 1); /* no proven function owner */
        if (!enqueue(b)) {
            return false;
        }
    }
    if (p->type == CALL && p->regs) {
        b = emit(p, SAMPLE, pc);
        location(&b, dst);
        reg_map(&b, r, p->regs, false);
        put(&b, ABSENT, 1);
        put(&b, ABSENT, 1);
        if (!enqueue(b)) {
            return false;
        }
    } else if (p->type == EXEC) {
        b = emit(p, HIT, pc);
        reg_map(&b, r, p->regs, true);
        if (!enqueue(b)) {
            return false;
        }
    }
    if (s.valid) {
        b = emit(p, VPTR, pc);
        put(&b, s.receiver, 8);
        put(&b, external ? EXTERNAL : MODULE, 1);
        put(&b, value, 8);
        put(&b, p->slot, 1);
        if (p->slot) {
            put(&b, (uint64_t)p->vptr_offset, 8);
        }
        put(&b, false, 1);
        put(&b, ABSENT, 1);
        if (!enqueue(b)) {
            return false;
        }
    }
    if (p->vptr && !s.valid && !omission(p, pc, s.failure, s.missing, 8)) {
        return false;
    }
    if (p->type == TRANSFER && p->regs) {
        b = emit(p, REG_CAPTURE, pc);
        reg_map(&b, r, p->regs, true);
        if (!enqueue(b)) {
            return false;
        }
    }
    return p->type != EXEC || slices(p, r, pc);
}

static bool drains(size_t *n, size_t *bytes) {
    while (*n < event_count && *n < DRAIN_ROWS && *bytes + event_sizes[*n] <= SNAP) {
        *bytes += event_sizes[*n];
        ++*n;
    }
    put(&out, *n < event_count, 1);
    put(&out, *n, 4);
    raw(&out, queue, *bytes);
    return true;
}

static void commit_drain(size_t n, size_t bytes) {
    event_count -= n;
    queue_len -= bytes;
    queue_cost -= bytes * 4 + n * 768;
    if (event_count) {
        memmove(queue, queue + bytes, queue_len);
        memmove(event_sizes, event_sizes + n, event_count * sizeof *event_sizes);
    }
}

static bool advance(void) {
    if (epoch == UINT64_MAX) {
        return failure(BAD_EPOCH);
    }
    ++epoch;
    causal_len = queue_len;
    causal_cost = queue_cost;
    causal_count = event_count;
    return true;
}

static bool matches(const Probe *p, uint64_t goal) {
    return p->mode == BREAK || p->id == goal;
}

static bool watch_events(Registers *r, unsigned fired, uint64_t goal, uint64_t *hit) {
    for (unsigned i = 0; i < WATCH_SLOTS; ++i) {
        if ((fired >> i & 1) && hw[i]) {
            Probe *p = &probes[hw[i] - 1];
            unsigned char now[8];
            bool captured = p->delta && read_mem(p->addr, now, p->size) == p->size;
            Bytes b = emit(p, WATCH_HIT, r->gp.rip);
            put(&b, p->addr, 8);
            put(&b, p->size, 8);
            put(&b, p->access, 1);
            put(&b, captured, 1);
            if (captured) {
                blob(&b, p->old, p->size);
                blob(&b, now, p->size);
                memcpy(p->old, now, p->size);
            }
            if (!enqueue(b)) {
                return false;
            }
            if (p->delta && !captured && !omission(p, r->gp.rip, MISSING_MEMORY_SPAN, p->addr, p->size)) {
                return false;
            }
            if (p->regs) {
                if (!extra_regs(r, p->regs)) {
                    return false;
                }
                Bytes b = emit(p, REG_CAPTURE, r->gp.rip);
                reg_map(&b, r, p->regs, true);
                if (!enqueue(b)) {
                    return false;
                }
            }
            if (!slices(p, r, r->gp.rip)) {
                return false;
            }
            if (p->id == goal || (!*hit && matches(p, goal))) {
                *hit = p->id;
            }
        }
    }
    return true;
}

/* A process-tree or image change invalidates this single-image session.
 * Don't report an observer limitation as a completed guest fault. */
static bool unsupported_stop(void) {
    fprintf(stderr, "runtime adapter: unsupported process stop; observation incomplete\n");
    session_poisoned = true;
    terminal = FAULT;
    return failure(REMOTE_IO);
}

/* A delivery stop is not completion of the instruction being observed.
 * Return to the run loop first so any displaced breakpoint is rearmed
 * before entering a guest handler. */
static bool resume(bool step, Registers *r, unsigned *watched) {
    int status;
    *watched = 0;
    int deliver = pending_signal;
    if (ptrace(step ? PTRACE_SINGLESTEP : PTRACE_CONT, child, 0, (void *)(uintptr_t)deliver) < 0) {
        return failure(REMOTE_IO);
    }
    pending_signal = 0;
    if (!wait_child(&status)) {
        return failure(REMOTE_IO);
    }
    if (WIFEXITED(status) || WIFSIGNALED(status)) {
        child = 0;
        terminal = WIFEXITED(status) ? EXITED : FAULT;
        terminal_code = WIFEXITED(status) ? WEXITSTATUS(status) : WTERMSIG(status);
        return true;
    }
    if (!get_regs(r, 0)) {
        return false;
    }
    last_pc = r->gp.rip;
    if (!WIFSTOPPED(status) || (unsigned)status >> 16) {
        return unsupported_stop();
    }
    siginfo_t info;
    if (ptrace(PTRACE_GETSIGINFO, child, 0, &info) < 0) {
        return unsupported_stop();
    }
    if (WSTOPSIG(status) != SIGTRAP) {
        pending_signal = WSTOPSIG(status);
        return true;
    }
    long dr6 = peek(PTRACE_PEEKUSER, debug_offset(DR_STATUS));
    if (errno || !poke(PTRACE_POKEUSER, debug_offset(DR_STATUS), 0)) {
        return failure(REMOTE_IO);
    }
    *watched = (unsigned)dr6 & DR_FIRED;
    if (info.si_code == TRAP_BRKPT || info.si_code == SI_KERNEL) {
        if (!r->gp.rip || !find_point(r->gp.rip - 1)) {
            /* Linux reports TRAP_BRKPT on single-step across syscall. */
            if (step && info.si_code == TRAP_BRKPT) {
                return true;
            }
            pending_signal = SIGTRAP;
            return true;
        }
        last_pc = --r->gp.rip;
        if (ptrace(PTRACE_SETREGS, child, 0, &r->gp) < 0) {
            return failure(REMOTE_IO);
        }
    } else if (!*watched && info.si_code != TRAP_TRACE && info.si_code != TRAP_HWBKPT) {
        /* Guest-generated traps (including SI_USER and SI_TKILL) belong
         * to the guest handler, not to an observer breakpoint. */
        pending_signal = SIGTRAP;
    }
    return true;
}

/* Run requests preserve a resolved return token across observer stops. */
typedef struct {
    enum RunUntil kind;
    uint64_t limit, goal, steps, hit;
    ReturnGoal target;
    unsigned missing_bytes;
    enum StopReason reason;
} Run;

static bool stack_return(Bytes *in, Run *run) {
    ReturnGoal *target = &run->target;
    target->spreg = reg_arg(in);
    int64_t offset = (int64_t)get(in, 8);
    unsigned width = (unsigned)get(in, 2);
    enum Endian endian = get(in, 1);
    if (in->bad || target->spreg > R_R15 || !width || width > 64 || width % 8 || endian > BIG) {
        return false;
    }
    if (terminal != RUNNING) {
        return true;
    }
    Registers regs;
    if (!get_regs(&regs, 0)) {
        return false;
    }
    uint64_t sp = word(&regs, target->spreg), slot;
    if (!relative(sp, offset, &slot)) {
        return value_error(BAD_ADDR, sp, 8);
    }
    if (!read_pointer(slot, width / 8, endian, &target->addr)) {
        if (err.data[0] != NO_MEMORY) {
            return false;
        }
        err.len = 0;
        run->missing_bytes = width / 8;
        target->addr = slot;
        return true;
    }
    target->min_sp = slot + width / 8;
    target->check_sp = true;
    return true;
}

static bool parse_return(Bytes *in, Run *run) {
    ReturnGoal *target = &run->target;
    size_t len = in->cap - in->len;
    if (return_goal.len && len == return_goal.len && !memcmp(return_goal.key, in->data + in->len, len)) {
        *target = return_goal;
        in->len = in->cap;
        return true;
    }
    if (len > sizeof target->key) {
        return false;
    }
    memcpy(target->key, in->data + in->len, len);
    target->len = len;
    switch (get(in, 1)) {
    case STACK_SLOT:
        return stack_return(in, run);
    case LINK_REGISTER: {
        unsigned reg = reg_arg(in);
        if (in->bad || reg_width(reg) > 64) {
            return false;
        }
        if (terminal == RUNNING) {
            Registers regs;
            if (!get_regs(&regs, reg_bit(reg))) {
                return false;
            }
            target->addr = word(&regs, reg);
        }
        return true;
    }
    case ADDRESS:
        if (!parse_address(in, &target->addr)) {
            return value_error(BAD_ADDR, target->addr, 8);
        }
        return true;
    default:
        return false;
    }
}

static bool parse_run(Bytes *in, Run *run) {
    run->kind = get(in, 1);
    switch (run->kind) {
    case RUN_STEPS:
        run->limit = get(in, 8);
        if (run->limit > STEPS) {
            value_error(STEP_BUDGET, run->limit, 8);
            put(&err, STEPS, 8);
            return false;
        }
        break;
    case RUN_TRIGGER:
        run->goal = get(in, 8);
        if (!probe(run->goal)) {
            return value_error(NO_PROBE, run->goal, 8);
        }
        break;
    case RUN_RETURN:
        if (!parse_return(in, run)) {
            return false;
        }
        break;
    case RUN_EXIT:
        break;
    default:
        return false;
    }
    return complete(*in);
}

static bool transfer_at(const Probe *p, uint64_t pc) {
    return p->id && (p->type == TRANSFER || p->type == CALL) && p->addr == pc;
}

static bool observe_exec(Run *run, Registers *regs, uint64_t pc) {
    uint64_t mask = 0;
    for (unsigned i = 0; i < nprobes; ++i) {
        const Probe *p = &probes[i];
        if (p->id && p->type != WATCH && p->addr == pc) {
            mask |= p->regs;
        }
    }
    if (!extra_regs(regs, mask)) {
        return false;
    }
    if (!consumed_exec) {
        for (unsigned i = 0; i < nprobes; ++i) {
            const Probe *p = &probes[i];
            if (!p->id || p->type != EXEC || p->addr != pc) {
                continue;
            }
            if (!observe(p, regs, pc, pc, receiver(p, regs))) {
                return false;
            }
            if (p->id == run->goal || (!run->hit && matches(p, run->goal))) {
                run->hit = p->id;
            }
        }
        if (!capped) {
            consumed_exec = true;
        }
    }
    return true;
}

/* Capture arguments before stepping, but publish the edge only after the
 * instruction completes. A signal delivery cancels its speculative slices. */
static bool step_breakpoint(Run *run, Registers *regs, Breakpoint *point, unsigned *watched) {
    uint64_t pc = point->addr;
    size_t before_len = queue_len, before_cost = queue_cost, before_count = event_count;
    Registers before = *regs;
    Receiver receivers[PROBES];
    consumed_exec = false;
    for (unsigned i = 0; i < nprobes; ++i) {
        const Probe *p = &probes[i];
        if (!transfer_at(p, pc)) {
            continue;
        }
        receivers[i] = receiver(p, &before);
        if (!slices(p, &before, pc)) {
            return false;
        }
    }
    if (capped) {
        return true;
    }
    if (!byte_at(pc, point->byte)) {
        return failure(REMOTE_IO);
    }
    bool resumed = resume(true, regs, watched);
    if (child && terminal == RUNNING && !byte_at(pc, INT3)) {
        return failure(REMOTE_IO);
    }
    if (!resumed) {
        return false;
    }
    if (pending_signal) {
        queue_len = before_len;
        queue_cost = before_cost;
        event_count = before_count;
        return true;
    }
    ++run->steps;
    if (terminal != RUNNING) {
        return true;
    }
    for (unsigned i = 0; i < nprobes; ++i) {
        const Probe *p = &probes[i];
        if (!transfer_at(p, pc)) {
            continue;
        }
        if (!observe(p, &before, pc, regs->gp.rip, receivers[i])) {
            return false;
        }
        if (p->id == run->goal || (!run->hit && matches(p, run->goal))) {
            run->hit = p->id;
        }
    }
    return true;
}

static bool run_loop(Run *run, Registers *regs) {
    while (terminal == RUNNING && !run->missing_bytes && !capped &&
           (event_limit == EVENTS || event_count < event_limit)) {
        last_pc = regs->gp.rip;
        if (!pending_signal && run->kind == RUN_RETURN && last_pc == run->target.addr &&
            (!run->target.check_sp || word(regs, run->target.spreg) >= run->target.min_sp)) {
            run->reason = RETURNED;
            return_goal.len = 0;
            break;
        }
        if (run->kind == RUN_STEPS && run->steps == run->limit) {
            break;
        }
        Breakpoint *point = pending_signal ? NULL : find_point(last_pc);
        unsigned watched = 0;
        if (point) {
            if (!advance() || !observe_exec(run, regs, last_pc)) {
                return false;
            }
            if (capped || run->hit) {
                break;
            }
            if (!step_breakpoint(run, regs, point, &watched)) {
                return false;
            }
            if (pending_signal) {
                continue;
            }
        } else {
            consumed_exec = false;
            if (!resume(run->kind == RUN_STEPS, regs, &watched)) {
                return false;
            }
            if (pending_signal) {
                continue;
            }
            if (run->kind == RUN_STEPS) {
                ++run->steps;
            }
            if (!advance()) {
                return false;
            }
        }
        if (terminal == RUNNING && watched && !watch_events(regs, watched, run->goal, &run->hit)) {
            return false;
        }
        if (run->hit) {
            break;
        }
    }
    return true;
}

static void stop_report(const Run *run) {
    enum StopReason reason = run->reason;
    if (capped) {
        reason = LIMIT;
    } else if (terminal != RUNNING) {
        reason = terminal;
    } else if (run->missing_bytes) {
        reason = MISSING;
    } else if (run->hit) {
        reason = FIRED;
    }
    location(&out, last_pc);
    put(&out, epoch, 8);
    put(&out, reason, 1);
    switch (reason) {
    case FIRED:
        put(&out, run->hit, 8);
        break;
    case RETURNED:
        location(&out, run->target.addr);
        break;
    case EXITED:
        put(&out, (unsigned)terminal_code, 4);
        break;
    case FAULT:
        put(&out, FAULT_TRAP, 1);
        put(&out, ARCH_TRAP, 1);
        put(&out, (unsigned)terminal_code, 4);
        break;
    case MISSING:
        put(&out, run->target.addr, 8);
        put(&out, run->missing_bytes, 8);
        break;
    case LIMIT:
        break;
    case RUNNING:
    case EXTERNAL_BOUNDARY:
        abort(); /* never produced by this backend */
    }
    put(&out, run->steps, 8);
}

static bool run(Bytes *in) {
    Run request = {.reason = LIMIT};
    if (!parse_run(in, &request)) {
        return false;
    }
    return_goal.len = 0;
    Registers regs;
    Breakpoint *ret = NULL;
    if (terminal == RUNNING) {
        if (!get_regs(&regs, 0)) {
            return false;
        }
        last_pc = regs.gp.rip;
        if (request.kind == RUN_RETURN && !request.missing_bytes) {
            ret = add_point(request.target.addr);
            if (!ret) {
                return value_error(BAD_ADDR, request.target.addr, 8);
            }
            return_goal = request.target;
        }
    }
    capped = false;
    bool ok = run_loop(&request, &regs);
    if (ret && !remove_point(ret)) {
        return failure(REMOTE_IO);
    }
    if (!ok) {
        return false;
    }
    stop_report(&request);
    return true;
}

/* Startup contract and ordered request dispatch. */
static bool hello(Bytes *in, int fd, char **argv) {
    enum Arch arch = get(in, 1);
    const unsigned char *expected = take(in, SHA1_BYTES);
    uint64_t static_base = get(in, 8);
    if (!complete(*in)) {
        return false;
    }
    if (arch != X86_64) {
        value_error(ARCH_MISMATCH, arch, 1);
        put(&err, X86_64, 1);
        return false;
    }
    if (memcmp(expected, digest, SHA1_BYTES)) {
        failure(DIGEST_MISMATCH);
        raw(&err, expected, SHA1_BYTES);
        raw(&err, digest, SHA1_BYTES);
        return false;
    }
    if (static_base) {
        value_error(STATIC_MISMATCH, static_base, 8);
        put(&err, 0, 8);
        return false;
    }
    if (!image(fd, argv)) {
        fprintf(stderr, "runtime adapter: could not start or verify ELF64 placement\n");
        return failure(REMOTE_IO);
    }
    put(&out, X86_64, 1);
    raw(&out, digest, SHA1_BYTES);
    put(&out, 0, 8);
    put(&out, base, 8);
    put(&out, nloads, 4);
    for (unsigned i = 0; i < nloads; ++i) {
        put(&out, loads[i].start, 8);
        put(&out, loads[i].end - loads[i].start, 8);
    }
    put(&out, CAP_OBSERVE | CAP_MUTATE | CAP_HW_WATCHPOINT, 2);
    return true;
}

static bool dispatch(enum Message tag, Bytes *in, int fd, char **argv, size_t *count, size_t *bytes) {
    switch (tag) {
    case HELLO:
        return hello(in, fd, argv);
    case SNAPSHOT:
        return snapshot(in);
    case INSTALL:
        return install(in);
    case REMOVE:
        return remove_probe(in);
    case RUN:
        return run(in);
    case DRAIN:
        return complete(*in) && drains(count, bytes);
    case APPLY:
        return apply(in);
    case CHECKPOINT:
    case RESTORE:
    case RELEASE:
        if (in->cap == (tag == CHECKPOINT ? 0U : 8U)) {
            return value_error(UNSUPPORTED, REVERSIBLE, 1);
        }
        return false;
    default:
        return false;
    }
}

static bool serve(int fd, char **argv) {
    bool connected = false;
    unsigned char header[HEADER_BYTES];
    while (full_io(STDIN_FILENO, header, 1, false)) {
        if (!full_io(STDIN_FILENO, header + 1, sizeof header - 1, false)) {
            return false;
        }
        enum Message tag = header[TAG_OFFSET];
        size_t len = (size_t)decode(header + LENGTH_OFFSET, 4, false);
        if (memcmp(header, "IRPB", 4) || header[VERSION_OFFSET] != IRPB_VERSION ||
            decode(header + FLAGS_OFFSET, 2, false) || len > FRAME || tag < HELLO || tag > RELEASE ||
            (tag == HELLO) == connected || !full_io(STDIN_FILENO, request, len, false)) {
            return false;
        }
        Bytes in = {request, 0, len, false};
        out = (Bytes){response, 0, sizeof response, false};
        err = (Bytes){error, 0, sizeof error, false};
        size_t count = 0, bytes = 0;
        bool ok = dispatch(tag, &in, fd, argv, &count, &bytes);
        if (peer_closed) {
            break;
        }
        if (!ok && !err.len) {
            value_error(PROTOCOL, in.bad ? TRUNCATED : INVALID_VALUE, 1);
        }
        if (!frame(ok ? tag | RESPONSE_BIT : ERROR_RESPONSE, ok ? out : err)) {
            return false;
        }
        if (tag == HELLO) {
            connected = ok;
        }
        if (!connected || session_poisoned) {
            return false;
        }
        if (ok && tag == DRAIN) {
            commit_drain(count, bytes);
        }
    }
    return true;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "usage: linux_ptrace_adapter ELF [ARG ...]\n");
        return 2;
    }
    signal(SIGPIPE, SIG_IGN);
    const char *limit = getenv("IRPB_EVENT_LIMIT");
    if (limit) {
        char *end;
        unsigned long n = strtoul(limit, &end, 10);
        if (!*end && n && n < EVENTS) {
            event_limit = (size_t)n;
        }
    }
    int fd = open(argv[1], O_RDONLY | O_CLOEXEC | O_NONBLOCK);
    struct stat file;
    if (fd < 0 || fstat(fd, &file) < 0 || !S_ISREG(file.st_mode) || !sha_file(fd)) {
        fprintf(stderr, "runtime adapter: cannot read ELF\n");
        return EXIT_FAILURE;
    }
    bool ok = serve(fd, argv + 1);
    cleanup();
    close(fd);
    if (wake_fd >= 0) {
        close(wake_fd);
    }
    return ok ? EXIT_SUCCESS : EXIT_FAILURE;
}
