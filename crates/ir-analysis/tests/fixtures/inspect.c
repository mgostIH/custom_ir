/* Regenerate the linked images and symbol/range manifests with ./inspect-regenerate.sh. */
struct Entry {
    int keys;
    unsigned short flags;
    unsigned short reserved;
};

_Static_assert(sizeof(int) == 4 && sizeof(unsigned short) == 2, "fixture widths");
_Static_assert(sizeof(struct Entry) == 8
               && __builtin_offsetof(struct Entry, flags) == 4, "fixture stride");

union View {
    unsigned word;
    struct { unsigned short lo, hi; } half;
};

struct Shared {
    union View head;
    unsigned tail;
};

_Static_assert(sizeof(union View) == 4
               && __builtin_offsetof(struct Shared, tail) == 4, "fixture shared layout");

volatile struct Shared inspect_shared = { { .word = 0x12345678 }, 9 };

#define NOINLINE __attribute__((noipa))

NOINLINE unsigned scan_entries(const struct Entry *entries, unsigned long count)
{
    unsigned sum = 0;
    for (unsigned long i = 0; i < count; ++i)
        sum += (entries[i].keys >> 3) + entries[i].flags;
    return sum;
}

NOINLINE unsigned read_shared(void)
{
    return inspect_shared.head.word + inspect_shared.tail;
}

NOINLINE void write_shared(unsigned short mask, unsigned delta)
{
    inspect_shared.head.half.lo ^= mask;
    inspect_shared.tail += delta;
}

/* A dense control switch written as GNU C computed goto so the table is a
 * table of code destinations on all three targets, not a value lookup or a
 * Thumb runtime library call. The default arm never touches the table. */
NOINLINE unsigned dispatch(unsigned long selector, unsigned x)
{
    static void *const table[] __asm__("inspect_table") = { &&a, &&b, &&c, &&d, &&e, &&f };
    if (selector >= sizeof table / sizeof *table)
        return x ^ 0x5a;
#if defined(__arm__) && !defined(__thumb__)
    /* Keep an explicit branch rather than independently predicated loads. */
    __asm__ volatile ("" ::: "memory");
#endif
    goto *table[selector];
a:  return x + 17;
b:  return x - 5;
c:  return x ^ 0xa5;
d:  return x * 3;
e:  return x >> 2;
f:  return x << 1;
}

/* Volatile C locals need not reuse a spill slot. Force two complete
 * write/read lifetimes of the same slot; use the second value's sign.
 * The ARM block transfer encodings reload without LDR's rotate. */
extern unsigned reuse_slot(const struct Entry *entry, long number);

#if defined(__thumb__)
__asm__(
    ".text\n"
    ".p2align 1\n"
    ".global reuse_slot\n"
    ".type reuse_slot,%function\n"
    ".thumb_func\n"
    "reuse_slot:\n"
    "push {r0}\n"
    "pop {r2}\n"
    "ldrh r0, [r2, #4]\n"
    "push {r1}\n"
    "pop {r1}\n"
    "asr r1, r1, #31\n"
    "eor r0, r1\n"
    "bx lr\n"
    ".size reuse_slot, .-reuse_slot\n");
#elif defined(__arm__)
__asm__(
    ".text\n"
    ".p2align 2\n"
    ".global reuse_slot\n"
    ".type reuse_slot,%function\n"
    "reuse_slot:\n"
    "stmdb sp!, {r0}\n"
    "ldmia sp!, {r2}\n"
    "ldrh r0, [r2, #4]\n"
    "stmdb sp!, {r1}\n"
    "ldmia sp!, {r1}\n"
    "asr r1, r1, #31\n"
    "eor r0, r0, r1\n"
    "bx lr\n"
    ".size reuse_slot, .-reuse_slot\n");
#elif defined(__x86_64__)
__asm__(
    ".text\n"
    ".global reuse_slot\n"
    ".type reuse_slot,@function\n"
    "reuse_slot:\n"
    "movq %rdi, -8(%rsp)\n"
    "movq -8(%rsp), %rcx\n"
    "movzwl 4(%rcx), %eax\n"
    "movq %rsi, -8(%rsp)\n"
    "movq -8(%rsp), %rcx\n"
    "sarq $63, %rcx\n"
    "xorl %ecx, %eax\n"
    "ret\n"
    ".size reuse_slot, .-reuse_slot\n");
#else
#error Unsupported inspection corpus target
#endif

unsigned inspect_fixture(const struct Entry *entries, unsigned long count,
                         unsigned long selector, long number)
{
    unsigned sum = scan_entries(entries, count);
    unsigned before = read_shared();
    write_shared((unsigned short)sum, (unsigned)number);
    unsigned split = reuse_slot(entries, number);
    return dispatch(selector, sum ^ before ^ split);
}
