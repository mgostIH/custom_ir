/* SysV variants of the strict_utf8.c algorithms. Use basic asm in naked
 * functions to pin the two independent register layouts. No spills, hidden
 * reads of a compiler constant pool, red zone, or host ISA dependence.
 * Compare, rather than TEST, in the lossless proof bodies: the native kernel
 * rejects even dead ReadInput(UNDEFINED_FLAGS). See the AF audit build. */
#include <stddef.h>
#include <stdint.h>

#define LABEL(x) ".globl " #x "\n" #x ":\n"
#define CHECK_ZERO(reg) "cmp $0, " reg "\n"
#ifdef AUDIT_AF
#undef CHECK_ZERO
#define CHECK_ZERO(reg) "test " reg ", " reg "\n"
#endif

/* need, lo, hi, rejected = edx, ecx, r8d, r9d. Continue after a failure,
 * so even a rejected input has an exact, once-only consumption history.
 * The remaining count is max(old_need - 1, new_lead_width - 1, 0). */
__attribute__((naked)) int utf8_scalar(const uint8_t *p, size_t n) {
    __asm__ volatile (
        "mov $0, %edx; mov $128, %ecx; mov $191, %r8d; mov $0, %r9d\n"
        LABEL(scalar_cut)
        CHECK_ZERO("%rsi") "je 4f\n"
        LABEL(scalar_byte)
        "movzbl (%rdi), %eax; mov $1, %r11d\n"
        "cmp $0, %edx; je 1f\n"
        "cmp %ecx, %eax; cmovb %r11d, %r9d\n"
        "cmp %r8d, %eax; cmova %r11d, %r9d\n"
        "sub $1, %edx; jmp 2f\n"
        "1: cmp $128, %eax; jb 2f\n"
        "cmp $194, %eax; cmovb %r11d, %r9d\n"
        "cmp $244, %eax; cmova %r11d, %r9d\n"
        "2: mov $0, %r10d; cmp $194, %eax; cmovae %r11d, %r10d\n"
        "mov $2, %r11d; cmp $224, %eax; cmovae %r11d, %r10d\n"
        "mov $3, %r11d; cmp $240, %eax; cmovae %r11d, %r10d\n"
        "mov $0, %r11d; cmp $244, %eax; cmova %r11d, %r10d\n"
        "cmp %r10d, %edx; cmovb %r10d, %edx\n"
        "mov $128, %ecx; mov $191, %r8d\n"
        "mov $160, %r11d; cmp $224, %eax; cmove %r11d, %ecx\n"
        "mov $144, %r11d; cmp $240, %eax; cmove %r11d, %ecx\n"
        "mov $159, %r11d; cmp $237, %eax; cmove %r11d, %r8d\n"
        "mov $143, %r11d; cmp $244, %eax; cmove %r11d, %r8d\n"
        "add $1, %rdi; sub $1, %rsi; jmp scalar_cut\n"
        "4: add %r9d, %edx; sete %al; movzbl %al, %eax; ret\n"
    );
}

#define HALF(bits, reg) "movabs $" #bits ", %rax; movq %rax, " reg "\n"
#define SPLAT(bits, reg) HALF(bits, reg) "punpcklqdq " reg ", " reg "\n"
#define TABLE(lo, hi, reg) HALF(lo, reg) HALF(hi, "%xmm12") "punpcklqdq %xmm12, " reg "\n"
/* Mask for threshold < byte <= F4, using only unsigned saturating sub. */
#define LEAD(x, threshold, dst) \
        SPLAT(threshold, "%xmm8") \
        "movdqa " x ", " dst "; psubusb %xmm8, " dst "; pcmpeqb %xmm6, " dst "\n" \
        "movdqa " x ", %xmm11; psubusb %xmm7, %xmm11; pcmpeqb %xmm6, %xmm11\n" \
        "pandn %xmm11, " dst "\n"

/* xmm0 = previous 16 logical bytes (initially zero); xmm1 = sticky errors.
 * A short tail uses MOVD to pad one byte inside a register. Only lane zero
 * participates, then PALIGNR shifts this byte into the high history lane.
 * The single final ASCII sentinel is checked, never consumed. */
__attribute__((naked)) int utf8_ssse3(const uint8_t *p, size_t n) {
    __asm__ volatile (
        "pxor %xmm0, %xmm0; pxor %xmm1, %xmm1\n"
        LABEL(vector_cut)
        "cmp $16, %rsi; jb 1f\n"
        LABEL(vector_block)
        "movdqu (%rdi), %xmm2; movdqa %xmm2, %xmm3\n"
#ifndef WRONG_ASCII
        "por %xmm0, %xmm3\n"
#endif
        LABEL(ascii_mask)
        "pmovmskb %xmm3, %eax\n"
        CHECK_ZERO("%eax") "je 3f; jmp vector_errors\n"
        "1: pxor %xmm2, %xmm2\n"
        CHECK_ZERO("%rsi")
#ifdef OMIT_PENDING
        "je 5f\n"
#else
        "je vector_errors\n"
#endif
        LABEL(vector_byte)
        "movzbl (%rdi), %eax; movd %eax, %xmm2\n"
        LABEL(vector_errors)
        "movdqa %xmm2, %xmm3; movdqa %xmm2, %xmm4; movdqa %xmm2, %xmm5\n"
#ifdef WRONG_ALIGNMENT
        "palignr $14, %xmm0, %xmm3\n"
#else
        "palignr $15, %xmm0, %xmm3\n"
#endif
        "palignr $14, %xmm0, %xmm4; palignr $13, %xmm0, %xmm5\n"
        "pxor %xmm6, %xmm6\n"
        SPLAT(0xf4f4f4f4f4f4f4f4, "%xmm7")
        LEAD("%xmm3", 0xc1c1c1c1c1c1c1c1, "%xmm9")
        LEAD("%xmm4", 0xdfdfdfdfdfdfdfdf, "%xmm10")
        "por %xmm10, %xmm9\n"
        LEAD("%xmm5", 0xefefefefefefefef, "%xmm10")
        "por %xmm10, %xmm9\n"
        /* In signed bytes 80..bf is [-128,-65]. */
        SPLAT(0xc0c0c0c0c0c0c0c0, "%xmm8")
        "movdqa %xmm8, %xmm4; pcmpgtb %xmm2, %xmm8; pxor %xmm8, %xmm9\n"
        "movdqa %xmm2, %xmm10; psubusb %xmm7, %xmm10; por %xmm10, %xmm9\n"
        SPLAT(0xfefefefefefefefe, "%xmm10")
        "pand %xmm2, %xmm10; pcmpeqb %xmm4, %xmm10; por %xmm10, %xmm9\n"
        /* H[hi(a)] & L[lo(a)] & K[hi(x)]: E0, ED, F0, F4. */
        SPLAT(0x0f0f0f0f0f0f0f0f, "%xmm7")
        "movdqa %xmm3, %xmm4\n"
#ifdef WRONG_HIGH
        "psrlw $5, %xmm4\n"
#else
        "psrlw $4, %xmm4\n"
#endif
        "pand %xmm7, %xmm4\n"
#ifdef WRONG_TABLE
        TABLE(0, 0x0c01000000000000, "%xmm8")
#else
        TABLE(0, 0x0c03000000000000, "%xmm8")
#endif
        "pshufb %xmm4, %xmm8\n"
#ifdef WRONG_LOW
        SPLAT(0x0707070707070707, "%xmm5")
        "pand %xmm5, %xmm3\n"
#else
        "pand %xmm7, %xmm3\n"
#endif
        TABLE(0x0000000800000005, 0x0000020000000000, "%xmm10")
        "pshufb %xmm3, %xmm10; pand %xmm10, %xmm8\n"
        "movdqa %xmm2, %xmm4; psrlw $4, %xmm4; pand %xmm7, %xmm4\n"
#ifdef WRONG_RANGE
        TABLE(0, 0x0a0a0805, "%xmm10")
#else
        TABLE(0, 0x0a0a0905, "%xmm10")
#endif
        "pshufb %xmm4, %xmm10; pand %xmm10, %xmm8; por %xmm8, %xmm9\n"
        "cmp $16, %rsi; jb 4f; por %xmm9, %xmm1\n"
        "3:\n"
#ifdef WRONG_HISTORY
        "pxor %xmm0, %xmm0\n"
#else
        "movdqa %xmm2, %xmm0\n"
#endif
        "add $16, %rdi; sub $16, %rsi; jmp vector_cut\n"
        "4: movd %xmm9, %eax\n"
#ifdef WRONG_PADDING
        "movzwl %ax, %eax\n"
#else
        "movzbl %al, %eax\n"
#endif
        "movd %eax, %xmm9; por %xmm9, %xmm1\n"
        CHECK_ZERO("%rsi") "je 5f\n"
        "palignr $1, %xmm0, %xmm2; movdqa %xmm2, %xmm0\n"
        "add $1, %rdi; sub $1, %rsi; jmp vector_cut\n"
        "5:\n"
        LABEL(vector_finish)
#ifdef WRONG_MOVEMASK
        "pmovmskb %xmm1, %eax; cmp $0, %eax\n"
#else
        "pxor %xmm2, %xmm2; pcmpeqb %xmm2, %xmm1\n"
        "pmovmskb %xmm1, %eax; cmp $65535, %eax\n"
#endif
        "sete %al; movzbl %al, %eax; ret\n"
    );
}
