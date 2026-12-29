/* SysV x86-64. No tables or implicit constant-memory premises. In the
 * reflected ring Q = 1 + x * 0x82f63b78, one zero bit multiplies by x^-1.
 * All CRC arguments/results are external (complemented) checksums. */
.text

/* Fold two 64-bit halves in parallel, with a pair of residues in xmm4. */
.macro fold lane, scratch, high=0x11
    movdqa \lane, \scratch
    pclmulqdq $0x00, %xmm4, \lane
    pclmulqdq $\high, %xmm4, \scratch
    pxor \scratch, \lane
.endm

.globl crc32c_fold
.type crc32c_fold, @function
crc32c_fold:                           /* (seed, bytes, size_t n) */
    mov %edi, %eax
    not %eax
    mov $0, %ecx
    cmp $64, %rdx
    jb tail_head
init64:
    movd %eax, %xmm4
    movdqu   (%rsi), %xmm0
    movdqu 16(%rsi), %xmm1
    movdqu 32(%rsi), %xmm2
    movdqu 48(%rsi), %xmm3
#ifdef WRONG_SEED
    pxor %xmm4, %xmm1
#else
    pxor %xmm4, %xmm0
#endif
    mov $64, %ecx
fold_head:
    mov %rdx, %r8
    sub %rcx, %r8
    cmp $64, %r8
    jb collapse
fold64:
#ifdef WRONG_CONSTANT
    mov $0x740eef03, %eax
#else
    mov $0x740eef02, %eax              /* k1 = x^-512 */
#endif
    movd %eax, %xmm4
    mov $0x9e4addf8, %eax              /* k2 = x^-448 */
    pinsrq $1, %rax, %xmm4
    movdqu   (%rsi,%rcx), %xmm8
#ifdef WRONG_PACKING
    movdqu 16(%rsi,%rcx), %xmm10
    movdqu 32(%rsi,%rcx), %xmm9
#else
    movdqu 16(%rsi,%rcx), %xmm9
    movdqu 32(%rsi,%rcx), %xmm10
#endif
    movdqu 48(%rsi,%rcx), %xmm11
#ifdef WRONG_SELECTOR
    fold %xmm0, %xmm12, 0x01
#else
    fold %xmm0, %xmm12
#endif
    fold %xmm1, %xmm13
    fold %xmm2, %xmm14
    fold %xmm3, %xmm15
    pxor %xmm8, %xmm0
    pxor %xmm9, %xmm1
    pxor %xmm10, %xmm2
    pxor %xmm11, %xmm3
#ifdef WRONG_LENGTH
    lea 63(%rcx), %rcx
#else
    lea 64(%rcx), %rcx
#endif
    jmp fold_head

collapse:
    mov $0xf20c0dfe, %eax              /* k3 = x^-128 */
    movd %eax, %xmm4
    movabs $0x14cd00bd6, %rax          /* k4 = x^-64 (even representative) */
    pinsrq $1, %rax, %xmm4
    fold %xmm0, %xmm5
#ifdef WRONG_LANE_ORDER
    pxor %xmm2, %xmm0
    fold %xmm0, %xmm5
    pxor %xmm1, %xmm0
#else
    pxor %xmm1, %xmm0
    fold %xmm0, %xmm5
    pxor %xmm2, %xmm0
#endif
    fold %xmm0, %xmm5
    pxor %xmm3, %xmm0

    /* 128 -> 96 -> 64. Each right shift cancels low terms, which
     * re-enter via multiplication by the appropriate inverse power. */
    movdqa %xmm0, %xmm1
    psrldq $8, %xmm1
    pclmulqdq $0x10, %xmm4, %xmm0
    pxor %xmm1, %xmm0
    mov $0xdd45aab8, %eax              /* k5 = x^-32 */
    movd %eax, %xmm4
    movd %xmm0, %eax
    movd %eax, %xmm1
    psrldq $4, %xmm0
    pclmulqdq $0, %xmm4, %xmm1
    pxor %xmm1, %xmm0

    /* Reflected Barrett: q = (lo * mu) mod x^32. The low 32 bits of
     * r + q*Q vanish; the upper half is r*x^-32 modulo Q. */
#ifdef WRONG_BARRETT
    mov $0xdea713f0, %eax
#else
    mov $0xdea713f1, %eax              /* mu = 1/Q mod x^32 */
#endif
    movd %eax, %xmm4
    movabs $0x105ec76f1, %rax          /* reflected 33-bit 0x11edc6f41 */
    pinsrq $1, %rax, %xmm4
    movdqa %xmm0, %xmm1
    pclmulqdq $0, %xmm4, %xmm1
    movd %xmm1, %eax
    movd %eax, %xmm1
    pclmulqdq $0x10, %xmm4, %xmm1
    pxor %xmm1, %xmm0
    pextrd $1, %xmm0, %eax

tail_head:
    mov %rdx, %r8
    sub %rcx, %r8
#ifdef WRONG_TAIL
    cmp $1, %r8
#else
    cmp $0, %r8
#endif
    jbe tail_done
tail_byte:
    crc32b (%rsi,%rcx), %eax
#ifdef DUPLICATE_BYTE
    crc32b (%rsi,%rcx), %eax
#endif
tail_tick:
    lea 1(%rcx), %rcx
    jmp tail_head
tail_done:
#ifndef WRONG_COMPLEMENT
    not %eax
#endif
    ret
.size crc32c_fold, .-crc32c_fold

.globl crc32c_scalar
.type crc32c_scalar, @function
crc32c_scalar:
    mov %edi, %eax
    not %eax
    mov $0, %ecx
scalar_head:
    cmp %rdx, %rcx
    jae scalar_done
scalar_byte:
    crc32b (%rsi,%rcx), %eax
scalar_tick:
    lea 1(%rcx), %rcx
    jmp scalar_head
scalar_done:
    not %eax
    ret
.size crc32c_scalar, .-crc32c_scalar

/* Two independent updates, with the public complemented checksum at
 * the interface. Argument 4 is the split offset, 0 <= split <= n. */
.globl crc32c_stream
.type crc32c_stream, @function
crc32c_stream:
    mov %rcx, %r9
    mov %edi, %eax
    not %eax
    mov $0, %ecx
a_head:
    cmp %r9, %rcx
    jae a_done
    crc32b (%rsi,%rcx), %eax
a_tick:
    lea 1(%rcx), %rcx
    jmp a_head
a_done:
    not %eax
restart:
    not %eax
b_head:
    cmp %rdx, %rcx
    jae b_done
    crc32b (%rsi,%rcx), %eax
b_tick:
    lea 1(%rcx), %rcx
    jmp b_head
b_done:
    not %eax
    ret
.size crc32c_stream, .-crc32c_stream

/* Compact GF(2) matrix representation: L_p(v) = x^-64 * (v*p) mod Q.
 * Thus L_p o L_p = L_{L_p(p)}. CRC32q reduces one full 32x32 product.
 * The two-register ladder consumes all significant bits of uint64_t len2. */
.macro times_power reg
    movd \reg, %xmm0
    movd %ecx, %xmm1
    pclmulqdq $0, %xmm1, %xmm0
    movq %xmm0, %r8
    mov $0, %r9d
    crc32q %r8, %r9
    mov %r9d, \reg
.endm
.globl crc32_combine
.type crc32_combine, @function
crc32_combine:                        /* (crc1, crc2, uint64_t len2) */
    mov %edi, %eax
    mov $0xbf818109, %ecx             /* x^56 mod Q: L_p = x^-8 */
combine_head:
    cmp $0, %rdx
    je combine_done
combine_step:
    movq %rdx, %xmm2
    mov $1, %r8d
    movd %r8d, %xmm3
    ptest %xmm3, %xmm2
    jz square
    times_power %eax
square:
    times_power %ecx
    psrlq $1, %xmm2
    movq %xmm2, %rdx
    jmp combine_head
combine_done:
    movd %eax, %xmm0
    movd %esi, %xmm1
    pxor %xmm1, %xmm0
    movd %xmm0, %eax
    ret
.size crc32_combine, .-crc32_combine
.section .note.GNU-stack,"",@progbits
