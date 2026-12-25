.text

# Add 8x32-bit lanes from (%rdi) + (%rsi) into (%rdx) using a scalar loop.
.globl scalar_add8
.type scalar_add8, @function
scalar_add8:
    xorl %ecx, %ecx
.Lloop_add8:
    movl (%rdi, %rcx, 4), %eax
    addl (%rsi, %rcx, 4), %eax
    movl %eax, (%rdx, %rcx, 4)
    addl $1, %ecx
    cmpl $8, %ecx
    jne .Lloop_add8
    xorl %eax, %eax
    ret
.size scalar_add8, .-scalar_add8

# Equivalent 256-bit AVX2 kernel (1x256-bit load/add/store).
.globl avx2_add8
.type avx2_add8, @function
avx2_add8:
    vmovdqu (%rdi), %ymm0
    vpaddd (%rsi), %ymm0, %ymm0
    vmovdqu %ymm0, (%rdx)
    vzeroupper
    xorl %eax, %eax
    ret
.size avx2_add8, .-avx2_add8

# Buggy AVX2 kernel: returns 0 like scalar_add8, but flips bit 0 of byte 31 in output RAM.
.globl avx2_add8_buggy
.type avx2_add8_buggy, @function
avx2_add8_buggy:
    vmovdqu (%rdi), %ymm0
    vpaddd (%rsi), %ymm0, %ymm0
    vmovdqu %ymm0, (%rdx)
    xorb $1, 31(%rdx)
    vzeroupper
    xorl %eax, %eax
    ret
.size avx2_add8_buggy, .-avx2_add8_buggy

# Scalar zeroing of 32 bytes at (%rdi).
.globl scalar_zero32
.type scalar_zero32, @function
scalar_zero32:
    xorl %eax, %eax
    movq %rax, (%rdi)
    movq %rax, 8(%rdi)
    movq %rax, 16(%rdi)
    movq %rax, 24(%rdi)
    ret
.size scalar_zero32, .-scalar_zero32

# Equivalent AVX2 zeroing idiom (`vpxor ymm1, ymm1, ymm1` reads uninitialized ymm1).
.globl avx2_zero32
.type avx2_zero32, @function
avx2_zero32:
    vpxor %ymm1, %ymm1, %ymm1
    vmovdqu %ymm1, (%rdi)
    vzeroupper
    ret
.size avx2_zero32, .-avx2_zero32

# Modeled x86-64 NaN propagation: `addss xmm1, xmm0` returns quietized payload from xmm0 (0x7fc00001).
.globl snan_addss_lr
.type snan_addss_lr, @function
snan_addss_lr:
    movl $0x7f800001, %eax
    movd %eax, %xmm0
    movl $0x7f800003, %eax
    movd %eax, %xmm1
    addss %xmm1, %xmm0
    movd %xmm0, %eax
    ret
.size snan_addss_lr, .-snan_addss_lr

# Swapped operands: `addss xmm0, xmm1` returns quietized payload from xmm1 (0x7fc00003).
.globl snan_addss_rl
.type snan_addss_rl, @function
snan_addss_rl:
    movl $0x7f800001, %eax
    movd %eax, %xmm0
    movl $0x7f800003, %eax
    movd %eax, %xmm1
    addss %xmm0, %xmm1
    movd %xmm1, %eax
    ret
.size snan_addss_rl, .-snan_addss_rl
