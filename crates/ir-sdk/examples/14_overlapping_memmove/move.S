// SysV: RDI = destination, RSI = source, RDX = byte count. One .text
// mapping contains each implementation and its independently lifted mutants.
.text
.macro move name, family, fault=none
.globl \name
.type \name,@function
\name:
    mov %rdi, %rax
    cld
    cmp %rsi, %rdi
    jbe .Lup\@
    mov %rdi, %r8
    sub %rsi, %r8
    cmp %rdx, %r8
.ifc \fault,direction
    jbe .Lup\@
.else
    jae .Lup\@
.endif
    mov %rdx, %rcx
.ifc \family,rep
    lea -1(%rsi,%rdx), %rsi
    lea -1(%rdi,%rdx), %rdi
    std
\name\()_down_rep:
    rep movsb
.ifnc \fault,df
    cld
.endif
    jmp .Ldone\@
.Lup\@:
    mov %rdx, %rcx
\name\()_up_rep:
    rep movsb
.else
\name\()_down_byte:
    cmp $0, %rcx
    je .Ldone\@
.ifc \fault,decrement
    // Skip one pending byte, but never underflow on a one-byte tail.
    cmp $1, %rcx
    je .Lsingle\@
    sub $1, %rcx
.Lsingle\@:
.endif
    sub $1, %rcx
    movzbl (%rsi,%rcx), %r8d
    mov %r8b, (%rdi,%rcx)
    jmp \name\()_down_byte
.Lup\@:
    mov $0, %ecx
\name\()_up_byte:
    cmp %rdx, %rcx
    jae .Ldone\@
    movzbl (%rsi,%rcx), %r8d
    mov %r8b, (%rdi,%rcx)
    add $1, %rcx
    jmp \name\()_up_byte
.endif
.Ldone\@:
.ifc \fault,extra
    movb $0x55, (%rdi,%rdx)
.endif
.ifc \fault,outside
    movb $0x55, -1(%rdi)
.endif
.ifc \fault,restore
    // Always a permitted read. With dst = src+1 both writes are
    // forbidden even though the second restores the original byte.
    movzbl (%rsi), %r8d
    movb $0x55, (%rsi)
    mov %r8b, (%rsi)
.endif
.ifc \fault,return
    add $1, %rax
.endif
.ifc \fault,stack
    movb $0x55, -8(%rsp)
.endif
    ret
.size \name, .-\name
.endm

// Local block kernel. RSI/RDI already point at the low byte of the
// selected block in either traversal. RCX returns the remaining count.
.macro block name, fault=none
.globl \name
.type \name,@function
\name:
    cld
.ifc \fault,order
    movdqu %xmm0, (%rdi)
.endif
.ifc \fault,lane
    movdqu 1(%rsi), %xmm0
.else
    movdqu (%rsi), %xmm0
.endif
\name\()_block_store:
.ifnc \fault,order
    movdqu %xmm0, (%rdi)
.endif
    mov %rdx, %rcx
    sub $16, %rcx
    mov %rdi, %rax
    ret
.size \name, .-\name
.endm

move copy_bytes, byte
block copy_vector
move copy_rep, rep
move wrong_direction, byte, direction
block store_first, order
block wrong_lane, lane
move wrong_decrement, byte, decrement
move extra_store, byte, extra
move outside, byte, outside
move write_restore, byte, restore
move wrong_return, byte, return
move leave_df, rep, df
move stack_write, byte, stack
.section .note.GNU-stack,"",@progbits
