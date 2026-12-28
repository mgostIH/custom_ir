/* Linux x86-64, no libc. Specialize a fixed four-byte arithmetic function
 * with a packed displacement. No arguments, files or external code inputs. */
.section .rodata
packed_bias:
    .long 7 ^ 0x55555555
add_template:
    lea 1(%rdi), %eax
    ret

.text
.globl reference
.type reference, @function
reference:
    mov %edi, %eax
    add $7, %eax
    ret
.size reference, .-reference

.globl _start
.type _start, @function
_start:
    mov $9, %eax                 /* mmap two private RW pages */
    xor %edi, %edi
    mov $8192, %esi
    mov $3, %edx
    mov $0x22, %r10d
    mov $-1, %r8d
    xor %r9d, %r9d
    syscall
    test %rax, %rax
    js failed
    mov %rax, %r12

    mov packed_bias(%rip), %eax
    xor $0x55555555, %eax
    mov %eax, 4096(%r12)         /* read-only constant after publication */
    mov add_template(%rip), %ecx
    mov %ecx, (%r12)
    mov %al, 2(%r12)             /* decode the LEA displacement */

    mov $10, %eax                /* mprotect second page R */
    lea 4096(%r12), %rdi
    mov $4096, %esi
    mov $1, %edx
    syscall
    test %eax, %eax
    jne failed
    mov $10, %eax                /* mprotect first page RX */
    mov %r12, %rdi
    mov $5, %edx
    syscall
    test %eax, %eax
    jne failed
    mov $35, %edi
.size _start, .-_start

.globl invoke
.type invoke, @function
invoke:
    call *%r12
    cmp $42, %eax
    jne failed
    xor %edi, %edi
    jmp done
failed:
    mov $1, %edi
done:
    mov $60, %eax
    syscall
.size invoke, .-invoke
.section .note.GNU-stack,"",@progbits
