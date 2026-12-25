.text

# Pure integer function: rax = ((rdi + 2 * rsi) as u32) + 4 * rdi + 7 (wrapped to u32, zero-extended to u64).
# Uses `leal` only so the lifted IR contains no floating-point ops, traps, or undefined-flag inputs.
.globl int_mix
.type int_mix, @function
int_mix:
    leal (%rdi, %rsi, 2), %eax
    leal 7(%rax, %rdi, 4), %eax
    ret
.size int_mix, .-int_mix
