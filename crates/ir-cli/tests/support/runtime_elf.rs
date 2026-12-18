use std::{path::Path, process::{Command, Stdio}, io::Write};

const FIXTURE: &str = r#"
.text
.globl _start
.type _start,@function
_start:
    xor %ebx,%ebx
    cmpq $1,(%rsp)
    jbe 1f
    mov 16(%rsp),%rax
    movzbl (%rax),%ebx
1:  cmp $122,%ebx
    je publish_pid
    mov %ebx,%esi
    lea state(%rip),%rdi
    call sample
    lea add_value(%rip),%rax
    cmp $98,%ebx
    jne dispatch
    lea xor_value(%rip),%rax
.globl dispatch
.type dispatch,@function
dispatch:
    call *%rax
    mov $300,%ecx
2:  call marker
    loop 2b
    mov $60,%eax
    xor %edi,%edi
    syscall
.size dispatch,.-dispatch
.size _start,.-_start
.globl sample
.type sample,@function
sample:
    lea (%rsi,%rsi,2),%rax
    add (%rdi),%rax
    shl $2,%rax
    shr $2,%rax
    mov %rax,8(%rdi)
    ret
.size sample,.-sample
.globl marker
.type marker,@function
marker:
    ret
.size marker,.-marker
.type publish_pid,@function
publish_pid:
    mov $39,%eax
    syscall
    push %rax
    mov $1,%eax
    mov $2,%edi
    mov %rsp,%rsi
    mov $8,%edx
    syscall
.size publish_pid,.-publish_pid
.globl wait_forever
.type wait_forever,@function
wait_forever:
    jmp wait_forever
.size wait_forever,.-wait_forever
.type add_value,@function
add_value:
    add $17,%rax
    ret
.size add_value,.-add_value
.type xor_value,@function
xor_value:
    xor $31,%rax
    ret
.size xor_value,.-xor_value
.data
.balign 8
.globl state
.type state,@object
state: .quad 5,0
.size state,.-state
.section .note.GNU-stack,"",@progbits
"#;

pub(super) fn build(path: &Path, pie: bool) {
    let mut compiler = Command::new("gcc").args(["-nostdlib", if pie { "-pie" } else { "-no-pie" }, "-Wl,--build-id=none", "-x", "assembler", "-", "-o"])
        .arg(path).stdin(Stdio::piped()).stderr(Stdio::piped()).spawn().expect("fixture compiler");
    compiler.stdin.take().expect("compiler input").write_all(FIXTURE.as_bytes()).expect("emit assembly fixture");
    let output = compiler.wait_with_output().expect("fixture build");
    assert!(output.status.success(), "{}", String::from_utf8_lossy(&output.stderr));
}
