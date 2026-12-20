# Constructor-only DSO fixture. No libc, no external symbols.
# Its exported sentinel is deliberately never referenced by the executable.
.text
.type .Lctor,@function
.Lctor:
    mov $1,%eax
    mov $1,%edi
    lea .Lmsg(%rip),%rsi
    mov $10,%edx
    syscall
    ret
.size .Lctor,.-.Lctor
.globl ctor_unused_export
.type ctor_unused_export,@function
ctor_unused_export:
    xor %eax,%eax
    ret
.size ctor_unused_export,.-ctor_unused_export
.section .rodata,"a",@progbits
.Lmsg:
    .ascii "ctor-only\n"
.section .init_array,"aw",@init_array
    .quad .Lctor
.section .note.GNU-stack,"",@progbits
