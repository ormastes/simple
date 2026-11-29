# Genuine COFF weak-alias fixture for Clang's AMD64 integrated assembler.
# Compile --target=x86_64-pc-windows-msvc; inspect aux fallback before use.
        .text
        .globl capsule_public_weak_entry
capsule_public_weak_entry:
        jmp capsule_weak_alias
        .globl capsule_weak_target
capsule_weak_target:
        movl $23, %eax
        retq
        .weak capsule_weak_alias
        .set capsule_weak_alias, capsule_weak_target
