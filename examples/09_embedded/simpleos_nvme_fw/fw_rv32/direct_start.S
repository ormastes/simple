    .section .text.entry, "ax"
    .globl _start
_start:
    la      sp, _stack_top
#ifdef NVME_RV32_SERVICE
service_loop:
    call    nvme_fw_rv32_service_once
    j       service_loop
#else
    call    nvme_fw_direct_entry__nvme_fw_rv32_selftest
    bnez    a0, fail
    lui     t0, 0x10000
.macro putc byte
    li      t2, \byte
1:  lbu     t1, 5(t0)
    andi    t1, t1, 0x20
    beqz    t1, 1b
    sb      t2, 0(t0)
.endm
    putc 65
    putc 76
    putc 76
    putc 32
    putc 82
    putc 86
    putc 51
    putc 50
    putc 32
    putc 78
    putc 86
    putc 77
    putc 69
    putc 32
    putc 70
    putc 87
    putc 32
    putc 67
    putc 72
    putc 69
    putc 67
    putc 75
    putc 83
    putc 32
    putc 80
    putc 65
    putc 83
    putc 83
    putc 10
    j done
fail:
    lui     t0, 0x10000
    putc 70
    putc 65
    putc 73
    putc 76
    putc 10
done:
    lui     t0, 0x100
    li      t1, 0x5555
    sw      t1, 0(t0)
1:  wfi
    j       1b
#endif

    .globl rt_riscv_uart_put
rt_riscv_uart_put:
    lui     t0, 0x10000
1:  lbu     t1, 5(t0)
    andi    t1, t1, 0x20
    beqz    t1, 1b
    sb      a0, 0(t0)
    ret

    .globl rt_pool_safepoint
rt_pool_safepoint:
    li      a0, 0
    li      a1, 0
    ret

    .globl rt_native_eq
rt_native_eq:
    xor     a0, a0, a1
    seqz    a0, a0
    li      a1, 0
    ret

    .globl rt_native_neq
rt_native_neq:
    xor     a0, a0, a1
    snez    a0, a0
    li      a1, 0
    ret

    .globl rt_rv32_nand_ram_load
rt_rv32_nand_ram_load:
    li      t0, 64
    bgeu    a0, t0, 1f
    slli    a0, a0, 2
    la      t0, _nandram_start
    add     t0, t0, a0
    lw      a0, 0(t0)
    li      a1, 0
    ret
1:  li      a0, 0
    li      a1, 0
    ret

    .globl rt_rv32_nand_ram_store
rt_rv32_nand_ram_store:
    li      t0, 64
    bgeu    a0, t0, 1f
    slli    a0, a0, 2
    la      t0, _nandram_start
    add     t0, t0, a0
    sw      a1, 0(t0)
1:  ret

    .globl rt_rv32_nvme_mmio_load
rt_rv32_nvme_mmio_load:
    andi    t0, a0, 3
    bnez    t0, 1f
    li      t0, 0x64
    bgtu    a0, t0, 1f
#ifdef NVME_RV32_QEMU_HOST
    li      t0, 0x80100000
#else
    lui     t0, 0x20000
#endif
    add     t0, t0, a0
    lw      a0, 0(t0)
    li      a1, 0
    ret
1:  li      a0, 0
    li      a1, 0
    ret

    .globl rt_rv32_nvme_mmio_store
rt_rv32_nvme_mmio_store:
    andi    t0, a0, 3
    bnez    t0, 1f
    li      t0, 0x64
    bgtu    a0, t0, 1f
#ifdef NVME_RV32_QEMU_HOST
    li      t0, 0x80100000
    add     t1, t0, a0
    sw      a1, 0(t1)
    li      t2, 0x50
    bne     a0, t2, 2f
    li      t2, 1
    bne     a1, t2, 1f
    lw      t3, 0(t0)
    andi    t3, t3, -2
    sw      t3, 0(t0)
1:  ret
2:  li      t2, 0x64
    bne     a0, t2, 1f
    lw      t3, 0x58(t0)
    bnez    t3, 5f
    lw      t3, 0x54(t0)
    li      t2, 1
    beq     a1, t2, 3f
    li      t2, 2
    beq     a1, t2, 4f
    j       5f
3:  lw      t4, 0(t3)
    sw      t4, 0x60(t0)
    sw      zero, 0x64(t0)
    ret
4:  lw      t4, 0x5c(t0)
    sw      t4, 0(t3)
    sw      zero, 0x64(t0)
    ret
5:  li      t3, 0x40000000
    sw      t3, 0x64(t0)
#else
    lui     t0, 0x20000
    add     t0, t0, a0
    sw      a1, 0(t0)
#endif
1:  ret
