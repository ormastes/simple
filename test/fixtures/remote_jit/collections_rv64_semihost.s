# RV64 adaptation of baremetal/hello_riscv32_collections.s in the baremetal
# submodule (4c6ba6caa132a74274c95751f254df477ead4e82). The collection
# storage and 32-bit hash operations stay the same; stack addresses, saved
# registers and the semihost exit parameter block use the RV64 ABI. The tests
# exercise mutable array, open-addressed map and circular queue operations.

.section .text
.global _start

_start:
    # Set up stack at 0x80004000
    li sp, 0x80004000

    # Set up global pointer (required for gp-relative data access)
    .option push
    .option norelax
    la gp, __global_pointer$
    .option pop

    li s1, 0               # failed collection checks

    # === Print test header ===
    la a0, msg_header
    jal ra, print_string

    # === Test 1: FixedArray push/pop ===
    jal ra, test_fixed_array

    # === Test 2: FixedMap hash/put/get ===
    jal ra, test_fixed_map

    # === Test 3: RingBuffer enqueue/dequeue ===
    jal ra, test_ring_buffer

    # === Print summary ===
    la a0, msg_summary
    jal ra, print_string

    # === Exit ===
    li a0, 0x20             # SYS_EXIT_EXTENDED
    la a1, exit_block
    sd s1, 8(a1)
    .option push
    .option norvc
    slli zero, zero, 0x1f
    ebreak
    srai zero, zero, 0x7
    .option pop

halt:
    wfi
    j halt

# FixedArray: five 32-bit values followed by length.
array_push:
    lw t0, 20(a0)
    li t1, 5
    bgeu t0, t1, 1f
    slli t1, t0, 2
    add t1, a0, t1
    sw a1, 0(t1)
    addi t0, t0, 1
    sw t0, 20(a0)
    li a0, 1
    ret
1:  li a0, 0
    ret

array_pop:
    lw t0, 20(a0)
    beqz t0, 1f
    addi t0, t0, -1
    sw t0, 20(a0)
    slli t0, t0, 2
    add t0, a0, t0
    lw a0, 0(t0)
    ret
1:  li a0, -1
    ret

test_fixed_array:
    addi sp, sp, -64
    sd ra, 56(sp)
    sd s0, 48(sp)
    sd s2, 40(sp)
    mv s0, sp
    sw zero, 20(s0)
    li s2, 10
.fa_push_loop:
    mv a0, s0
    mv a1, s2
    call array_push
    beqz a0, .fa_fail
    addi s2, s2, 10
    li t0, 60
    blt s2, t0, .fa_push_loop
    lw t0, 20(s0)
    li t1, 5
    bne t0, t1, .fa_fail
    mv a0, s0
    li a1, 60
    call array_push
    bnez a0, .fa_fail
    li s2, 50
.fa_pop_loop:
    mv a0, s0
    call array_pop
    bne a0, s2, .fa_fail
    addi s2, s2, -10
    li t0, 10
    div t1, s2, t0
    lw t0, 20(s0)
    bne t0, t1, .fa_fail
    bnez s2, .fa_pop_loop
    mv a0, s0
    call array_pop
    li t0, -1
    bne a0, t0, .fa_fail
    la a0, msg_fa_pass
    j .fa_print
.fa_fail:
    addi s1, s1, 1
    la a0, msg_fa_pop_fail
.fa_print:
    call print_string
    ld s2, 40(sp)
    ld s0, 48(sp)
    ld ra, 56(sp)
    addi sp, sp, 64
    ret

# FixedMap: sixteen 8-byte slots, with key 0 denoting an empty slot.
# Find the key or the first free slot, probing at most one full table.
map_find_slot:
    li t0, 0x9E3779B1
    mulw t0, a1, t0
    andi t0, t0, 15
    li t3, 16
.map_probe:
    slli t1, t0, 3
    add t1, a0, t1
    lw t2, 0(t1)
    beqz t2, .map_slot
    beq t2, a1, .map_slot
    addi t0, t0, 1
    andi t0, t0, 15
    addi t3, t3, -1
    bnez t3, .map_probe
    li a0, 0
    ret
.map_slot:
    mv a0, t1
    ret

map_put:
    addi sp, sp, -16
    sd ra, 8(sp)
    call map_find_slot
    beqz a0, .map_put_done
    sw a1, 0(a0)
    sw a2, 4(a0)
.map_put_done:
    ld ra, 8(sp)
    addi sp, sp, 16
    ret

map_get:
    addi sp, sp, -16
    sd ra, 8(sp)
    call map_find_slot
    beqz a0, .map_miss
    lw t0, 0(a0)
    bne t0, a1, .map_miss
    lw a0, 4(a0)
    j .map_get_done
.map_miss:
    li a0, -1
.map_get_done:
    ld ra, 8(sp)
    addi sp, sp, 16
    ret

test_fixed_map:
    addi sp, sp, -144
    sd ra, 136(sp)
    sd s0, 128(sp)
    mv s0, sp
    mv t0, s0
    addi t1, s0, 128
.fm_clear:
    sd zero, 0(t0)
    addi t0, t0, 8
    bne t0, t1, .fm_clear
    mv a0, s0
    li a1, 42
    li a2, 100
    call map_put
    addi t0, s0, 80         # key 42 hashes to bucket 10
    bne a0, t0, .fm_fail
    mv a0, s0
    li a1, 58
    li a2, 200
    call map_put
    addi t0, s0, 88         # key 58 collides and probes to bucket 11
    bne a0, t0, .fm_fail
    mv a0, s0
    li a1, 42
    call map_get
    li t0, 100
    bne a0, t0, .fm_fail
    mv a0, s0
    li a1, 58
    call map_get
    li t0, 200
    bne a0, t0, .fm_fail
    mv a0, s0
    li a1, 74               # same initial bucket, absent from the table
    call map_get
    li t0, -1
    bne a0, t0, .fm_fail
    la a0, msg_fm_pass
    j .fm_print
.fm_fail:
    addi s1, s1, 1
    la a0, msg_fm_get_fail
.fm_print:
    call print_string
    ld s0, 128(sp)
    ld ra, 136(sp)
    addi sp, sp, 144
    ret

# RingBuffer: four values, then head, tail and count.
ring_enqueue:
    lw t0, 24(a0)
    li t1, 4
    bgeu t0, t1, 1f
    lw t1, 20(a0)
    slli t2, t1, 2
    add t2, a0, t2
    sw a1, 0(t2)
    addi t1, t1, 1
    andi t1, t1, 3
    sw t1, 20(a0)
    addi t0, t0, 1
    sw t0, 24(a0)
    li a0, 1
    ret
1:  li a0, 0
    ret

ring_dequeue:
    lw t0, 24(a0)
    beqz t0, 1f
    lw t1, 16(a0)
    slli t2, t1, 2
    add t2, a0, t2
    addi t1, t1, 1
    andi t1, t1, 3
    sw t1, 16(a0)
    addi t0, t0, -1
    sw t0, 24(a0)
    lw a0, 0(t2)
    ret
1:  li a0, -1
    ret

test_ring_buffer:
    addi sp, sp, -64
    sd ra, 56(sp)
    sd s0, 48(sp)
    sd s2, 40(sp)
    mv s0, sp
    sw zero, 16(s0)
    sw zero, 20(s0)
    sw zero, 24(s0)
    li s2, 10
.rb_fill:
    mv a0, s0
    mv a1, s2
    call ring_enqueue
    beqz a0, .rb_fail
    addi s2, s2, 10
    li t0, 50
    blt s2, t0, .rb_fill
    lw t0, 20(s0)           # tail wrapped after the fourth insertion
    bnez t0, .rb_fail
    mv a0, s0
    li a1, 99
    call ring_enqueue
    bnez a0, .rb_fail
    mv a0, s0
    call ring_dequeue
    li t0, 10
    bne a0, t0, .rb_fail
    mv a0, s0
    li a1, 50
    call ring_enqueue
    beqz a0, .rb_fail
    lw t0, 0(s0)            # insertion reused the first slot
    li t1, 50
    bne t0, t1, .rb_fail
    li s2, 20
.rb_drain:
    mv a0, s0
    call ring_dequeue
    bne a0, s2, .rb_fail
    addi s2, s2, 10
    li t0, 60
    blt s2, t0, .rb_drain
    lw t0, 24(s0)
    bnez t0, .rb_fail
    li t1, 1
    lw t0, 16(s0)           # head also wrapped while draining
    bne t0, t1, .rb_fail
    lw t0, 20(s0)
    bne t0, t1, .rb_fail
    mv a0, s0
    call ring_dequeue
    li t0, -1
    bne a0, t0, .rb_fail
    la a0, msg_rb_pass
    j .rb_print
.rb_fail:
    addi s1, s1, 1
    la a0, msg_rb_dequeue_fail
.rb_print:
    call print_string
    ld s2, 40(sp)
    ld s0, 48(sp)
    ld ra, 56(sp)
    addi sp, sp, 64
    ret

# ============================================================================
# print_string: Print null-terminated string via SYS_WRITE0
#
# Arguments: a0 = pointer to null-terminated string
# ============================================================================
print_string:
    mv a1, a0               # a1 = string pointer
    li a0, 0x04             # SYS_WRITE0

    .option push
    .option norvc
    slli zero, zero, 0x1f
    ebreak
    srai zero, zero, 0x7
    .option pop

    ret

# ============================================================================
# String Data
# ============================================================================

.section .data
.align 4

exit_block:
    .dword 0x20026          # ADP_Stopped_ApplicationExit
    .dword 0

msg_header:
    .asciz "=== Collection Algorithm Tests (RISC-V 64) ===\n"

msg_fa_pass:
    .asciz "PASS: FixedArray push/pop order correct\n"
msg_fa_size_fail:
    .asciz "FAIL: FixedArray size != 5\n"
msg_fa_pop_fail:
    .asciz "FAIL: FixedArray pop order incorrect\n"

msg_fm_pass:
    .asciz "PASS: FixedMap hash/put/get correct\n"
msg_fm_hash_fail:
    .asciz "FAIL: FixedMap hash index out of range\n"
msg_fm_get_fail:
    .asciz "FAIL: FixedMap get returned wrong value\n"

msg_rb_pass:
    .asciz "PASS: RingBuffer enqueue/dequeue with wrap-around correct\n"
msg_rb_count_fail:
    .asciz "FAIL: RingBuffer count mismatch\n"
msg_rb_dequeue_fail:
    .asciz "FAIL: RingBuffer dequeue returned wrong value\n"

msg_summary:
    .asciz "=== Collection Tests Complete ===\n"
