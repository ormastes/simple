.option norvc
.section .text.entry,"ax"
.globl _start
_start:
  lui t0, 0x80001
  li t1, 0x12345678
  sw t1, 0(t0)
  lw t2, 0(t0)
  bne t1, t2, failed
  lui t0, 0x88000
  lw t1, 0(t0)
  li t2, 0xdeadbeef
  bne t1, t2, failed
  lui t0, 0x10000
  li t1, 84
  sb t1, 0(t0)
  li t1, 69
  sb t1, 0(t0)
  li t1, 83
  sb t1, 0(t0)
  li t1, 84
  sb t1, 0(t0)
  li t1, 32
  sb t1, 0(t0)
  li t1, 80
  sb t1, 0(t0)
  li t1, 65
  sb t1, 0(t0)
  li t1, 83
  sb t1, 0(t0)
  li t1, 83
  sb t1, 0(t0)
  li t1, 69
  sb t1, 0(t0)
  li t1, 68
  sb t1, 0(t0)
  li t1, 10
  sb t1, 0(t0)
  j stopped
failed:
  lui t0, 0x10000
  li t1, 84
  sb t1, 0(t0)
  li t1, 69
  sb t1, 0(t0)
  li t1, 83
  sb t1, 0(t0)
  li t1, 84
  sb t1, 0(t0)
  li t1, 32
  sb t1, 0(t0)
  li t1, 70
  sb t1, 0(t0)
  li t1, 65
  sb t1, 0(t0)
  li t1, 73
  sb t1, 0(t0)
  li t1, 76
  sb t1, 0(t0)
  li t1, 69
  sb t1, 0(t0)
  li t1, 68
  sb t1, 0(t0)
  li t1, 10
  sb t1, 0(t0)
stopped:
  j stopped
