# x86_64 SimpleOS: syscall 84 (allocate DMA memory) does not write its result

- Status: OPEN
- Found: 2026-12-23
- Area: `userlib__syscall_raw__syscall` in
  `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c`

## Fault

The caller passes a size and the address of a 16-byte result: physical address,
then allocation id. The boot runtime's case 84 only calls `malloc(size)` and
returns the pointer. It ignores the result address, does not align the block to a
page, and gives no allocation id.

`nvme_alloc_dma` then finds a physical address of 0 and allocates again through
`dma_raw_alloc`. NVMe works because of that fallback, not because the call works.
The first block is never freed, so every DMA allocation also loses its own size.

## The fallback buffer

`rt_dma_alloc` in the same file, checked in the machine code of the desktop
kernel:

- Alignment: at least 4096 bytes. The driver passes a direction (2) where the
  runtime expects an alignment; values below 4096 are raised to 4096.
- Contiguity: the block lies in the static heap, which is one physical range
  mapped one to one, so it is physically contiguous.
- It is not cleared. The driver must clear queues itself.
- `rt_dma_free` does nothing.

## Wanted

Case 84 returns page-aligned memory and fills in both result fields.
