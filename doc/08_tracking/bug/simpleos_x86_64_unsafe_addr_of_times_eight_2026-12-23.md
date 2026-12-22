# x86_64 SimpleOS: `unsafe_addr_of` returned the address times eight

- Status: OPEN. The function is repaired in the source; not proven in the guest.
- Found: 2026-12-23
- Area: `examples/09_embedded/simple_os/arch/x86_64/boot/primitives.c`

## Fault

`unsafe_addr_of` returned `ENCODE_INT(v)`, the tagged pointer shifted left by
three. Compiled code uses the result as a raw address.

`nvme_alloc_dma` (`src/os/drivers/nvme/_NvmeDriver/dma_allocation.spl`) reads a
result record through it. It read ordinary RAM at eight times the address. In
boots 4 and 5 that RAM was zero, so the driver took its fallback and worked. In
boot 6 the heap had been moved to 0x2c000000 with a debugger; eight times an
address there is above the 4 GiB that are mapped, and NVMe bring-up faulted.

The fault address of boot 6 fits: 0x16e244788 / 8 = 0x2dc488f1, a tagged pointer
in the moved heap. The next fault is eight bytes on, the second field.

## Repair

The function returns the address without the tag. Test: case
`simpleos_x86_64_address_of` in
`test/01_unit/os/x86_64_boot_runtime_contract_test.shs`.

## Not repaired: byte arrays

An x86_64 array holds its capacity at offset 16 and a pointer to its elements at
offset 24. These callers add 16 to the address of a `[u8]` and expect the first
byte there. They were wrong before the repair and still are:

| caller | access |
|---|---|
| `_shell_ipc_send` (`shell_workspace_methods.spl`) | kernel reads the message |
| `_ipc_send` (`wm_codec.spl`) | kernel reads the message |
| `_ipc_materialize_received` (`syscall_ipc.spl`) | returns the address; the receiver reads the message |
| `posix_pread_exact_bytes` (`fd_io.spl`) | `posix_read` **writes** the file data |

The last one overwrites the array's capacity, its element pointer and what
follows in the heap. `rt_array_data_ptr` gives the right address on this runtime.

The desktop does not reach them today. It starts no user program, and its window
manager service does not start (`Failed to create IPC port`), which guards the
other three. Fix them before either changes.
