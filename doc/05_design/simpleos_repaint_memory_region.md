# SimpleOS: give back the memory of a repaint

Status: written, off by default, NOT yet built or run. Only the C syntax was checked.
Problem: `doc/08_tracking/bug/simpleos_desktop_repaint_heap_growth_2026-12-23.md`

## Goal

After warm-up, 300 repaints leave the live heap where it was. No object that is
still in use is released, so every frame stays byte-identical.

## This is a stopgap

The proper repair is in the compiler: it must release texts, structs and arrays
when their owner goes away. The owner of the project decided for a
reference-counted memory model. This collector does not replace that decision and
must go once the compiler releases these objects. It exists because the lost
memory comes from 4,823 call chains, so releasing by hand is not possible, and a
rewind at the end of a frame would free cached objects.

Nothing existing could be reused. `src/lib/*/gc.spl` manages only objects made in
its own heap. The hosted `rt_transient_array_scope` needs a type registry that raw
kernel structs lack. The kernel's `rt_gc_*` functions are empty.

## Design

`arch/common/simpleos_heap_collect.h` marks and frees; it never moves a block.
`arch/x86_64/boot/heap_collect_kernel.h` supplies roots, moment and report.

- Everything live when the desktop loop starts is pinned: kept and scanned for good.
- The desktop loop calls the tick between two events. No repaint is on the stack.
- A collection runs when the live heap grew by 32 MB and no input came for 250 ms,
  or at once when less than a quarter of the heap plus 32 MB is free.
- Interrupts are masked during a collection.
- A damaged block header or an unusable root frees nothing and is reported.

| `SIMPLEOS_HEAP_COLLECT` | |
|---|---|
| 0 (default) | no collector in the kernel |
| 1 | collect as above |
| 2 | the same; dead blocks are filled with 0xDB and held until the next collection, which counts blocks written to or reached again |
| 3 | mode 2, and a collection after every event that changed the heap |

### Roots

| Memory | Covered by |
|---|---|
| Module variables, C globals, caches | `__data_start` to `__bss_end`, without the heap and the two side tables |
| Boot stacks of other processors, interrupt stack, system call stack, ring 3 resume buffer | same range, all in `.bss` |
| Linker-script heap (16 MB) | `__heap_start` to `__heap_end` |
| Current stack | stack pointer to `_stack_top` |
| Saved registers | rbx, rbp, r12 to r15 |
| Device memory whose address only a device knows | pinned in `nvme_alloc_aligned`, `rt_dma_alloc`, `rt_alloc_page_aligned` |

It refuses to run when another processor was started, when the stack is unknown,
or when the struct registry was used (it holds every struct's address for good).

### Forms of an address

Recognised at every aligned 8-byte word, for any address inside a block or one
past its end: raw; with tag bits 0 to 2; times 8 (tagged integer); tagged, then
times 8. A number that looks like an address keeps a block too long, which is safe.

Not recognised, with the reason it does not occur across a collection:

| Form | Where | Why it is safe |
|---|---|---|
| Page number (address >> 12) | virtio queue register | buffer is pinned |
| Address in the upper 32 bits | `rt_gui_draw_text` | not linked into this kernel; an argument only |
| Two 32-bit halves | virtio descriptors | halves are adjacent and form the 8-byte address |
| Hash of an address | text literal cache | the full address is stored beside it |
| Unaligned or XORed | none found | - |

Pages of the physical page allocator are not scanned. In this kernel they hold
page tables and device rings. This was found by reading the callers, not by a test.

## Cost

Marking touches every live byte that is not skipped. The boot C files are compiled
without optimisation, so the scan loop is written in assembler. Time per
collection has not been measured. Above about 8 ms it must run only when idle.

## Tests

`src/runtime/test/simpleos_heap_collect_selfcheck.c`, run by
`scripts/check/check-simpleos-reclaim-heap.shs`: each address form; survivors
reached through older blocks; a pinned device buffer; grown array storage; a
deliberately hidden (XORed) pointer that the pattern mode must report; refusals; a
random object graph against a model.

Still to do, with the desktop kernel as a host process: 300 drag repaints, 20 theme
switches and 20 F11 pairs in modes 2 and 3, every frame byte-identical to mode 0;
the live heap after each collection; time per collection at 1440x900 and 3840x2160.

## Open

- The peak: F11 and theme switches allocate large pixel buffers before the old ones
  can be freed. Reusing those buffers is a separate step.
- Port to the separate simple-os repository.
