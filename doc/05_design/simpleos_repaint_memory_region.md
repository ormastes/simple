# SimpleOS: give back the memory of a repaint

Status: written, off by default. The self-check passes on the host. The first run
of the desktop kernel in mode 3 found a missed root, now repaired (see Roots).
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
| Module variables, C globals, caches | `__data_start` to `__bss_end`, without the heap and the records of the allocator and the collector |
| Page tables, device rings, memory of processes | every page the page allocator has marked as given out |
| Boot stacks of other processors, interrupt stack, system call stack, ring 3 resume buffer | same range, all in `.bss` |
| Linker-script heap (16 MB) | `__heap_start` to `__heap_end` |
| Current stack | stack pointer to `_stack_top` |
| Saved registers | rbx, rbp, r12 to r15 |
| Device memory whose address only a device knows | pinned in `nvme_alloc_aligned`, `rt_dma_alloc`, `rt_alloc_page_aligned` |

Roots are read at every byte. The compiler packs module variables: 1,281 of about
2,000 in the desktop kernel lie at 4 past a multiple of 8. The first version read
aligned words only, freed the active theme, and mode 3 stopped in
`active_wm_theme_id`. An audit by reading had missed this.

It refuses to run when another processor was started, when the stack is unknown,
or when the struct registry was used (it holds every struct's address for good).

### Forms of an address

Recognised at every byte of a root and at every aligned 8-byte word of a heap
block, for any address inside a block or one
past its end: raw; with tag bits 0 to 2; times 8 (tagged integer); tagged, then
times 8. A number that looks like an address keeps a block too long, which is safe.

Not recognised, with the reason it does not occur across a collection:

| Form | Where | Why it is safe |
|---|---|---|
| Page number (address >> 12) | virtio queue register | buffer is pinned |
| Address in the upper 32 bits | `rt_gui_draw_text` | linked, but nothing calls it; when it runs it sets `simpleos_packed_address_seen` and the collector refuses from then on |
| Two 32-bit halves | virtio descriptors | halves are adjacent and form the 8-byte address |
| Hash of an address | text literal cache | the full address is stored beside it |
| Unaligned inside a heap block | none | counted in modes 2 and 3 (`unaligned_start`); the hits so far lie in texts and number tables, none in a struct, enum or closure |
| XORed | none found by reading | mode 3 is the test |

### Assumptions, and what checks them

| Assumption | Check |
|---|---|
| Fields inside blocks are aligned | modes 2 and 3 read every kept block at the seven other offsets too. In the rehearsal a struct with bool, i32, u8 and text fields, an array of it, an enum and a closure kept their texts through every collection |
| No address is passed in 32 bits | refuses after the first call of `rt_gui_draw_text` |
| One processor, known stack, no struct registry | refuses otherwise |
| A word that names a dead block is noise | each is printed with the block that holds it (`[heap] find dead`) |
| Only the three pinned allocators give a device an address nothing else stores | by reading; `held_written` in mode 2 on a machine with devices is the test. The rehearsal has none |
| No interrupt handler holds an address only in a register | by reading; interrupts are masked and saved states lie in `.bss` or on the stack |
| The pages of the page allocator are read completely | self-check with a made-up bitmap only; the rehearsal starts no page allocator |

The last three rows are why the first boot with the collector should use mode 2.

## Cost

Marking touches every live byte that is not skipped. The boot C files are compiled
without optimisation, so the scan loop is written in assembler. Artificial
heaps on a Windows host took 11 to 16 ms with 20 MB of pixels and 43 to 49 ms with
200 MB, each with 50,000 objects. That is above 8 ms, so a collection waits for a
pause in the input unless the reserve is reached. The kernel is not measured yet.

## Sweeping in portions (self-check passes, not yet run in the kernel)

Measured in mode 1 with the desktop kernel as a host process, 17 collections: 535
to 715 ms. A straight line through them gives 249 ms per million freed blocks and
94 ms for the rest, which is mostly marking. So freeing leaves the pause; marking
stays in one piece, because compiled code reports no writes (no write barrier).

A collection becomes two phases:

1. **Mark**, between two events, interrupts masked, nothing on the stack. Every live
   block ends up reached, pinned, or dead (`free_previous` NULL).
2. **Sweep**, from low to high addresses, in portions: some blocks per idle tick, two
   per allocation. `cursor` names the next block to judge. Blocks before it are done.

### What must hold between the two

| Rule | Reason |
|---|---|
| `cursor` names a LIVE block, or is NULL when the sweep is over | free neighbours merge; a merged block has no header in its middle for the cursor to name |
| A block allocated at or after `cursor` is marked reached at once | its `free_previous` is NULL, so the sweep would take it for dead |
| Before an explicit free or a realloc of the block at `cursor`, that block is judged as kept (its mark is reset) and the cursor moves on to the next live block | the header may vanish by merging; a block that keeps its mark would never be scanned again, and what it names would be freed |
| No live block carries a mark when the next mark starts, except pinned and held ones | the same; pattern mode checks it |
| Pattern mode fills all dead blocks at the end of the mark, not in the sweep | otherwise a stale read or write between mark and cursor goes unseen |
| The growth that starts the next collection counts from the bytes marked, not from the live heap at the end of the mark | that still includes everything dead, so each start would come 32 MB later than the one before |
| Dead blocks stay LIVE for the allocator until the sweep frees them | nothing unswept can be handed out |
| A dead block cannot come back to life | no root or reached block named it, and a program can only copy addresses it has |
| No mark starts while `cursor` is set | the marks of the last one are still needed. A request sweeps a portion instead |
| When an allocation fails, the whole sweep is finished and the allocation tried once more | the marks are complete, so this is safe in the middle of a repaint |
| All headers are checked before anything is freed | a damaged heap frees nothing. The check is part of the pause for now (`headers=` in the report) |

An interrupt handler must not allocate. In the linked desktop kernel all 256 gates of
the interrupt table lead to `_fault_handler` in `crt0.s`: assembler, serial port only,
no heap. `idt_init`, `idt_set_handler`, `rt_install_idt` and every `sti` of the runtime
are not linked, and the keyboard and mouse are polled. The host process has no
interrupts, so no rehearsal shows this. Two checks replace the assumption:

- Before each mark the kernel reads the table. Any other gate: no collection,
  `status=refused-interrupt-handlers`.
- malloc, free and realloc entered while one of them is running: a line on the serial
  port and halt.

### The index leaves the pause as well

One bit per live block start is kept up to date by malloc, free and realloc. The
pause then only derives the page table from the bits and visits no dead block. The
check of all headers then runs in portions as well, all of them before the first
portion that frees. Only worth it if `headers=` turns out large; not written yet. An
address in free space must not count for the live block before it, so the search
checks the end of the block. Pattern mode also builds the bits the old way, from all
headers, and compares. This is a commit of its own.

### When a collection starts

- **Idle:** no input for 250 ms, and the live heap grew by 32 MB; or it grew by 8 MB
  and fewer than five of the largest planes seen so far still fit into the free blocks.
- **At once, after an event:** less than a quarter of the heap plus 32 MB is free; or
  that event itself asked for such a plane and fewer than five still fit. A drag asks
  for none, so the second case never falls into a drag.

How often the reserve falls into a drag, with 512 MB: measured 3 marks in 300 repaints
at 1440x900 and 4 at 3840x2160, one in about 90 and 70 repaints. That takes a drag
without any pause of 250 ms, because an idle mark comes first otherwise.

Five is the number of planes that one F11 at 3840x2160 holds at the same time. The
total of free memory is not enough as a rule: the third F11 failed with 256 MB free
and 61.7 MB in the largest piece, for a request of 62.0 MB. This rule alone does not
make F11 at 3840x2160 fit into 512 MB: a run that collected after every event still
failed at the seventh press.

### Tests, written before the code

- Self-check: allocate, free and realloc at, before and after the cursor, in every
  order; free of the cursor's neighbours; a second request during the sweep; an
  allocation that only fits after the sweep; a random graph with a portion of one
  block between any two operations, compared with the collection in one piece.
- Pattern mode with portions of a few blocks, so that repaints run in between.
- Many collections in one run, so that a start that moves later each time shows.
- Report separately, from time stamps and not from a fit: roots, mark, fill, and the
  longest portion. Target for a portion: 8 ms. The mark is expected to stay above
  that, and a mark that the reserve starts during a drag is seen as a pause.

## Tests

`test/01_unit/os/kernel/simpleos_heap_collect_selfcheck.c`, run by
`scripts/check/check-simpleos-reclaim-heap.shs`: each address form; survivors
reached through older blocks; a pinned device buffer; grown array storage; a
deliberately hidden (XORed) pointer that the pattern mode must report; refusals; a
random object graph against a model.

Still to do, with the desktop kernel as a host process: 300 drag repaints, 20 theme
switches and 20 F11 pairs in modes 2 and 3, every frame byte-identical to mode 0;
the live heap after each collection; time per collection at 1440x900 and 3840x2160.

## The peak

F11 at 3840x2160 peaked at 408 MB with 218 MB live afterwards (old base). Reusing
buffers between repaints would not lower that: the large blocks are needed at the
same time. Besides the 66 MB scratch surface and the 62 MB web surface, one glass
box over the whole window holds three buffers of 62 MB in
`draw_ir_glass_material.spl`: the backdrop, the horizontally blurred copy and the
result. The second pass reads only 2r+2 rows of the blurred copy at a time, so a
ring of that many rows could replace it and save about 62 MB. Proposed, not done.

## Open

- Pixel buffers hold no addresses but are scanned. Marking them when they are
  allocated would shorten a collection. Decide with the kernel's real times.
- Port to the simple-os repository: committed locally there, not pushed or built.
