# SimpleOS: give back the memory of a repaint

Status: design only. Nothing here is built.
Problem: `doc/08_tracking/bug/simpleos_desktop_repaint_heap_growth_2026-12-23.md`

## Goal

After warm-up, 300 repaints leave the live heap where it was. No object that is
still in use is released.

## What exists

- `simpleos_reclaim_heap.h` frees single blocks. Its header states that it never
  rewinds a frame, because objects of a frame can be kept.
- The compiler inserts no releases in this kernel. The hosted runtime has a scope
  for temporary arrays (`rt_transient_array_scope_begin/end`); on x86_64 SimpleOS
  those are empty functions.

## Design

A repaint runs inside a region. Every block allocated while the region is open
carries the region's number. At the end, blocks that something outside the region
can still reach are kept; the others are freed.

1. `begin`: the heap stores a new region number in each block it hands out. The
   block header has room in `free_next`, which a live block does not use.
2. The repaint runs.
3. `end`: mark, then free.
   - Roots: module variables, and the shell object that owns the desktop state.
   - Follow pointers from the roots. Blocks older than the region must be
     followed too, since an old list may point to a new object.
   - A value counts as a pointer only if it is the exact start of a live block.
     A number that looks like one keeps a block too long, which is safe.
   - Free every block of this region that was not marked.

`end` is called from one place, the desktop main loop, between two events. There
no repaint code is on the stack, so the stack needs no scan apart from the main
loop's own variables, which are passed as roots.

### Why not a plain rewind

Caches keep objects from inside a repaint: glyph atlas, font metrics, window
content, glass material, the retained scratch surface. A rewind would free them.

### Cost

Marking touches every live object. Live data is dominated by a few pixel and font
buffers without pointers inside; packed arrays are skipped by their type. If the
time is too high, run `end` every n-th repaint or when free memory is low, not
after every frame.

## Rules

- Memory that hardware uses, such as NVMe queues, must be a root or be allocated
  outside a region. Only the driver knows those addresses.
- Raw addresses kept in plain integers are found by the exact-start check only
  when they point to the start of a block. `rt_dma_alloc` returns an aligned
  address inside its block, so it must register the block.
- Interrupt handlers must not allocate while `end` runs.
- If marking meets a block it cannot read, `end` frees nothing and logs it.

## Tests, written first

On the Linux host, with the production boot runtime:

1. An object made in a region and dropped is freed.
2. An object made in a region and stored in an older array, dictionary, structure
   or module variable survives, with its contents.
3. The same through two levels, and through an enum payload and a closure.
4. An array that grew in the region: the new storage survives, the old is freed.
5. A number equal to a block address keeps the block; nothing breaks.
6. An aligned DMA buffer inside its block survives.
7. Region in region: `begin` twice is refused, not nested.
8. Freed blocks are overwritten with a pattern in the test build, so a wrong
   release shows as damaged data.

With the desktop's repaint code on the host:

9. 300 repaints with drag, theme switches and maximize: live bytes after repaint
   300 equal those after warm-up, and all frames are byte-identical to a run
   without regions.
10. Every expected window is present in each checked frame.

## Open questions

- Which variables of the main loop are roots? The compiler gives no list.
- Do module variables lie in one address range in the kernel image? If not, the
  linker script must collect them.
- Does any code store a pointer in a changed form, for example shifted? Then the
  exact-start check misses it, and a region must not be used until it is fixed.
