# Seed JIT: an annotated scalar-array `Let` is never released (2026-12-05)

- **Status:** partly fixed (annotated `Let`, `s.chars()` loop, method lend). Push and reassigned-`var` shapes still open; see the status update below.
- **Found:** 2026-12-05, attributing the IDE frame loop's per-frame retention
  (lane `gui-frame-mem`, PRs #14340 and #14347).
- **Lane:** Rust seed JIT (`bin/simple run` / `@jit_spec_entry`), seed sha256
  `1d9d1ae141b9cf55` (vulkan,cuda). That build predates #14249 and #14275,
  so the numbers need a re-run on a seed built from the current tip.
- **Related:** `doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`
  (S1/S2), `native_array_drop_never_frees_2026-12-05.md` (struct arrays),
  `2026-11-24_native_struct_array_field_read_leaks_copy.md`, todo 611.

## Repro: same literal, with and without a type annotation

Each loop body runs 10,000 times; the number is the growth of
`rt_heap_array_capacity_bytes()` per iteration.

```simple
val a = [1, 2]                 # 0 B   (released)
val a = [i, i + 1, i + 2]      # 0 B   (released)
val a: [i64] = [i, i]          # 32 B  (never released)
val a: [i64] = []              # 128 B (never released, default capacity)
var a: [i64] = []; a.push(i)   # 128 B
val a: [u32] = [i as u32, 1u32]  # 32 B
val a: [u32] = [0u32; 46]      # 368 B
```

The same holds in a helper function, whether the local is only read
(`a.len()`, `a[0]`) or passed to a borrowing callee.

## Likely cause (not confirmed)

`array_move.rs` admits a literal `Let` only when `value.ty == slot_ty`
("the initializer must be exactly the slot's type"). With an annotation the
slot type comes from the annotation and the literal's type from inference;
if they are different `TypeId`s for the same `[T]`, the S1 release is never
emitted. This is a candidate, not a finding: confirm with a debug build
before changing the predicate. An empty `[]` literal may have no element
type of its own, so it needs its own rule.

## Where it costs, in the IDE frame

Annotated array locals are common in hot library code, for example in the
software backend (`backend_software.spl`): `var span: [u32] = []` and
`var work_buf: [u32] = [0u32; count]` in `sw_fill_rect_rows`,
`val empty_u32: [u32] = []` in the span kernels, and
`var region: [u32] = []` / `var result: [u32] = [0u32; w * h]` in
`emu_draw_image_blend` (`backend_emu_adv.spl`). Measured per call on the
software lane at 1120x720: `draw_rect_filled` (non-full-width, opaque)
3 arrays / 624 B, `draw_image_blend` 8x8 4 arrays / 512 B.

## Two neighbouring shapes seen in the same frame

- `for ch in s.chars()` in a callee: the character array is never freed,
  8 bytes per character per call (634 B for a 72-character path). Worked
  around in `_e2d_sfnt_run_hash` by reading `byte_at` in place.
- A class field read into a local and passed to a `me` method call
  (`val memo = self._fill_memo_span; self._sw_write_rect_rows(memo, ...)`):
  368 B per call for a 46-element `[u32]`, i.e. the copy is still not freed
  for a `self` field read on a class receiver.

## IDE frame residual after the SFNT fix

Retained engine, 1120x720, 300 frames, caller releases each frame:
vulkan 13.9 KB array capacity, ~385 strings (25.9 KB) and ~700 raw blocks
per frame; software 64.4 KB array capacity and ~1,130 raw blocks per frame
(`draw_rounded_rect` alone: 116 raw blocks / 4.6 KB per call;
alpha `draw_rect_filled`: 40 raw blocks / 1.6 KB per call). RSS over 300
frames stays flat within noise on both lanes; the counters grow.

## Status update (2026-12-05, lane arr-leak-878)

Re-measured on a seed built from the release tip (`5a1ceca76cb`, features `''`,
sha256 `08d3d3a2946bf0ac`). All three shapes still leaked there. Each was fixed
in its own PR:

| shape | before | after | PR |
|---|---|---|---|
| `val a: [i64] = [i, i]` | 32 B | 0 | #14373 (+ pins #14384) |
| `val a: [i64] = []` | 128 B | 0 | #14373 |
| `val a: [u32] = [0u32; 46]` | 368 B | 0 | #14373 |
| `for ch in s.chars()` (10 chars) | 80 B | 0 | #14387 (+ #14394) |
| `val memo = self.f; self.m(memo, ..)` (46 x u32) | 368 B | 0 | #14400 |

Cause of the annotated-`Let` leak, confirmed: `TypeRegistry::register` does not
intern, so each `[T]` annotation gets its own `TypeId`. The literal also carries
`size: Some(n)`. As a result `value.ty == slot_ty` never held for an annotated
slot. S1 now compares the scalar element type instead.

Still open (todo 878 stays open for these):

- `var a = [x]; a.push(y)`: 32 B per call, annotated or not. Mutating methods
  are outside the S1 allowlist.
- A reassigned `var span: [u32] = []`: 128 B. This is the shape in
  `sw_fill_rect_rows`; its `empty_u32` goes to an unsummarized free function and
  `work_buf` is stored into a field. These account for the IDE primitive rows
  `draw_rect_filled` (624 B = 128 + 128 + 368) and `draw_image_blend_8x8`
  (128 B), which are unchanged by these fixes.
- `for ch in s.chars()`: the character strings themselves are not freed. With a
  72-character path that is 26 B of live bytes per call (634 B before).
- The pure-Simple MIR has no S1 block-end array release yet
  (`src/compiler/50.mir/array_move/mir_array_move.spl` header TODO), so none of
  these fixes has a twin.
