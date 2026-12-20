# Seed JIT: an annotated scalar-array `Let` is never released (2026-12-05)

- **Status:** partly fixed (annotated `Let`, `s.chars()` loop, method lend, push, reassigned `var`, group A 2026-12-06). Open: `[text]` overwrite, twin `for` snapshot, text concat; see the status updates below.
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

Landed since (2026-12-05): #14446 (reassigned literal 496 B to 0, unannotated
reassign 64 B to 0), #14463 (statement `push` 32 B to 0, annotated-empty 128 B
to 0), #14468 (non-ASCII `chars()` 130 B to 0).

Still open (todo 878 stays open for these):

1. Pure-Simple twin port of the three fixes into
   `src/compiler/50.mir/array_move/mir_array_move.spl` (S1; the pure-Simple MIR
   has no block-end array release yet, so none of the fixes has a twin). The
   seed side is about 3.9k lines. Owned by lane `simple-twin-port-878`.
2. The last 128 B per software `draw_image_blend` (item 3 of the update below).
3. Text concat, in its own lane (item 4 of `seed-leak-878c` and the
   `concat-leak-878d` update below).

## Status update (2026-12-05, lane seed-leak-878c)

Seeds built from release `7334e9ff9ae`, features `''`: base sha256
`3d7169dcd4491fc5`, with #14480 sha256 `4d8323742f54d327`. Software lane,
1120x720, array capacity per call from the IDE primitive harness. The
#14489 row is a library change, measured before and after on the base seed.

| primitive | before | after | PR |
|---|---|---|---|
| `draw_rect_filled`, 46 px, opaque | 368 B | 0 | #14480 |
| `draw_image_blend` 8x8 | 512 B | 128 B | #14489 |

1. `draw_rect_filled` (#14480, seed). `_sw_write_rect_rows` writes its `span`
   parameter with `self.buf.write_span(span, ..)`. The release proof counted
   the source of `write_span` as a keeping use, so the method was summarized as
   keeping `span` and the caller's `[color; count]` was never freed. The source
   of an array receiver's `write_span` is now a lend: `rt_array_write_span`
   copies out of it and keeps nothing. 200,000 rect fills grew array capacity
   by 71,875 KB before and 0 KB after.
2. Review notes on #14480, not fixed: a parameter lent this way in a
   summarized body is not confirmed at lowering (the caller's own local is);
   an imported `Array.write_span`, or a trait default `write_span` on `Array`,
   would turn the admitted call into a hard lowering error. No such
   definition exists in the tree.
3. `draw_image_blend` (#14489, library). The 512 B were four empty `[]`
   placeholders of 128 B each: `region` and `fb` in `emu_draw_image_blend`,
   `region` in `read_pixels_region_raw`, `buf` in `SoftwareBackend.draw_image`.
   The first three are gone. `buf` stays: the interpreter's taken-surface path
   needs the local, and the seed cannot release an empty literal that is dead
   on one branch or replaced later. That needs a flow-sensitive overwrite
   release or zero-capacity empty literals.
4. `t = t + ch`: measured on the base seed, the replaced strings are released.
   Five iterations leave one string per call (the final accumulator), not
   five. With non-ASCII input one more string per character stays (1,000
   calls on "éàüöß" left 6,001 strings; on "abcde" 1,258). Owned by
   lane `simple-concat-leak-878d`.
5. Found on the base, before any change: 7 Rust `array_release_tests` fail
   (`default_lowering_emits_no_release`, `keeps_float_and_u64_element_arrays`,
   `keeps_for_element_alias_and_for_iterable`,
   `keeps_local_mentioned_in_a_loop_invariant`,
   `keeps_local_whose_use_site_type_differs_from_its_declared_type`,
   `keeps_type_annotated_locals_that_escape`,
   `s3_fresh_result_is_not_released_off_the_jit_lane`), and 2 examples of
   `jit_block_array_release_spec.spl` fail (float arrays, `for` iterable).
   Each asserts that a release must not happen and sees one. Not triaged:
   either a wrong release landed or the tests are stale.

## Status update (2026-12-05, lane concat-leak-878d)

**Item 4, fixed in the cranelift lane (lane concat-leak-878d).** The old `t` was
already freed. The loop is rewritten to a string builder
(`mir/string_accum.rs`). Cranelift boxed every pushed piece into a fresh
runtime string (`box_text_args`) for `rt_string_builder_push` and never
freed that copy, so each push of a piece of two or more bytes leaked
one string (26 B for `"é"`). `rt_string_builder_push` copies the bytes into its own buffer, so
the copy is now freed right after the call
(`boxed_text_copy_freed_after_call`). With 40 pushes of `"é"`, a call leaked
41 strings / 1,144 B before the fix and 1 string / 104 B after it. Spec:
`jit_string_accum_push_release_spec.spl`.

Still open for text concat:
- The final accumulator is not freed when it is not returned: one string
  per call, with the builder on or off.
- An accumulator declared in a nested block and read mid-loop still leaks
  its old value each iteration (40 strings per call at n=40).
  `string_overwrite_locals` admits only top-level `Let`s.

## Status update (2026-12-06, lane leak878b)

- Text loop exits: a `break` out of a text loop and a `return` inside it
  skipped the latch and leaked the current character string. The seed now
  frees it on that edge (`text_loop_char_drops`, mirroring
  `for_entry_snapshots`: same lambda frame, innermost loop only for
  `break`, saved across outlined bodies, example-scope base). On that edge
  it frees the current AND the unvisited strings of the owned characters
  array (`emit_text_tail_free`, index to end; the latch freed the earlier
  ones). The twin frees only the current one, at the end of a block the element's block dominates that ends in `Ret`
  or a `Goto` out of that region (`tlc_exit_blocks`). A conditional exit in
  the twin still keeps that one string, and the twin still leaks the
  unvisited tail (a free loop inserted into finished MIR; not done).
- Final accumulator: `string_final_drop_locals` frees the last value at the
  fallthrough end of the declaring list when no `return` / tail hands it
  out, with no `defer` and no inlined sspec example in the function. Early
  exits after the `Let` keep it (one string).
- Nested `Let`: `string_overwrite_locals` no longer requires a top-level
  `Let`. `rt_value_to_string` (returns a string argument unchanged) is no
  longer a pure read for that proof. The twin already handled nested
  accumulators (MIR has no block scopes); spec examples added.
- Twin final accumulator: not done. MIR has no scope ends, so a final free
  needs a definite-assignment dataflow (the slot may be unwritten on a path
  to a `Ret`) plus a no-escape admission stricter than `text_accum_release_v1`
  rule 3 (which is sound only because an escaped value is never freed).
- The two LLVM-backend boxing sites (`llvm/functions.rs`,
  `llvm/functions/calls.rs`) made the same unfreed copy. Fixed in lane
  leak878b: both free the copy after `rt_string_builder_push`
  (`free_boxed_text_copies`, IR test
  `boxed_text_copy_freed_after_builder_push_only`), and the pure-Simple twin
  (`box_text_abi_args` / `emit_boxed_text_copy_frees`, spec
  `boxed_text_push_copy_free_spec.spl`) does the same.

## Status update (2026-12-06, lane leak878a, group A)

Seeds built from release `373601fddc8`, features `''`: base sha256
`055162cc6dcbdee1`, fix sha256 `4efab389f8123695`. Live arrays left by 1,000
calls (`rt_heap_live_count_by_kind(2)`), spec
`jit_block_array_release_group_a_spec.spl` (7 positive rows red on base, 11/11
green on the fix):

| shape | base | fix |
|---|---|---|
| `var a: [i64] = [x, 2]; a = []` | 2,000 | 0 |
| `var a: [i64] = [x, 2]; a = fresh(x)` | 2,000 | 0 |
| push at the tail of a `-> ()` function / unannotated loop tail | 1,000 | 0 |
| `for v in a: a.push(v)` | 1,000 | 0 |
| `for v in a: a = [v, k]` | 4,000 | 0 |
| `var a: [text] = [..]; a = [..]` | 2,000 | 2,000 (deferred) |

1. **Overwrite by `[]` or a fresh call (seed + twin).** `fresh_array_overwrite`
   admits an empty literal whatever its own element type, and a plain call to
   a function whose every definition returns a fresh array of the slot's
   element type (`BorrowSummary::returns_fresh`). Lowering frees the replaced
   buffer after the store; for a call it first confirms the stored register is
   that plain call's result and fails closed with an internal error otherwise.
   Twin: `rsf_array_stmt_events_v1` counts `x = fresh(..)` for a primitive
   callee, `maybe_free_overwritten_array_v1` accepts the plain call's result
   (`last_plain_struct_call_local`).
2. **Push at the tail of a function that returns nothing (seed + twin).** The
   body's tail value is dead when the function is `VOID`
   (`lower_function` ends it with `Return(None)`). An unannotated seed function
   whose body ends in the push is NOT void: HIR types it `Any`
   (`body_produces_value`) and it returns the array, so it stays kept (the
   caller holds it). Twin: an explicit `HirTypeKind.Unit` only.
3. **Iterated array mutated in its own loop (seed only).** `for v in x` over a
   scalar-array local is no longer an escape (`iterated_array_local`). Safe
   because a body that may change `x` walks a private entry snapshot on the
   same JIT lane (#14468 `body_may_change_iterable`), pinned by an
   `rt_array_copy` count in `releases_iterated_array_that_is_mutated`. The
   plain `for x in a` row of `jit_block_array_release_spec` and
   `keeps_for_element_alias_and_for_iterable` (both failing on base because the
   returned-struct pass already released that shape) now assert the release.
   **Twin deferred:** the pure-Simple `for` lowering has no entry snapshot, so
   a free or a relocating push inside the loop would be read by the loop
   (`rsf_iterated_v1` gate kept).
4. **`[text]` overwrite: deferred.** Text literal elements are interned (0
   strings per call), so a buffer-only free would reclaim the whole 2 arrays
   per call; with interpolated elements 2 strings per call stay as well. Not
   done: S1 condition 4 excludes heap-element arrays, and the proof's element
   reads (`a[i]`, `for s in a`) admit only scalars. A buffer-only release needs
   those reads admitted as aliases of strings the array does not free (an owner
   decision on condition 4); a deep free additionally needs a proof that no
   element string escaped, since `a[i]` hands out the element without a count.
5. **#14367 regression spec.**
   `test/01_unit/app/compiler_entrypoint/source_authority_cache_transient_scope_spec.spl`
   (JIT lane) passes on base and crashes (child died by signal) with
   `_source_authority_cache_mutable_v1` forced to `true`.

Cargo `mir::lower::tests` on the fix: 879 pass, 30 fail, all 30 also failing
on base (the 7 pre-existing `array_release_tests` rows of item (4) above less
`keeps_for_element_alias_and_for_iterable`, `heap_field_release_tests`, and
`object_release_tests::keeps_module_init_array_local`).
