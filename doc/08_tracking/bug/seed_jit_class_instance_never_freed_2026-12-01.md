# Seed JIT never frees short-lived class instances (2026-12-01)

Status: **Fixed for literal-bound locals** (branch `work/jit-class-instance-leak-20261201`).
Residual shapes are still open: see "Not covered" below and todo row 611.

## Symptom

During the GPU offload memory work, the seed JIT grew RSS by about 44-89 MB
per 1,000,000 short-lived class instances. The interpreter stays flat.
Minimal repro:

```simple
class Pt:
    var x: i64
    var y: i64

fn main():
    var sum = 0
    var i = 0
    while i < 1000000:
        val p = Pt(x: i, y: 1)
        sum = sum + p.x + p.y
        i = i + 1
    print "sum={sum}"
```

The growth is linear, about 72 bytes per instance. It comes from a 16-byte
`calloc` block plus its raw/transient registry entries.

## Root cause

On the JIT lane, a struct or class literal lowers to `MirInst::StructInit`.
`compile_struct_init` (`codegen/instr/closures_structs.rs`) turns that into
`rt_alloc(size)`, which returns a raw block tagged with bit 0. A vtable, if
present, sits at offset 0 of the same block.

Nothing frees that block before its transient scope ends, so a dead instance
lives for the rest of the module run:
- `MirInst::Drop` is a no-op for non-scalars.
- `emit_function_drops` drops only scalar locals.
- `rt_object_free` has no compiler caller.
- The proven-unique block-end release (S1/S2/S3, `mir/lower/array_move.rs`
  `block_release_locals`) only ever admitted scalar arrays and fresh strings.

## Fix

Struct and class locals now go through the same S1 proof as arrays
(`ReleaseScan.obj_init_ok`). A local is released when all of these hold:
- its single `Let` stores a `StructInit` of exactly the slot's type;
- the type is a `HirType::Struct` that is not a generic template and not
  `#[snapshot]`;
- every other mention is a read or write of one of its declared fields, at
  the declared field type (`object_field_access`);
- it is not captured by a closure and not re-assigned.

Any other mention makes it `bad`: an argument, a method receiver (including a
user `len()` and an index operator), an alias, a store into a field, array or
global, or a return.

Lowering adds two things:
- It confirms that the stored register is the `dest` of the `StructInit` it
  just emitted. That excludes `@inject` constructor calls and the
  `str(x)`/`int(x)` intercepts.
- The release itself is `Load(I64)`, `& !0x7`, `rt_free`. This reuses the
  existing allocator, so no new `rt_*` symbol is needed. The release runs at
  fall-through of the declaring list and on `break`, `continue` and `return`
  edges (the existing `ExitReleaseWalk`).

The summary scans (`deps` and `fresh`) are unchanged, so no array verdict
moves.

## Evidence

Baseline: `bin/local/simple`, sha256 prefix `b71aa5634bc1117e`. Control:
`simple.pre` (`da621d681a0a7d52`), the same source without the fix. Fixed:
staged seed `8d0baffe571c0588` (`SEED_FEATURES=vulkan,cuda`, built from this branch). Every run uses
JIT, `MemoryMax=12G`, and `/usr/bin/time` max RSS. Wall time and RSS are the
median of 3 alternated rounds.

| N instances | baseline | control | fixed |
|---|---|---|---|
| 1 | 36,428 KB | - | 36,684 KB |
| 1,000,000 | 107,748 KB / 0.27 s | 107,640 KB / 0.29 s | 36,556 KB / 0.16 s |
| 4,000,000 | 324,068 KB / 1.01 s | 323,960 KB / 1.00 s | 36,480 KB / 0.41 s |
| 1M, `p.sum()` method receiver (not covered) | 107,824 KB | - | 107,980 KB |

The interpreter on the baseline, at 1M instances, reached 33,132 KB in 4.68 s.

Red to green: `test/01_unit/compiler_core/interpreter/jit_block_object_release_spec.spl`
measures RSS growth over 500,000 instances against a 16,384 KB budget.
- Baseline: +31,968 KB, fail (the other 9 cases pass).
- Fixed: +0 KB, 11/11 on cranelift-jit (a trait-implementing class case is included; the baseline fails both RSS cases). It also passes 10/10 with
  `SIMPLE_MEM_HARDEN=1`, which poisons and quarantines freed blocks, so a kept
  instance that had been wrongly freed would read poison.

`mir/lower/tests/object_release_tests.rs` has 22 MIR-shape pins:
- one `rt_free` for each positive shape, including a trait-implementing class;
- two on a `continue` edge;
- zero for each escape: array, field, global, return, alias, call argument,
  method receiver, user `len()`, self-registering method, closure, `defer` (poisons the function), `&p.f` (Ref/PointerNew), re-assigned
  `var`, a call result, and the interpreter lane.

Regression runs:
- `jit_*` driver specs and the S1/S2/S3 array release specs: 109/109 on the
  fixed seed.
- `mir::` unit tests: 793 pass, plus 1 pre-existing parse failure
  (`deref_assignment_after_multiline_call_lowers_to_mir`, which fails in the
  parser before MIR).
- GPU offload perf specs (`test/05_perf/browser/web_frame_memory_spec.spl`,
  `web_vulkan_glyph_cap_rss_spec.spl`) pass on both binaries with
  **unchanged** numbers: array capacity per frame is identical (2,935 / 2,903 KB),
  RSS per frame within the documented ±10 MB run noise. Their per-frame growth
  is frame-sized arrays, not literal-bound class locals, so this fix does not
  move them. Both also pass under `SIMPLE_MEM_HARDEN=1` on the final seed
  (mismatches=0), which exercises releases inside real library code.

## Not covered (still leaks)

These shapes still leak:
- instances that are only ever a method receiver or a call argument;
- factory or call results (`val p = make()`);
- unbound temporaries (`Pt(x: 1, y: 2).x`);
- module-init loops (`is_module_init_function`);
- the field values an instance holds when it is freed. Only the block itself
  is released; a heap field value stays allocated.

Releasing any of these needs a borrow summary for methods and callees, as
S2/S3 did for arrays. This is the same design item as
`caret_cs_jit_lane_never_frees_rss_growth_2026-11-14.md`.

Related: `seed_jit_field_store_array_copy_never_freed_2026-11-04.md`,
`web_vulkan_4k_text_page_exceeds_12gb_2026-12-01.md`,
`doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`.
