# `Vec4f` f32 SIMD externs receive a boxed `Float32` instead of a raw `f32`

**Status:** FIXED — projected from `bug_db.sdn` status `fixed` on 2026-12-11; this record had no Status line.
## Status: FIXED (source fix `06c37c33347`, 2026-11-06; pinned by Rust tests 2026-11-06) — see "Resolution" below

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Date:** 2026-07-20
**Component:** interpreter value-passing for `extern fn rt_simd_mul_f32x4`
(and likely sibling `rt_simd_{add,sub,div,fma}_f32x4`) in
`src/lib/nogc_sync_mut/simd.spl`, reached via
`src/lib/nogc_async_mut/linalg/simd_ops.spl::simd_dot4_f32_values`.
**Severity:** Medium — any caller building a `Vec4f` from a `std.ndarray`
`Float32` wrapper's `.value` field and passing it into an `rt_simd_*_f32x4`
extern crashes at runtime; f64 SIMD paths (`Vec4d`, if the analogous
wrapper is used) were not checked but should be audited for the same class.

## Symptom

`test/perf/scilib_simd_ops_perf_spec.spl`, example
`"records public SIMD-backed operation timings"`, fails at the
`simd_f32_dot_avg_ns` step (after the f64 dot/axpy steps already ran clean)
with:

```
runtime: rt_simd_mul_f32x4: field x must be a float, got Float32(1.0)
```

i.e. the `x` field of the `Vec4f` struct handed to the
`rt_simd_mul_f32x4` extern contains a boxed `Float32(value: f32)` struct
instance (from `std.ndarray`, `struct Float32: value: f32` with a
`static fn new(value: f32) -> Float32`) instead of the raw `f32` scalar
`Vec4f.x: f32` declares.

## Minimal repro

```simple
use std.spec
use std.ndarray.*
use std.linalg.*

describe "simd f32 dot repro":
    it "reproduces the boxed-Float32 crash":
        val left = vector_from_f32([Float32.new(1.0f32), Float32.new(2.0f32), Float32.new(3.0f32), Float32.new(4.0f32)])
        val right = vector_from_f32([Float32.new(4.0f32), Float32.new(3.0f32), Float32.new(2.0f32), Float32.new(1.0f32)])
        val result = dot_f32(left, right).unwrap()
        expect(result.value).to_equal(20.0f32)
```

Run: `bin/simple test <this file>` on the deployed binary
`bin/release/x86_64-unknown-linux-gnu/simple`.

## Root-cause hypothesis

`simd_dot4_f32_values` (`simd_ops.spl:123-138`) builds:

```simple
val left_vec = Vec4f(
    x: left[0].value,
    y: left[1].value,
    z: left[2].value,
    w: left[3].value
)
```

where `left: [Float32]` (the `std.ndarray` struct wrapper) and
`left[0].value` is field-accessed to obtain the raw `f32` before it is
placed into `Vec4f.x: f32`. Despite the source correctly reading
`.value` before assigning into a field explicitly typed `f32`, the value
that reaches the extern boundary (`rt_simd_mul_f32x4(a: Vec4f, b: Vec4f)`
via `simd_mul_f32x4` at `simd.spl:299-301`, a one-line passthrough) is
still the boxed `Float32` wrapper, not the unboxed scalar. This is the
same general class as the previously-fixed f64/enum heap-box interp/JIT
landmine (see MEMORY "Tag-box f64-enum fix", landed `aa7ae5506c6` /
`f33dc52320f`) — a scalar wrapped in a one-field struct fails to fully
unbox when threaded through nested struct-field construction into an
`extern fn` SFFI call — but this specific `f32`-into-`Vec4f`-field path
was not covered by that fix and reproduces independently on the currently
deployed binary. Not traced further into
`interpreter_extern/simd.rs`/`runtime/src/value/simd_*.rs` — that's the
next step for whoever picks this up.

## Notes

- Not attempted as a live fix here — this is interpreter/SFFI
  value-representation code (`.rs`), out of scope for a spec-triage sweep
  and requires a binary rebuild to verify any fix.
- Affected spec: `test/perf/scilib_simd_ops_perf_spec.spl`. It had a second,
  independent stale-API issue that was fixed and kept (not reverted): every
  `Float32.new(N.0)` call passed a bare literal (defaults to `f64`) to a
  `value: f32` static-method parameter, which the semantic checker rejects
  as "unknown static method new on class Float32" instead of a type-mismatch
  diagnostic — fixed by adding the required `f32` literal suffix
  (`Float32.new(N.0f32)`, 10 call sites). That fix is landed in the spec file
  as-is; it unblocked compilation and correctly exposed the real defect
  documented here. The spec is left RED (not weakened) against this
  remaining runtime bug — it is not in the triage pass's FIXED list because
  it does not go green.

## Addendum 2026-07-20 (cluster `cl_scilib` triage) — confirms the "likely sibling" hypothesis

The same bare-`f64`-literal-into-`f32`-param stale-API pattern (and the same
literal-suffix fix) was independently hit across 6 more `test/feature/scilib/`
specs. After the `f32` suffix fix unblocks compilation, all 6 now fail with
this exact runtime bug (confirming the original "likely sibling
`rt_simd_{add,sub,div,fma}_f32x4`" hypothesis, PLUS a previously-unlisted
8-lane instance):

```
runtime: rt_simd_add_f32x4: field x must be a float, got Float32(1.0)
runtime: rt_simd_sub_f32x4: field x must be a float, got Float32(...)
runtime: rt_simd_mul_f32x4: field x must be a float, got Float32(...)
runtime: rt_simd_div_f32x4: field x must be a float, got Float32(...)
runtime: rt_simd_fma_f32x4: field x must be a float, got Float32(...)
runtime: rt_simd_fma_f32x8: field e0 must be a float, got Float32(1.0)
```

The `f32x8` (`Vec8f`) hit is new scope beyond the `Vec4f` externs this doc
originally covered — same class of bug, `Vec8f`'s `static fn splat` /
`rt_simd_fma_f32x8`, not previously listed.

Newly affected specs (literal-suffix fix landed in each file as-is, left
RED against this runtime bug, NOT in the triage pass's FIXED list):
- test/feature/scilib/linalg_simd_spec.spl (`rt_simd_mul_f32x4`, `rt_simd_fma_f32x4`)
- test/feature/scilib/ndarray_broadcast_spec.spl (`rt_simd_{add,sub,mul,div}_f32x4`)
- test/feature/scilib/ndarray_reduction_spec.spl (`rt_simd_add_f32x4`)
- test/feature/scilib/ndarray_simd_spec.spl (`rt_simd_{add,mul}_f32x4`)
- test/feature/scilib/ndarray_ufunc_spec.spl (`rt_simd_{sub,mul}_f32x4`)
- test/feature/scilib/simd_f32_spec.spl (`rt_simd_fma_f32x8`)

One additional spec in this cluster hit the identical stale-literal issue
but has NO remaining runtime dependency on the boxed-`Float32` SIMD path
after the suffix fix, so it goes fully green and IS in the triage pass's
FIXED list: `test/feature/scilib/ndarray_dtype_spec.spl`.


## Resolution (2026-11-06)

Root cause: `require_f64_field` in
`src/compiler_rust/compiler/src/interpreter_extern/simd.rs` (~line 524), the
lane extractor behind `unpack_vec4f`/`unpack_vec8f`/`unpack_vec4d`, matched
`Value::Float` and `Value::Int` but not `Value::Float32`, so a lane holding an
`f32` value (`x as f32`, a `Float32.value` field) was rejected with
"field x must be a float, got Float32(1.0)". The "boxed Float32 struct"
reading in the original record was the `Debug` print of `Value::Float32`, not
a wrapper object.

The `Value::Float32(n) => Ok(*n as f64)` arm was first added in `45a0e1636ad`
(2026-08-23), was lost again before `release/1.0.0`, and was re-added in
`06c37c33347` (2026-11-06). This lane added Rust regression tests so it
cannot silently regress a third time:
`interpreter_extern::simd::f32_lane_value_tests::f32x4_lane_ops_accept_float32_fields`
and `f32x8_lane_ops_accept_float32_fields` — FAILED with the arm removed
(`Runtime("rt_simd_mul_f32x4: field x must be a float, got Float32(1.0)")`,
`... rt_simd_fma_f32x8: field e0 ...`), ok with it.

Repro `test/fixtures/seed_interp/simd_f32x4_float32_repro.spl` (interpreter):
before (seed `bin/simple.exe`, 2026-10-05): `error: runtime:
rt_simd_mul_f32x4: field x must be a float, got Float32(1.0)`; after (seed
built from `work/seed-interp-correctness-20261106`): `simd_mul_f32x4 2.0 4.0`.

## Verification 2026-11-25 (work/p2w5-ac-20261125)

The source fix is confirmed present at release/1.0.0 HEAD by inspection:
`require_f64_field` in `src/compiler_rust/compiler/src/interpreter_extern/simd.rs:527`
matches `Value::Float32(n) => Ok(*n as f64)`, and the Rust regression tests
`f32x4_lane_ops_accept_float32_fields` / `f32x8_lane_ops_accept_float32_fields`
(`simd.rs:3471`, `:3480`) pin it. The FIXED status stands.

Runtime re-verification on this host is blocked, with a limit worth recording:
the pinned worktree seed (v1.0.0-rc.1) no longer produces the documented
`field x must be a float, got Float32(1.0)` error on the repro fixture, but
the fixture still does not go green here — pure-interpreter mode fails at load
with the repo-wide `unknown decorator '@representation_boundary'`
seed/HEAD inconsistency, and default hybrid mode demotes at the extern
(`[engine-demotion] reason=hybrid-interp-splice detail=rt_simd_mul_f32x4`) and
then fails with `rt_simd_mul_f32x4: expected Vec4f Object, got Nil` — a
distinct JIT→interp splice marshalling gap in the seed, not the lane-typing
bug this record covers. A minimal `Vec4f` construction probe without the
extern call passes (`constructed: 1.0`). The splice-marshalling gap is
Rust-seed-only and out of scope for this lane (no Rust rebuilds); file it
fresh if it still reproduces on a current seed.
