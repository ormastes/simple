# Seed JIT: `[1.0; count]` makes an array that allocates at every write

- **Filed:** 2026-12-31
- **Status:** open
- **Area:** Rust seed, JIT (`simple run`). Native builds of rc87 are not affected.

## Symptom

`ForwardRenderer3D` took its depth buffer from `[1.0; size]` in place of a loop
of `push(1.0)`. Images stayed the same. One 1920 x 1080 frame with eight
full-screen layers (`bench_forward_reference_3d.spl forward_overdraw8`, median of
five) on linux aarch64:

| depth buffer | seed JIT |
|---|---|
| `[1.0; size]` | 4.75 s |
| pushed | 0.17 s |

`[0; size]` for the `[i64]` pixels makes no difference.

## Cause

Inferred, not traced: the repeat literal yields the generic array layout, whose
elements are boxed, while `push` on a `[f64]` yields the packed one. A store
into the first allocates about once per pixel.

## Workaround

`empty_depth` in `src/lib/nogc_async_mut/engine/render/renderer3d.spl`.
