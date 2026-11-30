# `cuda_available` re-export ambiguity drops the whole module to the interpreter (2026-11-30)

**Status:** open. Pre-existing on `origin/release/1.0.0` (reproduced on a clean detached checkout).

## Symptom

`simple run` of any program that reaches `src/lib/gc_async_mut/gpu/engine2d/cuda_session.spl`
(e.g. `Engine2D.probe_backend_viable("cuda")`) prints:

```
[jit-fallback] HIR lowering error: ambiguous call to `cuda_available`: 2 co-compiled definitions
(src/lib/gc_async_mut/cuda/mod.spl, src/lib/nogc_sync_mut/cuda/mod.spl) and
src/lib/gc_async_mut/gpu/engine2d/cuda_session.spl neither defines nor imports it ...
whole module dropped to the interpreter (expect ~100-1000x slowdown).
```

`cuda_session.spl:14` does import it: `use std.gc_async_mut.cuda.{cuda_available, ...}`, and
`gc_async_mut/cuda` re-exports the `nogc_sync_mut/cuda` definition. The resolver reports the
selective import as absent and sees two co-compiled bodies.

## Impact

Every CUDA / cuda_vulkan Engine2D run under `simple run` (JIT) silently executes in the
interpreter, so any perf number taken that way is not representative.

## Repro

Seed: Rust seed built with `--features vulkan,cuda` from `work/gpu-offload-w2-web-20261130`.
Probe: `Engine2D.probe_backend_viable("cuda")` in a 6-line `main`; 3 ambiguity reports on
clean `release/1.0.0`.

## Fix direction

Either the resolver honours a selective import that names a re-exported symbol, or one of the
two `cuda_available` definitions is renamed / the `gc_async_mut` one becomes a pure re-export
without its own body. Acceptance: the probe prints no `jit-fallback` line.
