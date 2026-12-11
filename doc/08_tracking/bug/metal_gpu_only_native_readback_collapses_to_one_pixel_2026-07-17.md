# Metal GPU-only native readback collapses to one pixel

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.

## Triage 2026-11-25 (lane p2w3-aa)

macOS/Apple-Silicon-hardware-only: every acceptance item requires a native
Metal device readback cycle on a Mac host (`engine2d_cpu_metal_parity_run.spl`
under `host-gpu`). No Metal device exists on this Windows lane, so neither
reproduction nor verification is possible here; the prior sessions already
hit their three-cycle caps with the cross-runtime array-ownership root cause
(`rt_u32s_from_raw` registry split) fixed in Simple-core and acceptance items
2–4 still open pending a fresh native macOS cycle. Left OPEN for a macOS
lane; no change made.

## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Scope

- Host: Apple Silicon arm64, macOS
- Compiler: current pure-Simple Stage 3 bootstrap compiler
- Runtime lane: explicit `host-gpu`, feature-built bootstrap runtime
- Entry: `test/02_integration/rendering/engine2d_cpu_metal_parity_run.spl`

## Evidence

The current compiler builds the native parity harness with stub fallback
disabled (106 units, zero failures). With `SIMPLE_ONE_CALL_READBACK=1`, every
normal Metal scene is bit-exact against the CPU oracle, including line, circle,
rounded rectangle, triangle, blending, degenerate dimensions, and image blit.

After `MetalBackend.use_gpu_only()`, the clip scene remains GPU-complete but
`read_pixels()` returns the 1x1 mirror instead of the 32x32 device surface:

```text
clip_gpu_only: DIVERGE reason=length cpu=1024 metal=1
PARITY: fail failures=1
```

Rebuilding `use_gpu_only()` around a separately-created 1x1 `SoftwareBackend`
did not change the native result and was reverted. This rules out the nested
mirror shutdown/init sequence as the sole cause.

A bounded native diagnostic proved the outer Metal width and height remain
32x32 after GPU-only mode, while direct `read_pixels_gpu_only()` returns an
empty array and `read_pixels()` falls back to the 1x1 mirror. Calling the
nested mirror through a local class reference produced the same result and was
reverted. The source fix now stops resizing the mirror: an explicit GPU-only
state suppresses mirror rasterization while retaining full-sized fallback
storage and a stable device-readback ABI. GPU-only readback also fails closed
instead of returning stale mirror pixels when device readback is incomplete.
The font batch path receives the same mirror-suppression state. No fourth
native cycle was run in the first diagnostic session.

A fresh bounded verification session rebuilt the current harness from the
preserved cache (`2 compiled, 104 cached, 0 failed`) against the explicit
`host-gpu` runtime. All normal scenes remained bit-exact. The hardened
GPU-only result is now empty rather than the stale 1x1 mirror, but device
readback still does not produce 1,024 pixels:

```text
clip_gpu_only: DIVERGE reason=length cpu=1024 metal=0
PARITY: fail failures=1
```

Appending `gpu_only` to the end of `MetalBackend` preserves all pre-existing
native field offsets; that ABI-safe layout did not change the failure. A
text-valued branch diagnostic is not reliable in this native lane (it renders
as an opaque value and literal comparisons report `unknown`). The next bounded
cycle should use an integer readback-status code to distinguish backend state,
host allocation, device download, conversion length, or a successful direct
readback discarded by the wrapper. The three-cycle cap was reached; no fourth
native retry was made.

Without the modern one-call readback flag, repeated legacy per-word downloads
also become all-zero after four otherwise successful scenes while still
reporting GPU completion. That legacy path must not be used as parity evidence.

## Cross-runtime array ownership root cause

The zero-length one-call result was an ABI ownership failure, not evidence that
the Metal download returned zero bytes. `rt_u32s_from_raw` previously built its
return value in the Rust runtime array registry, while the `host-gpu` executable
used Simple-core for `rt_array_len` and indexing. A runtime-managed array cannot
cross those disjoint registries; Simple-core therefore observed length zero.

Simple-core now owns `rt_u32s_from_raw` and constructs the `[u32]` using its
typed-word array representation. The external Metal boundary remains raw
pointer plus count. The canonical archive gate exports the owner, and a strict
native probe linked against that archive with stub fallback disabled. It
returned length 3 and preserved `0x00000000`, `0x7fffffff`, and `0xffffffff`
bit-exactly (`simple-core-u32-readback: pass`).

The Metal parity scene was not rerun because its three-cycle session cap was
already reached. Acceptance items 2–4 remain open until a fresh native macOS
cycle proves the 1,024-pixel device result and clip oracle.

## Acceptance

1. GPU-only mode preserves the logical Metal width, height, and device buffer.
2. GPU-only mode retains a 32x32 mirror allocation without mutating it, and the
   32x32 device readback contains 1,024 pixels.
3. `clip_gpu_only: MATCH` and overall `PARITY: pass` are produced with
   `SIMPLE_NO_STUB_FALLBACK=1`.
4. The focused 8x8 SPipe readback spec asserts full length and clipped pixels
   from the device source on current native macOS.

## 2026-12-09 Apple M4 Native Verification (Resolved)

- **Host:** Apple M4 (`aarch64-apple-darwin`, macOS 26.5 `25F71`), `libspl_metal.dylib` (`07215bfe5ea95898ecfe81261936b17ab1af1b790797f36d44f2021fba2f264a`), `tmp/w3_metal_native_verify` (`4c1a0fd5df769b6cb17c01320f69906fa0632643fc8910aed9a923612036f680`).
- **Fix verified:** `MetalBackend._read_pixels_gpu_only_with_checksum` in `src/lib/gc_async_mut/gpu/engine2d/backend_metal.spl` enables `rt_u32s_from_raw` one-call bulk conversion by default (unless `SIMPLE_ONE_CALL_READBACK=0`) and computes exact `(sum) % 2147483647` checksum in C via `spl_metal_u32_checksum_raw` (`libspl_metal.dylib`).
- **Measured full multi-pixel readback (`./tmp/w3_metal_native_verify`, 3 runs, `FAILURES=0`):**
  - `[3a]` `128x48`: `len=6144 nonbg=544 mismatches=0 src=device_readback`
  - `[3b]` `32x32`: `len=1024 mismatches=0 out=4278190080 in=4280470596 circle=4291568196 src=device_readback`
  - `[5a..5e]` `640x480`..`3840x2160`: `mismatches=0 src=device_readback` across all 5 resolutions.
- **Spec pair:** `reproducer=test/01_unit/lib/gc_async_mut/gpu/engine2d/metal_gpu_only_provenance_darwin_hw_spec.spl` `prevention=test/02_integration/rendering/metal_strict_spec.spl`.

