# Engine2D "auto" backend falls back to `qualcomm`, which has no LCD text path (2026-12-01)

**Status:** open. **Severity:** medium (silent wrong pixels under concurrent
GPU use; no error, no reason surfaced to the caller).

Found in the PR #13242 review (`work/web-bullet-stem-gap-20261201`, Chrome 159
LCD pre-blend quantization), listed there as open item 3. The wiki already
carries a trap note:
`doc/00_llm_process/feature_expert/web_render_css_parity/skill.md` ("Trap —
"auto" backend falls back to qualcomm").

## Symptom

A Chrome-pinned LCD subpixel text spec rendered on backend `"auto"` goes red
when another process holds the GPU, and passes on a serial rerun. Observed on
an aarch64 Linux host with an NVIDIA GPU (no Adreno), on
`simple_web_renderer_spec` "uses explicit line-height for wrapped text layout"
(darkest ink pixel 0x4B3E5A):

```
[backend-resolve] cuda rejected: ... CUDA context creation failed
[backend-resolve] selected qualcomm
```

| backend | 0x4B3E5A pixels (base) | (head) |
|---|---|---|
| cpu_simd | 1 | 1 |
| vulkan | 1 | 1 |
| cuda | 1 | 1 |
| qualcomm | 0 | 0 |

The reviewer's own head run (concurrent with another GPU run) selected
`qualcomm` while the base run selected `cuda`, so it compared two backends and
first blamed the PR. Serial rerun at `6ab36ddf74b` (seed `f43f68c218e`, 12G
cap) logged `[backend-resolve] selected cuda` and gave 121/123, the same two
unrelated failures as base. Text on `qualcomm` paints gray (grayscale AA)
instead of LCD subpixel coverage.

## Cause

1. **Resolver order.** `Engine2D.detect_best_backend_viable()`
   (`src/lib/gc_async_mut/gpu/engine2d/engine.spl:2580-2636`) walks
   `engine2d_auto_probe_order_for_platform()` (`engine.spl:242`) ->
   `backend_default_priority_order()` (`helpers_availability.spl:146`) ->
   `renderer_priority_order()`
   (`src/lib/gc_async_mut/gpu/engine2d/renderer_select.spl:18`):
   `metal, cuda, rocm, qualcomm, vulkan, ..., cpu_simd, software, cpu`.
   After `cuda` (and `rocm`) are rejected, `qualcomm` is the next candidate that inits, and
   the loop selects it at `engine.spl:2626-2630`. The result is memoized per
   process (`_viable_auto_backend_cache`), so the whole run stays on it.
2. **Viability probe does not check the feature set.**
   `probe_backend_viable()` (just above, ending `engine.spl:2578`) proves only
   device provenance plus a fill/clip/blit pixel round-trip. It does not ask
   whether the backend can draw LCD text. It also admitted `qualcomm` on an
   aarch64 NVIDIA host. `QualcommBackend.init()`
   (`backend_qualcomm.spl:84-89`) gates only on the build target through
   `qualcomm_supports_target()` (`:279-286`: `arm64`/64, `arm32`/32,
   `arm-mixed`/3264), then delegates to `VulkanBackend.init()`. There is no
   Adreno or Vulkan vendorID check, so on any ARM build it inits on any
   Vulkan device. On x86_64 builds it never inits, which is why this
   fallback is not seen there.
3. **LCD gating is keyed on the backend name.** `Engine2D._lcd_text_active()`
   (`engine.spl:3401-3405`) returns true only for `cpu`, `cpu_simd`,
   `software`, `vulkan`, `cuda_vulkan` and `cuda`. `"qualcomm"` is not in the
   list, even though it renders through the same Vulkan backend, so LCD text
   is turned off and the font batch takes the grayscale path. Other font paths
   also check the backend name: `engine.spl:3560` (`== "cuda"` under
   `_lcd_text_active()`), `:3692` (`== "cpu_simd"` on x86_64, for the SIMD
   font dispatch), and `:3862` (the strict DrawIR font boundary returns
   false unless the name is exactly `"vulkan"`). `backend_qualcomm.spl` has no LCD
   reference at all.
4. **The caller is told nothing.** The `"auto"` branch of
   `simple_web_engine2d_resolved_backend_name_with_reason`
   (`src/lib/gc_async_mut/gpu/browser_engine/simple_web_engine2d_renderer.spl:1316-1321`)
   returns `(Engine2D.detect_best_backend_viable(), "")`: the empty reason
   means "no fallback happened", although `cuda` was rejected.

## Expected behaviour (proposal)

- When `"auto"` resolves for a caller that needs LCD subpixel text, skip any
  candidate without an LCD path and fall back to one that has it (`vulkan`,
  then `cpu_simd`), or fail loudly with the rejection reason. Never silently
  select a backend that cannot produce the requested feature set.
- Either give `qualcomm` the Vulkan LCD path it already renders through (add it
  to `_lcd_text_active()`, `engine.spl:3405`), or exclude it from
  auto-resolution on a device whose Vulkan vendorID is not Adreno (0x5143).
  Adding it to `_lcd_text_active()` alone may not be enough: the DrawIR font
  boundary (`engine.spl:3862`) and the Vulkan backend arm at `engine.spl:5649`
  test for exactly `"vulkan"`, so a `qualcomm` engine still misses the Vulkan
  font path. The fix needs a capability check, not one more name.
- Return a non-empty reason from the `"auto"` branch when a higher-priority
  candidate was rejected, so a spec can report "cuda rejected: ..." next to a
  pixel mismatch.

## Workaround

New LCD specs pin an explicit backend (e.g. `cpu_simd`), as
`lcd_preblend_quantized_gamma_chrome159_spec.spl` does for the #0f172a row.
Before trusting an LCD failure on `"auto"`, read the
`[backend-resolve] selected` line, and rerun GPU specs serially.
