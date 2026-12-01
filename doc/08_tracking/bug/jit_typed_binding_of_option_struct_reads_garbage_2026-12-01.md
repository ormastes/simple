# JIT: a typed `val` binding of an option of a struct reads garbage fields (2026-12-01)

**Status:** worked around at one site, open in the compiler. **Severity:** P2
(wrong evidence values, no wrong pixels).

## Symptom

Under the JIT (`SIMPLE_JIT_SPEC_ENTRY=1 simple run`, seed sha256
`966cc231b23a79b8`) the font evidence in a Draw IR result of a Vulkan or
CUDA-Vulkan frame was not the engine's evidence. 320x200 page, two frames in
one process, `simple_web_layout_render_html_engine2d_result(html, 320, 200,
"vulkan")`:

| field | frame 0 | frame 1 | engine value |
|---|---|---|---|
| `font_readback_nonblank_pixels` | 7304664273096297518 | 3980887314912 | 64000 |
| `font_device_executed` | true | false | true |
| `font_promotion_ready` | false | true | false |
| `font_readback_source`, `font_device_checksum` | the `print` that interpolates them prints an empty line | | `device_readback`, the readback checksum |

`SimpleWebLayoutEngine2DReadbackResult.vector_font_*` copies these fields, so
it carried the same garbage. The software lane (option is `None`) was correct.

## Cause

`_engine2d_draw_ir_adv_composition_owner_with_images`
(`src/lib/gc_async_mut/gpu/engine2d/draw_ir_adv.spl`):

```
val target_font = eng.draw_ir_font_evidence()      # DrawIrTargetFontEvidence?
if target_font.is_some():
    val evidence: DrawIrTargetFontEvidence = target_font
    result.font_device_checksum = evidence.device_checksum
```

The typed binding does not unwrap the option under the JIT; the field loads
read the option's storage as if it were the struct.

## Workaround in this change

`if val Some(evidence) = target_font:` at that site. With it the result
carries `device_readback`, the whole-readback checksum and the non-zero pixel
count on both frames, pinned by
`test/05_perf/browser/web_vulkan_font_evidence_walk_spec.spl`.

## Still open

- The same typed binding in
  `_engine2d_draw_ir_strict_vulkan_result_with_font_evidence` (same file) was
  not changed: no JIT run in this lane exercises it.
- The compiler should either unwrap or reject a typed binding from `T?` to
  `T`.
