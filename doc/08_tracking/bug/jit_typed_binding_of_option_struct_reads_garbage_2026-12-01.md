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

## Unproven on the freestanding x86 lane

The typed binding was itself a workaround: commit `cef5424a059` (2026-07-25)
replaced `val evidence = vulkan_font.?` with the plain rebinding because the
freestanding x86 native build lowered the `.?` to the guard boolean
(`doc/08_tracking/bug/x86_freestanding_guarded_optional_unwrap_returns_bool_2026-07-25.md`).
`if val Some(evidence) = target_font` is a third form on that path, and it
was **not** run on the freestanding x86 lane in this change. What is known:

- That record is marked fixed in codegen on 2026-10-19 (`dc662dde275`,
  PR #6751): the `.?` value arm yields the payload on a freestanding x86_64
  ELF object, and "the source workaround is harmless".
- The same `if val Some(..)` form is used 115 times under `src/os`
  (desktop shell, x86_32 paging), and twice more in this file
  (`_engine2d_draw_ir_execute_strict_vulkan_primitives`,
  `engine2d_draw_ir_adv_strict_vulkan_submit_damage_with_images`); those two
  are strict-Vulkan paths and do not run on the freestanding lane.
- A minimal reproducer (a method returning a struct option, bound with
  `if val Some(..)`, present and absent cases) prints the fields and takes the
  `else` arm on the hosted seed.
- Three attempts to build that reproducer with
  `native-build --target x86_64-unknown-none --emit-object` on seed
  `966cc231b23a79b8` failed before codegen: two source-inventory admission
  errors in the lane's own worktree, then
  `ambiguous call to parse_full_frontend_in_borrowed_scope_with_advisory_policy_v1`
  in the native-build worker. No object was produced, so the lowering was not
  inspected.
- No compile-time target-conditional idiom was found to keep the old binding
  for the freestanding target only.

Risk: if the freestanding lowering of this form is wrong for a struct option
returned by a method, the general Draw IR owner path
(`_engine2d_draw_ir_adv_composition_owner_with_images`) is affected on
SimpleOS x86. Check before relying on it there: build the reproducer for
`x86_64-unknown-none` with a self-hosted compiler and confirm the field loads
go through the unwrapped pointer, or boot the x86 desktop frame lane.

## Still open

- `check-ui-showcase-exact-backend-matrix.shs` (line 112) accepts any non-zero
  `font_device_checksum`, `font_oracle_checksum` and `font_nonblank`, so a
  garbage value from the typed binding passes it.
- The same typed binding survives in
  `_engine2d_draw_ir_strict_vulkan_result_with_font_evidence`
  (`draw_ir_adv.spl` lines 4388-4390, reached from the strict-Vulkan executor
  at line 4686). It was not changed: no JIT run in this lane exercises it.
- The compiler should either unwrap or reject a typed binding from `T?` to
  `T`.
