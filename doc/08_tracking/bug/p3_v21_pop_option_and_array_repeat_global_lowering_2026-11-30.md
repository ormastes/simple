# p3-v21 Native Lowering Bugs: `.pop()` `Option<T>` Unwrap & Module-Level `[V; N]` Global Re-Evaluation (2026-11-30)

**Status:** fix-implemented-verification-pending (P1) — Root compiler lowering fixes implemented in `src/compiler/50.mir/` (`ArrayRepeat` static global single-init in `__simple_init_*` and `.pop()` Option unwrapping at scalar/non-scalar struct field, array index, typed `var` assign, and `Array.push` sinks); reproducer (`test/01_unit/compiler/mir/pop_option_leak_and_global_array_repeat_repro_spec.spl`) and prevention (`test/01_unit/compiler/mir/array_repeat_global_once_and_pop_slot_unwrap_spec.spl`) specs written, pending Stage-3 MIR native-build verification + `vulkan_cpu_chrome_bench_native` runtime check.

## 1. `.pop()` Returns Raw `_rt_enum_new` `Option<T>` Pointer Into `i32` / Value Bindings

- **Symptom:** Native `vulkan_cpu_chrome_bench_native` panicked with `PANIC: bounds_check intrinsic index=<heap_addr> len=82` inside `simple_web_html_layout_renderer_foundation._parse_html_with_limits` (`+1172`).
- **Disassembly Proof (`html_tree_builder.o`, `html_tree_builder_flat_projection_with_limits` at `0x6a70..0x6ad0`):**
  - For `val parent = parent_stack.pop()` and `val depth = depth_stack.pop()` (`[i32]`), `p3-v21` emitted `_rt_enum_new(1, 0, val)` (`Option<i32>` heap object) and stored that raw `RuntimeEnum` pointer directly into `HtmlFlatNode.parent` (`+0x18`) and `HtmlFlatNode.depth` (`+0x20`) without calling `_rt_unwrap_or_self`.
  - By contrast, `val node = node_stack.pop()` called `_rt_unwrap_or_self` when reading `.tag_name`/`.data`.
  - `_parse_html_with_limits` then loaded `[flat + 0x18]` and indexed `skip_subtree[flat.parent]`, crashing on the `RuntimeEnum` address (or misinterpreting it as `< 0` when bit 31 was set).
- **Workaround:** Replaced `val x = stack.pop()` with `val x = stack[stack.len() - 1]` + `val _ = stack.pop()` inside `while stack.len() > 0:` loops at:
  - `src/lib/gc_async_mut/gpu/browser_engine/html_tree_builder.spl`
  - `src/lib/gc_async_mut/gpu/browser_engine/dom_identity_index.spl`
  - `src/lib/gc_async_mut/gpu/browser_engine/script/dom_api.spl`
  - `src/lib/gc_async_mut/gpu/browser_engine/script/simple_script_vm.spl`
  - `src/lib/gc_async_mut/web/browser_session.spl`

## 2. Module-Level `var X: [T] = [V; N]` Initializer Inlined at Every Read/Write Site

- **Symptom:** Native `vulkan_cpu_chrome_bench_native` hit `23.2 GB` physical footprint and `SIGKILL` (`exit 137`) inside `font_renderer._kern_cache_clear_slot` -> `rt_array_repeat` -> `rt_core_register_immortal_ptr`.
- **Disassembly Proof (`font_renderer.o`, `_kern_cache_clear_slot` at `0x289f8..0x28a60`):**
  - `var _kern_ascii_vals: [i32] = [_KERN_EMPTY; 72200]` followed by `_kern_ascii_vals[base + i] = _KERN_EMPTY` in a 9,025-iteration loop lowered to `bl _rt_array_repeat(_KERN_EMPTY, 72200)` + `bl _rt_array_set` **inside every iteration of the loop**, allocating ~5.2 GB of immortal arrays per call and discarding the write.
  - Same `var X = [V; N]` pattern produced `37` `_rt_array_repeat` relocations in `backend_vulkan.o` and `43` in `simple_web_html_layout_renderer_foundation.o`.
- **Workaround:** Changed all module-level `var X: [T] = [V; N]` globals in `src/lib/` to `[]` with one-time `_ensure_*()` initialization inside function scope:
  - `src/lib/nogc_sync_mut/text_layout/font_renderer.spl`
  - `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl`
  - `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_foundation.spl`
  - `src/lib/skia/feature/text/text_render_parity.spl`

## 3. `arr[idx] = arr[idx] + rhs` Skips RuntimeValue Unbox & Re-Box (`sfnt_glyf` + 5 Modules)

- **Symptom:** Native `vulkan_cpu_chrome_bench_native` panicked with `PANIC: bounds_check intrinsic index=144 len=33` in `lib.common.encoding.sfnt_glyf._lcd_aaa_mask + 9940` (`sfnt_glyf.spl:3436 -> 3462`).
- **Disassembly Proof (`_lcd_aaa_mask` at `0x100400520..0x100400580`):**
  - For `cnt[ci] = cnt[ci] + cnt[ci - 1]`, `p3-v21` called `_rt_array_get(cnt, ci)` WITHOUT `_rt_value_as_int_wide`, added unboxed `cnt[ci - 1]` to the raw tagged `RuntimeValue`, and called `_rt_array_set` WITHOUT `_rt_value_int_wide`.
  - Whole-binary disassembly audit (`otool -tv` across all 324 compiled modules) identified exactly **17 sites** across 6 files with this unboxed integer RMW pattern: `sfnt_glyf.spl:2820,3436`, `simple_web_html_layout_renderer_compose_support.spl:199`, `simple_web_html_layout_renderer_foundation.spl:502,503,2923`, `backend_vulkan.spl:4187,4258`, `draw_ir_glass_material.spl:346-349,377-380`, and `font_renderer.spl:2078`.
- **Workaround:** Split every site into `val next = arr[idx] + rhs; arr[idx] = next`.

## 4. Related Native Bounds-Check Fix (`layout_table.spl`) & Framebuffer Per-Row Array-Clone OOM (`paint_primitives.spl`)

- **Symptom 4a (`layout_table.spl`):** Native `vulkan_cpu_chrome_bench_native` panicked with `PANIC: bounds_check intrinsic index=-1 len=76` inside `layout_table.simple_web_collect_table_rows + 104`.
- **Root Cause 4a:** `simple_web_html_layout_renderer_layout_engine.spl:3154` calls `simple_web_collect_table_rows(nodes, child_index, -1)` when `st.display != "table"`, and `layout_table.spl:137` indexed `child_index.first_child[table]` without checking `table < 0`.
- **Fix Staged 4a:** Added `if table < 0 or table >= child_index.first_child.len(): return SimpleWebTableRows(rows: rows, groups: groups)` in `src/lib/gc_async_mut/gpu/browser_engine/layout_table.spl`.

- **Symptom 4b (`paint_primitives.spl`):** Native `vulkan_cpu_chrome_bench_native` climbed to `81.9 GB` physical footprint inside `fb_blend_const_row_opacity` -> `_scalar_blend_const_row_opacity` -> `rt_array_push`.
- **Root Cause 4b:** Prebuilt C `rt_engine2d_blend_const_span_pct_u32` mutates `out` in place and returns `out` (`len == out.len()`), whereas the Rust interpreter returns an `n`-element span (`len == n`); checking `if span.len() != n:` forced native execution into `_scalar_blend_const_row_opacity`, and every `var out = fb` inside per-row/per-span helpers deep-cloned the entire 921,600-pixel framebuffer via `rt_array_push` on every row.
- **Fix Staged 4b:** Accepted both `span.len() == out.len()` and `span.len() == n`, and routed per-row/per-span loops in `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_primitives.spl` through private `_in_place(mut out: [u32], ...)` helpers without inner `var out = fb` clones.
