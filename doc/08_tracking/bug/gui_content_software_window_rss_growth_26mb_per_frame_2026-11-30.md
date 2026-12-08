# Software GUI content frames grow RSS ~26 MB per frame under `simple run` (2026-11-30)

**Status:** OPEN (P2), reduced 2026-12-01 twice: 27.6 -> ~20 MB/frame (#13180, sfnt), then -> ~1.1 MB/frame on every product path (retained CPU engine per window; see the last section). Pre-existing on `origin/release/1.0.0` (`ab7ac9103ea`). Measured both
before and after the retained-GUI-engine change (lane `work/gpu-w5-guiperf-20261130`); that
change does not touch the CPU path and the growth is the same on both trees. Not fixed here.

## Symptom

Rendering the same 152x84 GUI-session window repeatedly on the CPU lane grows resident memory
linearly, about 26 MB per frame, and nothing is returned:

| tree | frames | RSS frame 0 | RSS frame 49 | growth | per frame |
|---|---|---|---|---|---|
| base `ab7ac9103ea` (one-shot `gui_session_content_frame_selected`, `"software"`) | 50 | 1,031,244 kB | 2,406,264 kB | +1,343 MB | ~27 MB |
| lane (same call path for CPU) | 50 | 1,134,184 kB | 2,424,056 kB | +1,260 MB | ~26 MB |

Per-frame time stays flat (median 20 ms / 18 ms), so this is retention, not a slowdown.

For contrast, the same probe on the retained Vulkan lane grows +27 MB over 50 frames total,
and the full hosted-compositor frame (`HostCompositor.render_frame_engine2d`, software
executor, 30 frames) stays flat at ~1.41-1.48 GB. So the growth is tied to the standalone
CPU content-frame path as driven by this probe, not to every caller.

## Binary identity

Rust seed `/home/yoon/.cache/cargo-target-gpu-w4/release/simple`, sha256 prefix
`8bbad247f3b46666`, 63,259,176 bytes, built `--features vulkan,cuda`, run with
`simple run` (JIT-capable), aarch64 Linux, under
`systemd-run --user --scope -p MemoryMax=12G`.

## Reproduce

```spl
# probe_window.spl, run from the repo root:
#   PROBE_BACKEND=software PROBE_FRAMES=50 SIMPLE_LIB=$PWD/src simple run probe_window.spl
use std.sosix.time.{sosix_time_now_monotonic_ms}
use std.io_runtime.{file_read, env_get}
use common.ui.builder.{build_tree, column, row, label, button, checkbox}
use common.ui.widget.{UIEvent, UITree}
use nogc_sync_mut.ui.session.{UISession}
use os.compositor.host_wm_theme_bootstrap.{install_default_host_wm_theme}
use std.gc_async_mut.ui.gui_content_renderer.{gui_session_content_frame_selected}

fn gui_tree() -> UITree:
    build_tree(column("root", [
        label("title", "Settings"),
        row("actions", [button("ok", "OK", "accept"), button("cancel", "Cancel", "reject")]),
        checkbox("remember", "Remember me", true),
    ]))

fn rss_kb() -> i64:
    for line in file_read("/proc/self/status").split("\n"):
        if line.starts_with("VmRSS:"):
            return line.replace("VmRSS:", "").replace("kB", "").trim().to_int()
    -1

fn main():
    val _t = install_default_host_wm_theme()
    var i = 0
    while i < env_get("PROBE_FRAMES").to_int():
        var s = UISession.new(gui_tree())
        s.dispatch(UIEvent.Resize(152, 84))
        val f = gui_session_content_frame_selected(s, "1", "", 0, 0, 152, 84, i, i, [], env_get("PROBE_BACKEND"))
        print "frame={i} rss_kb={rss_kb()} {f.resolved_backend}"
        i = i + 1

main()
```

## Bisect (2026-12-01, seed `8bbad247f3b46666`, JIT, 152x84, 30 frames)

| probe (per frame) | KB/frame |
|---|---|
| `UISession` + `submit_widget_draw_ir` only | 273 |
| fresh CPU Engine2D, clear + read_pixels + shutdown | 35 |
| one-shot frame, empty scene (no text) | 862 |
| one-shot frame, one `label` | 26,137 |
| one-shot frame, settings form (bug scene) | 27,579 |
| prebuilt composition replayed on a FRESH engine per frame | 27,579 |
| prebuilt composition replayed on ONE reused engine | 509-1,034 |
| fresh engine + `select_font_identity(<GUI face>)` only | 3,275 |
| same + one `draw_text` | 8,610 |

So the growth is per ENGINE and comes from text: each fresh engine loads the
1.7 MB NotoSansMono face and its parsers kept copies of it. Root cause is the
seed JIT never freeing an array copied out of a struct field into a local that
is then passed to a call
(`2026-11-24_native_struct_array_field_read_leaks_copy.md`, 2026-12-01 section):
`parse_fvar_axes` alone retained 1,468 KB per call. The interpreter retains
none of those copies (its own growth here was not bisected).

## 2026-12-01: reduced, not fixed

`sfnt.spl` `parse_fvar_axes` and `sfnt_cmap.spl` `parse_cmap_format4/12` now
pass `font.blob` as an argument instead of binding it to a local. Measured:
`parse_fvar_axes` 1,468 -> 0 KB/call, `load_selected_font_file` 4,247 -> 140,
`validate_selected_font_asset` 2,344 -> ~0, `validate_default_glyf_font`
1,318 -> 1. The bug scene: **27,579 -> 19,519-21,097 KB/frame**. Pinned by
`test/05_perf/text/sfnt_parse_rss_spec.spl` (JIT).

What remains (~20 MB/frame) is still per engine: a fresh engine's
`select_font_identity` leaves ~2.4-2.9 MB, and drawing text more. Each engine
owns its own copy of the face and the JIT never frees an array held by a dead
struct (same design doc, stage S2). Product impact: `compositor.spl:2743` and
`_DesktopShell/shell_runtime_methods.spl:448` render every visible GUI-session
window one-shot every frame, so a long-running desktop grows by this per window
per frame. Two fixes, either closes it:

1. seed S2 (free copies passed as call arguments / held by dead structs);
2. let CPU windows use `GuiContentEngineCache` (one engine per window, measured
   ~0.5-1 MB/frame), which reverses the cache's "CPU frames retain nothing"
   contract from #13140 and needs a retained-vs-one-shot 0 px check on CPU.

## 2026-12-01: retained CPU engine per window (owner decision)

`GuiContentEngineCache.render_selected` now keeps one CPU engine per window
for "", "auto" and CPU lanes (it used to render those one-shot), and the two
direct one-shot callers use it: the SimpleOS `Compositor` (field
`gui_content_engines`, released in `destroy_window`) and the desktop shell's
`runtime_content_frames`. The hosted compositor already went through
`render_selected`.

Measured, JIT, the bug scene, 30 frames, same seed: one-shot **23,062
KB/frame** -> cache **1,096 KB/frame**; the frame checksum sum is identical on
both paths. Spec: `gui_content_retained_engine_spec` "retains one CPU engine
per software window" (red: created 0 -> green: created 1, checksum = software
oracle).

Still open: ~1.1 MB/frame (~55 MB over 50 frames) is above the acceptance
below; the residue is per-frame `UISession` + Draw IR + readback arrays under
the same JIT reclamation gap (S2).

## 2026-12-01: seed S2 measured (branch `work/seed-jit-s2-20261201`)

Seed S2 (a copy passed to a borrowing callee, and early exits, are now
released; see `2026-11-24_native_struct_array_field_read_leaks_copy.md`) was
measured on the probe above, 50 frames, growth per frame over frames 5..49,
base seed sha256 `b3286811f4c32916` against fixed seed `eeef8af92b54ff69`,
both on the tree with the sfnt parsers folded back to `val blob = font.blob`:

| path | base seed | fixed seed |
|---|---|---|
| one-shot (`gui_session_content_frame_selected`, `"software"`) | 29,638 KB/frame | 23,211 KB/frame |
| retained (`GuiContentEngineCache.render_selected`), 3 runs each | 1,521 / 1,535 / 1,629 KB/frame | 947 / 1,260 / 1,326 KB/frame |

The frame checksum sum of the retained run is identical on both seeds.

So S2 removes the font-parser copies without the library workaround, and
about a quarter of the retained path's residue. It does not close this bug:
the one-shot path still holds what a dead engine struct owns, and the retained
path still grows by about 1 MB per frame. Those are arrays held by a struct
that dies, text and nested arrays, and arrays passed to methods, which S2 does
not release (design stages S3 and S5).

## Not yet known

Which allocation is retained. The candidates are the per-frame `UISession`/widget tree, the
CPU Engine2D created and shut down each frame (`Engine2D.create_with_backend(.., "cpu")` +
`shutdown()`), and the `WmContentFrame` pixel arrays. It has not been bisected, and it has not
been checked whether the interpreter (`simple test`) shows the same growth.

## Acceptance

RSS stays flat (within a few MB) over 50 CPU content frames of the probe above.

## 2026-12-01: frame-sized arrays (branch `work/gpu-frame-memory-20261201`)

Retained Vulkan window at 1280x800 (`GuiContentEngineCache.render_selected`),
seed `db800f2d82523104`, JIT, array capacity per frame
(`heap_array_capacity_bytes`; one frame is 8,000 KB):

| | base `f47ed73a8d1` | lane |
|---|---|---|
| caller keeps every frame | 25,980 KB (3.25 frames) | 8,300 KB (the caller's frame) |
| caller releases each frame | 18,575 KB | 307 KB |

The 2.2 extra frames came from `engine2d_pixel_checksum`
(`backend.spl`): the receipt built by `engine2d_readback_with_identity`
copied every row into a fresh array and sliced every 256-pixel block, and
the JIT frees none of them. Compiled lanes now sum in one pass (the
interpreter keeps the row/block route); pinned on both lanes by
`engine2d_pixel_checksum_lanes_spec.spl`. A caller that owns a frame
releases it with `heap_release_sole_u32_array` (`sffi/host_heap.spl`);
`frame.pixels` and `readback.pixels` of a `GuiContentBackendFrame` name one
array (header pointers measured equal), so it is released once.
Spec: `test/05_perf/gui/gui_retained_vulkan_frame_memory_spec.spl` (30
frames, checkbox toggled, previous frame re-checked after the next render,
0 px, `device_readback`); also clean under `SIMPLE_ARRAY_FREE_QUARANTINE=1`.
Frame median 21-24 ms (lane) against 42-65 ms (base), alternated, 3 rounds.

Still open: no product caller releases its frame (hosted compositor,
SimpleOS compositor, desktop shell), so product windows are reduced to one
frame per frame, not bounded. The hosted compositor passes frames on to
images, nested frames and the composition, so a sole holder is not proven
there. The 307 KB per frame left is per-frame session and Draw IR work.

## 2026-12-08: one-shot font-owner reuse (`work/goal-fix-p2-open-5-20261208`)

- `src/lib/gc_async_mut/ui/gui_content_renderer.spl`: added `_gui_spare_fonts`
  (`_gui_adopt_spare_fonts`, `_gui_park_spare_fonts`, `gui_content_has_spare_font_owner`)
  so `gui_session_content_frame_on_backend` (used by `gui_session_content_frame_selected`)
  and `_gui_content_target_evict` / `gui_session_content_frame` reuse the healthy
  `Engine2DFontOwner` across one-shot CPU renders instead of rebuilding the
  `FontRenderer` face and glyph atlas on every frame.
- Verified (`--mode=interpreter`): `gui_content_oneshot_font_reuse_spec.spl` 1/1 PASS,
  `gui_content_renderer_spec.spl` 7/7 PASS.
- Status remains `OPEN`: seed JIT stages S3/S5 (~1 MB/frame residue in dead structs/session/Draw IR) and 50-frame JIT RSS probe verification remain pending.

### Update (2026-12-08 FIX-P2-COMP-DRAWIR)

- **Code changes (`src/lib/gc_async_mut/ui/gui_content_renderer.spl`):**
  - Added single-entry spare CPU `Engine2D` reuse (`_gui_spare_cpu_engine`, `_gui_spare_cpu_backend`, `_gui_cpu_engine_key`, `_gui_acquire_cpu_or_create_engine`, `_gui_park_spare_cpu_engine`, `gui_content_has_spare_cpu_engine`) across one-shot `gui_session_content_frame_on_backend` / `gui_session_content_frame_selected` calls, clearing clip/mask on reuse, replacing mismatched sizes/backends, and releasing the parked engine in `gui_content_frame_cache_clear`.
- **Verification (`SIMPLE_LIB=.../src` against Dec 5 `/home/yoon/dev/simple/bin/local/simple`):**
  - `test/01_unit/lib/gc_async_mut/ui/gui_content_software_rss_regression_spec.spl` (`--mode=interpreter`): **1 total, 1 passed, 0 failed** (`outcome=OK`).
  - `test/01_unit/lib/gc_async_mut/ui/gui_content_oneshot_font_reuse_spec.spl` (`--mode=interpreter`): **1 total, 1 passed, 0 failed** (`outcome=OK`).
  - `test/01_unit/lib/gc_async_mut/ui/gui_content_renderer_spec.spl` (`--mode=interpreter`): **7 total, 7 passed, 0 failed** (`outcome=OK`).
  - Baseline 10-frame probe on Dec 5 `bin/local/simple run` hit `[engine-demotion] reason=hybrid-interp-splice` (`frames=5 rss_delta_kb=1976 cap_delta_kb=1342` between frames 4 and 9 before timeout), leaving full 50-frame JIT `simple run` RSS verification unverified on this binary.
- **Status:** Remains `open` pending clean 50-frame JIT `simple run` RSS probe verification without hybrid-interpreter demotion.
