# Software GUI content frames grow RSS ~26 MB per frame under `simple run` (2026-11-30)

**Status:** OPEN (P1). Pre-existing on `origin/release/1.0.0` (`ab7ac9103ea`). Measured both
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

## Not yet known

Which allocation is retained. The candidates are the per-frame `UISession`/widget tree, the
CPU Engine2D created and shut down each frame (`Engine2D.create_with_backend(.., "cpu")` +
`shutdown()`), and the `WmContentFrame` pixel arrays. It has not been bisected, and it has not
been checked whether the interpreter (`simple test`) shows the same growth.

## Acceptance

RSS stays flat (within a few MB) over 50 CPU content frames of the probe above.
