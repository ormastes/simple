# Web renderer (Engine2D auto lane) on non-Linux hosts, 2026-12-12

Todo row 870 (`doc/08_tracking/todo/todo_db.sdn`): "Web renderer (Engine2D
auto lane, software at all sizes) on non-Linux: no numbers exist."

| OS | status | binary |
|---|---|---|
| macOS 26.5 arm64 (Apple M4, 24 GB) | NOT measured: rc.76 cannot native-build the web renderer (see "macOS") | rc.76 `darwin-arm64` |
| FreeBSD x86_64 | NOT measured, see "FreeBSD" | rc.76 `freebsd-x86_64` |
| Windows x86_64 | NOT measured: needs a Windows host with `simple-bootstrap-1.0.0-rc.76-windows-x86_64.spk` (cannot run from this Mac) | - |

## Binary

Release `rc-1.0.0-rc.76` (`gh release download rc-1.0.0-rc.76`), each `.spk`
checked against its published `.sha256`:

| asset | sha256 |
|---|---|
| `simple-bootstrap-1.0.0-rc.76-darwin-arm64.spk` | `8854e8e42796e9186a66cc2f0a694ed0cc2fbaecf39e4155b713e1cc46326633` |
| `.../bin/simple-runtime` (darwin, inside the spk) | `c827c9da129943d8bedbeb65f1e45b06710163ba5f56250a564a2a67a3327666` |
| `simple-bootstrap-1.0.0-rc.76-freebsd-x86_64.spk` | `297ac9180c63f4bad53960d5624d62fb61361df2883950347116ff28dabb71d5` |
| `.../bin/simple-runtime` (freebsd, inside the spk) | `a6c83665cf67732d76af201718685fea7fdd4a80662ae721b7f0820c8e441748` |

`simple-runtime --version` prints `simple-bootstrap 1.0.0-rc.1`. It is the
bootstrap CLI: it has only `compile` and `native-build`, no `run` or `test`.
So the benchmark was native-built with the rc.76 binary against the rc.76
package's own `src/` (`SIMPLE_LIB=src`, run from the unpacked package root),
not against this checkout's `src/lib`.

## Harness

The Linux numbers row 870 refers to are
`doc/10_metrics/ui/gpu_offload/auto_lane_before_after_2026-12-01.md`, taken
with uncommitted probes. This run rebuilds the same shape: the sparse page of
`test/05_perf/browser/gpu_offload_web_perf_spec.spl` and a 120-row list page,
rendered through `simple_web_render_html_to_readback_with_engine2d_backend`
with `software` and with `auto`; one warm frame, then the median of 7 steady
frames; order A (software first); one process for all sizes. The resolved
`auto` backend and its reason come from
`simple_web_resolved_engine2d_backend_name_with_reason`. The probe is not
committed (same as the Linux probes); its text is in the appendix.

`test/05_perf/web_render_chrome/chrome_vs_simple_spec.spl`, named in the row,
asserts hard-coded sentinel records and produces no timing, so it cannot
supply numbers on any OS.

## macOS: not measured (rc.76 compiler defect)

`native-build probe/auto_lane_web_probe.spl` with the rc.76 darwin binary ran
94 min (14074 s user, 309% CPU, loaded host) and failed: no executable. The
probe imports only `simple_web_renderer`; every renderer entry (including
`test/05_perf/web_render_chrome/simple_runner.spl`) pulls in the same modules.
Backend errors (all sources tracked in the build snapshot, 22125 files;
`web_glyph_scale` is defined in
`src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_paint_primitives.spl`):

```
AOT compile error in lib.gc_async_mut.gpu.browser_engine.simple_web_html_layout_renderer_core:
  E-BACKEND-LLVM-CALL-ORIGIN: web_glyph_scale: callee lacks proven source/runtime/foreign origin
  LLVM Call destination %l55 was not emitted (fn _sparse_resolve_text_vector_metrics)
  LLVM Call destination %l6536 was not emitted (fn compute_styles_with_material)
AOT compile error in lib.gc_async_mut.gpu.browser_engine.simple_web_html_layout_renderer_layout_engine:
  E-BACKEND-LLVM-CONST-TYPE: integer constant cannot define void; use an explicit MIR Cast
  (dest=_13 const_type=i64 value=0) (fn abs_parent_cb_right_anchor_device_dx)
```

Parser errors were also logged for
`src/lib/common/ui/render_opt/retained_frame_schedule.spl:12:35`,
`retained_draw_ir_frame.spl:13:29` and one more file at `6:29`
(`unexpected token in expression: ':'`).

A three-line `print` program native-builds and runs with the same binary and
settings, so the toolchain itself works; the web renderer modules do not
compile with it.

Inference, not measured: the FreeBSD rc.76 package carries the same compiler
source and would most likely fail the same build.

Note for whoever reruns this: the Linux baseline was `simple run` under the JIT
(`SIMPLE_JIT_SPEC_ENTRY=1`); a native-built probe is AOT, so ratios against the
Linux table are not like-for-like.

## FreeBSD: not measured

Probed on this Mac (Apple M4, macOS 26.5), 2026-12-12:

- `file` reports the rc.76 FreeBSD binary as
  `ELF 64-bit LSB executable, x86-64, ... for FreeBSD 15.1`; both repo lanes
  pin FreeBSD 14.4 (`FREEBSD_VERSION="14.4"`). Whether it runs on 14.4 is
  untested.
- No amd64 base image is provisioned (`~/.simple/qemu/images/freebsd` holds
  only an arm64 checksum, no qcow2). The wrapper does not download media
  ("Admitted FreeBSD base image required; provision shared media"). The
  downloading tool, `bin/simple run src/app/test/freebsd_qemu_setup.spl
  --download --quick`, fails on the deployed macOS binary before any download:
  `unbound extern function: rt_process_run (no runtime binding)`.
- The benchmark has to be native-built inside the guest (no cross target:
  `native-build --help` has only `--profile`). On this Mac the same build ran
  94 min and failed (see "macOS"). An in-guest build under x86_64 TCG was
  not attempted.
- Any numbers from an x86_64 guest on this arm64 host would be TCG-emulated
  and not comparable to native FreeBSD.

No VM was started.

Unblock (all OSes): a release whose compiler native-builds
`simple_web_html_layout_renderer_core` / `_layout_engine`, or a full-CLI
release binary with `run`; then the probe below on a macOS host, a FreeBSD
amd64 host or KVM guest, and a Windows host.

## Host state

A separate bootstrap (`bootstrap-from-scratch.sh --full-bootstrap
--stop-after-stage2`) was running on the same host for the whole session
(load average 17-26). The data volume was at 100% (about 120 MiB free) when
this session started, which truncated the first unpack of the darwin spk. All
macOS numbers are therefore from a loaded host.

## Release findings

- `native-build` with the rc.76 darwin binary refuses to start outside a git
  checkout (`SCV-E-ADMISSION: source-inventory-root-not-git`), needs `src/app`,
  `tools/counterpart` and `examples/10_tooling/trace32_tools` (symlink targets
  of `src/app/*t32*`), and ends with
  `native-build Darwin identity admission failed: target-identity-error:
  current-tool-artifact-missing` even though the executable is written and
  runs.
- With another build on the host it refuses by default
  (`below the 12288 MiB reserve`); this run set
  `SIMPLE_BUILD_MEMORY_RESERVE_BYTES=1073741824`,
  `SIMPLE_HIR_SHARD_WORKER_KB=1048576`, `SIMPLE_MIR_SHARD_WORKER_KB=1048576`,
  `SDKROOT=$(xcrun --show-sdk-path)`, `MACOSX_DEPLOYMENT_TARGET=14.0`.

## Appendix: probe

```simple
# Todo 870 probe: web page, software vs unpinned ("auto") lane, per size.
# Same shape as doc/10_metrics/ui/gpu_offload/auto_lane_before_after_2026-12-01.md:
# sparse page of gpu_offload_web_perf_spec.spl + 120-row list page, 1 warm frame,
# median of 7 steady frames, order A (software first).
use std.gc_async_mut.gpu.browser_engine.simple_web_renderer.{
    simple_web_resolved_engine2d_backend_name_with_reason,
    simple_web_render_html_to_readback_with_engine2d_backend
}
use std.io_runtime.{time_now_unix_micros, env_get}

fn sparse_html() -> text:
    "<html><body style=\"margin:8px;background:#f4f6fb;font-family:sans-serif\">" +
        "<h1 style=\"color:#1d4ed8\">GPU offload</h1>" +
        "<p>Software and device lanes render the same page.</p>" +
        "<div style=\"background:#10b981;width:120px;height:24px;border-radius:6px\"></div>" +
        "<ul><li>alpha</li><li>beta</li></ul>" +
        "<button>Apply</button></body></html>"

fn list_html() -> text:
    var s = "<html><body style=\"margin:8px;background:#ffffff;font-family:sans-serif\"><ul>"
    var i = 0
    while i < 120:
        s = s + "<li>row " + i.to_text() + "</li>"
        i = i + 1
    s + "</ul></body></html>"

fn median_ms(v: [i64]) -> text:
    var a = v
    var i = 1
    while i < a.len():
        var j = i
        while j > 0 and a[j - 1] > a[j]:
            val t = a[j]
            a[j] = a[j - 1]
            a[j - 1] = t
            j = j - 1
        i = i + 1
    val us = a[a.len() / 2]
    (us / 1000).to_text() + "." + ((us % 1000) / 100).to_text()

fn lane(html: text, w: i32, h: i32, backend: text) -> text:
    val first0 = time_now_unix_micros()
    val warm = simple_web_render_html_to_readback_with_engine2d_backend(html, w, h, backend)
    val first_us = time_now_unix_micros() - first0
    var samples: [i64] = []
    var k = 0
    while k < 7:
        val t0 = time_now_unix_micros()
        val _f = simple_web_render_html_to_readback_with_engine2d_backend(html, w, h, backend)
        samples.push(time_now_unix_micros() - t0)
        k = k + 1
    var nonbg = 0
    if warm.pixels.len() > 0:
        val bg = warm.pixels[0]
        for p in warm.pixels:
            if p != bg:
                nonbg = nonbg + 1
    "first_ms=" + (first_us / 1000).to_text() + " steady_median_ms=" + median_ms(samples) +
        " pixels=" + warm.pixels.len().to_text() + " nonbg=" + nonbg.to_text()

fn main() -> i64:
    var sizes = [(320, 200), (1280, 720), (1920, 1080), (3840, 2160)]
    val only = env_get("PROBE_MAX_W")
    for size in sizes:
        val (w, h) = size
        if only != "" and w > only.to_i64():
            continue
        val (rn, rr) = simple_web_resolved_engine2d_backend_name_with_reason(w, h, "auto")
        print "[probe] " + w.to_text() + "x" + h.to_text() + " auto_resolves=" + rn + " reason=\"" + rr + "\""
        print "[probe] " + w.to_text() + "x" + h.to_text() + " sparse software " + lane(sparse_html(), w, h, "software")
        print "[probe] " + w.to_text() + "x" + h.to_text() + " sparse auto " + lane(sparse_html(), w, h, "auto")
        print "[probe] " + w.to_text() + "x" + h.to_text() + " list software " + lane(list_html(), w, h, "software")
        print "[probe] " + w.to_text() + "x" + h.to_text() + " list auto " + lane(list_html(), w, h, "auto")
    0
```
