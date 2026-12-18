# Seed JIT never frees array fields of dead struct temporaries (S5) (2026-12-15)

**Status:** FIXED (P2, closed 2026-12-18, verified at `06889aa5d0dc2d118c6043c4bbb4b336c4d0fca0` on `TIP_SEED_SIMPLE` interp + cranelift-jit). Layer: Rust seed JIT (`simple run`, cranelift-jit).

## Repro (`simple run` vs `--mode=interpreter`)

```spl
use std.io_runtime.{file_read, env_get}

struct Holder:
    name: text
    data: [i64]
    rows: [[i64]]

fn make_holder(i: i64) -> Holder:
    var d: [i64] = []
    var r: [[i64]] = []
    var k = 0
    while k < 4096:
        d.push(k + i)
        k = k + 1
    var j = 0
    while j < 8:
        r.push([j, i, j + i])
        j = j + 1
    Holder(name: "h{i}", data: d, rows: r)

fn rss_kb() -> i64:
    for line in file_read("/proc/self/status").split("\n"):
        if line.starts_with("VmRSS:"):
            return line.replace("VmRSS:", "").replace("kB", "").trim().to_int() ?? -1
    -1

fn main():
    val n = env_get("PROBE_FRAMES").to_int() ?? 10
    var sum: i64 = 0
    var i = 0
    val r0 = rss_kb()
    while i < n:
        val h = make_holder(i)
        sum = sum + h.data.len() + h.rows.len()
        i = i + 1
    print "iters={n} sum={sum} rss_delta_kb={rss_kb() - r0}"

main()
```

Seed sha256 prefix `54d7f96f51a6733b`, aarch64, `PROBE_FRAMES=2000`, MemoryMax=6G:

| lane | RSS delta | per iteration |
|---|---|---|
| `simple run` (JIT) | +59,204 KB | ~30 KB (the whole `data` array) |
| `simple run --mode=interpreter` | +28 KB | ~0 |

## Impact

Every per-frame struct (UI session, widget tree, Draw IR composition, frame and
readback receipts) is retained under the JIT. The remaining ~545
KB/frame of `gui_content_software_window_rss_growth_26mb_per_frame_2026-11-30` is
consistent with this (located by stage bisect, not by per-array accounting).

## Expected / fix direction

Stage S5 of `doc/05_design/compiler/jit_memory/seed_jit_array_reclamation.md`
("struct temporaries with proven array fields, including freeing the
`rt_alloc` block"); S1-S3 are implemented, S5 is not.
