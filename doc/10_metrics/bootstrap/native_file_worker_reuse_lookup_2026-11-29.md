# Native file-worker reuse lookup, 2026-11-29

This microbenchmark measures PERF-08 in the [performance recovery plan](../../05_design/compiler/perf/compiler_bootstrap_build_runner_performance_recovery.md). It compares the legacy per-claim file read and scan with one manifest load and indexed lookups. Both paths run in a single native binary.

| Input | Value |
|---|---|
| Measured source revision | `68d59e18d5a54a0ff0f65ced7e5eefeaf1ff085f` |
| Reviewed release follow-up | [PR #12699](https://github.com/ormastes/simple/pull/12699) |
| Producer | Admitted Stage 2, `simple-bootstrap 1.0.0-rc.1`, source pin `38cb1016a31f` |
| Producer SHA-256 | `c7c151462a203bc700d3793c65e917b6df0119efa54a058dccf486c3707b05a0` |
| Host and backend | Shared Linux AArch64 host, LLVM, hosted C runtime bundle |
| Fixture SHA-256 | `184935a002a4104ef9c08ded1f794b4afe97fe5318cb279c8137431d7758980e` |
| Output CSV SHA-256 | `2a80a6fd8c9150ac7f955eebb5616fe9d1e15922e933f03465ee1d11b65f881e` |

Each sample looks up every row and checks the sum of the function counts. Five samples at each size alternate which implementation runs first. Indexed timing includes the load and index construction. The fixture uses empty object paths so it measures manifest work with no object existence checks. The monotonic clock has millisecond resolution.

| Rows | Legacy median (min–max) | Indexed median (min–max) | Result checksum |
|---:|---:|---:|---:|
| 250 | 72 ms (56–79) | 1 ms (1–1) | 31,125 |
| 500 | 281 ms (271–310) | 2 ms (2–3) | 124,750 |
| 1,000 | 1,049 ms (1,042–1,185) | 5 ms (5–5) | 499,500 |

A separate native correctness probe compared all 1,000 rows, including first-match handling for a duplicate path. It also checked missing paths and objects, malformed rows, and reuse after truncation. Its `openat` trace showed two manifest read opens for the indexed load and two per legacy lookup. Indexed lookups after truncation opened the manifest zero times.

The hosted C runtime hashes dictionary keys. Simple core scans dictionary entries and can retain quadratic lookup work even with a single file read. The measurements cover the hosted lookup workload. Full-bootstrap timing remains to be measured.

## Reproduce

Use an isolated checkout of the measured revision, an admitted AArch64 Stage 2 producer and its hosted C runtime capsule. Save the fixture below as `reuse_bench.spl` under a fresh scratch directory. Set `producer`, `runtime` and `scratch` to absolute paths. Run the build from the checkout root.

```sh
mkdir -p "$scratch/cache" "$scratch/tmp"
env SIMPLE_BINARY="$producer" SIMPLE_PROJECT_ROOT="$PWD" SIMPLE_LIB="$PWD/src" \
    SIMPLE_RUNTIME_PATH="$runtime" SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap \
    SIMPLE_NATIVE_BUILD_CACHE_DIR="$scratch/cache" \
    SIMPLE_FRONTEND_CACHE_DIR="$scratch/cache/frontend" \
    SIMPLE_HIR_CACHE_DIR="$scratch/cache/hir" TMPDIR="$scratch/tmp" \
    "$producer" native-build --target aarch64-unknown-linux-gnu --backend llvm \
    --runtime-bundle core-c-bootstrap --runtime-path "$runtime" --mode one-binary \
    --threads 1 --cache-dir "$scratch/cache" "$scratch/reuse_bench.spl" \
    -o "$scratch/reuse_bench"
(cd "$scratch" && ./reuse_bench > reuse_bench.csv)
```

```simple
use compiler.driver.driver_build.native_file_worker_reuse_v1.{file_worker_reuse_load_v1, file_worker_reuse_lookup_index_v1, file_worker_inc_reuse_lookup_v1}
use std.io_runtime.{file_write, time_now_monotonic_ms}

fn scan_reuse(paths: [text]) -> i64:
    var sum = 0
    for path in paths:
        val row = file_worker_inc_reuse_lookup_v1("benchmark.tsv", path) ?? return -1
        sum = sum + row.functions
    sum

fn indexed_reuse(paths: [text]) -> i64:
    val rows = file_worker_reuse_load_v1("benchmark.tsv")
    var sum = 0
    for path in paths:
        val row = file_worker_reuse_lookup_index_v1(rows, path) ?? return -1
        sum = sum + row.functions
    sum

fn main() -> i64:
    print("rows,repeat,indexed_ms,legacy_ms,sum")
    for n in [250, 500, 1000]:
        var lines: [text] = []
        var paths: [text] = []
        for i in 0..n:
            val path = "source{i}.spl"
            paths.push(path)
            lines.push("{path}\t\t{i}\t0\tcapsule\n")
        file_write("benchmark.tsv", lines.join(""))
        val expected = (n * (n - 1)) / 2
        for sample in 0..5:
            var start = time_now_monotonic_ms()
            var a = 0
            var b = 0
            var indexed_ms = 0
            var legacy_ms = 0
            if sample % 2 == 0:
                a = indexed_reuse(paths)
                indexed_ms = time_now_monotonic_ms() - start
                start = time_now_monotonic_ms()
                b = scan_reuse(paths)
                legacy_ms = time_now_monotonic_ms() - start
            else:
                b = scan_reuse(paths)
                legacy_ms = time_now_monotonic_ms() - start
                start = time_now_monotonic_ms()
                a = indexed_reuse(paths)
                indexed_ms = time_now_monotonic_ms() - start
            if a != expected or b != expected:
                return 1
            print("{n},{sample},{indexed_ms},{legacy_ms},{a}")
    0
```
