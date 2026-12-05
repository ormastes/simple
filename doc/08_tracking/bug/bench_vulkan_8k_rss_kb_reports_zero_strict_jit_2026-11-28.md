# `bench_vulkan_8k_retained_damage` `rss_kb()` reports 0 under strict JIT and macOS Darwin (2026-11-28)

Status: FIXED 2026-11-29 (`P3`)

## Symptom

In `test/05_perf/graphics_2d/bench_vulkan_8k_retained_damage.spl`, `rss_kb()` printed `rss_kb=0` under `SIMPLE_JIT_STRICT=1` on Linux even while external `/usr/bin/time -v` measured `1205296` KiB (lavapipe) and `1125568` KiB (NVIDIA GB10), and also returned `0` on macOS Darwin.

## Root Cause

1. **Single-quoted raw tab literal never matched `/proc/self/status`**: in Simple, single-quoted literals `'...'` do not unescape escape sequences, so `'\t'` is a 2-character string (`\` + `t`) rather than a horizontal tab (`0x09`). Because Linux `/proc/self/status` formats the field as `VmRSS:\t 1205296 kB`, `status[i] == '\t'` evaluated to `false` (verified empirically under `SIMPLE_JIT_STRICT=1`: `direct_eq_tab=false`, `direct_eq_tab_dq=true`, `old=0` vs `new=1205296`), exiting the whitespace loop before reaching the digits and returning `0`.
2. **Non-portable / strict-JIT-fragile parsing and raw extern**: the helper used `status.find(marker)`, `status[i]` indexing, single-quoted `' '` / `'0'` / `'9'` literals, `(status[i] as i64 - '0' as i64)`, and a local `extern fn rt_file_read_text(path: text) -> text?` declaration instead of `std.io_runtime`.
3. **No macOS Darwin / non-procfs fallback**: `/proc/self/status` does not exist on macOS Darwin, so `rt_file_read_text("/proc/self/status") ?? ""` returned `""` and `rss_kb()` unconditionally returned `0`.

## Fix

Updated `test/05_perf/graphics_2d/bench_vulkan_8k_retained_damage.spl`:
- Replaced `extern fn rt_file_read_text` with `use std.io_runtime.{file_exists, file_read, process_run, getpid}` (`direct-env-runtime-guard.shs` compliant; `extern fn rt_time_now_nanos() -> i64` preserved).
- Replaced the inline parser with `digit_value(ch: text) -> i64`, `_is_rss_ws(ch: text, skip_newlines: bool) -> bool`, `_parse_decimal_after(s: text, start_idx: i64, skip_newlines: bool) -> i64`, `parse_proc_status_vmrss_kb(status: text) -> i64`, and `parse_ps_rss_kb(raw: text) -> i64` using `index_of`, `substring(i, i + 1)`, and double-quoted `" "` / `"\t"` / `"\r"` / `"\n"` / `"0"`..`"9"` (zero `'...'` literals, zero `as i64` on `text`, zero `status[i]`).
- Updated `rss_kb() -> i64` to check `file_exists("/proc/self/status")` + `file_read("/proc/self/status")` + `parse_proc_status_vmrss_kb(status)` first (returning when `> 0`), and otherwise query `getpid()` + `process_run("/bin/ps", ["-o", "rss=", "-p", "{pid}"])` + `parse_ps_rss_kb(out)` when `code == 0`.

## Regression Specs

- `test/01_unit/perf/bench_vulkan_8k_rss_kb_reproducer_spec.spl`: verifies the `'\t'` length-2 root-cause reproducer, `parse_proc_status_vmrss_kb` (including newline boundary and missing `VmRSS:`), `parse_ps_rss_kb`, and the `bench_vulkan_8k_retained_damage.spl` source contract.
- `test/01_unit/perf/bench_vulkan_8k_rss_kb_darwin_live_spec.spl`: verifies `getpid()` + `process_run("/bin/ps", ["-o", "rss=", "-p", "{pid}"])` and `live_rss_kb()` return a positive non-zero RSS in KiB on the live host.

## Verification

- `sh scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS direct-env-runtime-guard`.
- `p3-v21/simple compile test/05_perf/graphics_2d/bench_vulkan_8k_retained_damage.spl --format=smf`: `bench_vulkan_8k_retained_damage` passed parse, surface freeze, HIR lowering (0 errors), and MIR lowering (140/141 modules lowered; the single failure was pre-existing `_bitmap_text_atlas_path` in unowned `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl`).
- `SIMPLE_JIT_STRICT=1` and `--mode=interpreter` execution of all 34 parser, source-contract, and live Darwin `/bin/ps` assertions (`verify_all_assertions.spl` in scratch): 34/34 `PASS`, zero demotions, non-zero `live_rss_kb` reported (`29904` KiB strict JIT / `29968` KiB interpreter in standalone probe).
- macOS arm64 SSpec overlay verification (`2026-11-29`):
  - `test/01_unit/perf/bench_vulkan_8k_rss_kb_reproducer_spec.spl`: `4 examples, 0 failures` (`outcome=OK`).
  - `test/01_unit/perf/bench_vulkan_8k_rss_kb_darwin_live_spec.spl`: `2 examples, 0 failures` (`outcome=OK`).
