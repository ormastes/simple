# P3a: compiling one engine2d SPIR-V blob module peaks at 11 to more than 30 GiB RSS

- **Date:** 2026-11-30
- **Status:** open (measured; cause not located)
- **Area:** native codegen / native-cache step for modules that are mostly constant `u32` arrays
- **Producer:** P3a `build/phase3-a/simple`, sha256 `480241e1fa8d…` (dynlib), built from `be698e8279c`
- **Source:** `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan_*spirv*.spl` at `be698e8279c`

## Measurement

Each module compiled alone by P3a on the positional per-file route
(`native-build <file> --profile=prod --release --strip --mode one-binary`),
in its own cgroup with `MemoryMax=30G MemorySwapMax=0`. Peak is the maximum
resident set size reported by `time -v` (KiB), shown here in GiB (KiB / 1048576).

| Module | Source | Object | Peak RSS | Wall | Result |
|---|---|---|---|---|---|
| `backend_vulkan_shadow_rect_spirv` | 62 KB | 0.69 MB | 11.4 GiB | 96 s | object stored |
| `backend_vulkan_affine_coverage_spirv` | 76 KB | 0.88 MB | 18.1 GiB | 110 s | object stored |
| `backend_vulkan_font_spirv` | 113 KB | 1.28 MB | 19.7 GiB | 124 s | object stored |
| `backend_vulkan_spirv_raster_blobs` | 225 KB | 2.55 MB | 28.4 GiB | 171 s | object stored |
| `backend_vulkan_gradient_layer_spirv` | 107 KB | — | over 30 GiB | 56 s | cgroup OOM, no object |
| `backend_vulkan_glass_material_spirv` | 140 KB | — | over 30 GiB | 65 s | cgroup OOM (twice), no object |

Where a peak was measured it is 135 to 255 MB of peak RSS per KB of source
(`peak_rss_kb` from `time -v` is KiB, so peak bytes = KiB x 1024; source
bytes from `stat`; MB = 10^6 B, KB = 10^3 B): shadow_rect 198, affine_coverage
255, font 187, spirv_raster_blobs 135. Per MB of object it is 11 to 21 GiB. It is not a function of source size alone: the 225 KB
module fit under the 30G (GiB) cap and the 107 KB one did not.

For scale, `engine2d.engine` (266 KB of ordinary code) peaked at 3.7 GiB on the
same route.

## How it was found

In the full-CLI build (P4 run 7) the MIR shard worker sat at 49.6 GB for ten
staged batches and then grew by 32 GB in about 13 seconds at the start of the
native-cache step of the batch that contained
`backend_vulkan_glass_material_spirv`, and was killed at an 80G cgroup cap
(`p4_single_mir_worker_over_60gb_2026-11-30.md`, § "Second failure mode").
The 2026-11-29 worker died at the same log position.

## Impact

One of these modules in a staged batch can take a 50 GB worker past an 80 GB
cap, and a worker death loses its whole share
(`mir_shard_ledger_seals_finished_claims_as_crash_on_worker_death_2026-11-30.md`).
The P4 lane steps over the six modules with `SIMPLE_ICE_SKIP_MODULES` and
compiles them by hand.

## Not yet known

- Which step holds the memory (MIR constant-array lowering, the native-cache
  key computation, or LLVM IR construction). The pool log places the growth at
  `phase=native_cache state=running ... current=pending`, before any
  `[codegen]` line.
- The peaks of the two modules that exceeded 30 GiB; they are queued under a
  60G cap.
- Whether a compiler built from release behaves the same.

## Evidence

Lane `/home/yoon/dev/p4-lane-20261130`: `handcompile/results.txt`,
`handcompile/<label>/run.log` and `<label>.time`, `hc_run.sh`, `hc_batch.sh`;
kernel log 2026-11-30 15:39:47, 15:40:26 and 15:46:52 (`Memory cgroup out of
memory`, anon-rss 29.96 GB).

## Addendum 2026-12-24: the same peak on macOS, in the hosted window manager build

- **Host:** Apple M4, 24 GB, macOS 26.5
- **Compiler:** Stage 2 binary, sha256 `26ae7c85553bcc40766d384fa94b85d40357914dfb3b0c420f2111dbfd2a8734`
- **Source:** `e476f608be1` plus 5 uncommitted lines in `src/os/hosted/hosted_entry.spl`
- **Command:** `/usr/bin/time -l simple native-build --source src/os/hosted/hosted_entry.spl --entry src/os/hosted/hosted_entry.spl --entry-closure --strip --backend=llvm --threads 2 --mode dynload ...` (1,112 modules)
- **Largest single process:** 14,458,191,872 bytes (13.5 GiB)
- **Wall time:** 11,821 s. The build failed for unrelated source errors.

Highest `rss_mib` values printed by `[codegen]`:

| Batch, by its last module | rss_mib | Seconds |
|---|---|---|
| `backend_vulkan_shadow_rect_spirv` | 12746 | 68 |
| `backend_vulkan_rect_batch_spirv` | 12229 | 99 |
| `lib.gc_async_mut.io.mod_stub` | 12070 | 1 |
| `lib.nogc_sync_mut.io.vulkan_sffi` | 12030 | 0 |
| `lib.nogc_sync_mut.text_layout.text_line_break` | 9405 | 17 |

How to read this:

- Codegen ran in the worker process itself (`concurrency=1 (serial lane in this
  process ...)`), up to 8 modules per batch. The line names only the last module
  of a batch, so it does not prove which module caused the peak.
  `shadow_rect` alone peaked at 11.4 GiB in the table above. `rect_batch` has not
  been measured alone.
- The worker held 3.6 to 4.0 GB (`resident_kib`) before each of the two SPIR-V
  batches, and `mod_stub` and `vulkan_sffi` show about 12 GB after 0 to 1 second.
  That suggests memory from earlier modules is kept, but it was not traced.
- None of the 10 engine2d SPIR-V modules in this build failed, including
  `gradient_layer` and `glass_material`, which exceeded 30 GiB on Linux. Why the
  peak is lower here is not known.

Not checked: each module alone on macOS, swap use at the peak, and which step
holds the memory.

## 2026-12-30: fix in source, peak not yet measured again

The literals of these modules no longer become three MIR instructions for each
byte. See the dated section of
`p3_llvm_large_u8_array_literal_60gb_vm_2026_11_29.md`. The table above has to be
measured again with a compiler that contains the change.
