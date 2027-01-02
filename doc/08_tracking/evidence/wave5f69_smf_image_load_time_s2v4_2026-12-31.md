# Wave 5F-69 Evidence: Live Linux Stage-2 SMF Image Load Time and Peak RSS Verification (`smf_image_load_time_large_image_2026-12-24`)

- **Date:** 2026-12-31
- **Platform:** `linux-x86_64`
- **Branch:** `work/close-smf-image-load-time-wave5f69-20261231` (base `origin/release/1.0.0` `2eb9070835f0b41688daabac5f0091825354a4c4`)
- **Signed Stage-2 Compiler (`S2_V4`):** `/home/yoon/dev/bootstrap-stage2-tip-v4/stage2/x86_64-unknown-linux-gnu/simple` (`bf4a6ea820`, `sha256: 970cac46e3870774fe6b69be11c50df26cb298dad2046173b39dc462d5b06fe1`)
- **Signed Seed Test Runner Authority:** `/home/yoon/dev/bootstrap-stage2-tip-v4/stage3/x86_64-unknown-linux-gnu/stage2-runtime-authority/simple` (`sha256: aedfaf16ba36dc64566ed7c6222486a4a338f3fca6d843c3802259075defcc9a`)
- **Bug Closed:** `smf_image_load_time_large_image_2026-12-24` ("SMF image loader needs 1.3 s for a 3.4 MB image")

## 1. Live Diagnosis and Zero-Copy Follow-Up Optimization

Commit `7e5cb31e0e49be6669be8bbd2d6ab5694bc71882` landed four pure-Simple fast-load optimizations in `src/compiler/99.loader/smf_image_exec.spl` (direct-to-mmap linking, lazy zero-alloc symbol scanning, zero-alloc raw 24-byte relocation streaming, and fast LE pointer reads).

When built natively on `linux-x86_64` with `S2_V4` (`--runtime-bundle core-c-bootstrap`, `--release`, `--threads 1`, `SIMPLE_FILE_WORKERS=1`, `MemoryMax=6G`), the initial Stage-2 `simple_smf_run` (`sha256: 86257dff9b914400ea93941c75bcc78aad9137befba6b946800930d2b9ab08a0`) ran the 10,551,684-byte `smf_run.smf` (122 modules, 2,489 sections, 8,783 symbols, 198,299 relocations) in `0.10-0.11 s` wall time, but peak RSS reached `155,444-155,820 KiB` (~14x file size). Disassembly of `simple_smf_run` revealed two remaining native-mode bottlenecks:

1. **Redundant `rt_array_copy` deep copies of `data: [u8]`** (10 calls in `smf_image_execute_main_v1`, 16 in `_smf_image_plan_fast_v1`, 10 in `_smf_image_link_into_mapping_v1`, 1 in `SmfReaderMemory.from_data`): storing the entire SMF byte array inside `SmfReaderMemory.data` and `SmfImagePlanV1.data` caused native value semantics to deep-copy the multi-megabyte payload on struct construction, tuple/Result return, and field reads.
2. **Per-relocation `Result<i64, text>` heap allocations**: `_smf_fast_decode_sym_section` returned `Result<i64, text>` across ~360k calls (8,783 symbols + 198,299 plan relocs + ~155k link relocs).

Wave 5F-69 resolved both in `src/compiler/99.loader/smf_image_exec.spl` with zero public API changes (`version_bump_required: 0`):
- `_smf_fast_parse_header_meta(data, basis, data_len)` parses the SMF header, validates machine/section bounds, and locates the string table directly without constructing `SmfReaderMemory`.
- `_smf_image_plan_fast_core_v1(data, false)` returns `SmfImagePlanV1` with an empty `plan.data` (`[]`), and `smf_image_execute_main_v1` passes the single borrowed `data` buffer directly into `_smf_image_link_into_mapping_with_data_v1`.
- `_smf_fast_decode_sym_section_raw` returns a plain `i64` sentinel (`>= 0` section index, `-1` undefined, `< -1` out-of-range error code) with zero `Result` heap allocations on the hot path.
- `_smf_image_entry_is_relro_fast` uses 64-bit LE pointer reads when `basis != 0`.

## 2. Live Linux `x86_64` Stage-2 Measurements

Built Stage-2 `simple_smf_run`:
- **Command:** `systemd-run --user --scope -p MemoryMax=6G -- env SIMPLE_FILE_WORKERS=1 MALLOC_ARENA_MAX=2 MALLOC_TRIM_THRESHOLD_=0 SIMPLE_LIB=$PWD/src SIMPLE_NATIVE_RUNTIME_BUNDLE=core-c-bootstrap SIMPLE_NO_STUB_FALLBACK=1 $S2_V4 native-build --target x86_64-unknown-linux-gnu --backend llvm --runtime-bundle core-c-bootstrap --source src/compiler --source src/app --source src/lib --entry-closure --release --threads 1 --cache-dir build/wave5f69/smf_run_cache --entry src/app/smf_run/main.spl -o build/wave5f69/simple_smf_run`
- **Binary SHA-256:** `5e7ba804f916c788b3e9c8072f4e37c1ffeaca87268dd78a19cc3b79fed3e6da`
- **Empty process baseline (no args):** `0:00.00` wall, `3,312 KiB` (`3.23 MiB`) peak RSS.

### Benchmark Summary vs Pre-Fix Baseline

| Workload | File Size (bytes) | Modules / Sections / Symbols / Relocs | Mapped Code+RoData+Data | Exit / Output | `/usr/bin/time -v` Wall (5 runs) | Subprocess Wall Median (5 runs) | Peak RSS (KiB / MiB) | Comparison vs Baseline (`1.28 s`, `45 MB` on `3.43 MB`) |
| --- | ---: | --- | ---: | --- | --- | ---: | --- | --- |
| Pre-fix baseline (`smf_run` 117-mod) | 3,430,889 (3.27 MiB) | 117 modules | — | — | `1.28 s` (1,280 ms) | — | `45 MB` | baseline |
| `large_runnable.smf` (`use std.io_runtime`) | 7,494,282 (7.15 MiB, **2.18x**) | 83 / 1,640 / 5,952 / 141,520 | 3,535,688 B | `0` / `wave5f69-large-ok linux x86_64` | **`0:00.03` (30 ms)** all 5 runs (`0.02s` user, `0.00s` sys) | **`56.72 ms`** (`45.21-59.09 ms`) | **`21,788-22,632 KiB`** (median **`21.69 MiB`**) | **42.7x faster wall** (`0.03 s` vs `1.28 s`), **2.07x lower RSS** (`21.69 MiB` vs `45 MB`) at **2.18x file size** |
| `smf_run.smf` (`src/app/smf_run/main.spl`, recursive inner load) | 10,551,684 (10.06 MiB, **3.08x**) | 122 / 2,489 / 8,783 / 198,299 | 4,957,550 B | `1` / host-symbol guard on recursive inner load | **`0:00.08` (80 ms)** warm (`0:00.10` cold) | **`95.13 ms`** (`88.79-125.82 ms`) | **`93,008-93,472 KiB`** (`90.8-91.3 MiB`, down from `155,444 KiB`) | **16x faster wall** at **3.08x file size** (includes recursive second load of itself until `spl_host_symbol_address_v1` guard) |
| `sha.smf` (`test/fixtures/smf_image/programs/sha.spl`) | 312,811 (305 KiB) | 12 / 220 / 552 / 4,175 | 152,729 B | `0` / SHA-256 `ba7816bf...` | **`0:00.00-0:00.01`** | **`3.28 ms`** (`3.18-4.07 ms`) | **`7,744 KiB`** (`7.56 MiB`) | sub-4 ms end-to-end |

Artifact digests:
- `large_runnable.smf` `sha256: b90d6a9ea46705c7dc17f9a39cf66abe0a5024f733e592ba69f3fb4090c90e19`
- `smf_run.smf` `sha256: b1d6d35ecb1cd37909bfb043240703238c8438415493ab168836f827f48f652d`
- `sha.smf` `sha256: 68697d9efbb171281e758e9256182e50e31153c3330478fead1ad7ee6d9b3b7d`

Malformed-image native checks with `simple_smf_run`:
- Truncated `large_runnable.smf` (1000 bytes): exit `1`, `error: SMF load failed ... Invalid SMF magic: expected 'SMF\0'`
- Empty file (0 bytes): exit `1`, `error: SMF load failed ... file is missing or empty`
- Foreign architecture (AArch64 header byte on `x86_64` host): exit `1`, `error: SMF load failed ... built for another machine or system`

## 3. Unit Specification Verification

Executed sequentially under `systemd-run --user --scope -p MemoryMax=5G -- env SIMPLE_FILE_WORKERS=1 MALLOC_ARENA_MAX=2 MALLOC_TRIM_THRESHOLD_=0`:

- `test/01_unit/compiler/loader/smf_image_fast_load_spec.spl`: **14/14 PASS** (`outcome=OK declared>=14 executed=14 passed=14 failed=0 skipped=0 blocked=0 dropped=0`), including the new borrowed zero-copy `plan.data.len() == 0` bit-for-bit parity test across `x86_64` and `AArch64`.
- `test/01_unit/compiler/loader/smf_image_exec_spec.spl`: **33/33 PASS** (`outcome=OK declared>=33 executed=33 passed=33 failed=0 skipped=0 blocked=0 dropped=0`).
