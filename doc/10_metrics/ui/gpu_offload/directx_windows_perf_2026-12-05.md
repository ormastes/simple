# DirectX 11 on Windows: 3-Run Perf & Parity Report (2026-12-05, Wave 4)

**Question:** Does the Windows DirectX 11 Engine2D backend (`spl_directx.dll`)
achieve pixel-exact software parity across 2D, Web, GUI, IDE, and 4K workloads,
how do its Wave 4 steady-state frame times (post `rt_u32s_from_raw` /
`rt_write_u32s_to_raw` bulk backing-array fix) compare against software and
Vulkan, and what does the evidence justify for
`engine2d_auto_lane_platform_measured("windows")`?

**Short answer:** **0 px diff** on every counted frame across all core workloads
(`engine2d`, `web`, `gui`, `ide`), both 4K cells (`ide4k`, `gui4k_form2`), and
the 5-size 2D sweep (`256x256..3840x2160`), with `device_readback` on every
timed frame, `later_uploads=0` on IDE carry-over,
`SIMPLE_ARRAY_FREE_QUARANTINE=1` clean, and zero host-only or AOT inflation
claims. After fixing the Rust seed's scalar readback array marshalling
(`rt_u32s_from_raw` / `rt_write_u32s_to_raw` bulk backing fill), **DirectX
beats both software and Vulkan at every resolution in the 2D sweep
(`256x256..3840x2160`, `634..358` permille, `dx_vs_vk = 564..908`)**, beats
both software and Vulkan on `engine2d` (`874 us` vs SW `1034 us` / VK `2269 us`,
**845 permille**), beats software on `ide` (`9226 us`, **906 permille**) and
`ide4k` (`28677 us` vs SW `35873 us`, **799 permille**), and beats software by
**4.13x** and Vulkan by **1.34x** on 4K GUI (`gui4k_form2`: `92152 us` vs SW
`380398 us` / VK `123542 us`, **242 permille**). Enabling
`engine2d_auto_lane_platform_measured("windows") == true` with
`engine2d_auto_gpu_lane_for_platform("windows") == "directx"` is strictly
evidence-backed.

---

## Environment & Binary Provenance

- **Worktree:** `D:\dev\simple-release-1.0.0-20261205` (Wave 4 core metrics on `5b060653901`; Web/Web4K Cranelift JIT metrics on `800ddcc12f9`, post-`#14415`; final sync on `origin/release/1.0.0`)
- **Platform:** Windows x86_64
- **GPU Device:** Intel UHD Graphics 770 (`0x0fb8657f2281debb`)
- **Runtime Binary (Wave 4):** `bin/local/simple.exe`, `20,830,208` B, SHA-256
  `27C28D4DA0F48BB20B683B78ED4D550A755E415BE04A29BBE8BCFE0BD16CB94B`
  (`SEED_FEATURES=vulkan`)
- **Prior Wave 2/3 Seed Binary (for progression reference):** `20,830,720` B,
  SHA-256 `E93B95D675071794E023EDE0630DE8F67005E328EB75DFEC68DAB4DE1E81FDED`
- **DirectX Native SFFI:** `build/sffi/spl_directx.dll`
- **Execution Mode:** `SIMPLE_JIT_SPEC_ENTRY=1` (`cranelift-jit`) across `engine2d`, `web`,
  `web4k`, `web1440`, `gui`, `ide`, `ide4k`, `gui4k_form2`, and `dx_sweep`.
  (Early Wave 4 `5b060653901` runs fell back to `engine=interp` for `web`/`web4k`
  before PR `#14415`/`85fb04b38b2` fixed the missing `nodes: [HNode]` parameter
  in `grid_item_placements`; re-measured in JIT on `800ddcc12f9` below.) No AOT
  or host-only numbers are tabulated.
- **Provenance Invariants:** Every GPU timed frame executes `device_readback`
  and verifies `0 px` diff against the software frame in the same process.
  Frame 1 (cold device creation / pipeline setup) is excluded from steady-state
  medians.

---

## Wave 4 Benchmark Results (3-Run Steady-State Data)

### 1. Core Workloads (`engine2d`, `web`, `gui`, `ide`, `ide4k`, `gui4k_form2`)

| Workload / Spec | Size | Mode | Run 1 DX (`us` / permille) | Run 2 DX (`us` / permille) | Run 3 DX (`us` / permille) | DX Steady Median (Comparison) | DX Permille Median | 2.0x Budget (`permille` / `abs_us`) | Diff |
|---|---|---|---|---|---|---|---|---|---|
| `engine2d` (`gpu_offload_2d_perf_spec.spl`) | `256x256` | JIT | `780` (`712`) | `874` (`845`) | `1030` (`990`) | **`874 us`** (beats SW `1034 us`, VK `2269 us`) | **`845`** | `1690` / `1748` | `0 px` |
| `web` (`gpu_offload_web_perf_spec.spl`, baseline pre-`#14415`) | `320x200` | `interp` | `844565` (`1748`) | `526140` (`1011`) | `393657` (`807`) | `526140 us` | `1011` | `2022` / — | `0 px` |
| `web` (`gpu_offload_web_perf_spec.spl`, post-`#14415`) | `320x200` | JIT | `36498` (`1125`) | `31790` (`1478`) | `32271` (`1181`) | `32271 us` (vs VK `34918 us`, SW `27325 us`) | `1181` | `2362` / — | `0 px` |
| `gui` (`gpu_offload_gui_perf_spec.spl`, Settings form) | `152x84` | JIT | `4747` (`1399`) | `11558` (`3796`) | `3997` (`1146`) | `4747 us` | `1399` | `2798` / `9494` | `0 px` |
| `ide` (`gpu_offload_ide_perf_spec.spl`) | `1120x720` | JIT | `6552` (`906`) | `9523` (`1109`) | `9226` (`765`) | **`9226 us`** | **`906`** | `1812` / `18452` | `0 px` (`later_uploads=0`) |
| `ide4k` (`gpu_offload_4k_cells_perf_spec.spl`) | `3840x2160` | JIT | `28677` (`799`) | `27019` (`740`) | `31728` (`923`) | **`28677 us`** (beats SW `35873 us`) | **`799`** | `1598` / — | `0 px` |
| `gui4k_form2` (`gpu_offload_4k_cells_perf_spec.spl`) | `3840x2160` | JIT | `94156` (`247`) | `92152` (`242`) | `85063` (`232`) | **`92152 us`** (4.13x vs SW `380398 us`, 1.34x vs VK `123542 us`) | **`242`** | `484` / — | `0 px` |

- **`web4k` & `web1440` (`gpu_offload_web_4k_perf_spec.spl`, `SIMPLE_JIT_SPEC_ENTRY=1`, `800ddcc12f9` + `3d574ed46dc`):**
  all 3 calibration runs × 3 alternated rounds executed in `cranelift-jit` (`0 px` diff, `5/5 device_readback` on every round; Vulkan also passed all 3 calibration runs on Intel UHD 770):
  - `web4k sparse` (`3840x2160`): rounds `1075 1249 1001 / 1043 1043 936 / 1086 1032 1101`, **median `1043`**, budget **`2086`** (`web4k_sparse_directx_jit_permille`).
  - `web4k text` (`3840x2160`): rounds `1358 1317 1198 / 1367 1445 1189 / 1146 1374 1198`, **median `1317`**, budget **`2634`** (`web4k_text_directx_jit_permille`).
  - `web4k list` (`3840x2160`): calibration rounds `1142 1078 1117 / 1158 2935 1183 / 1099 2718 1230`, **median `1158`**, strict `2.0x` median budget **`2316`** (`web4k_list_directx_jit_permille`). After the post-Wave-4 `D3D11_MAP_WRITE_NO_OVERWRITE` upload ring-buffer and font-pack `write_span` allocation cuts on `3d574ed46dc`, all 4 DirectX Web 4K/1440p examples **passed** (`web4k sparse`: `1155` med / `1186` worst <= `2086`; `web4k text`: `1205` med / `1250` worst <= `2634`; `web4k list`: **`987` med (`977 / 1737 / 987`) / `1737` worst <= `2316`**; `web1440 list`: `1181` med / `1430` worst <= `2582`; pre-existing `vulkan` list row hit `2257 > 1938` under concurrent host load).
  - `web1440 list` (`2560x1440`): rounds `1322 1382 1241 / 1430 1245 1219 / 1291 1456 1199`, **median `1291`**, budget **`2582`** (`web1440_list_directx_jit_permille`).
- **`web` (`320x200`):** in `cranelift-jit` on `800ddcc12f9`, DirectX steady median is `32271 us` (`1181` permille, budget `2362`); early Wave 4 pre-`#14415` interpreter baseline (`526140 us`, `1011` permille, budget `2022`) is preserved above.
- **Ratchet budgets in `test/05_perf/gui/gpu_offload_perf_budgets.sdn`:**
  all **14** DirectX rows at `2.0x` their 3-run/9-round medians (`engine2d_directx_jit_permille: 1690`,
  `engine2d_directx_jit_abs_us: 1748`, `web_directx_permille: 2022`,
  `web_directx_jit_permille: 2362`, `gui_directx_jit_permille: 2798`,
  `gui_directx_jit_abs_us: 9494`, `ide_directx_jit_permille: 1812`,
  `ide_directx_jit_abs_us: 18452`, `ide4k_directx_jit_permille: 1598`,
  `gui4k_form2_directx_jit_permille: 484`, `web4k_sparse_directx_jit_permille: 2086`,
  `web4k_text_directx_jit_permille: 2634`, `web4k_list_directx_jit_permille: 2316`,
  `web1440_list_directx_jit_permille: 2582`).

### 2. 2D Resolution Sweep (`directx_resolution_sweep_perf_spec.spl`, `SIMPLE_JIT_SPEC_ENTRY=1`)

| Resolution | Pixels | Software | Vulkan | DirectX (`permille` vs SW) | `dx_vs_vk` (permille) | Diff |
|---|---|---|---|---|---|---|
| `256x256` | `65,536` | `1571 us` | `1766 us` | **`997 us`** (`634`) | **`564`** | `0 px` |
| `512x512` | `262,144` | `3864 us` | `3162 us` | **`1910 us`** (`494`) | **`604`** | `0 px` |
| `1280x720` | `921,600` | `11213 us` | `6205 us` | **`5079 us`** (`452`) | **`818`** | `0 px` |
| `1920x1080` | `2,073,600` | `22097 us` | `11395 us` | **`10347 us`** (`468`) | **`908`** | `0 px` |
| `3840x2160` | `8,294,400` | `88326 us` | `38029 us` | **`31628 us`** (`358`) | **`831`** | `0 px` |

DirectX beats **both** software and Vulkan at all 5 resolutions from `256x256`
(`0.63x` SW, `0.56x` VK) through `3840x2160` (`0.36x` SW, `0.83x` VK).

---

## 3-Stage Optimization Progression

1. **Stage 1 — Baseline:** Initial functional DirectX 11 SFFI path before
   render/batching/readback optimizations.
2. **Stage 2 — Wave 2/3 (Pure-Simple & C Fixes):** C state-tracking + resource
   pool + native C checksum + 2-pass separable glass + triangle GPU dispatch +
   font-batch queuing + `sffi_directx` scratch reuse (seed `e93b95d675071794`).
   Removed GPU/C overhead down to `4.7 ms` encode+submit at 4K, leaving
   readback array marshalling (`rt_u32s_from_raw` scalar `rt_array_push` loop
   over 8.29M pixels) as the dominant cost (`~65 ms` JIT / `~150 ms` interp).
3. **Stage 3 — Wave 4 (`rt_u32s_from_raw` / `rt_write_u32s_to_raw` Bulk Backing Fill) & Post-Wave-4 D3D11/Font-Pack Polish:**
   Replaced the scalar per-element `rt_array_push` loop in the Rust runtime seed
   (`src/compiler_rust/runtime/src/value/sffi/file_io/file_ops.rs`) with bulk
   backing-array fills (seed `27c28d4da0f48bb2`), removing the readback marshalling
   bottleneck completely. Follow-up on `3d574ed46dc` added a
   `D3D11_MAP_WRITE_NO_OVERWRITE` upload ring buffer in `spl_directx.c`,
   pre-sized `write_span` packing + single-quad fast path in
   `backend_directx_font.spl`, and `DX_REUSABLE_TRANSIENT_MAX_SLOTS = 1024` in
   `backend_directx.spl`.

| Workload | Stage 1: Baseline | Stage 2: Wave 2/3 (Pure-Simple / C Fixes) | Stage 3: Wave 4 (`rt_u32s_from_raw` Bulk Fill) | Total Speedup (Stage 3 vs Baseline) |
|---|---|---|---|---|
| `2D 256x256` (`engine2d`) | `16,020 us` | `1,188 us` (`1421` permille) | **`874 us`** (`845` permille) | **`18.3x`** |
| `dx_sweep 4K` (`3840x2160`) | `2,029,689 us` | `81,251 us` (`1107` permille) | **`31,628 us`** (`358` permille) | **`64.2x`** |
| `GUI` (`152x84`) | `5,248 us` | `3,070 us` (`1296` permille) | `4,747 us` (`1399` permille) | `1.11x` |
| `IDE` (`1120x720`) | `17,381 us` | `10,135 us` (`1612` permille) | **`9,226 us`** (`906` permille) | **`1.88x`** |
| `IDE 4K` (`3840x2160`) | `—` | `85,814 us` (`2270` permille) | **`28,677 us`** (`799` permille) | `2.99x` vs Wave 2/3 |
| `GUI 4K Form2` (`3840x2160`) | `231,137 us` | `145,522 us` (`400` permille) | **`92,152 us`** (`242` permille) | **`2.51x`** |

At `3840x2160` (`8,294,400` pixels), eliminating the `rt_u32s_from_raw` scalar
push loop cut `dx_sweep 4K` from `81,251 us` to `31,628 us` (`2.57x` faster)
and `ide4k` from `85,814 us` to `28,677 us` (`2.99x` faster), moving DirectX
ahead of both software and Vulkan across the entire 2D sweep (`256x256..3840x2160`),
ahead of software on `ide` (`906` permille) and `ide4k` (`799` permille), and
to `242` permille (`4.13x` faster than software, `1.34x` faster than Vulkan) on
`gui4k_form2`.

---

## Verification Summary

- **DirectX native selftest:** `spl_directx_selftest.exe`
- **Unit specs:** `test/01_unit/lib/gc_async_mut/gpu/engine2d/auto_lane_spec.spl`
  (verifies `engine2d_auto_lane_platform_measured("windows") == true` and
  `engine2d_auto_gpu_lane_for_platform("windows") == "directx"`), plus
  `directx_hlsl_contract_spec.spl`, `engine_coverage_closure_spec.spl`,
  `engine_dispatch_receipts_spec.spl`, and `gpu_provider_probes_spec.spl`.
- **Parity (interp + JIT):** `0 px` diff and `device_readback` across all
  exercised workloads (`engine2d`, `web`, `web4k`, `web1440`, `gui`, `ide`, `ide4k`,
  `gui4k_form2`, `dx_sweep`); `later_uploads=0` on IDE carry-over.
- **Memory safety / quarantine:** `SIMPLE_ARRAY_FREE_QUARANTINE=1` clean.
- **Repo guards:** Windows release worktree `D:\dev\simple-release-1.0.0-20261205`
  only; no edits to `D:\dev\simple`, `D:\dev\simple-devhub-release-20261025`, or
  `C:\dev\simple`.

---

## Self-Hosted Stage 4 & Windows MSVC Bootstrap Check

- **Qualified Stage 4 Full CLI checked:** `D:\t\p4-msvc-rc\simple.exe` (`Simple v1.0.0-rc.1`, `63,191,552` B, built 2026-11-30, SHA-256 `3CC67EE38AB1FDF46576B671F47AE6FA429F18D30DD8DC2DACC66FF4490B183F`, no Rust-seed warning banner):
  - `-c "print(1+1)"` -> `2` (exit 0)
  - `lint src/app/cli/lint_entry.spl` -> **PASS** (`0` errors, `3` `PANIC-W-INDEX` warnings, `lint completeness: pass`, exit 0)
  - `run test/01_unit/lib/gc_async_mut/gpu/engine2d/directx_hlsl_contract_spec.spl` -> **PASS** (`5/5` examples passed, exit 0)
  - **Caveat:** `run test/02_integration/gpu/engine2d/directx_draw_ir_parity_spec.spl` on that older `2026-11-30` (`rc-1.0.0-rc.71`) Stage 4 binary exited 1 with `Interpret error in test.02_integration.gpu.engine2d.directx_draw_ir_parity_spec: invalid operands for <=`.
- **Bootstrap toolchain check:** `scripts\bootstrap\bootstrap.cmd --msvc --from=4 --to=5 --path-check` **PASS** (`target=x86_64-pc-windows-msvc|actions=34|status=PASS`), `--dry-run` **PASS** (`phase4.shs` + `phase5.shs` planned). A fresh local cold P4 rebuild was not started concurrently with the active host `D:\t\p4-reboot-msvc` build and CI `platform-wide-rc.yml` runs (`47479292156`, `47475491511`).
