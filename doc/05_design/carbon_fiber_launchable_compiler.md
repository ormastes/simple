# Detail Design: Carbon Fiber-Launchable Compiler + CPU/IO/Wait Profiler & Fibers-Per-Process Sizer

**Date:** 2026-12-08  
**Status:** Active  
**Branch:** `work/carbon-fiber-compiler-20261208` (`release/1.0.0`)  
**Module:** `src/app/buildrunner/compiler_fiber_launcher_v1.spl`

---

## 1. Constants & Resolution Modes

```text
DEFAULT_COMPILER_FIBERS_PER_PROCESS_V1 : i64 = 2
COMPILER_FIBERS_ENV_V1                 : text = "SIMPLE_COMPILER_FIBERS"
COMPILER_FIBERS_FLAG_PREFIX_V1         : text = "--fibers-per-process="

FIBER_SIZE_MODE_DEFAULT_V1  : text = "default"
FIBER_SIZE_MODE_EXPLICIT_V1 : text = "explicit"
FIBER_SIZE_MODE_AUTO_V1     : text = "auto"
```

### Mode Precedence & Validation (`resolve_fibers_per_process_v1`)
1. **Flag overrides env:** If `--fibers-per-process=<val>` is provided (non-empty), parse `<val>`; otherwise read `SIMPLE_COMPILER_FIBERS` (if passed or via `app.io.env_ops.env_get`).
2. **`default` mode (empty or `"default"`):**
   - Returns `resolved_fibers = 2` (`DEFAULT_COMPILER_FIBERS_PER_PROCESS_V1`), `mode = "default"`, `reason_code = "conservative-default-2"`, `io_fibers = recommendation.io_fibers`, `ok = true`.
3. **`auto` mode (`"auto"`):**
   - Invokes `compute_optimal_fibers_per_process_v1(sizer_input)` using `cores`, `avail_ram_bytes`, `per_fiber_peak_bytes`, `cpu_us`, `io_us`, `wait_us`.
   - Returns `mode = "auto"`, `resolved_fibers = rec.compile_fibers`, `ram_clamped = rec.ram_clamped`, `reason_code = rec.reason_code`.
4. **`explicit` mode (any other string):**
   - Parses base-10 integer strictly (rejects non-digit/empty/negative strings or `N <= 0` -> fails closed with `ok = false`, `resolved_fibers = 0`, `error = "invalid explicit fibers_per_process: ..."`).
   - When `clamp_explicit_to_ram == true` and `avail_ram_bytes > 0` and `per_fiber_peak_bytes > 0`:
     computes `mem_cap = max(1, (avail_ram_bytes - reserve_ram_bytes) / per_fiber_peak_bytes)`; if `N > mem_cap`, clamps `resolved_fibers = mem_cap`, sets `ram_clamped = true`, and records `reason_code = "explicit-ram-clamped"`. Otherwise `resolved_fibers = N`, `ram_clamped = false`, `reason_code = "explicit-user-value"`.

---

## 2. Core Data Structures

### 2.1 `CompilerFiberProfileV1`
Tracks per-fiber or aggregated build CPU vs. File-I/O vs. Wait vs. Arena memory telemetry:
- `unit_id: text` (or `"aggregate"` on launcher summary)
- `fiber_id: i64`
- `stage: text` (`"all"` for unit summary or stage name)
- `cpu_us: i64`
- `file_io_us: i64`
- `wait_us: i64`
- `wall_us: i64` (`cpu_us + file_io_us + wait_us` or measured wall span)
- `arena_peak_bytes: i64`
- `io_wait_milli_ratio: i64` (`((file_io_us + wait_us) * 1000) / max(cpu_us, 1)`)

### 2.2 `FiberSizerInputV1`
- `cores: i64` (`>= 1` required by validation; `<= 0` clamped or rejected in strict validate)
- `avail_ram_bytes: i64` (`RAM_process`)
- `reserve_ram_bytes: i64` (`RAM_reserve`, default `0` if caller passes net available RAM)
- `per_fiber_peak_bytes: i64` (`arena_peak_per_fiber`)
- `cpu_us: i64`
- `io_us: i64` (`file_io_us`)
- `wait_us: i64`

### 2.3 `FiberSizerRecommendationV1`
- `ok: bool`
- `mode: text` (`"default"` | `"explicit"` | `"auto"`)
- `requested_fibers: i64` (`0` for `default`/`auto`, `N` for `explicit`)
- `resolved_fibers: i64` (`compile_fibers` for `auto`, `2` for `default`, `N` or clamped `N` for `explicit`)
- `compile_fibers: i64` (`N_compile_fibers`)
- `io_fibers: i64` (`N_io_fibers`)
- `cpu_target_fibers: i64` (`ceil(C * (1 + r_io))` uncapped)
- `cpu_cap_fibers: i64` (`2 * C`)
- `mem_cap_fibers: i64` (`floor((RAM_process - RAM_reserve) / arena_peak_per_fiber)`)
- `io_wait_milli_ratio: i64` (`r_io * 1000`)
- `ram_clamped: bool`
- `reason_code: text`
- `error: text`

### 2.4 `CompilerFiberContextV1` & `CompilerFiberLauncherV1`
- `CompilerFiberContextV1`: `fiber_id: i64`, `unit_id: text`, `source_path: text`, `arena_budget_bytes: i64`, `arena_peak_bytes: i64`, `transient_scope_paused: bool`, `parse_ctx_isolated: bool`.
- `CompilerFiberLaunchResultV1`:
  - `ok: bool`
  - `recommendation: FiberSizerRecommendationV1`
  - `unit_subprocess_spawns: i64` (**always `0`** for in-process multi-fiber compile)
  - `active_fiber_peak: i64`
  - `fibers_launched: i64`
  - `units_compiled: i64`
  - `artifacts: [CompilerServiceArtifactV1]` (deterministically sorted)
  - `diagnostics: [CompilerServiceDiagnosticV1]` (deterministically sorted)
  - `unit_profiles: [CompilerFiberProfileV1]` (deterministically sorted by `unit_id`)
  - `aggregate_profile: CompilerFiberProfileV1`
  - `sdn_receipt: text`
  - `error: text`

---

## 3. Exact `compute_optimal_fibers_per_process_v1` Clamping Rules

Given `input: FiberSizerInputV1`:
1. Validate `cores >= 1`, `per_fiber_peak_bytes >= 0`, `avail_ram_bytes >= 0`, `reserve_ram_bytes >= 0`, `cpu_us >= 0`, `io_us >= 0`, `wait_us >= 0` (fail closed on negative values or `cores <= 0`).
2. Compute `net_ram = max(0, input.avail_ram_bytes - input.reserve_ram_bytes)`.
3. Compute `io_plus_wait = input.io_us + input.wait_us`.
   - If `input.cpu_us > 0`:
     - `io_wait_milli_ratio = (io_plus_wait * 1000) / input.cpu_us`
     - `cpu_target = ((input.cores * (input.cpu_us + io_plus_wait)) + input.cpu_us - 1) / input.cpu_us` (exact integer `ceil(C * (1 + r_io))`)
   - Else (`input.cpu_us == 0`):
     - If `io_plus_wait > 0`: `io_wait_milli_ratio = 2000`, `cpu_target = input.cores * 2`
     - Else: `io_wait_milli_ratio = 0`, `cpu_target = input.cores`
4. Compute `cpu_cap = input.cores * 2`.
5. Compute `cpu_bound = min(cpu_target, cpu_cap)`.
6. Compute `mem_cap`:
   - If `input.avail_ram_bytes > 0` and `input.per_fiber_peak_bytes > 0`:
     `mem_cap = net_ram / input.per_fiber_peak_bytes`
     If `mem_cap == 0`: `ram_clamped = true`, `compile_fibers = 1`, `reason_code = "ram-floor-1"`
     Else if `mem_cap < cpu_bound`: `ram_clamped = true`, `compile_fibers = mem_cap`, `reason_code = "ram-clamped"`
     Else: `ram_clamped = false`, `compile_fibers = cpu_bound` (`"io-bounded"` if `cpu_target < cpu_cap` else `"cpu-2x-capped"`)
   - Else (RAM limit unspecified): `mem_cap = cpu_cap`, `ram_clamped = false`, `compile_fibers = cpu_bound`.
7. Compute `io_fibers`:
   - `2 * cores` if `io_wait_milli_ratio < 250`
   - `3 * cores` if `250 <= io_wait_milli_ratio < 1000`
   - `4 * cores` if `io_wait_milli_ratio >= 1000`

---

## 4. SDN Profile Receipt Schema (`simple-compiler-fiber-launch-v1`)

SDN is the default structured format:

```sdn
schema: "simple-compiler-fiber-launch-v1"
mode: "auto"
resolved_fibers: 4
compile_fibers: 4
io_fibers: 8
ram_clamped: false
reason_code: "ram-clamped"
unit_subprocess_spawns: 0
fibers_launched: 4
active_fiber_peak: 4
units_compiled: 4
cpu_us_total: 120000
file_io_us_total: 35000
wait_us_total: 461000
wall_us_total: 616000
arena_peak_bytes: 536870912
io_wait_milli_ratio: 4133
```

Followed by an SDN table `unit_profiles |unit_id, fiber_id, cpu_us, file_io_us, wait_us, arena_peak_bytes|` sorted deterministically by `unit_id`.