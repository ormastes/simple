# `SIMPLE_EXTREME_PUBLIC_API` Flip Readiness & AC-8 API Surface Baseline Audit

**Date:** 2026-12-06  
**Branch / Base Commit:** `release/1.0.0` (Wave 1 baseline `1ea823e4349`; Wave 2 Lane C remediation on `c6c5d45db59`; Wave 3 Lane A G3 cache-identity parity on `0644d43c9b3`)  
**Requirements:** `REQ-PROD-007` (`doc/02_requirements/feature/simple_1_0_production_readiness.md`), `REQ-EAPI-001`–`REQ-EAPI-009` (`doc/02_requirements/feature/extreme_typing_traceability.md`), AC-8 (`doc/08_tracking/api_surface/README.md`)  
**Executable System Specs:** `test/03_system/compiler/robustness_cached_admission_parity_spec.spl`, `test/03_system/compiler/extreme_public_api_e3_progress_spec.spl`, `test/03_system/compiler/e4_cache_identity_api_guard_spec.spl`  
**Verdict:** **HOLD (Not Ready to Flip Default to `deny` at `robust`)** — Opt-in enforcement (`SIMPLE_EXTREME_PUBLIC_API=1` + `SIMPLE_SAFETY_PROFILE=robust`) and fresh-vs-cached admission refusal parity are active and verified. Wave 2 Lane C closed **G2** (disposition summary exhaustiveness at `moderate` -> `"advisory"`) and **G4** (AC-8 guard parser repair, baseline/arch-hash reconciliation, and quarantine clearance) and completed **G1 Batch 1** (privatizing all 4 non-workaround file-internal `_`-prefixed `pub fn` helpers in `src/lib/`). Wave 3 Lane A closed **G3** (E4 cache-identity & cached-SMF admission parity: `compile_options_hash_compute` now binds optional `api_publication_policy` and `driver_types.spl` passes `extreme_public_api_effective_profile_summary_v1()`, separating cache keys across `warn_only`, `deny`, and `off` flips while both `driver_api_interpret.spl` and `driver_orchestration.spl` refuse cached admission under active `deny`). Flipping the unset default from `warn_only` to `deny` remains honestly **HOLD** on full **G1** E3 stdlib migration (13,764 remaining bare-builtin `pub fn`s across `src/lib/`).

---

## 1. Current Enforcement & Fresh-vs-Cached Admission State

The named rule `extreme_public_api` is activated through `src/compiler/00.common/api_publication_activation_v1.spl` and evaluated once at phase-5 dispatch by `guard_api_publication_v1` (`src/compiler/80.driver/driver_api_publication_guard_v1.spl`, called from `src/compiler/80.driver/driver_orchestration.spl:637`).

| `SIMPLE_EXTREME_PUBLIC_API` | `SIMPLE_SAFETY_PROFILE` | `active_v1()` | `warn_only_v1()` | Effective Disposition | `denies_cached_admission_v1()` | Fresh vs. Cached Parity |
|---|---|---|---|---|---|---|
| `1` | `robust` / `critical` / `verified` | `true` | `false` | `deny` | `true` | Fresh compile denies violating/unknown roots; cached SMF (`driver_api_interpret.spl:52`) and native no-op (`driver_orchestration.spl:288`) admission are both refused so full compile evaluates fresh facts. |
| unset (temporary default) | `robust` | `true` | `true` | `warn_only` | `false` | One summary warning per exporter module (or full diagnostics with `SIMPLE_EXTREME_PUBLIC_API_VERBOSE=1`); cached admission permitted. |
| `0` | `robust` | `false` | `false` | `off` | `false` | Rule inert (`rule-inactive`); cached admission permitted. |
| `1` | `strict` | `true` | `false` | `warn` | `false` | Non-denying profile; emits warnings without failing compile or refusing cache. |

Separately, `src/compiler/80.driver/driver_pipeline_passes.spl:22-28` preserves mandatory ownership/borrow enforcement for admitted strict no-GC modules: when `self.ctx.options.no_borrow_check` is set alongside `self.ctx.nogc_ownership_required`, `borrow_check()` records `NOGC-POLICY-002: --no-borrow-check cannot disable mandatory ownership checking for admitted strict no-GC modules` and returns `false`.

### Code-Inspection Finding in `api_publication_activation_v1.spl` — CLOSED (Wave 2 Lane C)
Wave 1 identified that `src/compiler/00.common/api_publication_activation_v1.spl:51-54` matched `api_publication_disposition_v1(profile_name)` against `ApiPublicationDispositionV1.Off` instead of `ApiPublicationDispositionV1.Advisory`. Wave 2 Lane C updated the arm to `case ApiPublicationDispositionV1.Advisory: "advisory"` and added unit (`test/01_unit/compiler/driver/api_publication_guard_v1_spec.spl`) and subprocess-isolated system (`test/03_system/compiler/extreme_public_api_e3_progress_spec.spl`) coverage verifying `moderate` + `SIMPLE_EXTREME_PUBLIC_API=1` produces `profile=moderate flag=1 disposition=advisory denies_cached_admission=false`.

---

## 2. Audit of the AC-8 "303-Symbol" API Surface Baseline (`doc/08_tracking/api_surface/`)

### 2.1 Documented Claim vs. Actual `baseline.sdn`
`doc/08_tracking/api_surface/README.md` describes `baseline.sdn` as **303 symbols across 11 module files** covering 9 `SNAPSHOT_ROOTS`. Direct inspection of `doc/08_tracking/api_surface/baseline.sdn` shows:

- **Actual module blocks:** **10** (not 11)
- **Actual `symbol =` entries:** **300** (not 303), of which **298** are unique per-module (`parse_status` and `status_to_string` each appear twice under `src/lib/nogc_sync_mut/database/__init__.spl`)
- **Malformed entries baked into `baseline.sdn`:** **17** (broken multi-line `export use ...` fragments, unexpanded `.*` globs, and a docstring comment)
- **Docstring false positives baked into `baseline.sdn`:** **6** (`Bar`, `Foo`, `baz`, `foo`, `foo.Bar`, `foo.Baz   (dotted re-exports — keep as-is)` scraped from `api_surface_snapshot.spl`'s own `_parse_export_line` docstring)
- **Underscore-prefixed internal names exported in `baseline.sdn`:** **27** (`src/app/cli/__init__.spl`: 14, `query_rich_common.spl`: 7, `query_rich.spl`: 6)

| Baseline Module (`baseline.sdn`) | Baseline Entries | Unique | Malformed / Glob | `_`-Prefixed | Live `release/1.0.0` Delta (`-rem / +add`) | Bare-Builtin Direct Fns in File |
|---|---:|---:|---:|---:|---|---|
| `src/app/cli/api_surface_snapshot.spl` | 13 | 13 | 1 (+5 docstring) | 0 | unchanged (13) | 9 / 10 fns (0 `@allow`) |
| `src/app/cli/dispatch.spl` | 7 | 7 | 0 | 0 | `-0 / +1` | 8 / 9 fns (0 `@allow`) |
| `src/app/cli/__init__.spl` | 63 | 63 | 0 | 14 | `-0 / +3` | 0 direct (re-export facade) |
| `src/app/cli/main.spl` | 5 | 5 | 4 | 0 | `-2 / +47` | 5 / 5 fns (0 `@allow`) |
| `src/app/cli/query_rich_common.spl` | 8 | 8 | 0 | 7 | `-0 / +17` | 23 / 27 fns (1 `@allow`) |
| `src/app/cli/query_rich.spl` | 23 | 23 | 10 | 6 | unchanged (23) | 0 direct (re-export facade) |
| `src/app/cli/query_visibility.spl` | 2 | 2 | 2 | 0 | `-2 / +80` | 0 direct (re-export facade) |
| `src/lib/nogc_sync_mut/http/limits.spl` | 9 | 9 | 0 | 0 | `-9 / +1` (multi-line `export use`) | 0 direct (delegates to `std.common.net.http_core`) |
| `src/lib/nogc_sync_mut/http/path_security.spl` | 7 | 7 | 0 | 0 | `-7 / +1` (multi-line `export use`) | 0 direct (delegates to `std.common.net.http_core`) |
| `src/lib/nogc_sync_mut/database/__init__.spl` | 163 | 161 | 0 | 0 | `-2 / +4` | 0 direct (re-export facade) |
| **Total** | **300** | **298** | **17** | **27** | **8 of 10 modules drifted** | **45 / 51 direct fns** |

### 2.2 Live `scripts/check/check-api-arch-guard.shs` Failures & Drift
Executing `sh scripts/check/check-api-arch-guard.shs` on `release/1.0.0` currently **fails with exit code 1 during Step 1** before emitting any symbol diff:

1. **Trailing-comma `set -eu` abort:** `src/app/cli/bootstrap_surface_inspection_route_v1.spl` contains a multi-line export line ending in a comma (`export bootstrap_shard_child_active, bootstrap_coordinator_needs_authority_v1,`). Splitting on `,` produces an empty `clean_name`, causing `[ -n "$clean_name" ] && printf ...` to exit `1` under `set -eu` and abort snapshot generation silently.
2. **Unreconciled module growth in `SNAPSHOT_ROOTS`:** Simulating the same line scan without the abort yields **42 modules and 614 symbol lines** (32 new `export`-bearing files added since baseline capture across `src/app/cli`, `src/lib/nogc_sync_mut/database`, and `src/lib/nogc_sync_mut/http`).
3. **Multi-line `export use` breakage:** `src/lib/nogc_sync_mut/http/limits.spl` and `path_security.spl` were refactored to multi-line `export use std.common.net.http_core.{ ... }`, causing the single-line `^export ` grep to drop all 16 real symbols and record `use std.common.net.http_core.{`.
4. **Zero-coverage `SNAPSHOT_ROOTS`:** 6 of the 9 configured roots contribute **0 entries** to both `baseline.sdn` and the live scan (`src/lib/nogc_sync_mut/simple_db_if`, `src/os/services/nvfs`, `src/os/services/nvfs/core`, `src/os/services/nvfs/driver`, `src/os/services/nvfs/posix`, `src/os/kernel/net`) because their `maxdepth 1` `.spl` files contain `pub fn` declarations without `^export ` lines.
5. **Arch-doc SHA-256 drift:** `doc/08_tracking/api_surface/arch_doc_hashes.txt` matches on `mcp_performance_regression_enforcement.md` and `perf_opt_design.md`, but has drifted on `doc/04_architecture/compiler/00_compiler_architecture.md` (baseline `5529bc70c9a8...` vs. current `ff6666d034e5...`).
6. **Quarantined specs:** `doc/08_tracking/api_surface/quarantine.md` still records 3 pre-existing E0410 `std.http_server.*` specs (`rate_limit_spec.spl`, `request_validation_spec.spl`, `security_headers_spec.spl`).

---

## 3. Exact Overlap & Gap Between AC-8 Surface Guard and `extreme_public_api`

### 3.1 Structural Overlap vs. Responsibility Gap

| Dimension | AC-8 API Surface Guard (`doc/08_tracking/api_surface/`) | `extreme_public_api` (`REQ-EAPI-001`–`006`) | Gap to Close Before Flip |
|---|---|---|---|
| **Purpose** | Regression diff of exported symbol *names* across perf-umbrella roots | Semantic ban on bare builtin types (`bool`, `text`, `char`, integers, floats, scalars) on effective public APIs at `robust+` | AC-8 detects renames/removals; it cannot validate type safety or measure E3 migration completion. |
| **Extraction Authority** | Shell/Simple line grep over `^export ` (`maxdepth 1`) | Compiler-owned HIR/semantic `PublicSurfaceGraph`, `api_export_closure_facts_v1`, and `TypeExposureWalker` (`src/compiler/35.semantics/lint/semantic_api/`) | AC-8 misses `pub fn` without `export`, breaks on multi-line `export use`, and scrapes docstrings; `extreme_public_api` requires semantic closure. |
| **Stdlib Coverage** | Only **3 files** in `src/lib/` (`http/limits.spl`, `http/path_security.spl`, `database/__init__.spl`) = **179 baseline entries** in 1 runtime family (`nogc_sync_mut`) | All effective public exports across `src/lib/**` (5 runtime families + domain packages) and user/compiler packages | **99.97% of `src/lib/` files** (10,218 of 10,221 `.spl` files) are outside AC-8's baseline. |
| **Type & Container Recursion** | None (name-only) | Recurses through transparent aliases, `Option`/`Result`/arrays/tuples/unions/callbacks, public fields, constructors, getters, traits, and generated macro/AOP/postmono exports | Name presence in `baseline.sdn` tells nothing about bare-builtin exposure in signatures or transitive re-exports. |
| **Allowlist / Exemptions** | Manual `--update-baseline` | No legacy `@allow(primitive_api)` or pure-math waiver at `robust+` (`REQ-EAPI-003`) | Existing **4,286 `@allow(primitive_api)`** annotations in `src/` (**2,253** in `src/lib/`) do not unblock `extreme_public_api`. |

### 3.2 Measured `src/lib/` Bare-Builtin Public Signature Footprint (E3 Migration Gap)
A static inventory of `pub fn` declarations across `src/lib/` on `release/1.0.0` (`1ea823e4349`) shows the exact scale of the E3 stdlib migration blocking the default flip:

| `src/lib/` Tree | `.spl` Files | Files with `export` | `export` Lines | `pub fn` Count | `pub fn` with Bare Builtins | Bare-Builtin Share |
|---|---:|---:|---:|---:|---:|---:|
| `src/lib/nogc_sync_mut` | 2,879 | 822 | 6,261 | 6,048 | 5,159 | 85.3% |
| `src/lib/common` | 1,688 | 565 | 2,897 | 5,326 | 4,553 | 85.5% |
| `src/lib/gc_async_mut` | 1,664 | 1,045 | 2,983 | 2,245 | 1,970 | 87.8% |
| `src/lib/nogc_async_mut` | 2,037 | 1,051 | 3,883 | 1,753 | 1,275 | 72.7% |
| `src/lib/nogc_async_mut_noalloc` | 188 | 54 | 399 | 83 | 73 | 88.0% |
| Other `src/lib/*` packages (`editor`, `scv`, `hardware`, `skia`, `sys`, `blink`, `nogc_async_immut`, etc.) | 1,765 | 1,270 | 2,759 | 895 | 755 | 84.4% |
| **Total `src/lib/`** | **10,221** | **4,807** | **19,182** | **16,350** | **13,785** | **84.3%** |

*Note:* This syntactic count covers `pub fn` signatures directly declaring bare builtin types (`bool`, `text`, `char`, `i8..i64`, `u8..u64`, `f32`, `f64`, `int`, `float`, `str`); it is a **lower bound** because semantic `TypeExposureWalker` (`REQ-EAPI-002`/`004`) also traverses transparent type aliases, public struct fields, enum payloads, traits, globals, and re-exported non-`pub` items through `__init__.spl` facades.

Flipping `SIMPLE_EXTREME_PUBLIC_API` unset default to `deny` at `robust` today would immediately reject virtually every hosted application importing `std.common`, `std.nogc_sync_mut`, `std.gc_async_mut`, `std.nogc_async_mut`, or `std.nogc_async_mut_noalloc` — as well as the self-hosted CLI (`src/app/cli` itself has 437 `pub fn`s across 143 top-level files).

---

## 4. Wave 2 Lane C Remediation Progress (Before / After Metrics)

| Metric / Blocker | Wave 1 Baseline (`1ea823e4349`) | Pre-Batch Head (`c6c5d45db59`) | After Wave 2 Lane C | Delta (Batch) | Status |
|---|---:|---:|---:|---:|---|
| `api_publication_activation_v1.spl` `Advisory` arm | broken (`Off`) | broken (`Off`) | `Advisory -> "advisory"` | fixed | **CLOSED (G2)** |
| `check-api-arch-guard.shs` live execution | FAIL (exit 1, ~106s) | FAIL (exit 1, ~106s) | **PASS (exit 0, ~0.46s)** | GREEN (~220x faster) | **CLOSED (G4)** |
| `baseline.sdn` module blocks | 10 (drifted, 32 missing) | 10 (drifted) | **41** (reconciled) | +31 reconciled | **CLOSED (G4)** |
| `baseline.sdn` symbol entries (unique per module) | 300 (298 unique) | 300 (298 unique) | **639 (639 unique)** | +341 unique | **CLOSED (G4)** |
| `baseline.sdn` malformed / glob entries | 17 | 17 | **0** | -17 | **CLOSED (G4)** |
| `baseline.sdn` docstring false positives | 6 | 6 | **0** | -6 | **CLOSED (G4)** |
| `baseline.sdn` duplicate per-module entries | 2 | 2 | **0** | -2 | **CLOSED (G4)** |
| `http/limits.spl` + `path_security.spl` symbols captured | 0 live (16 dropped) | 0 live (16 dropped) | **16** (9 + 7 recovered) | +16 | **CLOSED (G4)** |
| `arch_doc_hashes.txt` mismatches | 1 (`00_compiler_architecture.md`) | 1 | **0** | -1 | **CLOSED (G4)** |
| `quarantine.md` active quarantined specs | 3 (`std.http_server.*`) | 3 | **0** (all 3 pass check & 26/26 test) | -3 | **CLOSED (G4)** |
| `src/lib/` total `pub fn` declarations | 16,350 | 16,240 | **16,236** | -4 (-114 vs W1) | **IN PROGRESS (G1)** |
| `src/lib/` bare-builtin `pub fn` declarations | 13,785 (84.3%) | 13,767 (84.8%) | **13,764 (84.8%)** | -3 (-21 vs W1) | **IN PROGRESS (G1)** |
| `src/lib/` underscore-prefixed `pub fn _*` | — | 98 (4 non-workaround file-only) | **94 (0 non-workaround file-only)** | -4 | **Batch 1 DONE (G1)** |
| `compile_options_hash_compute` & `driver_types.spl` API policy binding | unbound | unbound | **bound (`api-publication-policy-v1`)** | distinct hashes across `warn_only`/`deny`/`off` | **CLOSED (G3)** |

### Post-Batch `src/lib/` Bare-Builtin Inventory (2026-12-06)

| `src/lib/` Tree | `.spl` Files | Files with `export` | `export` Lines | `pub fn` Count | `pub fn` with Bare Builtins | Bare-Builtin Share |
|---|---:|---:|---:|---:|---:|---:|
| `src/lib/nogc_sync_mut` | 2,879 | 823 | 6,262 | 6,057 | 5,188 | 85.7% |
| `src/lib/common` | 1,688 | 565 | 2,897 | 5,322 | 4,561 | 85.7% |
| `src/lib/gc_async_mut` | 1,664 | 1,045 | 2,983 | 2,249 | 1,976 | 87.9% |
| `src/lib/nogc_async_mut` | 2,037 | 1,051 | 3,883 | 1,634 | 1,211 | 74.1% |
| `src/lib/nogc_async_mut_noalloc` | 188 | 54 | 399 | 77 | 71 | 92.2% |
| Other `src/lib/*` packages | 1,790 | 1,288 | 2,814 | 897 | 757 | 84.4% |
| **Total `src/lib/`** | **10,246** | **4,826** | **19,238** | **16,236** | **13,764** | **84.8%** |

**G1 Batch 1 Privatized File-Internal Helpers (100% backward-compatible, 0 external callers):**
- `src/lib/common/compress/utilities.spl`: `pub fn _validate_options` -> `fn _validate_options` (removed bare `u8` exposure)
- `src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_core_selectors.spl`: `pub fn _has_top_level_double_colon` -> `fn _has_top_level_double_colon` (removed bare `text`/`bool` exposure and obsolete `# @allow(primitive_api)` comment)
- `src/lib/gc_async_mut/gpu/browser_engine/script/event_api.spl`: `pub fn _event_with_page_payload` -> `fn _event_with_page_payload` and `pub fn _event_execute_page_action` -> `fn _event_execute_page_action` (removed bare `text` exposure)

*(Remaining 3 file-only `pub fn _*` in `src/lib/` — `platform/host_io.spl:_host_occupancy_worker` and `async_host/runtime.spl:_host_run_publish`/`_host_run_result_publish` — are explicitly documented cross-module thread/lambda-visibility callbacks and preserved intact.)*

---

## 5. Required Exit Gates Before Flipping `SIMPLE_EXTREME_PUBLIC_API` Default to `deny` at `robust`

| Gate | Status | Blocker / Remaining Work | Concrete Exit Criterion |
|---|---|---|---|
| **G1 · E3 Stdlib Migration** | **IN PROGRESS (Batch 1 done)** | 13,764 bare-builtin `pub fn`s remain across `src/lib/` (84.8%) plus legacy `@allow(primitive_api)` markers that do not waive `extreme_public_api` | Migrate exported hosted-SDK stdlib entrypoints (or isolate raw FFI/primitive helpers behind private modules + typed `newunit`/domain facades per `REQ-EAPI-007`) and verify a representative hosted app + self-hosted check compiles cleanly with `SIMPLE_EXTREME_PUBLIC_API=1 SIMPLE_SAFETY_PROFILE=robust`. |
| **G2 · Disposition Summary Exhaustiveness** | **CLOSED (2026-12-06)** | Fixed in `src/compiler/00.common/api_publication_activation_v1.spl` (`ApiPublicationDispositionV1.Advisory -> "advisory"`); covered by unit and SPipe tests | Keep `api_publication_guard_v1_spec.spl` and `extreme_public_api_e3_progress_spec.spl` green. |
| **G3 · E4 Multi-Engine & Policy-Bound Cache Parity** | **CLOSED (2026-12-06)** | `compile_options_hash_compute` (`src/compiler/80.driver/cache/compile_options_hash.spl`) binds optional `api_publication_policy` (`api-publication-policy-v1`, preserving default unconfigured baseline compatibility) and `compute_options_hash` (`src/compiler/80.driver/driver_types.spl`) supplies `extreme_public_api_effective_profile_summary_v1()`; both cached SMF (`driver_api_interpret.spl:52`) and native no-op (`driver_orchestration.spl:288`) refuse cached admission whenever `extreme_public_api_denies_cached_admission_v1()` is `true`; verified by `test/03_system/compiler/e4_cache_identity_api_guard_spec.spl` and `test/03_system/compiler/robustness_cached_admission_parity_spec.spl` | Keep `e4_cache_identity_api_guard_spec.spl`, `robustness_cached_admission_parity_spec.spl`, and `compile_options_hash_spec.spl` green. |
| **G4 · AC-8 Guard Repair & Baseline Reconciliation** | **CLOSED (2026-12-06)** | Repaired `check-api-arch-guard.shs` (single-pass POSIX `awk`, ~0.46s) and `api_surface_snapshot.spl`; refreshed `baseline.sdn` (41 modules, 639 unique symbols, 0 malformed, 0 docstring false positives, 0 duplicates) + `arch_doc_hashes.txt`; cleared all 3 `quarantine.md` `std.http_server.*` specs. *(Note: the 6 `SNAPSHOT_ROOTS` without `export` statements remain tracked for compiler-owned `PublicSurfaceGraph` expansion.)* | Keep `sh scripts/check/check-api-arch-guard.shs` GREEN (`api_arch_guard_ok=true`) and `api_surface_snapshot_spec.spl` green. |
| **G5 · Gate 2 Parity Regression Protection** | **PASS (Ongoing)** | Fresh vs. cached enforcement parity and strict no-GC borrow protection must never regress | Keep `test/03_system/compiler/robustness_cached_admission_parity_spec.spl`, `test/03_system/compiler/e4_cache_identity_api_guard_spec.spl`, `test/03_system/compiler/extreme_public_api_e3_progress_spec.spl`, and `test/01_unit/compiler/driver/api_publication_guard_v1_spec.spl` green on both interpreter and self-hosted native runners, including `NOGC-POLICY-002` in `driver_pipeline_passes.spl`. |
