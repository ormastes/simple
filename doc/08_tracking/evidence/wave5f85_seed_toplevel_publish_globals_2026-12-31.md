# Wave 5F85 Evidence: Seed Interpreter Top-Level Call-Entry Global Publish O(1) Fix (2026-12-31)

- **Bug ID:** `seed_per_call_env_rebuild_o_globals_regression_2026-08-21`
- **Branch:** `work/perf-seed-toplevel-publish-globals-wave5f85-20261231`
- **Base commit:** `62dfbb0925` (`origin/release/1.0.0`)
- **Host / environment:** `linux-x86_64`
- **Before seed binary:** `/home/yoon/dev/simple/bin/local/simple` (SHA-256 `ce16b73b857f02443b63caf7b4c96ea62c346f1f28e536a907b05ecbe4ba32a1`, built from `15d84798375d50be23a904e96259a18b2387fc53`)
- **Rebuilt release seed binary:** `src/compiler_rust/target/release/simple` (SHA-256 `e34c677be26e446d2a754c9e8dd564276a171a2261cf404bcceccef8d0cc7006`, built via `cargo build --release --bin simple` under `MemoryMax=8G`, `CARGO_BUILD_JOBS=2`)

## Root Cause

1. Module top-level frames (`evaluate_module_items` in `interpreter_eval.rs` and `evaluation_helpers.rs`) execute with `env.scope() == None` and an empty `env.global_bindings` map (except when explicit lazy-import bindings are installed). Every top-level `var` / `val` / `const` / `static` declaration and top-level assignment already syncs directly into `MODULE_GLOBALS` and `MODULE_GLOBALS_BY_OWNER` (`record_flattened_global`, `record_owned_global`, `sync_module_global_write` -> `sync_flat_global`).
2. However, `env.insert(...)` also recorded every initialized top-level name in `dirty_names` and `nonlocal_overlay`. On every call out of the top-level frame, `publish_and_repoint` called `publish_live_bound_globals` (which walked all of `dirty_names U refreshed_globals`), `drop_published_globals` (which returned immediately because `scope` was `None`), and `mark_published_globals_refreshed` (which walked all of `dirty_names U refreshed_globals` again). Because `global_binding(name)` returned `None` for every initialized top-level name, none of them were ever published or drained, so every call rescanned all `N` module globals (`PUBLISH_GLOBALS_SCANNED = 82,000,000` over 20,000 calls at `n = 4096`, `PUBLISHED = 0`).
3. Additionally, inside scoped function frames (`scope == Some(...)`), walking `dirty_names U refreshed_globals` without intersecting `nonlocal_overlay` caused frames with many local writes and zero non-local overlay writes to scan every dirty local per call (re-introducing PERF-7 width scaling).

## Fix Summary

- `src/compiler_rust/compiler/src/value.rs`:
  - Added zero-allocation `PublishCandidateIter`, `CowEnv::bound_publish_candidate_entries`, `CowEnv::bound_publish_candidate_len`, and `CowEnv::has_bound_publish_candidates`.
  - Intersected candidate iteration with `nonlocal_overlay`, `(dirty_names U refreshed_globals)`, and (when `self.scope.is_none()`) `self.global_bindings`, always driving iteration from the smallest set.
  - Updated `CowEnv::publish_candidate_entries` / `publish_candidate_len` to intersect `nonlocal_overlay` with `(dirty_names U refreshed_globals)` so scoped frames with only local writes scan 0 entries.
  - Updated `CowEnv::drop_published_globals` and `CowEnv::mark_published_globals_refreshed` to fast-path on empty candidate sets, and updated `CowEnv::refreshed_global_entries` to iterate `refreshed_globals` instead of the full `overlay`.
- `src/compiler_rust/compiler/src/interpreter_call/core/function_exec.rs`:
  - Switched `publish_live_bound_globals`, `refresh_live_bound_globals`, and `sync_live_bound_globals` to `bound_publish_candidate_entries` / `bound_publish_candidate_len`.
  - Guarded `publish_before_block_clone` on `has_bound_publish_candidates()` and skipped `owned_globals_snapshot()` when `env.scope().is_none()`.
- `src/compiler_rust/compiler/src/perf_counters.rs`:
  - Documented `PUBLISH_GLOBALS_SCANNED` as tracking `CowEnv::bound_publish_candidate_entries`.

## Before vs After: 20,000-Call Cross-Module Scaling Probe (`SIMPLE_PERF_COUNTERS=1`, `linux-x86_64`)

| Workload | Before Wall | Before `SCANNED` | After Wall | After `SCANNED` | `NONLOCAL` (After) | `PUBLISHED` |
|---|---:|---:|---:|---:|---:|---:|
| Top-level `var`, `n=0` | `0.277s` | `80,000` (4/call) | `0.198s` | `0` (0/call) | `80,000` | `0` |
| Top-level `var`, `n=1024` | `1.125s` | `20,560,000` (1028/call) | `0.198s` | `0` (0/call) | `20,560,000` | `0` |
| Top-level `var`, `n=4096` | `4.422s` | `82,000,000` (4100/call) | `0.171s` | `0` (0/call) | `82,000,000` | `0` |
| Top-level `val`, `n=0` | `0.214s` | `80,000` (4/call) | `0.153s` | `0` (0/call) | `80,000` | `0` |
| Top-level `val`, `n=1024` | `1.117s` | `20,560,000` (1028/call) | `0.175s` | `0` (0/call) | `20,560,000` | `0` |
| Top-level `val`, `n=4096` | `4.208s` | `82,000,000` (4100/call) | `0.180s` | `0` (0/call) | `82,000,000` | `0` |
| `fn main()` `var`, `n=4096` | `0.239s` | `24,099` | `0.165s` | `0` (0/call) | `4,099` | `0` |

## Test & Verification Results

### Rust `cargo test -p simple-compiler` (`MemoryMax=8G`, `CARGO_BUILD_JOBS=2`)
- `--lib value::tests`: **153 passed, 0 failed** (`0.02s`) — includes 3 new unit tests in `value_tests_nonlocal_overlay.rs`.
- `--lib refreshed_globals_do_not_clobber_newer_callee_writes`: **1 passed, 0 failed**.
- `--test seed_toplevel_publish_globals_scaling` (with `SIMPLE_ENV_AUDIT=1`): **3 passed, 0 failed** (scaling `n=0/512/2048` for `var` & `val`, full semantic invariants for same-module/cross-module/nested/recursive/closures/shadowing/top-level `if`, and anti-vacuity scoped caller publish).
- `--test interpreter_call_env_o_args`: **2 passed, 0 failed**.
- `--test interpreter_flattened_module_globals`: **51 passed, 0 failed**.
- `--test interpreter_block_closure_globals_test`: **7 passed, 0 failed**.

### Rebuilt Seed Specs (`MemoryMax=5G`, `--mode=interpreter`)
- `test/01_unit/compiler/interpreter/seed_toplevel_publish_globals_repro_spec.spl`: **2/2 PASS** (`RC=0`; fails `0/2` `RC=1` on pre-fix seed).
- `test/01_unit/compiler/interpreter/env_scope_bucket_hoist_contract_spec.spl`: **2/2 PASS** (`RC=0`).
- `test/05_perf/interp/call_entry_publish_scan_spec.spl`: **3/3 PASS** (`RC=0`; `narrow=0`, `wide=0`, `extra=0`, `sem_caller_global_publish`: `CALLS=201`, `SCANNED=200`, `PUBLISHED=200`, `acc=200:200`, `sem_global_roundtrip`: `acc=400:400`).

### Lint Cost Budget Gate (Honest Residual Blocker)
- `SIMPLE_LIB=src sh scripts/check/check-lint-cost-budget.shs --fixture src/compiler/80.driver/driver_types.spl --budget 60 --simple-bin src/compiler_rust/target/release/simple`: **FAIL** (`RC=1`, `load=1.68`, `concurrent simple=0`; `--budget 240` also terminated at 127s `RC=143`).
- Disposition: **Kept `open`** because `crit_lint_cost_budget` remains red due to constant per-node interpreted body evaluation cost (`execute_function_body`), independent of O(module globals) env publish. All three O(module globals) / env-publish criteria (`crit_env_bucket_spec`, `crit_toplevel_scaling`, `crit_cargo_value_tests`) now PASS.
