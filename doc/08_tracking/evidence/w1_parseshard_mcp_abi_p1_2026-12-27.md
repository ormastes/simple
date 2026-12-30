# Wave-1 Linux P1 Audit & Verification Receipt: Parse-Shard Cold Cache, MCP Source-Form Gaps, and Stage-4 Provider ABI Skew (2026-12-27)

- **Lane:** `W1-PARSE-SHARD-AND-MCP-P1`
- **Branch:** `work/rel100-w1-parseshard-mcp-p1-20261227` (base: `origin/release/1.0.0` @ `d7fe03d0de`)
- **Host:** `linux_x86_64` (`Linux amd-192gb 7.0.0-56-generic #56-Ubuntu SMP PREEMPT_DYNAMIC`)
- **Binaries used (low-RAM mode; no full compiler native-build run):**
  - Interpreter (unit/integration specs): `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple` (`sha256=448cdc015a510559143c5cf2b158169f9565f58f58348996dc62a5721fe2f4e4`)
  - Native tiny-fixture smoke (`SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0`): `/home/yoon/dev/wt-rel100-bootstrap/build/p4a-seed-eecfd67a/simple-debug` (`Simple v1.0.0-rc.1`, `sha256=eecfd67abd6eed2d8c06c9582a2d149bfd12c73c175e27655588cfc2473124b9`)
- **Single-writer tracker rule:** Canonical shards (`doc/08_tracking/bug/db/*.sdn`) and `doc/08_tracking/bug/bug_db.sdn` were NOT modified in this lane. Recommended dispositions are recorded below for the single tracker writer.

## Disposition Summary

| Bug ID | Current Shard Status | Action Taken | Recommended Disposition | Distinct Passing `_spec.spl` Count |
|---|---|---|---|---|
| `native_build_fresh_hir_cache_dir_parse_shard_segfault_2026-11-12` | `closed` (`fixed`, 2026-12-11) | Fixed broken `env_unset` imports in both reproducer & prevention specs (were failing 1/2 each); verified cold-cache multi-file native build on `simple-debug` | `ALREADY_CLOSED` | 2 (`4/4` examples PASS) |
| `mcp_native_source_form_gaps_2026_10_11` | `blocked` (`blk_r2c_map_named_fn`, 2026-12-26) | Verified all 4 source-form compiler fixes natively on `simple-debug` (including `mcp_result_map_fn.spl` PASS) and 9 unit/integration specs; full `src/app/mcp/main.spl` native build & 3 `WORKAROUND` retirements remain pending admitted Stage 2/P3b | `MOVE TO VP` | 9 (`26/26` examples PASS) |
| `stage4_provider_abi_producer_source_skew_2026-12-16` | `closed` (`fixed`, 2026-12-18) | Audited `stage4_symbol_closure.spl` + `llvm_native_link_stage4_archives.spl`, passed all 5 Stage 4 specs, and compiled/checked all 6 Stage 4 C runtime providers on Linux x86_64 ELF with 0 symbol drift | `ALREADY_CLOSED` | 5 (`82/82` examples PASS) |

---

## 1. `native_build_fresh_hir_cache_dir_parse_shard_segfault_2026-11-12`

- **Canonical shard:** `doc/08_tracking/bug/db/native_build_fresh_hir_cache_dir_parse_shard_segfault_2026-11-12.sdn` (`bugs_active` status=`closed`, `bug_closure` reason=`fixed`, `2026-12-11`).
- **Source audit on `release/1.0.0` (`d7fe03d0de`):**
  - `src/compiler/10.frontend/cache_artifact/public_summary_projector.spl:342-344`: `flat_pool_state_take()` / `flat_pool_state_install(retained_pools)` isolates summary re-parses from reclaimed flat pools.
  - `src/compiler/10.frontend/frontend_parse_cache.spl:72-122`: `_fe_cache_scope_memo`, `frontend_parse_cache_promote_transient_owner()`, `rt_transient_heap_promote(_fe_cache_scope_memo)`, and `rt_heap_ref_wellformed(_fe_cache_scope_memo)` guard are intact.
  - `src/compiler/10.frontend/retained_parse_owners_v1.spl`: calls `frontend_parse_cache_promote_transient_owner`.
- **Actionable test regression found & fixed:**
  - Before fix: Both existing regression specs failed `1/2` (`RC=1`) on `release/1.0.0` with:
    `semantic: ambiguous call to 'env_unset': 3 co-compiled definitions` because both imported `env_unset` from `std.io_runtime` (`src/lib/io_runtime.spl`), which does not export `env_unset`.
  - Fix applied: Updated both specs to import `env_unset` from `std.nogc_sync_mut.env.variables.{env_unset}` and removed `env_unset` from their `use std.io_runtime.{...}` import lists:
    - `test/01_unit/compiler/driver/parse_shard_cold_cache_isolation_spec.spl`
    - `test/01_unit/compiler/driver/parse_shard_fresh_hir_cache_prevention_spec.spl`
- **Passing `_spec.spl` receipts (`--mode=interpreter --no-db`):**
  1. `test/01_unit/compiler/driver/parse_shard_cold_cache_isolation_spec.spl` — `2/2 PASS` (`outcome=OK`, `RC=0`)
  2. `test/01_unit/compiler/driver/parse_shard_fresh_hir_cache_prevention_spec.spl` — `2/2 PASS` (`outcome=OK`, `RC=0`)
- **Live cold-cache multi-file native-build smoke (`simple-debug`):**
  - Command: `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0 SIMPLE_HIR_CACHE_DIR=<fresh_empty> SIMPLE_FRONTEND_CACHE_DIR=<fresh_empty> SIMPLE_HIR_CACHE_SELFCHECK=1 simple-debug native-build --backend llvm --threads 2 --entry-closure --entry test/fixtures/compiler/import_cycle/main.spl --output <tmp>`
  - Result: `COLD_MULTI_FILE_BUILD_RC=0`, `RUN_RC=0`, stdout `seen 9`, `HIR_BLOBS=17`, `FE_BLOBS=19` (zero SIGSEGV).
- **Recommended disposition:** `ALREADY_CLOSED` (confirmed intact on `release/1.0.0`; broken spec imports repaired).

---

## 2. `mcp_native_source_form_gaps_2026_10_11`

- **Canonical shard:** `doc/08_tracking/bug/db/mcp_native_source_form_gaps_2026_10_11.sdn` (`bugs` status=`blocked`, `blk_r2c_map_named_fn`, updated `2026-12-26`).
- **Source & native verification on `release/1.0.0` (`d7fe03d0de`):**
  - `src/compiler/50.mir/_MirLoweringExpr/builtin_method_extras.spl`: `try_lower_result_named_mapper_v1` (lines 2122+) handles named 1-arg functions, bound 1-arg lambdas, and function-typed locals for `Result.map` / `Result.map_err`.
  - All 4 previously blocked native source forms now build and execute cleanly with `p4a-seed-eecfd67a/simple-debug` (`--backend llvm`, `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0`, fresh empty `SIMPLE_HIR_CACHE_DIR` & `SIMPLE_FRONTEND_CACHE_DIR`):
    1. `test/fixtures/repro/rel100_c21f_b/mcp_result_map_fn.spl` — `BUILD_RC=0`, stdout `3 c 2 -2 z7 r4 no row`, `RUN_RC=0` (previously refused in `vpclean-r2c` with `unsupported in stage2: Result.map(f) with a mapper that is not a one-parameter lambda literal`).
    2. `test/fixtures/repro/rel100_c21f_b/mcp_forms.spl` — `BUILD_RC=0`, stdout `3 c 2 -2 z7 r4 no row`, `RUN_RC=0`.
    3. `test/fixtures/compiler/struct_literal_order/main.spl` — `BUILD_RC=0`, stdout `ok`, `RUN_RC=0`.
    4. `test/fixtures/compiler/float_to_int_saturation_native.spl` — `BUILD_RC=0`, stdout `float builtin saturation: 12 checks passed`, `RUN_RC=0`.
- **Remaining verification items before `CLOSE`:**
  - Full `src/app/mcp/main.spl` native-build (`--threads 2`, expect exit 0 + stdio `initialize` and `tools/list` protocol response) on an admitted Stage 2 / P3b compiler (not executed in this lane to stay under RAM ceiling while host P3b bootstrap runs).
  - Retirement of the 3 remaining `# WORKAROUND(...)` sites in `src/app/mcp/` once full MCP native-build passes:
    - `src/app/mcp/main_static_tools.spl:255` (`WORKAROUND(mir_struct_literal_kind_unimplemented_2026_10_12)`)
    - `src/app/mcp/main_lazy_caret_tools.spl:94` (`WORKAROUND(mcp-native-array-extend-20261012)`)
    - `src/app/mcp/main_lazy_ctx_tools.spl:896` (`WORKAROUND(mcp-f64-to-int-20261012)` — currently `(score * 1000.0) as i64`; move to saturating `(score * 1000.0).to_int()` when retiring).
  - Note: `src/lib/nogc_sync_mut/storage_roots/resolver.spl:177` no longer carries a `WORKAROUND` tag (explicit `match` retained cleanly).
- **Passing `_spec.spl` receipts (`--mode=interpreter --no-db`):**
  1. `test/01_unit/compiler/mir_wave1/result_map_named_fn_repro_spec.spl` — `3/3 PASS` (`outcome=OK`, `RC=0`)
  2. `test/01_unit/compiler/mir_wave1/result_map_named_fn_prevention_spec.spl` — `3/3 PASS` (`outcome=OK`, `RC=0`)
  3. `test/01_unit/compiler/mir/struct_literal_order_source_spec.spl` — `2/2 PASS` (`outcome=OK`, `RC=0`)
  4. `test/01_unit/compiler/mir/float_to_int_saturation_lowering_spec.spl` — `4/4 PASS` (`outcome=OK`, `RC=0`)
  5. `test/01_unit/compiler/mir/float_to_int_saturation_mir_spec.spl` — `4/4 PASS` (`outcome=OK`, `RC=0`)
  6. `test/01_unit/compiler/mir/array_extend_lowering_spec.spl` — `1/1 PASS` (`outcome=OK`, `RC=0`)
  7. `test/02_integration/compiler/result_map_record_payload_spec.spl` — `4/4 PASS` (`outcome=OK`, `RC=0`)
  8. `test/01_unit/scripts/validate_mcp_native_smoke_source_spec.spl` — `2/2 PASS` (`outcome=OK`, `RC=0`)
  9. `test/02_integration/app/mcp_native_helper_imports_spec.spl` — `3/3 PASS` (`outcome=OK`, `RC=0`)
- **Recommended disposition:** `MOVE TO VP` (`blocked` -> `verification_pending`: all compiler source-form defects including named-fn `Result.map`/`Result.map_err` are fixed and natively verified on tiny fixtures; only full MCP native-build + protocol smoke on admitted Stage 2/P3b and 3 workaround retirements remain).

---

## 3. `stage4_provider_abi_producer_source_skew_2026-12-16`

- **Canonical shard:** `doc/08_tracking/bug/db/stage4_provider_abi_producer_source_skew_2026-12-16.sdn` (`bugs` status=`closed`, `bug_disposition` disposition=`fixed`, `2026-12-18`; follow-up `rt_process_exists` sync on `2026-12-25`).
- **Source & C-object ABI audit on `release/1.0.0` (`d7fe03d0de`):**
  - `src/compiler/70.backend/backend/stage4_symbol_closure.spl`: all 6 `stage4_validate_*_from_source` validators (`process`, `sqlite_demand`, `font`, `memtrack`, `time`, `fork`) intact.
  - `src/compiler/70.backend/backend/llvm_native_link_stage4_archives.spl`: lines 594, 646, 675, 705, 735, 765 invoke `*_from_source` against the target source tree's `stage4_symbol_closure.spl`.
  - Independently compiled all 6 Stage 4 C runtime providers on Linux x86_64 ELF (`clang -c -DSIMPLE_CORE_C_STANDALONE=1 -Isrc/runtime` + `nm -g`) and verified zero drift against `stage4_symbol_closure.spl`:
    - `src/runtime/runtime_process.c` (verified live inside `stage4_provider_abi_producer_source_skew_reproducer_spec.spl`, includes `rt_process_exists`) — exact match
    - `src/runtime/runtime_font.c` — `18/18` exact match
    - `src/runtime/runtime_memtrack.c` — `15/15` exact match
    - `src/runtime/runtime_timestamp.c` (time provider) — `6/6` exact match
    - `src/runtime/runtime_fork.c` — `22/22` exact match
    - `src/runtime/runtime_sqlite_demand.c` — `28/28` exact match
- **Passing `_spec.spl` receipts (`--mode=interpreter --no-db`):**
  1. `test/01_unit/compiler/backend/stage4_provider_abi_producer_source_skew_reproducer_spec.spl` — `3/3 PASS` (`outcome=OK`, `RC=0`)
  2. `test/01_unit/compiler/backend/stage4_provider_abi_producer_source_skew_prevention_spec.spl` — `4/4 PASS` (`outcome=OK`, `RC=0`)
  3. `test/01_unit/compiler/backend/stage4_native_link_source_contract_spec.spl` — `11/11 PASS` (`outcome=OK`, `RC=0`)
  4. `test/01_unit/compiler/backend/stage4_process_provider_spec.spl` — `8/8 PASS` (`outcome=OK`, `RC=0`)
  5. `test/01_unit/compiler/backend/stage4_final_symbol_closure_spec.spl` — `56/56 PASS` (`outcome=OK`, `RC=0`)
- **Recommended disposition:** `ALREADY_CLOSED` (verified clean on `release/1.0.0` `d7fe03d0de`, zero ABI drift across all 6 Stage 4 runtime providers on Linux x86_64 ELF).
