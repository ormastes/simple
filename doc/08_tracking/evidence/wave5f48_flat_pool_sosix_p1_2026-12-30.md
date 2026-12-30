# Wave 5F-48 Evidence: Refused Flat-Pool Recovery, SOSIX Directory-Pair Interpreter Bridge, and P1 Function-Checkpoint Verification

- **Date:** 2026-12-30
- **Environment:** `linux-x86_64`
- **Base Commit:** `59f854e162e11eb7a52a2a6589122ccf8d69faec` (`origin/release/1.0.0`)
- **Baseline Seed Binary:** `/home/yoon/dev/bootstrap-stage2-tip-v2/rust-cargo-target-e08db560b6d2/x86_64-unknown-linux-gnu/bootstrap/simple` (`sha256=ae8696bc5409fa5d730551253f71f4cc4b757cd7944bc2d85022a0ef9e700320`)
- **Rebuilt Seed Binary (Wave 5F-48 Rust bridge on `59f854e162`):** `build/cargo-target/debug/simple` (`sha256=b5f440ba1e4be8de29137d796bc37def74115b80645cf34fd52c1872803c96f0`)
- **Managed Stage-2 Binary (`S2_V2`, post-PR #22462):** `/home/yoon/dev/bootstrap-stage2-tip-v2/stage2/x86_64-unknown-linux-gnu/simple` (`sha256=e00513b80dd8029ad12a272fbe13a6461ab1ba6f5c636662993a97596d568dd8`, built from `e16ed3bf7d77ccfb99ba746a26f041d244873ac6` containing PR #22462 commit `8ac64f75ae1591a54cdbff7c4a11ea5e73b42741`; `stage2-provenance: pure-simple`, `stage2-sanity: pass`)

## 1. P2 Crash Fix: `refused_flat_pool_breaks_next_parse_2026-12-30` (open -> closed)

### Root Cause
When `build_module_from_flat_pool_blob` or `flat_pools_restore_all` rejected a blob whose header matched `FLAT_POOL_CODEC_VERSION` but whose body was damaged or truncated:
1. In-place decoders (`flat_pool_dec_*_into`) cleared single-element parser and declaration slots (`par_text_slot`, `par_line_slot`, `par_col_slot`, `par_kind_slot`, `module_path_slot`, `lexer_state_core_pos_slot`, `lexer_state_core_line_slot`) down to length `0`.
2. `parser_init_with_path` and `decl_slots_ensure_v1` only checked for uninitialized slots rather than length `0`, causing immediate index-out-of-bounds failures (`index is 0 but length is 0`) during recovery and subsequent parses in the same process.
3. `flat_pools_restore_reader_v1` only called `reset_all_pools()` on refusal without calling `ast_reset()` or restoring single-element slot invariants.

### Fix Summary
- `src/compiler/10.frontend/core/parser.spl`: added in-place length refills for `par_text_slot`, `par_line_slot`, `par_col_slot` in `parser_init_with_path`, and validated/refilled all four `par_*_slot` arrays on refusal in `flat_parser_state_restore`.
- `src/compiler/10.frontend/core/_Ast/decl_nodes.spl`: added length-0 refills in `decl_slots_ensure_v1`, ensured slot invariants on refusal in `flat_decl_pools_restore`, and required non-empty slot lengths in `flat_decl_pools_consistent`.
- `src/compiler/10.frontend/core/static_lock_level_metadata.spl`: called `lock_level_metadata_reset()` on every refusal branch in `flat_lock_level_pools_restore`.
- `src/compiler/10.frontend/_FlatAstBridge/module_assembly.spl`: added `ast_reset()` and lock-level metadata reset (`flat_lock_level_pools_restore(FlatPoolReader.new(""))`) alongside `reset_all_pools()` on both refusal exits of `flat_pools_restore_reader_v1` (body-only, preserving `version_bump_required: 0`).
- `test/03_system/app/compiler/feature/shared_parse_cache_boundary_spec.spl`: updated the malformed-payload fixture from stale `spl-flatpool-v7` to `FLAT_POOL_CODEC_VERSION` so it reaches `build_module_from_flat_pool_blob` and proves recovery.
- `test/01_unit/compiler/frontend/refused_flat_pool_recovery_spec.spl`: added focused 4-example prevention spec covering current-codec malformed blobs, direct `flat_pools_restore_all` refusal, mid-body truncated real blobs, and version-mismatched sequential refusals.

### Receipts (`linux-x86_64`)
- Baseline before fix (`SEED`, `shared_parse_cache_boundary_spec.spl`): `13 total, 12 passed, 1 failed` (stale codec rejected before hydration).
- After fix (`SEED` `ae8696bc5409fa5d730551253f71f4cc4b757cd7944bc2d85022a0ef9e700320` AND `REBUILT_SEED` `b5f440ba1e4be8de29137d796bc37def74115b80645cf34fd52c1872803c96f0`):
  - `test/03_system/app/compiler/feature/shared_parse_cache_boundary_spec.spl`: **PASS** (`13 total, 13 passed, 0 failed`)
  - `test/01_unit/compiler/frontend/refused_flat_pool_recovery_spec.spl`: **PASS** (`4 total, 4 passed, 0 failed`)
  - `test/01_unit/compiler/frontend/flat_pool_truncation_spec.spl`: **PASS** (`13 total, 13 passed, 0 failed`)
- Carbon library version gate (`sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`): `version_bump_required: 0` (`PASS — 16 pack(s) verified`).

## 2. P2 Fix: `interpreter_lacks_sosix_directory_pair_check_2026-12-30` (open -> closed)

### Root Cause
`std.nogc_sync_mut.io.directory_roots_v1` invokes `rt_sosix_directory_pair_check_v1`, and `std.nogc_sync_mut.io.shared_parse_cell` invokes `rt_shared_parse_cell_read_v1`. Both were implemented in the C runtime (`src/runtime/runtime_sosix_directory_roots_v1.h` via `runtime_native.c`, and `src/runtime/runtime_shared_parse_cell_private.h` via `runtime_secure_staging.c`) but absent from the Rust interpreter's `EXTERN_DISPATCH` table. Because neither symbol was listed in `RUNTIME_SYMBOL_NAMES`, `extern_drift_tests.rs` did not flag their absence.

### Fix Summary
- `src/compiler_rust/compiler/csrc/sosix_directory_pair_bridge.c` and `src/compiler_rust/compiler/build.rs`: compiled the canonical `src/runtime/runtime_sosix_directory_roots_v1.h` header behind private symbol `spl_interp_sosix_directory_pair_check_v1` (avoiding any symbol collision with `runtime_native.c`).
- `src/compiler_rust/compiler/src/interpreter_extern/system.rs`: added `rt_sosix_directory_pair_check_v1` with exact `rt_sdr_values_paths_v1` argument/length/NUL validation (`-22` / `-EINVAL` on bad args), delegating directly to `spl_interp_sosix_directory_pair_check_v1`, plus 2 Rust unit tests.
- `src/compiler_rust/compiler/src/interpreter_extern/file_io.rs`: added `rt_shared_parse_cell_read_v1` delegating directly to the already-linked `runtime_secure_staging.c` symbol `rt_shared_parse_cell_read_v1` (freeing the returned runtime string handle cleanly via `rt_string_free`), plus 1 Rust unit test.
- `src/compiler_rust/compiler/src/interpreter_extern/mod.rs`: registered `rt_sosix_directory_pair_check_v1` and `rt_shared_parse_cell_read_v1` in `EXTERN_DISPATCH` (keeping the handle-owning `open`/`revalidate`/`snapshot`/`close` entries fail-closed as tested).
- `src/compiler_rust/compiler/src/interpreter_extern/extern_drift_tests.rs`: pinned both C-only symbols in `PINNED_C_ONLY_SYMBOLS`.
- `test/01_unit/lib/io/sosix_directory_pair_check_v1_spec.spl`: added 3-example Simple prevention spec verifying disjoint admission (`0`), overlap rejection (`-1001`) on `linux`/`windows` (with fail-closed `< 0` assertion on other hosts such as macOS/FreeBSD), and invalid/traversal path rejection (`-22`) under the interpreter.

### Receipts (`linux-x86_64`)
- Baseline before fix (`SEED`, `frontend_shared_parse_cas_v1_spec.spl`): `4 total, 3 passed, 1 failed` (`unknown extern function: rt_sosix_directory_pair_check_v1`).
- Rust unit tests (`cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib`):
  - `sosix_directory_pair_check_v1_rejects_bad_args_and_paths`: **PASS**
  - `sosix_directory_pair_check_v1_admits_disjoint_and_rejects_overlap_and_symlink`: **PASS**
  - `rt_shared_parse_cell_read_v1_reads_regular_and_rejects_oversized_and_symlink`: **PASS**
  - `extern_dispatch_covers_declared_runtime_symbols_with_live_callers`: **PASS**
  - `interpreter_extern::tests` (fail-closed checks including `rt_sosix_directory_pair_open_v1`): **PASS**
- Rebuilt seed interpreter (`build/cargo-target/debug/simple`, `sha256=b5f440ba1e4be8de29137d796bc37def74115b80645cf34fd52c1872803c96f0`):
  - `test/01_unit/compiler/frontend/frontend_shared_parse_cas_v1_spec.spl`: **PASS** (`4 total, 4 passed, 0 failed`, including the competing publishers and lost `.u006` sidecar recovery example)
  - `test/01_unit/lib/io/sosix_directory_pair_check_v1_spec.spl`: **PASS** (`3 total, 3 passed, 0 failed`)

## 3. P1 Verification Probe: `native_build_sigsegv_function_checkpoint_with_call_values_2026-12-30` (open -> verification_pending)

### Provenance of `S2_V2`
- Binary: `/home/yoon/dev/bootstrap-stage2-tip-v2/stage2/x86_64-unknown-linux-gnu/simple`
- `sha256`: `e00513b80dd8029ad12a272fbe13a6461ab1ba6f5c636662993a97596d568dd8`
- Source commit: `e16ed3bf7d77ccfb99ba746a26f041d244873ac6` (contains PR #22462 `8ac64f75ae1591a54cdbff7c4a11ea5e73b42741`)
- Provenance receipt: `stage2-provenance: pure-simple`, `authority=explicit-full-bootstrap-stage2-trust-root`
- Sanity receipt: `stage2-sanity: pass`

### Measured Results (`linux-x86_64`, `MemoryMax=5G`)
Reproducer: single module with `half`, 40 functions `f1..f40` each computing `half(half(n)) + half(n)`, and `main` calling all 40 (`s = fN(s) + 10`), compiled with `native-build --source <dir> --source src/lib --entry-closure --entry <dir>/main.spl --opt-level=aggressive`.

| Probe | Compiler | Function Checkpoint | Build Exit | MIR Telemetry | Runtime Output |
|---|---|---|---|---|---|
| 41-function calls-as-values native-build | `S2_V2` (`e00513b8...`) | default (16) | 0 (no SIGSEGV) | `[mir] 1/1 rss_mib=1741` | `SUM=40` |
| 41-function calls-as-values native-build | `S2_V2` (`e00513b8...`) | `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=4` | 0 (no SIGSEGV) | `[mir] 1/1 rss_mib=476` | `SUM=40` |
| 41-function calls-as-values native-build | `S2_V2` (`e00513b8...`) | `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=1` | 0 (no SIGSEGV) | `[mir] 1/1 rss_mib=474` | `SUM=40` |

### Unit Regression Test Addition (Open Item 2)
- Added a 20-function single-module checkpoint-crossing example to `test/01_unit/compiler/50.mir/unit_function_value_use_spec.spl` (19 examples total).
- Verified on both `SEED` (`ae8696bc...`) and `REBUILT_SEED` (`b5f440ba...`): **PASS** (`19 total, 19 passed, 0 failed`).

### Honest Status Assessment
- `linux-x86_64` post-PR #22462 native-build reproducer passed 3/3 (intervals 16, 4, and 1) with zero SIGSEGV, and Open item 2 is complete.
- Remaining requirement before closure: run the external `ormastes/simple-os` smoke on `linux-aarch64` (and `linux-x86_64` CI) with the first published post-PR #22462 RC compiler and update the `rc.87` pins in `ormastes/simple-os`.
- Status transitioned conservatively from `open` to `verification_pending`.
