# Wave 5G-3: Stage-2 rc.86 verification_pending Bug Verification and Closure Sweep (2026-12-29)

## Environment and Binaries

- Host: `linux_x86_64`
- Worktree: `/home/yoon/dev/wt-wave5g3-vp-rc86-batch3`
- Branch: `work/close-vp-rc86-batch3-20261229`
- Base HEAD: `9dacf17387fe6223b4c04934dbd23a7d8711303e` (`origin/release/1.0.0`)
- Execution policy: sequential execution (1 Simple command at a time), wrapped in `systemd-run --user --scope -p MemoryMax=6G -- timeout 480s` (fresh seed) and `systemd-run --user --scope -p MemoryMax=9G -- timeout 480s` (Stage-2 `rc.86`).
- Fresh local Rust bootstrap seed (`SEED`):
  - Path: `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/fresh-seed-bin/simple`
  - Source commit: `7ceca7d5543f57c0c3ddada936494fdb983cd3fe`
  - SHA-256: `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`
- Admitted Stage-2 `rc.86` runtime (`RC86`):
  - Path: `/home/yoon/.gemini/antigravity-cli/brain/23ebe0f2-f747-49f1-b586-954ad47829fe/scratch/rc-compiler/unpacked/simple-bootstrap-1.0.0-rc.86-linux-x86_64/bin/simple-runtime`
  - Source commit: `4c7b648b53d18a2c19e631a76b28204191ebf08c`
  - SHA-256: `0314897dd5bc847f11696cc7af0ca54b3c6daad219ca74337dae3b35b9f06930`

## Ancestry Checks Against Stage-2 rc.86 (`4c7b648b53d18a2c19e631a76b28204191ebf08c`)

- `fff08444163` (`cross_directory_private_braced_import_accepted_2026-12-23`): ancestor of `rc.86` = YES
- `8e11cb8cf8b` (`legacy_interpreter_index_error_texts_2026-12-23`): ancestor of `rc.86` = YES
- `96a9f450df2` (`scv_receipt_bridge_module_surface_name_path_mismatch_2026_12_12`): ancestor of `rc.86` = YES
- `53337a554e` and `3f1944ad4e` (`scv_pack_v2_verify_skips_manifest_and_entry_hashes_2026-12-21`): ancestor of `rc.86` = YES

## Summary Verdict (4 Candidates: 1 Closed, 3 Held)

| # | Bug ID | Severity | Decision | Reason |
|---|---|---|---|---|
| 1 | `cross_directory_private_braced_import_accepted_2026-12-23` | P2 | **CLOSED (`closed`, disposition=`fixed`)** | Updated stale source assertion in `test/01_unit/compiler/driver/driver_hir_private_import_warning_spec.spl` to check `driver_hir_warning_is_printed_v1` body and all 5 `if driver_hir_warning_is_printed_v1(` -> `eprint(` replay sites in `driver_hir_pipeline_lowering.spl`. Fresh seed passed `2/2` and `18/18`; Stage-2 `rc.86` passed all 4 blocker checks (Cranelift/LLVM default + strict) on `private_braced` copied outside `test/`. |
| 2 | `legacy_interpreter_index_error_texts_2026-12-23` | P3 | **HELD (`verification_pending`, unmodified)** | Fresh seed passed `legacy_interp_index_error_spec.spl` (`4/4`) and `attr_eval_order_parity_spec.spl` (`5/5`), but Stage-2 `rc.86` `run` under `MemoryMax=9G` OOM-killed (`rc=143`, `9G` RAM + `6.2G` swap peak) after passing example 1 on both specs. |
| 3 | `scv_receipt_bridge_module_surface_name_path_mismatch_2026_12_12` | P3 | **HELD (`verification_pending`, unmodified)** | Stage-2 `rc.86` `run` passed prevention spec `scv_receipt_module_logical_name_prevention_spec.spl` (`2/2`, `rc=0`), but reproducer `scv_semantic_validation_receipt_bridge_v1_spec.spl` (`1089` modules) timed out (`rc=124`) at `375/1089` HIR modules (`elapsed_ms=476209`). |
| 4 | `scv_pack_v2_verify_skips_manifest_and_entry_hashes_2026-12-21` | P2 | **HELD (`verification_pending`, unmodified)** | Row lives in frozen `doc/08_tracking/bug/bug_db.sdn`. Stage-2 `rc.86` `native-build --entry src/app/scv/main.spl --entry-closure --backend llvm` (`786` modules, `9G`/`480s`) timed out (`rc=124`) at `phase=native_staged done=8/786`; direct `$RC86 run test/02_integration/app/scv_pack_v2_spec.spl` failed `0/17` (`rc=1`) because the spec harness hardcodes `$REPO/bin/simple` (`not found`, `exit=127`). |

---

## Detailed Verification Records

### 1. `cross_directory_private_braced_import_accepted_2026-12-23` — CLOSED (`fixed`)

- **Stale spec diagnosis and repair:**
  - `src/compiler/80.driver/driver_hir_pipeline_lowering.spl` refactored the 5 inline `if driver_hir_is_written_any_warning_v1(...)` warning-replay checks into `fn driver_hir_warning_is_printed_v1(message: text, bootstrap: bool) -> bool` (lines 446-454), which still returns `true` for `driver_hir_is_written_any_warning_v1(message)` and `message.contains("[W-HIR-PRIVATE-IMPORT-001]")`, and is called at all 5 warning-replay `eprint(...)` gates (lines 1356, 2022, 2117, 2855, 3011).
  - Updated `test/01_unit/compiler/driver/driver_hir_private_import_warning_spec.spl` to verify that `driver_hir_warning_is_printed_v1` is defined, checks both `driver_hir_is_written_any_warning_v1(message)` and `message.contains("[W-HIR-PRIVATE-IMPORT-001]")`, and gates all 5 `eprint(` replay sites. No changes made to `src/`.
- **Commands and observed results:**
  1. `systemd-run --user --scope -p MemoryMax=6G -- timeout 480s env SIMPLE_LIB=src "$SEED" test test/01_unit/compiler/driver/driver_hir_private_import_warning_spec.spl`
     - Exit code: `0`
     - Verdict: `SPEC FILE VERDICT: test/01_unit/compiler/driver/driver_hir_private_import_warning_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`Results: 2 total, 2 passed, 0 failed`)
  2. `systemd-run --user --scope -p MemoryMax=6G -- timeout 480s env SIMPLE_LIB=src "$SEED" test test/01_unit/compiler/hir/private_fn_import_cross_module_visibility_spec.spl`
     - Exit code: `0`
     - Verdict: `SPEC FILE VERDICT: test/01_unit/compiler/hir/private_fn_import_cross_module_visibility_spec.spl outcome=OK declared>=18 executed=18 passed=18 failed=0 skipped=0 blocked=0 dropped=0` (`Results: 18 total, 18 passed, 0 failed`)
  3. Copied `test/fixtures/repro/vpclean_l2/private_braced` to temporary checkout directory outside `test/` (removed on exit) with `F=<tmp>/private_braced/main.spl`:
     - Cranelift default: `env SIMPLE_LIB=src SIMPLE_BINARY="$RC86" "$RC86" compile "$F" --format=native --backend=cranelift -o <tmp>/x_cranelift` -> `rc=0`; build log emitted `[W-HIR-PRIVATE-IMPORT-001] private fn 'secret' of module 'sub.helper' ... is not visible`; `<tmp>/x_cranelift` printed `secret=41`.
     - LLVM default: `env SIMPLE_LIB=src SIMPLE_BINARY="$RC86" "$RC86" native-build --entry "$F" --backend llvm -o <tmp>/x_llvm` -> `rc=0`; build log emitted `[W-HIR-PRIVATE-IMPORT-001] private fn 'secret' of module 'sub.helper' ... is not visible`; `<tmp>/x_llvm` printed `secret=41`.
     - Cranelift strict: `env SIMPLE_LIB=src SIMPLE_BINARY="$RC86" SIMPLE_STRICT_PRIVATE_IMPORTS=1 "$RC86" compile "$F" --format=native --backend=cranelift -o <tmp>/x_cranelift_s` -> `rc=1`; build log emitted `[hir-fatal] ... [E-HIR-PRIVATE-IMPORT-001]`.
     - LLVM strict: `env SIMPLE_LIB=src SIMPLE_BINARY="$RC86" SIMPLE_STRICT_PRIVATE_IMPORTS=1 "$RC86" native-build --entry "$F" --backend llvm -o <tmp>/x_llvm_s` -> `rc=1`; build log emitted `[hir-fatal] ... [E-HIR-PRIVATE-IMPORT-001]`.

### 2. `legacy_interpreter_index_error_texts_2026-12-23` — HELD (`verification_pending`)

- **Commands and observed results:**
  1. `systemd-run --user --scope -p MemoryMax=9G -- timeout 480s env SIMPLE_LIB=src "$RC86" run test/01_unit/compiler/frontend/legacy_interp_index_error_spec.spl`
     - Exit code: `143` (kernel OOM-kill in systemd scope: `Failed with result 'oom-kill'`, `5min 48.007s` wall clock, `9G memory peak, 6.2G memory swap peak`).
     - Progress before OOM: completed HIR lowering of `277` modules at `elapsed_ms=300219`, passed example 1 (`it supports negative array reads and reports canonical OOB errors ... ok`), then exhausted the `9G` memory scope during subsequent `core_interpret` evaluations.
  2. `systemd-run --user --scope -p MemoryMax=9G -- timeout 480s env SIMPLE_LIB=src "$RC86" run test/02_integration/compiler/data/attr_eval_order_parity_spec.spl`
     - Exit code: `143` (kernel OOM-kill in systemd scope: `Failed with result 'oom-kill'`, `6min 1.803s` wall clock, `9G memory peak, 6.2G memory swap peak`).
     - Progress before OOM: completed HIR lowering of `277` modules, passed example 1 (`it evaluates the right-hand side before an indexed place, once each ... ok`), then exhausted the `9G` memory scope.
  3. `systemd-run --user --scope -p MemoryMax=6G -- timeout 480s env SIMPLE_LIB=src "$SEED" test test/01_unit/compiler/frontend/legacy_interp_index_error_spec.spl`
     - Exit code: `0` (`Results: 4 total, 4 passed, 0 failed`).
  4. `systemd-run --user --scope -p MemoryMax=6G -- timeout 480s env SIMPLE_LIB=src "$SEED" test test/02_integration/compiler/data/attr_eval_order_parity_spec.spl`
     - Exit code: `0` (`Results: 5 total, 5 passed, 0 failed`).
- **Disposition:** Held unmodified in `verification_pending`. Re-test once a post-Wave-5E-3 Stage-3 compiler (lower HIR/interpreter residency) is admitted or higher memory budget is available.

### 3. `scv_receipt_bridge_module_surface_name_path_mismatch_2026_12_12` — HELD (`verification_pending`)

- **Commands and observed results:**
  1. `systemd-run --user --scope -p MemoryMax=9G -- timeout 480s env SIMPLE_LIB=src "$RC86" run test/01_unit/app/buildrunner/scv_receipt_module_logical_name_prevention_spec.spl`
     - Exit code: `0` (`111` modules)
     - Verdict: `SPEC FILE VERDICT: test/01_unit/app/buildrunner/scv_receipt_module_logical_name_prevention_spec.spl outcome=OK declared>=2 executed=2 passed=2 failed=0 in_development=0 blocked=0 dropped=0` (`Results: 2 total, 2 passed, 0 failed`).
  2. `systemd-run --user --scope -p MemoryMax=9G -- timeout 480s env SIMPLE_LIB=src "$RC86" run test/01_unit/app/buildrunner/scv_semantic_validation_receipt_bridge_v1_spec.spl`
     - Exit code: `124` (hit `480s` timeout).
     - Progress before timeout: `phase=hir done=375 total=1089 remaining=714 elapsed_ms=476209`.
- **Disposition:** Held unmodified in `verification_pending`. Reproducer spec (`1089` modules) requires a faster/post-Wave-5E-3 Stage-3 compiler or native build completion beyond the `480s` budget.

### 4. `scv_pack_v2_verify_skips_manifest_and_entry_hashes_2026-12-21` — HELD (`verification_pending`)

- **Tracker storage finding:**
  - The row resides in frozen `doc/08_tracking/bug/bug_db.sdn` (line ~914). `scripts/check/check-sdn-row-shape.shs` (`frozen_check`) refuses new or edited rows in `bug_db.sdn`; any future update must be published as a new overriding shard `doc/08_tracking/bug/db/scv_pack_v2_verify_skips_manifest_and_entry_hashes_2026-12-21.sdn` sealed via `reseal-sdn-crc32.shs`, leaving `bug_db.sdn` untouched.
  - Distinct prevention spec candidates exist in-tree (`test/02_integration/app/scv_delta_pack_spec.spl`, `test/02_integration/app/scv_pack_verify_safety_spec.spl`), though they also shell out to `$REPO/bin/simple`.
- **Commands and observed results:**
  1. `systemd-run --user --scope -p MemoryMax=9G -- timeout 480s env SIMPLE_LIB=src SIMPLE_BINARY="$RC86" "$RC86" native-build --entry src/app/scv/main.spl --entry-closure --backend llvm -o /tmp/wave5g3_b4_.../scv_native`
     - Exit code: `124` (hit `480s` timeout).
     - Progress before timeout: `selected=786` modules; reached `phase=native_staged done=8 total=786 remaining=778 current=batch-1` before hitting `480s`.
  2. `systemd-run --user --scope -p MemoryMax=9G -- timeout 180s env SIMPLE_LIB=src "$RC86" run test/02_integration/app/scv_pack_v2_spec.spl`
     - Exit code: `1` (`Results: 17 total, 0 passed, 17 failed`, `1m17s`).
     - Failure cause: every example runs `/bin/sh -c ... "$REPO/bin/simple" run "$REPO/src/app/scv/main.spl" ...`, which exited `127` (`/bin/sh: 4: .../bin/simple: not found`) because no `bin/simple` binary exists in this worktree.
- **Disposition:** Held unmodified in `verification_pending` (`bug_db.sdn` untouched, no premature shard created). Needs a built native `bin/simple` (or native SCV binary built outside the `480s` cap) to run `scv_pack_v2_spec.spl` and `scv_delta_pack_spec.spl` natively.
