# Windows x86_64 Essential Verification Batch A (2026-12-29)

- **Worktree:** `C:\dev\wt-win-lane2-verify-a`
- **Branch:** `work/rel100-win-essential-close-batch-a-20261229`
- **Verified source SHA:** `09befcd46254035ddb7ac113d2cc8c6435c5899f` (base `origin/release/1.0.0` `c05dab4de91d29c9aa77f7595ca7a24e4357decc`)
- **Host / Toolchain:** Windows x86_64
  - Local MSVC Stage-2 `simple.exe` (pin `56e6b9de0c24`): `sha256=f23ef5b5f33f7bb67af88bd0732d094ff0ba3e46acf0316987044e7e3d20ace5` (`Simple v1.0.0-rc.1`, `rc=0`)
  - Local Rust seed `simple.exe` (pin `56e6b9de0c24`): `sha256=d806cbe85e7275669650aa903554da341f6acc337402cdb17cbd8a3b4e0144dc` (`Simple Language v1.0.0-rc.1`, `build-commit: 56e6b9de0c24ab443f89b455d635a7e7f13d0e71`, `rc=0`)
  - LLVM 23.1.1: `C:\dev\tool\clang+llvm-23.1.1-x86_64-pc-windows-msvc\bin\clang.exe`
  - Prepend PATH used for Stage-2 & tool execution: LLVM 23.1.1 `bin`, Stage-2 `x86_64-pc-windows-msvc`, providers `x86_64-pc-windows-msvc`

## Summary Table

| # | Bug ID | Verdict | Reason |
|---|--------|---------|--------|
| 1 | `candidate_hir_typekind_escapes_codec_visitor_2026-11-14` | **HELD (`verification_pending`)** | `check-hir-codec-complete.shs` PASS (100 decls fresh) and both HIR specs PASS (4/4 + 5/5). Reverted premature closure per PR #21961 Carbon review (P1): `compiler_cli_build.log` (pin `56e6b9de0c24`) predates the `hir_codec_part_00..10.spl` split and incremented `cached=1601 -> 1602` on `watcher_client.spl` rather than proving a fresh uncached (`cached=0`) `hir-cache-store` encode. |
| 2 | `phase2_one_thread_mir_admission_frontend_share_2026-12-15` | **CLOSED (`obsolete`, non-fix terminal)** | `phase-c-two-pass-mir-tree-budget-test.shs` PASS (`rc=0`), `tree-rss-policy.shs --selftest` PASS (134/134), repro spec 2/2 PASS, prevention spec 2/2 PASS, `shard_mem_clamp_spec.spl` 50/50 PASS. Per PR #21961 Carbon review (P1) and `tracking_acceptance_policy.md:24`, disposition changed `fixed -> obsolete` (`closed-obsolete`): `scripts/bootstrap/phase-c-backend-commands.shs:410-416` permanently retired/refused the phased two-pass MIR route (`rc=2`), making `blk_w1_phase2_mingw_1t` obsolete. The 3 new receipts (`stage=scripts`/`stage=seed`) verify the retirement guard and tree RSS policy while `stage=bootstrap` two-pass MIR is permanently retired. |
| 3 | `windows_stage_runnable_pe_admission_2026-11-07` | **HELD (`verification_pending`)** | Selftest 14/14 PASS and unit specs PASS (1/1 + 4/4), **but live scan of staged MSVC Stage-2 `simple.exe` FAILED (`rc=1`)**: `--version` ok (`rc=0`), `compile --format=smf` timeout (`rc=124`, 180s), `native-build` failed (`rc=2`: `SCV-E-ADMISSION: source-inventory-scope-unsupported: native entry must be inside the checkout`) |
| 4 | `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16` | **HELD (`verification_pending`)** | LLVM 23.1.1 C selfcheck PASS (`0 failure(s)`, `rc=0`), repro spec 2/2 PASS, prevention spec 3/3 PASS. Reverted premature closure per PR #21961 Carbon review (P0): `test_runner_build.log` ran `[file-worker]` via `process_spawn_async` (cache digest `1ee3d378...`, NOT `compiler_cli_build.log` `f23ef5b5...`), NOT the `worker_hir_owner_start_borrowed_v1` POv4 warm-up pool; `native_build_route=0` in both logs. Blocker `blk_win32_pov4_stage2_rebuild` restored. |
| 5 | `coff_weak_external_judged_by_nm_size_refuses_windows_link_2026-12-25` | **HELD (`verification_pending`)** | Unit specs PASS (`hosted_extern_fabrication_fence_spec.spl` 33/33, `coff_object_spec.spl` 26/26); upgraded `confidence` `candidate -> reviewed`. Held awaiting `gh run 52351654725` (`Assemble SDK (windows-x86_64-msvc)` still in progress at `Compile mandatory SDK binaries and backend plugin (fallback)`) |

## Note on Stage-2 `simple.exe test` vs Rust Seed `--mode=interpreter`

Attempting to run the 11 unit specs via Stage-2 `simple.exe test <spec> --mode=interpreter` on this fresh worktree hit SCV cold-init / decode timeouts (`rc=124` at 180s per spec):
- `hir_type_transport_completeness_spec.spl`: `[scv] cold-init scan start lines=115337` -> progress `70000/115337` -> `RC=124`
- `hir_codec_roundtrip_spec.spl`: `[scv] cold-init scan start lines=47113` -> progress `20000/47113` -> `RC=124`
- `phase2_one_thread_mir_admission_repro_spec.spl`: `[scv] cold-init scan done events=36254` -> `[scv] decode progress=20000/22111` (x2) -> `RC=124`
- Cancelled remaining Stage-2 test batch and executed all 11 specs via the pin-`56e6b9de0c24` Rust seed `simple.exe test <spec> --mode=interpreter` (`sha256=d806cbe85e7275669650aa903554da341f6acc337402cdb17cbd8a3b4e0144dc`), which completed all 11 specs (132/132 assertions) in 2m28s.

## Targeted Unit Spec Runs (Windows x86_64, `source_sha=09befcd46254035ddb7ac113d2cc8c6435c5899f`, `CC` unset, short `TMP=C:/dev/wt/tmp-seedspec`)

| Spec | Verdict | Counts | Exit |
|------|---------|--------|------|
| `test/01_unit/compiler/hir/hir_type_transport_completeness_spec.spl` | OK | `declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `test/01_unit/compiler/hir/hir_codec_roundtrip_spec.spl` | OK | `declared>=5 executed=5 passed=5 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `test/01_unit/scripts/phase2_one_thread_mir_admission_repro_spec.spl` | OK | `declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `test/01_unit/scripts/phase2_one_thread_mir_admission_prevention_spec.spl` | OK | `declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `test/01_unit/app/cli/shard_mem_clamp_spec.spl` | OK | `declared>=50 executed=50 passed=50 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `test/01_unit/scripts/windows_stage_runnable_pe_repro_spec.spl` | OK | `declared>=1 executed=1 passed=1 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `test/01_unit/scripts/stage_binary_platform_format_prevention_spec.spl` | OK | `declared>=4 executed=4 passed=4 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `test/01_unit/runtime/win32_process_observation_v4_reproducer_spec.spl` | OK | `declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `test/01_unit/runtime/win32_process_observation_v4_prevention_spec.spl` | OK | `declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `test/01_unit/compiler/linker/hosted_extern_fabrication_fence_spec.spl` | OK | `declared>=33 executed=33 passed=33 failed=0 skipped=0 blocked=0 dropped=0` | 0 |
| `test/01_unit/compiler/backend/linker/coff_object_spec.spl` | OK | `declared>=26 executed=26 passed=26 failed=0 skipped=0 blocked=0 dropped=0` | 0 |

Total: **11/11 specs, 132/132 passed, 0 failed, 0 skipped, 0 blocked, 0 dropped**.

## Bug-by-Bug Live Evidence

### 1. `candidate_hir_typekind_escapes_codec_visitor_2026-11-14`

- **Shell check:** `SIMPLE_BIN=.../simple.exe sh scripts/check/check-hir-codec-complete.shs` (with LLVM 23.1.1 + Stage-2 + providers on PATH; note earlier run without LLVM/providers on PATH failed exit 2):
  ```
  selftest: 2 fixture(s) ok
  PASS — 100 declaration(s) covered, generated codec fresh
  RC_HIR_CODEC=0
  ```
- **Specs:** `hir_type_transport_completeness_spec.spl` 4/4 PASS (`rc=0`), `hir_codec_roundtrip_spec.spl` 5/5 PASS (`rc=0`).
- **Live MSVC Stage-2 `watcher_client.spl` HIR+MIR evidence** (verified directly in `C:\dev\wt-win-bootstrap-restart\build\bootstrap\pinned-src\pinned-56e6b9de0c24\.simple\storage\build\bootstrap\stage2-compiler-tests\x86_64-pc-windows-msvc\verification\logs\compiler_cli_build.log`, 42,771,682 bytes, Stage-2 `sha256=f23ef5b5f33f7bb67af88bd0732d094ff0ba3e46acf0316987044e7e3d20ace5`, pin `56e6b9de0c24`, and cited in `watcher_client_stage2_evidence.txt`):
  ```
  232958: [build] phase=hir state=running unit_kind=modules done=313 total=4607 remaining=4294 succeeded=0 cached=1601 failed=0 task_done=2 task_total=6 elapsed_ms=708906 dt_ms=7154 current=compiler.driver.watcher.watcher_client
  232959: [build] phase=hir state=running unit_kind=modules done=313 total=4607 remaining=4294 succeeded=0 cached=1602 failed=0 task_done=2 task_total=6 elapsed_ms=708969 dt_ms=63 current=compiler.driver.watcher.watcher_client
  232960: [build] phase=hir state=running unit_kind=modules done=314 total=4607 remaining=4293 succeeded=0 cached=1602 failed=0 task_done=2 task_total=6 elapsed_ms=708971 dt_ms=2 current=compiler.driver.watcher.watcher_client
  233073: [mir-slow] dt_ms=2881 module=compiler.driver.watcher.watcher_client
  241993: [unit-tldr] import interface-hir hit path=.../src/compiler/80.driver/watcher/watcher_client.spl
  278858: [unit-tldr] import interface-hir hit path=.../src/compiler/80.driver/watcher/watcher_client.spl
  ```
  Full-log counts: `unencodable HirTypeKind=0`, `E-HIR-VISIT-UNHANDLED=0`, `hir-cache refused>0=0`.
  - **PR #21961 Carbon review correction (P1):** This `compiler_cli_build.log` came from pin `56e6b9de0c24`, which **predates** the `hir_codec.spl` split into 11 shard files (`hir_codec_part_00..10.spl`), AND lines 232958–232960 incremented `cached=1601 -> 1602` rather than proving a fresh uncached (`cached=0`) `hir-cache-store` encode of `watcher_client.spl`. Status reverted to `verification_pending`, stale `win_batch_a_20261229_s2_watcher_client` receipt removed, and `blk_win_msvc_stage2_watcher_client` restored.
  (Note: `compiler_cli_build.log` later hit unrelated fatal MIR errors on the obsolete `56e6b9de0c24` pin in `lowering_helpers.spl`, `module_build.spl`, `switch_operators_calls.spl`, and `portable_body_semantics.spl`; none involve `watcher_client.spl`, `HirTypeKind` codec, or `walk_hir_type`.)

### 2. `phase2_one_thread_mir_admission_frontend_share_2026-12-15`

- **Shell checks:**
  - `sh scripts/bootstrap/tests/phase-c-two-pass-mir-tree-budget-test.shs`:
    ```
    PASS Phase C two-pass MIR retirement: phased two-pass route unconditionally refused; per-file route uses SIMPLE_FILE_WORKERS=1
    RC_PHASE_C=0
    ```
  - `sh scripts/bootstrap/lib/tree-rss-policy.shs --selftest`:
    ```
    PASS — 134 fixture(s) checked, tree RSS policy scales with workers and fails closed
    RC_TREE_RSS=0
    ```
- **Specs:** `phase2_one_thread_mir_admission_repro_spec.spl` 2/2 PASS (`rc=0`), `phase2_one_thread_mir_admission_prevention_spec.spl` 2/2 PASS (`rc=0`), `shard_mem_clamp_spec.spl` 50/50 PASS (`rc=0`).
- **Contract inspection:** `scripts/bootstrap/phase-c-backend-commands.shs:410-416,424-426` permanently refuses `SIMPLE_FILE_WORKERS=0` / `SIMPLE_HIR_SHARDING=1` / `SIMPLE_MIR_SHARDING=1` / `SIMPLE_MIR_SHARD_INTERFACE_HIR=1` (`phased HIR/MIR/OBJ ... is permanently disabled; only file -> obj is supported (no compiler launched)`, `rc=2`) and defaults per-file builds to `pcb_file_workers_default=1`. The old blocker `blk_w1_phase2_mingw_1t` requested running the retired phased two-pass `BOOTSTRAP_VERIFY_BUILD_THREADS=1` route and is therefore obsolete. Per PR #21961 Carbon review (P1) and `tracking_acceptance_policy.md:24`, disposition is **`obsolete`** (`raw_status=closed-obsolete`, non-fix terminal) rather than `fixed`; the 3 new receipts (`stage=scripts`/`stage=seed`) verify the retirement guard and tree RSS policy while `stage=bootstrap` two-pass MIR is permanently retired.

### 3. `windows_stage_runnable_pe_admission_2026-11-07`

- **Selftest:** `sh scripts/check/check-stage-binaries-runnable.shs --selftest`:
  ```
  check-stage-binaries-runnable: selftest 14/14 fixtures correct
  PASS — selftest only, 14 fixture(s) checked, no scan requested
  RC_STAGE_SELFTEST=0
  ```
- **Specs:** `windows_stage_runnable_pe_repro_spec.spl` 1/1 PASS (`rc=0`), `stage_binary_platform_format_prevention_spec.spl` 4/4 PASS (`rc=0`).
- **Live scan against staged local MSVC Stage-2 `simple.exe`** (staged in scratch git repo `/c/dev/wt/tmp-stage-pe-repo/bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe`, immediately deleted after run):
  ```
  check-stage-binaries-runnable: probing bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe
  check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe --version -> rc=0 (ok)
  check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe compile -> rc=124 (crash)
  check-stage-binaries-runnable:   bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe native-build -> rc=2 (fail)
  FAIL — 3 invocation(s) executed across 1 binary(ies), 2 crashed/failed/wrong-arch: bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe:compile(crash,rc=124) bootstrap/stage2/x86_64-pc-windows-msvc/simple.exe:native-build(fail,rc=2)
  RC_STAGE_LIVE=1
  ```
- **Direct diagnostic stderr capture on `hello.spl` in `/c/dev/wt/tmp-pe-diag`:**
  ```
  === native-build ===
  SCV-E-ADMISSION: source-inventory-scope-unsupported: native entry must be inside the checkout
  NB_RC=2
  === compile (30s cap) ===
  CMP_RC=124
  ```
- **Honest verdict:** HELD as `verification_pending`. Code fix required: `check-stage-binaries-runnable.shs` stages `hello.spl` outside the checkout (`$TMPROOT/probe_$_n/hello.spl`), which Stage-2 `native-build` rejects with `SCV-E-ADMISSION`, and Stage-2 `compile --format=smf` times out (`rc=124`, 180s) on an un-warmed checkout.

### 4. `win32_process_observation_v4_unimplemented_hir_warmup_pool_refused_stage2_timeout_2026-12-16`

- **C selfcheck (LLVM 23.1.1):**
  `clang.exe -std=c11 -O1 -I src/runtime src/runtime/test/runtime_process_observation_v4_win32_selfcheck.c src/runtime/runtime_process_owned.c -o <scratch>/pov4_selfcheck.exe -ladvapi32 -lkernel32 -luser32 -lpsapi`:
  - `CLANG_RC=0` (3 CRT deprecation warnings on `getenv`/`sscanf` only)
  - `PASS: 0 failure(s)`
  - `RUN_RC=0` (scratch binary removed immediately)
- **Specs:** `win32_process_observation_v4_reproducer_spec.spl` 2/2 PASS (`rc=0`), `win32_process_observation_v4_prevention_spec.spl` 3/3 PASS (`rc=0`).
- **Live MSVC Stage-2 `workers=2` HIR warm-up pool admission evidence** (verified directly in `test_runner_build.log`, 9,626,380 bytes, and `compiler_cli_build.log`, 42,771,682 bytes, pin `56e6b9de0c24`, and cited in `watcher_client_stage2_evidence.txt`):
  - `test_runner_build.log`:
    - Line 21: `[hir-shard] admission SIMPLE_HIR_SHARD_WORKER_KB=3000000 source=override recorded_kib=0 budget_kib=3000000`
    - Line 23: `[hir-shard] admission worker estimate=3000000 kB (coordinator peak 572584 kB reserved for the coordinator only); warmup pool only, RSS guard authoritative`
    - Line 25: `[hir-shard] admission worker estimate=4194304 kB (coordinator peak 572584 kB reserved for the coordinator only); warmup pool only, RSS guard authoritative`
    - Line 26: `[file-worker] workers=2 (at most) hir_ledger=.../test-runner/hir/queue-15628-0 mir_ledger=.../test-runner/hir/mir-queue-15628-0`
    - Lines 7665, 7701, 15089, 15141, 23340, 23343, 27072, 30618, 34289, 37720, 44975, 45013, 48615, 51912: **10x `[hir-shard] done shard=0/2` and 6x `[hir-shard] done shard=1/2`** completed in parallel on Windows MSVC Stage-2; entered `phase=mir` cleanly.
    - Full-log counts: `[hir-shard] BLOCKED=0`, `warm-up pool refused=0`, `unsupported HIR worker=0`, `native_build_route=0`.
  - `compiler_cli_build.log`:
    - Line 31: `[file-worker] workers=1 (at most)` (clamped by free RAM headroom `22875656 kB`); **30x `[hir-shard] done shard=0/1`**.
    - Full-log counts: `[hir-shard] BLOCKED=0`, `warm-up pool refused=0`, `unsupported HIR worker=0`, `native_build_route=0`.
  - `task-5821` saved excerpt (`watcher_client_stage2_evidence.txt`): `workers=2` with `shard=0/2` (`lowered=71`) and `shard=1/2` (`lowered=73`, `lowered=49`).
  - **PR #21961 Carbon review correction (P0):** `test_runner_build.log` used cache key digest `1ee3d378e8d819d2b328af02748b44b37b5a2f9e18f26a585666e3ff17f412ee` (distinct from `compiler_cli_build.log`'s `f23ef5b5f33f7bb67af88bd0732d094ff0ba3e46acf0316987044e7e3d20ace5` — digest provenance mismatch!) and ran the `[file-worker]` route (which spawns workers via `process_spawn_async`, NOT `worker_hir_owner_start_borrowed_v1` / Process Observation V4). Neither log emitted `native_build_route: hir_workers=<n>` (`count=0` in both logs). Therefore `test_runner_build.log` does **NOT** prove POv4 warm-up pool admission. Status reverted to `verification_pending`, invalid `win_batch_a_20261229_pov4_s2_2w` receipt removed, and `blk_win32_pov4_stage2_rebuild` restored.

### 5. `coff_weak_external_judged_by_nm_size_refuses_windows_link_2026-12-25`

- **Specs:**
  - `test/01_unit/compiler/linker/hosted_extern_fabrication_fence_spec.spl` (CC unset): **33/33 PASS (`rc=0`)**.
  - `test/01_unit/compiler/backend/linker/coff_object_spec.spl`: **26/26 PASS (`rc=0`)**.
- **CI check (`gh run view 52351654725 --repo ormastes/simple --job=162056291562`):**
  Still **in progress** (`* Assemble SDK (windows-x86_64-msvc)`, running step `* Compile mandatory SDK binaries and backend plugin (fallback)`).
- **Honest verdict:** Upgraded `bug_classification.confidence` from `candidate` to `reviewed` (with `root_owner_ref=src/compiler/70.backend/backend/llvm_native_link.spl`, `review_ref=doc/08_tracking/evidence/win_essential_batch_a_2026-12-29.md`), updated passing receipts for both unit specs, and HELD as `verification_pending` under `blk_coff_weak_rebuilt_compiler_link` until `gh run 52351654725` completes.
