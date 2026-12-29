# Release stage1 native-build crashes before producing any binary

Canonical ID: `release_stage1_native_build_worker_sigsegv_2026_10_20`

Status: OPEN. No cause or fix is recorded for the Linux signal 11 (2026-12-24, vpclean-l2; see blk_vpl2_release_yml_stage1_runner). A workaround is active in `.github/workflows/release.yml`
(build-bootstrap "Create distribution package", the test-runner block marked
`@workaround bug=release_stage1_native_build_worker_sigsegv_2026_10_20`).
Registered in `doc/08_tracking/bug/bug_db.sdn` (bugs_active + bugs); this dated record is
the authority for diagnosis and acceptance.

## Failure

release.yml `build-bootstrap` builds stage1 (`build/bootstrap/stage1/simple[.exe]`)
from `src/app/cli/bootstrap_main.spl` with the bootstrap-only Rust seed:
`native-build --source src/compositions/kernel_llvm_cranelift --source src
--entry-closure --mode dynload` (plus `SIMPLE_NATIVE_BUILD_RUST=1`). The stage1
`--version` command works. Every `native-build` that stage1 runs then crashes
in the compiler itself, before any binary is written:

- **linux-x86_64**: run 39357315407, job 118415237993, ref `work/rc1-ci-trial`.
  - `src/app/test_runner_new/main.spl`: parse finishes for 285 modules. The
    single worker then dies at `phase=hir` on
    `app.test_runner_new.test_runner_main`:
    ```
    error: native-build worker terminated with signal 11 before producing a binary; NOT a compile failure.
      A SIGSEGV/SIGABRT is a crash in the compiler itself; take a backtrace from the core (see /var/crash).
    ```
  - `src/app/mcp/main.spl` and `src/app/simple_lsp_mcp/main.spl`: HIR shard
    workers report `[hir-shard] owner=0/1@N status=CRASH exit=-139`. The summary
    is `completed_workers=1 failed_workers=25 failed_modules=25`, followed by
    `error: HIR aggregate failure; final worker and artifact publication blocked`.
- **windows-x86_64**: run 39357315407, job 118415238097. This run includes the
  seed fix from PR #3942, which reduced the stage1 link stubs to `stat64i32`,
  `strtok_r` and `swprintf`. All three stage1 native-builds (MCP, LSP-MCP, test
  runner) segfault immediately, with no compiler output:
  `Segmentation fault ... "$BINARY_TO_PACKAGE" native-build ...`.
  The remaining stubs are unconfirmed suspects. For example, `swprintf` is used
  by the Windows process-spawn wrapper path in `src/runtime/runtime_process.c`.

**Update (run 39362039541, job 118430432384).** The Windows segfault was caused
by `MSYSTEM=MINGW64`: the seed picked the GNU flavor and built the core-C
runtime with MinGW headers. release.yml now pins `SIMPLE_LINKER_FLAVOR=msvc`, and
PRs #3942 and #3953 fixed the system-symbol stubs. Stage1 then links with zero
stub warnings and no longer segfaults. Each stage1 native-build now fails
cleanly instead:
`fatal: called unresolved symbol rt_secure_temp_dir_set_parent (stubbed for link only)`.
That runtime symbol has no Windows definition in the stage1 link. The seed
fallback still applies on Windows for this reason. Linux in the same run still
fails with the HIR worker SIGSEGV (job 118430432407).

The Linux MCP builds hit the same crash on earlier runs. They were masked
because those builds are non-fatal ("source fallback remains available").

## Workaround

The test-runner block in release.yml tries stage1 first. When stage1 fails, it
rebuilds `src/app/test_runner_new/main.spl` with the same bootstrap-only Rust
seed and flags that produced stage1. The step prints which producer built the
runner. It records the producer in `bin/simple_test_runner.provenance` inside
the `.spk`, so the rc1 artifact states where the runner came from.

Workaround commit: the release.yml change that introduces the marker on
`work/rc1-release-win-linux` (PR #3930).

## Fix owner / next steps

- Get a backtrace of the Linux HIR worker crash on
  `app.test_runner_new.test_runner_main`. Keep the core, or run the worker
  under gdb with `SIMPLE_NATIVE_BUILD_WORKER=1`.
- Check whether the Windows crash is the same defect or comes from one of the
  three remaining fabricated stubs.
- Once stage1 builds the runner, remove the seed fallback in a separate linked
  change. The provenance file must then say `stage1`.

**Revalidated 2026-11-02: still plausible because OPEN. A workaround is active in .github/workflows/release.yml; no merged fix commit with a passing regression is cited in this doc.**

## Windows stage1 unresolved symbol — 2026-11-03 trace

The Windows stage1 abort `called unresolved symbol rt_secure_temp_dir_set_parent`
came from the boxed secure-temp adapters being defined only in
`runtime_native.c` (full-C owner). `e8186daac75` (2026-10-24, "provide boxed
secure-temp adapters in bootstrap archive") moved them into
`runtime_secure_temp_split_private.h`, which `runtime_secure_staging.c` (the
bootstrap archive owner, built on Windows) now includes, so the symbol is
defined in the Windows stage1 link on release/1.0.0. Covered by
`src/runtime/test/rt_secure_temp_split_native_all_selfcheck.c`. Still needed:
a release.yml Windows rerun to confirm, then drop the Windows seed fallback.
The Linux HIR-worker SIGSEGV half remains open.

## 2026-11-03 follow-up (status: fix-implemented-verification-pending)

Windows: C owners (runtime_native.c; bootstrap archive via runtime_secure_staging.c) already define the symbol (e8186daac75). The Rust runtime crate lacked an `extern "C"` twin; added in `value/sffi/file_io/file_ops.rs` with a unit test. NOT compiled here (disk < 15 GB): run `cargo test -p simple-runtime secure_temp_dir_set_parent` in an own target dir. Needs a release.yml Windows rerun.

Linux HIR-worker SIGSEGV: NOT explained by this symbol (a missing symbol aborts with "called unresolved symbol", not SIGSEGV, and the Linux link uses runtime_native.c which always defined it). Still needed: `ulimit -c unlimited; gdb -batch -ex run -ex bt -ex "info sharedlibrary" --args <stage1 native-build worker cmd from release.yml>`; record the faulting frame and whether it is in HIR lowering.

## 2026-11-08 native verification attempt (status unchanged: verification-pending)

No release.yml run had reached stage1 since 2026-10-22 (the last release/1.0.0
run, 39728999309, died on `sudo: a password is required` on a self-hosted
runner before the seed build). Both self-hosted Linux runners are offline, so a
fresh `workflow_dispatch` on `release/1.0.0` (0ee4e247c0d) landed on GitHub-hosted
runners: run 42457312983.

- linux-x86_64 job 128659173410 (07:05-07:11 UTC): step "Build native Linux
  x86_64/arm64 binary via bootstrap-only Rust seed" fails BEFORE stage1 —
  `cargo build --profile bootstrap -p simple-driver` does not link:
  `rust-lld: error: undefined symbol:` `simple_process_stdout_take_v1`,
  `simple_process_byte_adopt_v1` (referenced by `runtime_socket_nonblock.o`,
  `rt_local_unix_stage_stdout_v1` / `rt_local_unix_adopt_byte_endpoint_v1`) and
  `rt_process_stream_claim_launch_v2`, `rt_process_stream_launch_not_started_v2`,
  `rt_process_stream_publish_broker_v2` (referenced by `runtime_process_owned.o`,
  `rt_lg_launch_broker_mode_v2`). All five are owned by `runtime_process.c`,
  which the seed cannot compile. Filed separately as
  `release_linux_seed_link_undefined_process_bridge_symbols_2026_11_08` with a
  seed-only provider fix; that bug is upstream of this one.
- Consequence: the HIR-worker SIGSEGV could neither be reproduced nor ruled out
  on this run. This bug stays `verification-pending`. Next: once the seed links
  on a release.yml run, read the "Create distribution package" step of the
  linux-x86_64 job — `simple_test_runner built by: stage1` verifies the Linux
  half; a `WORKAROUND release_stage1_native_build_worker_sigsegv_2026_10_20`
  warning means it is still failing and the gdb step above is next.

## WA-W2-5 Audit (2026-11-26)

- **Classification:** `KEPT-WITH-REASON`
- **Disposition:** Kept `.github/workflows/release.yml:1006` (`# @workaround bug=release_stage1_native_build_worker_sigsegv_2026_10_20`) untouched. Run 42457312983 (2026-11-08) failed upstream at the Linux Rust seed link (`release_linux_seed_link_undefined_process_bridge_symbols_2026_11_08`, whose follow-up verification on `release.yml` `linux-x86_64` is still pending), so Stage 1 HIR-worker stability across Linux/macOS/Windows CI remains unverified.

## WA-P9 Audit (2026-11-26)

- **Current CI evidence (`55ed337beea`, PR `#11877`):** Per `doc/08_tracking/bug/phase_ladder_linux_phase2_stage1_sigsegv_hir_2026-11-26.md`, Run `45659415417` hit SIGSEGV during Linux Phase 2 driven by `stage1` at HIR module `480/1629`, and Run `45739034803` rung 2 later lost hosted runner communication at HIR module `291/1630` (likely VM memory/swap starvation rather than a captured SIGSEGV, with rung 1 succeeding after PR `#11850`). Phase 2 by `stage1` has not passed.
- **Workflow disposition:** Kept `.github/workflows/release.yml:1006` (`# @workaround bug=release_stage1_native_build_worker_sigsegv_2026_10_20 reason=stage1-native-build-worker-sigsegv`) and the Rust-seed fallback for `simple_test_runner`; removing this guard without fixing the underlying `stage1` HIR SIGSEGV would break release packaging on Linux. Verified `release_checker_contract_spec.spl` (2/2 pass) and `release_archive_layout_spec.spl` (2/2 pass).

## Linux x86_64 Verification Note (2026-11-26, Lane 1)

- Compiled and ran the upstream Linux seed-link witness
  `src/runtime/test/bootstrap_process_bridge_unavailable_selfcheck.c` with
  `clang -std=c11` against `src/runtime/runtime_bootstrap_process_bridge_unavailable.c`:
  **PASS** (`PASS bootstrap_process_bridge_unavailable: 5 seed bridges resolve and fail closed`).
- `.github/workflows/release.yml:1006` still carries
  `# @workaround bug=release_stage1_native_build_worker_sigsegv_2026_10_20`.
- Status remains `verification-pending`: verifying the stage1 native-build
  HIR worker fix requires a `release.yml` CI `linux-x86_64` / `windows-x86_64`
  run reaching stage1 `native-build` of `test_runner_new/main.spl` (cannot run
  full stage1 bootstrap on this host during P3a).

## 2026-12-18 Windows x86_64 Verification (carbon-w4)

- Verification (`633d8910f376`, `windows_x86_64`): `cargo test -p simple-compiler --lib -- --skip jit_sandbox_native --test-threads=8` (6036 passed, 4 unrelated failed, 13 ignored). Remains `verification_pending` awaiting `release.yml` CI stage1 `native-build` verification.

## 2026-12-28 Re-inspection (p1fix-lane8)

- `.github/workflows/release.yml` `@workaround` fallback block now sits at lines `1095-1122` (previously `1024-1051` / `1006` / `918`). Both stage1 (`1080-1091`) and seed fallback (`1114-1120`) run `native-build --entry-closure --entry src/app/test_runner_new/main.spl --mode dynload --threads "$RUNNER_THREADS"`, differing only in `--source` list, `EXTRA_RUNNER_ARGS`, and `SIMPLE_NATIVE_BUILD_RUST=1`.
- Cross-ref: `phase_ladder_linux_phase2_stage1_sigsegv_hir_2026-11-26.md` closed with zero HIR SIGSEGV in runs `48834464437` and `49067318904`, but no `release.yml` CI proof exists yet on `linux-x86_64` and `windows-x86_64` showing `simple_test_runner built by: stage1` with no `WORKAROUND release_stage1` warning and `Smoke packaged simple and test runner` passing.
- `.github/workflows/release.yml` left **untouched**; status remains `open` under `blk_vpl2_release_yml_stage1_runner`.

## 2026-12-29 CI Log Root Cause, Windows Fix & Local Dynload Repro (p10-lane5)

- **Windows job `161586094479` (run `52232472158`), stage1 failure:** all three stage1 `native-build` invocations (`simple_mcp_server.exe`, `simple_lsp_mcp_server.exe`, `simple_test_runner.exe`) aborted on `fatal: called unresolved symbol rt_process_start_identity (stubbed for link only)` (`EXIT_-1073740791` / `0xC0000409`). Root cause: `src/compiler_rust/runtime/build.rs:555` compiles `runtime_process_tree.c` into `simple_native_all.lib` while excluding `runtime_process.c`, so the Rust seed emitted a trap stub for `rt_process_start_identity` (105 stubbed symbols total).
  - **Fix:** moved `rt_process_start_identity` from `src/runtime/runtime_process.c` into `src/runtime/runtime_process_tree.c` next to `rt_proc_start_time`, declared it in `src/runtime/runtime_process_tree.h`, added assertions in `src/runtime/test/process_tree_selfcheck.c`, and updated `scripts/check/runtime_c_twin_allowlist.txt` hash `806d1bc5cb9e9a0a` -> `4081ac227d47601c`.
  - **Checks:** `process_tree_selfcheck` PASS (`-Wall -Wextra -Werror`), `check-runtime-no-duplicate-rt-symbols.shs` PASS (`2429 symbol(s), 0 duplicated`), `check-runtime-c-twin-bodies.shs` (`66 allowlisted`; `rt_process_start_identity` removed from `drifted`).
- **Windows job `161586094479` step 32 (`Smoke packaged simple and test runner`):** failed solely because the older workflow ran `grep "SPEC FILE VERDICT: .*executed=1 "` while the packaged `simple_test_runner.exe` actually passed 3/3 (`outcome=OK declared>=3 executed=3 passed=3 failed=0`, exit=0). Already fixed at `ff2987435fdb` (`.github/workflows/release.yml:1244` uses `grep -E "SPEC FILE VERDICT: .*executed=[1-9][0-9]* "`).
- **Linux jobs `161586094665` (`linux-x86_64` phase 1) and `161586094425` (`linux-aarch64` phase 2):** both failed mid-`build-next-phase-ci.shs` before reaching packaging; 0 SIGSEGV / 0 signal 11.
- **Local `test_runner_new` dynload repro (`stage2-84423ba4/simple`, `SIMPLE_BOOTSTRAP_PROCESS_TREE_RSS_CAP_KIB=16777216`, `--threads 2 --mode dynload`):** 0 SIGSEGV / 0 signal 11 across 1760/1760 HIR modules (`fork-m0`: 71/71 passed; `fork-m1`: 56/64 passed). Stopped after batch 6 withheld 8 modules on a distinct non-SIGSEGV ICE-caught failure: `hir-residency body reload refused` for `lib.nogc_sync_mut.sffi.host_heap` and `lib.nogc_sync_mut.sffi.host_target_code` (`EXIT_1`). No `simple_test_runner` binary or smoke spec run was produced locally.
- Status updated `open` -> `verification_pending` under `blk_release_yml_ci_stage1_runner_proof`; `.github/workflows/release.yml` left **untouched**.
