# Linux WSL post-build qualification (2026-12-16) — NOT RUN, compiler build failed

Status: **FAIL.** The self-hosted Linux compiler build failed at the Stage 4 link, so no post-build check ran.
Nothing in this file is pass evidence. Bug: `doc/08_tracking/bug/stage4_provider_abi_producer_source_skew_2026-12-16.md`.

## Build (run 8)

| field | value |
|---|---|
| host | WSL `simple-crt-check-20261212` (Linux x86_64) |
| source | `4e486d0340f7c3ff98b5a56197d3e2897cff4884` |
| producer | `rc-1.0.0-rc.76` linux-x86_64 (tag commit `7f9f9bc1d5a4`), `bin/simple-runtime` sha256 `12bc11db493ed6fb9eaeb751da0df9ea994ec810af50982b7389719501e3d3a1` |
| command | `scripts/release/cross-compile-platform-rc.shs`, platform `linux-x86_64`, phase 4, variant `release`, composition `core-host-slim`, `--runtime-path` backfill |
| progress | 16/16 MIR shards and native codegen, 0 failures (~11 h, peak RSS ~14.6 GB under a 16 GB cap) |
| outcome | `overall_status: failed`, `bin_status: failed`, `bin_sha256: none` |

Error (Stage 4 link):

```
error: focused native-build: LLVM native linking failed: Stage4 process provider failed: Stage4 process provider definitions differ from the exact ABI: rt_browser_renderer_namespaces_active, rt_browser_renderer_preini... (102 symbols)
```

The producer's compiled-in process-provider list (rc.76: 17 symbols on ELF) does not cover the 102 symbols the `4e486d0`
runtime defines. Details and recovery options are in the bug doc.

Log (kept locally, not committed):
`C:/dev/simple-linux-crt-wsl-20261212/wsl-compiler-build-console.run8-4e486d0-stage4-process-abi-skew.log`
(error at lines 232325 and 232356; receipt fields at 232367-232374). The post-build driver printed
`ABORT: build failed` and did not run.

## Post-build checks — all not run

| check | status |
|---|---|
| `simple --version` on the new binary | not run (no binary) |
| stage report (expected `stage2`) | not run |
| CRT specs and native CRT smoke (bug `crt_startup_providers_missing_and_unqualified_2026-12-11`) | not run |
| `test/01_unit/language/enum_match_dispatch_spec.spl` interpreter / runner default / native | not run |
| `test/03_system/feature/features/ui_ssr_hydration/ui_ssr_hydration_spec.spl --mode=interpreter` | not run |

### 1. Inherent enum receivers — PR #16210

Fix `738c93395b7` "fix(interp): dereference inherent enum receivers" (merge `4daefc0df13`) is in the `4e486d0` source.
Regression: `test/01_unit/language/enum_match_dispatch_spec.spl`. Not executed on a self-hosted Linux compiler.
Note for the rerun: a `simple test` run with no `--mode` is a second interpreter run, not native evidence
(`src/app/test_runner_new/test_runner_args.spl:48` defaults to `TestExecutionMode.Interpreter`).

### 2. SSR hydration — TODO 51 and 52

Both rows stay **open**. `doc/08_tracking/todo/todo_db.sdn` records one `fail` receipt per row
(`hydration51_linux_wsl_build_fail`, `hydration52_linux_wsl_build_fail`; `executed_count` 0, `stage` `none`,
`artifact_digest` `none`) and no disposition. TODO 51 needs a self-hosted `--version`; TODO 52 needs a receipt with stage
exactly `stage2` in interpreter mode. Neither is proven by this run.

## Follow-up (2026-12-18)

Re-tested on the completed Linux x86_64 `s2prod` build (`de5147a45b3493f522a267da3f5be52c6acc89dba10161b71e1870552648065f`, `Simple v1.0.0-rc.1`) in `doc/08_tracking/evidence/linux_wsl_postbuild_qualification_2026-12-18.md`: PR #16210 PASS (3/3 modes), CRT specs PASS (8/8), Native CRT smoke FAIL at HIR lowering (`build_rc=1`), SSR hydration TIMEOUT (TODO 51/52 remain **open**).
