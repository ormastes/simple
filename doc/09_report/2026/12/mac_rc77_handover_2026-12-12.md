# Handover: macOS fixes and the 1.0.0 RC on `release/1.0.0` (Apple M4, aarch64-apple-darwin)

Snapshot: 2026-12-11 ~17:30 KST. This continues the agy handover
`~/.gemini/antigravity-cli/brain/e7eccd6f-5b04-4919-b05f-454e878c3b0f/handover.md`;
read its "What the running script does" section for the build pipeline.

## Status

| Area | Status |
|------|--------|
| Earlier macOS fix PRs (#15705 #15791 #15833 #15887 #15888 #15934 #15951 #15960 #15991) | Landed earlier |
| PRs from this session | **3 landed** (listed below) |
| 11-binary RC build and local deploy (`task-3171`, PID 80006) | **Running**: `[2a-slim]` done about 15:34; now `[2b]` P4a debug CLI (spy/xray), HIR 473/1732, 0 failures (17:19) |
| Post-deploy checks, live specs, `rc.77` staging | Pending: they need the build |
| Tracking closure (mark TODOs done, close bugs) | Pending: they need the build's evidence |
| Push `rc-1.0.0-rc.77` and publish the GitHub release | **Not allowed until the user approves** |

## Crash point and resume (18:13 KST)
- **Where it stopped:** `task-3171` (PID 80006) died at 18:13, during `[2b]` P4a debug-CLI HIR (about 372/1732 modules, `cached=881`, `failed=0`).
- **Cause:** the build did not fail. The RSS watchdog's macOS process observer errored once (`observer_errors=1`, `observer_restarts=1`). The `observation_failure_mode` was `enforce`, so it exited with `status=rss-measurement-failed` and `exit_status=89`. There were `independent_oom_kills=0`.
- **Evidence:** `stage-p34-top/logs/p4-cli-debug-xray.log.rss.env` and the tail of `p4-cli-debug-xray.log`.
- **Resume:** started at 18:14 in `/Users/ormastes/work/mac_rc` with
  `caffeinate -dims sh -c 'sh ./run-step2-synced.shs && sh ./deploy-local-release-bins.shs' > logs/resume_20261211-181429.log`.
  - Run the step script directly. Do not use the original task-3171 wrapper, which deletes `slim-bootstrap/simple`.
  - Same HEAD and a warm `cli-debug/cache` set `RESUME_WARM_CACHE=1`. The existing `slim-bootstrap/simple` (15:34, codesigned, 64 MiB stack) skips `[2a]`. The resume restarts at `[2b]` on the warm cache.
- **If it dies with exit 89 again:** the observer is flaky on this host.
  - The watchdog accepts `--observation-failure-mode=diagnostic`; see `repo/scripts/resource/process-tree-rss-watchdog.pl:1272`.
  - Diagnostic mode lets the workload continue, but it waives an enforced guard. Ask the user before switching.
  - Another option is to file a bug on the Darwin observer error.

## Landed on `release/1.0.0` this session
- **#16040** (merge `22adf09c622`)
  - Spec fix: `test/01_unit/compiler/hir/imported_callable_bound_and_has_sugar_spec.spl` imported `Module`, which doesn't exist; it now uses `ParserModule`.
  - Dated audit notes on TODOs 292, 320, 321, 325, 415, 868, 960, 1099, 975 and 1103. No status changed.
- **#16049** (`e269ac95a38`): Windows parity for the macOS CRT. The Mach-O start stubs in `src/runtime/startup/macos/{arm64,x86_64}/start.{S,spl}` no longer export a `_main` alias, which collided with the program's own `main`. The single entry is `__start`, which `startup_target_selector_v1.spl:115` already expects.
- **#16056**: resealed `todo_db.sdn`. #16040 and #16052 together had left two `.csm` seal files on it. `check-sdn-crc32-sealed.shs --rev origin/release/1.0.0` now passes (1346 files, 0 stale).
- #16052 is from another session. It is docs only: the macOS dyld/libSystem CRT lifecycle design and TODO #1150.

## Not landed, on purpose
- TODO #1150 (`__spl_exit` exits through libSystem `exit`): my commit `71748ec7d40` is in worktree `/Users/ormastes/work/mac_crt1150`, branch `work/macos-crt-libsystem-exit-20261211`, and was never pushed.
- It duplicates **#16083**, an open PR from another session (`work/prsb-wave2-crt-followup-20261211`) that touches the same files.
- #16083 says it must not merge until native evidence comes from its cross-host CI lanes. **Do not force-land it.**
- Delete my worktree once #16083 lands.

## Results from the old binary (Dec 7 `bin/simple`) to re-run on the new build
| Check | Result |
|-------|--------|
| `scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` | PASS |
| `find doc/06_spec -name '*_spec.spl'` | Empty: PASS |
| `simple check` on `src/compiler`, `src/lib`, `src/app/mcp`, `src/app/simple_lsp_mcp` | FAIL: 8, 64, 709 and 247 errors, all "missing module surface". Likely caused by the stale binary. |
| `native-build` of `imported_callable_bound_and_has_sugar_spec` | SEGV in `native_capsule_mir_identity_unscoped_v1+1228`, on the old binary |
| `explicit_import_beats_package_sibling_spec` | Not finished |
| Highest remote RC tag | `rc-1.0.0-rc.76`, so next is `rc.77` |

Logs: `/private/tmp/claude-501/-Users-ormastes-simple/b481467e-4007-4e17-a933-f76ccf1a23e8/scratchpad/chk_*.log` and `nb_*.log` (scratch, may be cleared).

## Closure audit findings (commit `1c78b53712a`, landed in #16040)
- None of the 8 TODOs can be closed yet. Each needs evidence from the Wave 5 build:
  - a full-CLI run, a Stage-3 probe or a `.gputrace` capture;
  - 320, 960 and 1099 were not fixed by any of the merged PRs.
- The "13 macOS bugs" could not be found as a set.
- Bugs already closed: `crash_handler_and_fork_bridge_absent_from_seed_macos`, `macos_test_runner_monitor_spawn_crash`, `wm_metal_glass_multi_receipt_opacity`.
- Still open, each with a named remaining step:
  - `bootstrap_macos_blocked_seed_compile…`
  - `llm_caret_native_closure_admission`
  - `macos_test_runner_blocked_inline_unsafe…`
  - `macos_vulkan_2d_vector_font_empty_batch…`
  - `profile_hir_workers_darwin_only…`
  - `gui_web_2d_retained_metal_simd…`
  - `self_hosted_symbol_table_hirtype…`
  - `gpu_glyph_rasterization…`
- Closing a bug requires the close-evidence check to see **two existing specs per bug**, one reproducing it and one guarding against it. Several bugs need these written first.
- The unique-ids check fails on 17 bug shards other sessions wrote today. That is not ours.

## What's left (in order, with estimates)
1. **`task-3171`** finishes `[2b]` (about 3–5 h). Then `[2c]`/`[2d]` and the deploy follow (about 3–5 h).
   - Completion means the 22 binaries under `/Users/ormastes/simple/bin/release/aarch64-apple-darwin{,-macho}/` have mtimes after 11:22.
   - The P4a log is `stage-p34-top/logs/p4-cli-debug-xray.log`. Several processes write to these logs, so per-line `done=` counts are interleaved and not a rate.
2. **Binary checks** (about 10 min):
   - `codesign --verify --strict` on all 22.
   - `LC_MAIN` stack size is 67108864.
   - `simple` has no `__xray`/`__LLVM` sections and `simple-debug` has `__xray_fn_slots`.
   - Hello world with `SIMPLE_CC=/usr/bin/false`.
3. **W5-A and live specs on the new binary** (about 1–2 h):
   - Re-run `simple check` on the 4 trees, the 2 HIR specs (native, check stdout for `ok` and no `FAILED`), and the MCP stdio and Darwin `.dylib` specs.
   - Run `matrix-bench/run-4cell-and-perf.shs`.
   - Run `qualify-and-stage-rc.shs 1.0.0-rc.77` and `stage-extra-rc-assets.shs 1.0.0-rc.77`.
4. **Closure PR** (about 1–2 h): mark the TODOs that now have evidence done, write the per-bug specs, close bug shards with `bug-db-shard.shs write`, reseal, and leave exactly one `.csm` per file.
5. **DB audit** for open, unblocked macOS-only bugs or TODOs (about 15 min).
6. **Ask the user** before pushing `rc-1.0.0-rc.77` or running `publish-and-verify-gh-rc.shs`.

Total is about 8–14 h. Nearly all of it is build time.

## Gotchas
- Run `unset GITHUB_TOKEN GH_TOKEN` before `git push` and `gh` (an `env -u` in a shell variable fails in zsh).
- `/Users/ormastes/simple` is git read-only, and its status must stay `A 63665`.
- Use worktrees under `/Users/ormastes/work/` (`mac_fix_w5`, `mac_crt` and `mac_crt1150` exist). Their branches are already merged or deleted except `mac_crt1150`.
- Other sessions (and the user) merge PRs on this account while checks are pending. After a merge, verify with `git merge-base --is-ancestor <sha> origin/release/1.0.0` and re-run the seal check.
- Known macOS CRT gaps not fixed here:
  - The start stubs read argc/argv from the stack, but dyld (LC_MAIN) passes them in registers.
  - Mach-O has no `__init_array_*`; per #16052 this is dyld `__mod_init_func`/`__mod_term_func`.
- Never `rm -rf build`. Don't overload the machine while the RC build runs. The native-build workers are interpreted and CPU-bound.

## Update 2026-12-12: the resume reached the link, failed, was fixed, and was restarted
- The resume ran `[2b]` through codegen, then failed at link (exit 1) at about 00:00:
  - Error: "Stage4 dynamic-loader provider definitions differ from the exact ABI".
  - Cause: CBS-W3 (`0d16a95b503`) added `spl_dynlib_admit_exact_v1`, `spl_dynlib_admit_exact_checked_v1` and 5 `rt_*` imports to `runtime_dynload.c`, but did not update `stage4_symbol_closure.spl`.
- **Fixed and landed in #16232** (merge `1a4083f391a`). A probe confirmed it:
  - `exact_macho_ok`: false → true.
  - Hidden and forbidden symbols are still rejected.
- The validator is compiled into the producer binary, so the build has to start again from `[2a]`.
  - `repo/` was moved to `1a4083f` (detached) and the build restarted: `logs/rebuild_<ts>.log`, background task b0yolremz.
  - Expect about 8–14 h.
- `stage4_contracts_provider_spec.spl` already errors at `stage4_symbol_closure.spl:550` ("dict key not found: simple_contract_check"), even on base. This is pre-existing, and the next step is to re-check it on the new binary.
- Worktree `/Users/ormastes/work/mac_dynabi` can be deleted.
- 2026-12-12 08:00: the clean rebuild at `1a4083f` failed in `[2a-slim]`: 16 modules were "withheld", reported as `lowering_failed`.
  - The cause was worker `2/3@0` exiting 1 before it claimed any module, with an empty stderr (`slim-bootstrap/cache/hir/mir-queue-45004-0/diagnostics/`).
  - No real lowering error was logged, so this is treated as a transient worker crash.
  - Retried on the warm slim cache: `logs/rebuild_<ts>.log`, background task b9bdic6cc.
  - If the same 16 modules fail again, it is real: reproduce `lib.common.crypto.constant_time` standalone.

## Session stop, 2026-12-12 ~08:15 KST
- **Build:** the RC build is still running in the background in `/Users/ormastes/work/mac_rc`, log `logs/rebuild_20261212-0805*.log`.
  - It now uses 6 threads. The 4-thread script is saved as `logs/run-step2-synced.shs.bak-4threads`.
- **TODO #1150:** landed through #16083, from another session. My duplicate commit `71748ec7d40` was dropped.
- **Next:** steps 2–6 of "What's left", run against the new binaries. Do not push `rc-1.0.0-rc.77` or publish without the user's approval.
