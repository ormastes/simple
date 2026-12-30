# Windows: native-build child JIT-loads the compiler closure from source (~4.9 GB / ~125 s before SCV admission); SCV inventory cold init is not the memory cost

- **ID:** `windows_scv_inventory_cold_init_memory_2026-11-07`
Status: VERIFICATION_PENDING (P2) — 2026-12-20 wave1-vp: PR #18830 cold-init zero-dict-copy landed; awaiting deployed Stage-3/4 RSS/wall measurement
- **Priority:** P2
- **Area:** `src/app/cli/native_build_main.spl` coordinator run from source by `bin/simple.exe` (not `src/app/compiler_entrypoint/inventory_events.spl`)
- **blocked_by:** phase3 self-hosted native-build deploy

## Re-scope (2026-11-07)

The original premise (cold SCV inventory init uses > 3.8 GB) is wrong.
`bin/simple.exe native-build` interprets/JITs the whole `native_build_main`
closure (src/compiler, src/lib, src/app; `[engine-demotion] reason=hybrid-interp-splice`)
and that load alone peaks at about 4.9 GB and takes about 125 s, BEFORE
SCV admission starts. The original probe (killed at 3818 MB after 44 s) was
still inside this load phase.

Binary: `bin/simple.exe` in a worktree at `fe52a1431e6` (origin/release/1.0.0, 2026-11-07).
Harness: PowerShell poll of `PeakWorkingSet64` every 250 ms, RSS timeline every 5 s.
Entry: two-line `test/scvmem_probe/hello.spl`; command
`bin/simple.exe native-build --backend cranelift --refresh-source-authority --entry-closure --entry test/scvmem_probe/hello.spl --runtime-bundle core-c-bootstrap --output test/scvmem_probe/hello.smf`
with `SIMPLE_BUILD_TRACE=1`.

| Run | Peak RSS | Wall | What it shows |
|---|---|---|---|
| run6, cold init, admission refused 1 ms after it started | 4867 MB | 126 s | No inventory work ran, same peak |
| run5, warm (no cold init) | 4898 MB | 129 s | Same peak without cold init |
| Both runs, at about 40 s | about 4.1 GB | — | Matches the original probe |
| run4, cold init that succeeded | 3.6–4.3 GB during admission | about 386 s admission | Cold init costs wall time, not RSS |
| `test --coverage` on a 1-spec dir | a child reached 5050 MB | hit the 600 s cap | Reproduces the reported shape |
| plain `test` on the same dir | 332 MB | 56 s | Without coverage the run stays small |

Disk: one cold-init run wrote about 295 MB to `<worktree>/build`, of which `build/scv` is 34 MB.

## Fix direction

A compiled native-build route or a precompiled worker, so the coordinator
does not load the compiler closure from source. Depends on the phase-3
self-hosted native-build deploy. Target unchanged: < 1 GB RSS and < 30 s for a
single-spec dir, pinned by a perf spec (a spec now would fail regardless of
inventory changes).

## Related

- `native_build_cold_init_admission_wall_386s_2026-11-07` (the real cold-init cost: wall time)
- `test_single_spec_dir_mcdc_manifest_contract_panic_2026-11-07`
- `coverage_test_flag_times_out_and_mcdc_no_probes_windows_2026-11-03`
- `windows_scv_inventory_cold_init_untracked_walk_slow_2026-09-13`
- `scv_inventory_cold_rescan_935s_per_tree_change_2026-09-26`

## Triage (2026-11-24)
Not a memory-accounting/admission decision bug: the cost is the source-loaded
compiler closure in the coordinator. Still OPEN and blocked on the phase-3
self-hosted native-build deploy; no change made.

## Plan 3 Z17 Verification (2026-12-16)
- `IMPL_SHA`: `18f4c646ff8e40ff0f68dc1e509c2cbd394eb819`
- Contract assertions in `test/01_unit/app/cli/worker_failure_reason_fallback_spec.spl` (9/9 examples PASS on Stage-4 `rc.71` `--mode=interpreter`, sha256 `819e6f2594120da21d5a6cba9fc7036d86f3ac8e34010a6289dc8c757fd8776b`) verify that `src/app/cli/native_build_main.spl` routes through pre-SCV cache/authority admission (`native_build_cache_admit_at_v1`) and in-process worker paths (`one_worker_inline_pool`, `one_worker_inline_pool_selected`, `native_build_inproc_inline_admitted_v1`), and that this document records the `~4.9 GB` / `~125 s` source-closure load blocker.
- Status stays OPEN, blocked (`blk_win_compiled_native_build_deploy`) awaiting Windows compiled self-hosted `native-build` coordinator deployment to eliminate the `~4.9 GB` / `~125 s` source-closure load and meet the `< 1 GB RSS` and `< 30 s` single-spec target.

## Blocker Sync (2026-12-18)
- Transitioned shard status `open` -> `blocked` matching active `bug_blockers` (`blk_win_compiled_native_build_deploy`; `host_dependency`).


## 2026-12-18 — Carbon Wave A W2 Windows Measurement

- Lane `qsw-w2` (`ef51cbf6f7ed`, `windows-x86_64`, deployed `rc-1.0.0-rc.71`): live Windows measurement confirmed SCV `cold-init` (`109,979` lines, `53,443` events) + `cold-apply` exceeds the 180s lane timeout (`175,040ms` / CPU `134.89s` / `161 MB` WS, and `High`-priority `179,056ms` / CPU `137.02s` / `162 MB` WS), while warm runs with snapshots/dirty state printed `6x [scv] decode progress=50000/53558` (~60s) + 74s HIR (`2,982 MB` WS).
- Held **BLOCKED** under `blk_win_compiled_native_build_deploy`.

## 2026-12-23 — Wave 5A Lane 5A-4 Pre-verification

- Source `63867a0a3d88bc791b760e216578efddff020026` (`windows_x86_64`, `SEED` sha256 `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`):
  - `SEED test test/01_unit/app/cli/worker_failure_reason_fallback_spec.spl test/01_unit/app/compiler_entrypoint/inventory_cold_init_zero_dict_copy_spec.spl --mode=interpreter`: 9/9 + 3/3 PASS (`rc=0`)
- Added `stage4_interpreter_sh` and `windows_compiled_native_build` selector groups to `bug_scope_selectors` (PR #19470).
- Kept **VERIFICATION_PENDING** for Wave `5C-4a`. Evidence: `doc/08_tracking/evidence/wave5a_lane4_2026-12-23.md`.
