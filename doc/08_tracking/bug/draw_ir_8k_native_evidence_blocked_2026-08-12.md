# DrawIR 8K Native Evidence Blocked — 2026-08-12

Status: VERIFICATION_PENDING (held 2026-12-23, vpclean-l1). The native 8K row exists on Stage 2: 20 frames, 0 mismatches. Missing: the three CLI and damage specs on a current Stage 4; the Stage 4 receipts are of 2026-12-16. See `doc/08_tracking/evidence/vpclean_l1_2026-12-23.md`.

Previous status: VERIFICATION_PENDING (P2) — 2026-12-20 wave-c2a: trimmed 8K bench to 4-module CPU DrawIR leaf closure (unit specs 25/25 PASS); Dec-18 Stage-2 hit 8 GiB cgroup cap on unit 2/4 (draw_ir.spl), awaiting post-PR-#18687 Stage-2/Stage-4 native build
Status re-verified 2026-08-17 by source inspection (triage shard 01).

The canonical retained-damage benchmark is
`test/05_perf/graphics_2d/draw_ir_damage_8k_bench.spl`. It measures twenty
7680x4320 CPU DrawIR frames with one changing 256x128 damage rectangle, keeping
seed and final full readback outside timing.

No production performance row is available on this host:

- `bin/simple_native --version` terminated with signal 11.
- `bin/simple run ...` identified itself as the Rust bootstrap seed, then its
  interpreter run was killed by the 60-second resource guard at 2,454,572 KiB
  peak RSS before producing frame results.
- A seed-driven `native-build` with entry closure, aggressive optimization,
  and `core-c-bootstrap` exceeded its explicit 300-second watchdog and produced
  no executable.

GDB localized the deployed self-hosted `--version` crash to a call through
address zero while entering `cli.main_part2.filter_internal_flags`. That helper
alone used `for arg in args`; its adjacent working flag cleaner used indexed
array traversal. The source now uses the indexed form and has a source-contract
regression. The deployed binary could not rebuild itself: its `native-build`
path separately passed a boxed value (`0x12`) to `rt_env_set` and crashed in
`strlen`. A no-stub seed-assisted build over narrowed `src/lib` roots still
timed out after 300 seconds without an artifact. Therefore the source repair is
not yet promoted as a verified self-hosted executable fix.
The encompassing CLI source-contract file currently reports 11/15 assertions
passing; four unrelated existing assertions fail, so this change has source
contract coverage but no green-file verification claim.

This blocks an honest pure-Simple DrawIR 8K/80 claim. Do not promote primitive,
interpreter, cached-replay, or compile-time observations as a frame result.
Resolution requires a verified self-hosted executable or a bounded successful
native build, followed by the benchmark's p50/p95, checksum, RSS, fallback, and
readback receipt.

## 2026-08-17 triage — BLOCKED, not re-measured in this lane

Read and left OPEN with its blocker intact. Deliberately **not** re-measured
here rather than reported on weakly: closing it requires either a working
self-hosted `native-build` or a QEMU/board evidence run, and both are outside
this lane's budget and permissions (one test process at a time, no main-compiler
build).

One relevant fact measured today that bears directly on the native-artifact half
of these blockers: `bin/simple native-build` currently fails outright on a
twelve-line struct probe with `error: semantic: undefined field 'kind': cannot
access field on value of type 'nil'` (gate:
`scripts/check/check-aot-smoke.shs` → `FAIL — AOT lane broken`). So the AOT lane
is broken ahead of any performance question — a native-renderer or DrawIR
artifact build cannot succeed while that holds, and re-attempting these
benchmarks before it is fixed would only re-derive the same blocker. Detail:
`doc/08_tracking/bug/aot_llvm_void_type_struct_probe_2026-08-10.md`.

## Triage 2026-09-13
Reconfirmed: same family as gui_8k_native_renderer_artifact_build_timeout_2026-08-13
(native-build artifact cannot be produced within the evidence bound on this
host). Needs a working self-hosted native-build path or GPU/board evidence
run, outside a single-bug budget. Left OPEN, no code change attempted.

## 2026-12-16 Wave 9d Lane Z7 — CLI/DrawIR regression verified, 8K native-build still BLOCKED

Verified on Windows Stage-4 `rc-1.0.0-rc.71` (`bin/release/x86_64-pc-windows-msvc/simple.exe`, SHA-256 `3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f`):

1. `simple.exe --version` printed `Simple v1.0.0-rc.1` and exited 0 (no SIGSEGV).
2. CLI source-contract and `filter_internal_flags` regression coverage (`IMPL_SHA=f261e3ce0d79b2a43362a1d034b68d2f930c72d4`):
   - Repaired 3 stale assertions in `test/01_unit/app/cli_native_build_main_contract_spec.spl` (tab delimiter in `driver_entry_closure_core.spl`, `driver_aot_emit_archive_v1` move to `driver_aot_optional_packaging_v1.spl`, sparse-checkout guard for `src/compiler_rust/...`) -> 16/16 pass (`--mode=interpreter`).
   - Extracted `cli_internal_flag_action` in `src/app/cli/_CliMain/startup_policy.spl`, wired `filter_internal_flags` in `src/app/cli/_CliMain/main_and_help.spl` while keeping indexed `while i < args.len():` traversal, and added `test/01_unit/app/cli/filter_internal_flags_spec.spl` -> 5/5 pass (`--mode=interpreter`). Two production mutations (`main_and_help.spl` `for arg in args:` regression and `startup_policy.spl` `--timeout` `skip_next` omission) failed RED as expected and were restored GREEN.
3. Retained-damage DrawIR unit coverage (`--mode=interpreter`):
   - Fixed `rc.71` interpreter incompatibilities in `src/lib/common/ui/draw_ir.spl` (`match` on `Option` instead of `.is_some()` in `draw_ir_command_has_unsupported_v4_state`/`draw_ir_commands_schema`, and `command_count += batch_cmd_count` in `simple_2d_draw_ir_adv_composition_plan`) and added `test/01_unit/lib/common/ui/draw_ir_retained_damage_spec.spl` -> 3/3 pass.
4. Native 8K benchmark build attempt (`test/05_perf/graphics_2d/draw_ir_damage_8k_bench.spl`):
   - `simple.exe native-build --source src/compiler --source src/app --source src/lib --source test/05_perf/graphics_2d --entry-closure --entry test/05_perf/graphics_2d/draw_ir_damage_8k_bench.spl --timeout 300 -o build/native/draw_ir_damage_8k_bench.exe` failed at SCV admission after `188931 ms` (`[scv] cold-init scan done events=53091`):
     `SCV-E-ADMISSION: directory-alias-inventory-invalid (owner: path_final_existing failed for alias 'C:/dev/simple/.worktrees/plan3-draw-ir-8k-20261216/src/app/mcp_t32': PATH_IDENTITY_OPEN)`.
   - Root cause on this worktree: `cli_native_build_admission_roots_v1` unconditionally includes `"src"`, and `src/app/mcp_t32` symlinks to `../../examples/10_tooling/trace32_tools/t32_mcp`, which is absent in the 51% sparse checkout. No executable was produced, and no native 8K p50/p95, checksum, RSS, fallback, or readback measurement is available.
   - Bug remains **OPEN** until `draw_ir_damage_8k_bench` compiles and executes natively on a full/admitted checkout with full p50/p95, checksum, RSS, fallback, and readback receipts.

## Blocker Sync (2026-12-18)
- Transitioned shard status `open` -> `blocked` matching active `bug_blockers` (`blk_scv_sparse_mcp_t32_and_native_8k_bench`; `environment`).

## 2026-12-20 — Wave C2-A Trimmed CPU Leaf Closure & Stage-2 Cgroup Verification (`linux_aarch64_gb10`, `source_sha=301a29b2b83038ba1beaeb78c502125b5f8f57ad`)

- Added leaf pure-CPU DrawIR retained-damage surface and prepared-plan executor `src/lib/common/ui/draw_ir_cpu_damage.spl` and trimmed `test/05_perf/graphics_2d/draw_ir_damage_8k_bench.spl` to CPU `common.ui.draw_ir*` leaf imports (`328` modules -> **`4` modules**), preserving the full `7680x4320` (`33,177,600`-pixel) CPU framebuffer, content-bound prepared damage plan, stale content-identity fail-closed guard (`prepared-damage-stale-content-identity`), 20 timed frames, full-frame readback verification, and all `draw_ir_damage_8k_*` stdout receipt keys.
- Verified unit regressions on Rust seed (`sha256:c5c106ccbc9713b42eae4bc49d45678c3dca7bf89cf011b40e7d98d608871b23`):
  - `test/01_unit/app/cli_native_build_main_contract_spec.spl`: `16/16 PASS` (`388ms`)
  - `test/01_unit/app/cli/filter_internal_flags_spec.spl`: `5/5 PASS` (`306ms`)
  - `test/01_unit/lib/common/ui/draw_ir_retained_damage_spec.spl`: `4/4 PASS` (`228ms`)
- Tested native compilation of the 4-module `draw_ir_damage_8k_bench.spl` closure via Dec-18 Stage-2 LLVM (`/tmp/p1-boot-s2/stage2/aarch64-unknown-linux-gnu/simple`, `sha256:d49786bf6ddd84545a3ca1f4467f0acb09c155fa3b179a853b0f0e1b899edb4f`) under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 -- timeout 240`:
  - Entry closure selected `4` modules (`coordinator peak 752,272 KiB`).
  - Under `SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY=1` (`SIMPLE_FILE_WORKERS=1`, `--threads 1`), unit `1/4` (`draw_ir_v4_state.spl`) compiled cleanly in `3.08s` (`rss_mib=469`), then unit `2/4` (`src/lib/common/ui/draw_ir.spl`, 1,018 lines) hit the `MemoryMax=8G` cgroup cap (`oom-kill`, `rc=143` at `21.1s` CPU) due to pre-PR-#18687 unreclaimed SCV/surface heap in the Dec-18 Stage-2 binary.
- Transitioned `open` -> `verification_pending` awaiting native 8K bench compilation and execution on a post-PR-#18687 rebuilt Stage-2/Stage-4 compiler. Evidence: `doc/08_tracking/evidence/wave_c2a_2026-12-20.md`.
