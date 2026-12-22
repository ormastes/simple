# Wave P3 TODO Verification & Drain Evidence (2026-12-22)

- **Lane:** `wave-p3-todo-drain` (`release/1.0.0`)
- **Branch:** `work/rel100-carbon-wave-p3-todo-drain-20261222`
- **Base Commit (`source_sha`):** `5f1e910f36e351bc89c58959a4b08dbde7eb362b`
- **Host / Environment:** `linux_aarch64_gb10` (`Linux 6.17.0-1032-nvidia aarch64`, headless: `DISPLAY` unset, `WAYLAND_DISPLAY` unset, no `libspl_winit*` artifact found in worktree)
- **Frozen Seed Binary:** `<wave-p-base-seed>` (`stage=seed`, `execution_mode=interpreter`, `backend=rust_seed`, `artifact_digest=b971462491a23d668f82529274bed61f1fa738cad10d7ef8bcfbb326270668d5`)
- **Build Policy:** zero Cargo builds or tests run; `SIMPLE_LIB=src SIMPLE_FILE_WORKERS=1 <wave-p-base-seed> test <spec> --mode=interpreter`
- **Scope:** 4 TODOs (`#1572`, `#581`, `#583`, `#729`)

---

## Disposition Summary

| TODO | Priority / Area | Prior -> New Status | Dry-Run Verdict (`--dry-run`) | Reason Held |
|---:|---|---|---|---|
| `#1572` | `P2` / `gui` | `verification_pending` -> `verification_pending` | `refused_contradictory_failure` (`rc=1`; was false-close `allowed_route_complete`, `rc=0`) | Plugged vacuous `route_ref` (`execution=native;backend=vulkan`) -> `linux_vulkan` with `execution=native`; `live_window_vulkan_present_spec.spl` failed 1/5 on frozen seed (`font_atlas_pixel_count` private visibility); interactive `DISPLAY`/`WAYLAND_DISPLAY` + `libspl_winit.so`, Stage-4 native binary, cross-platform window present, and 60-min/30-min soaks (G6-G8, Q05-Q07) remain unmet. |
| `#581` | `P1` / `browser` | `open` -> `open` | `refused_wrong_route` (`rc=1`) | Seed interpreter specs pass (15/15, 18/18); `jit_sandbox_native.rs` still caps `MAX_ARGS=8` and `MAX_HOST_FUNCTIONS=128`, rejects fn values per D11, hybrid JIT (`simple run`) status 8 and pure-Simple `rt_jit_sandbox_*` (`#585`) remain open. |
| `#583` | `P1` / `browser` | `open` -> `open` | `refused_wrong_route` (`rc=1`) | Seed interpreter specs pass (15/15, 18/18); `fib(35)` +53% overhead vs 5% target, linear runtime calls past deadline, non-transient heap/code pages unfreed, Mutex poison under `panic=unwind`/`panic=abort` (`#588`), and pure-Simple `rt_jit_sandbox_*` (`#585`) remain open. |
| `#729` | `P1` / `compiler` | `open` -> `open` | `verification_pending` (`rc=1`) | Seed interpreter specs pass (3/3, 52/52); added explicit `linux_aarch64_seed` selectors matching existing criteria; `crit_todo729_full_matrix` (A01-A16 native/JIT/interp parity and C/Rust/Go/Bun comparisons across Linux + Windows on Stage-4 CLI) remains `not_run`. |

---

## Live Spec Execution Results (`5f1e910f36e351bc89c58959a4b08dbde7eb362b`)

| TODO | Spec Path | Verdict | Counts | Duration | Notes |
|---:|---|---|---|---:|---|
| `#1572` | `test/03_system/app/game/feature/web_window_shell_spec.spl` | `PASS` (`outcome=OK`) | `3/3` | `869 ms` | Software/shell contract green |
| `#1572` | `test/03_system/app/game/feature/prefab_lifetime_spec.spl` | `PASS` (`outcome=OK`) | `3/3` | `4023 ms` | Companion Game SDK lifecycle check green |
| `#1572` | `test/03_system/app/game/feature/live_window_vulkan_present_spec.spl` | `FAIL` (`outcome=ERROR`) | `4/5 pass, 1 fail` | `14479 ms` | Example 4 failed: `semantic: private fn font_atlas_pixel_count of module src/lib/nogc_sync_mut/text_layout/font_types.spl is not visible to src/lib/gc_async_mut/gpu/engine2d/backend_vulkan_font.spl; mark it pub or export it`. Examples 1, 2, 3, 5 passed (`parity_vulkan_available=true`, `parity_backend_name=vulkan`, `parity_readback_source=device_readback`, `parity_mismatches=0`, `live_vk_window_backend=offscreen_compositor`). Logged transient `vkCreateDevice` retries (`VK_ERROR_INITIALIZATION_FAILED (-3)`) before succeeding. |
| `#581`, `#583` | `test/01_unit/lib/nogc_sync_mut/jit/jit_sandbox_seed_spec.spl` | `PASS` (`outcome=OK`) | `15/15` | `435 ms` | Rust seed sandbox regression green |
| `#581`, `#583` | `test/01_unit/lib/nogc_sync_mut/jit/jit_sandbox_host_survival_spec.spl` | `PASS` (`outcome=OK`) | `18/18` | `4545 ms` | Host survival regression green |
| `#729` | `test/05_perf/algorithms/a10_a12_a16_oracle_spec.spl` | `PASS` (`outcome=OK`) | `3/3` | `509 ms` | Seed oracle checks green |
| `#729` | `test/01_unit/compiler/interpreter/tiered_jit_hotspot_spec.spl` | `PASS` (`outcome=OK`) | `52/52` | `4359 ms` | Seed tiered JIT hotspot checks green |

---

## Source Inspection Notes

### `#1572` (`font_atlas_pixel_count` visibility failure)
- `src/lib/nogc_sync_mut/text_layout/font_types.spl:411` declares `fn font_atlas_pixel_count(atlas: FontAtlasPixels) -> i64:` (private, along with `fn font_atlas_pixel_at` at line 414).
- `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan_font.spl:36` imports `font_atlas_pixel_count` and `font_atlas_pixel_at` via `std.gc_async_mut.text_layout.font_renderer`, triggering the private visibility error during example 4 of `live_window_vulkan_present_spec.spl`.
- Not modified in Lane P3 because `src/lib/**` is outside exclusive lane ownership.

### `#1572` False-Close Hole Fixed in `todo_db.sdn`
- Previously, `crit_game_sdk_live_window_vulkan_soak` had `route_ref: execution=native;backend=vulkan`, which matched zero rows in `todo_scope_selectors` (`linux_vulkan`, `desktop_software`), causing `_tpol_selectors_for_group` to return `[]` and `_tpol_receipt_matches_group` to vacuously return `(true, "")`.
- As a result, `close todo 1572 --dry-run` falsely returned `allowed_route_complete` (`rc=0`) on interpreter-only receipts.
- Fixed by aligning `crit_game_sdk_live_window_vulkan_soak` to `route_ref: linux_vulkan`, adding `1572, linux_vulkan, execution, native` to `todo_scope_selectors`, adding `crit_p3_1572_web_window_shell` (`route_ref: seed_interpreter` with explicit `host_os=linux`, `execution=interpreter`, `backend=rust_seed` selectors), adding `crit_p3_1572_interactive_window_soaks` (`route_ref: linux_vulkan`, `policy: all_required_routes`, `not_run` receipt on `stage4`/`native`/`pure_simple`), recording the live `fail` receipt on `crit_game_sdk_live_window_vulkan_soak`, and recording blockers `blk_p3_1572_font_atlas_visibility` and `blk_p3_1572_interactive_window_soaks`.

### `#581` & `#583` (`src/compiler_rust/compiler/src/interpreter_extern/jit_sandbox_native.rs`)
- Confirmed `MAX_HOST_FUNCTIONS = 128` (line 49), `MAX_ARGS = 8` (line 51), `DEFAULT_STEPS = 20_000_000` (line 53), `DEFAULT_MEMORY_BYTES = 256 * 1024 * 1024` (line 55), `DEFAULT_PROCESS_MEMORY_BYTES = 1024 * 1024 * 1024` (line 68).
- Confirmed `Kind::Float` (line 80) and `Kind::JirF64` (line 88) are present (consistent with prior `doc/08_tracking/evidence/todo_difficult_win_cache_sffi_2026-12-19.md`), while function values remain `Kind::Unsupported` per D11.
- Confirmed `lock_unpoisoned` (lines 70-75) documents that under `panic=abort` or Windows `__fastfail`, Rust unwinding does not run `Drop`.
- Prior `doc/08_tracking/evidence/goal_s2_w2_l2c_2026-12-18.md` findings (hybrid JIT status 8, `fib(35)` +53% overhead vs 5% target, linear runtime calls past deadline, non-transient heap/code pages unfreed, Mutex poison `#588`, pure-Simple `rt_jit_sandbox_*` `#585`) remain open.
- Both rows remain `open` with `primary` selector `execution=jit`, refusing wrong-route interpreter receipts (`refused_wrong_route`, `rc=1`).

### `#729` (A01-A16 Algorithm Suite & Tiered JIT)
- Prior `crit_todo729_a10_a12_a16_oracle` and `crit_todo729_tiered_jit` used `route_ref: linux_aarch64_seed` without a matching `todo_scope_selectors` group; added explicit selectors (`host_os=linux`, `host_arch=aarch64`, `execution=interpreter`, `backend=rust_seed`, `stage=seed`).
- Appended fresh passing seed receipts (3/3 and 52/52), a `not_run` receipt on `crit_todo729_full_matrix` (`stage4`/`native`/`pure_simple`, empty `artifact_digest`), and blocker `blk_p3_729_full_matrix_stage4`.
- Row remains `open`; dry-run holds at `verification_pending` (`rc=1`, `missing_criteria: crit_todo729_full_matrix`).
