# Goal Easy FileView Gap — `rt_file_view_*` Interpreter Extern Registry Fix (2026-12-22)

- **Branch:** `work/goal-easy-fileview-interp-gap-20261222`
- **Base commit:** `origin/release/1.0.0` (`351bd663b0b347f6f3f6a3f826a2c9adffab923f`)
- **Host:** Windows x86_64 (`C:\dev\wt-goal-win-lane-b`, Git `C:\dev\tool\Git\bin\sh.exe`)
- **Build slot constraint:** No heavy `simple.exe` compiler build and no `cargo build --release` were run (`W2-2` owns the sole heavy local build slot).
- **Bug:** `check_gates_remaining_red_2026-09-02`
- **Verdict:** **Kept at `verification_pending` (NOT closed).** `blk_interp_extern_gap_file_view_20261222` is resolved and removed, and all 5 static check gates run in this lane PASS (`check-interpreter-extern-registry-gap.shs` now passes with `0 new, 0 stale`). No partial `result=pass` receipt is attached to `static_check_gates_linux` because `check-sffi-v2-authority.shs` (required route in `static_check_gates_linux`) and Rust seed build/unit tests were not re-run in this Windows lane.

## 1. Root Cause & Baseline Failure

Before edits on `351bd663b0b347f6f3f6a3f826a2c9adffab923f`:

```text
check-interpreter-extern-registry-gap: FAIL — 282 symbol(s) checked, 16 new, 0 stale — new: rt_file_view_close_v1 rt_file_view_device_v1 rt_file_view_inode_v1 rt_file_view_map_copy_v1 rt_file_view_map_ro_close_v1 rt_file_view_map_ro_open_v1 rt_file_view_map_ro_read_slice_v1 rt_file_view_map_ro_read_u32_le_v1 rt_file_view_map_ro_read_u64_le_v1 rt_file_view_map_ro_read_utf8_v1 rt_file_view_map_ro_size_v1 rt_file_view_mapping_supported_v1 rt_file_view_open_beneath_no_follow_v1 rt_file_view_pread_exact_v1 rt_file_view_prefetch_v1 rt_file_view_size_v1
```

Inspection showed all 16 `rt_file_view_*_v1` externs were **already** implemented and bridged:
- Runtime ABI aliases: `src/compiler_rust/runtime/src/file_view.rs` (`spl_c_file_view_*` backed by `src/runtime/runtime_file_view.c`).
- Runtime symbol registry: `src/compiler_rust/common/src/runtime_symbols.rs:1279-1294`.
- Codegen SFFI spec: `src/compiler_rust/compiler/src/codegen/runtime_sffi.rs:2716-2731`.
- Interpreter bridge: `src/compiler_rust/compiler/src/interpreter_extern/cache_host.rs` (`SUPPORTED` + `dispatch`), invoked from the fallback arm at `src/compiler_rust/compiler/src/interpreter_extern/mod.rs:4223`.

When commit `93e4a233972` added `extern fn rt_file_view_*_v1` declarations to `src/compiler/70.backend/backend/interpreter_run_abi.spl:926-956`, `scripts/check/check-interpreter-extern-registry-gap.shs` flagged all 16 because `extract_registered()` reads explicit `insert*!("rt_name", ...)` rows in `interpreter_extern/mod.rs`, not the fallback `cache_host::is_supported_name` arm.

## 2. Changes Implemented

- Added 16 thin per-symbol entry points in `src/compiler_rust/compiler/src/interpreter_extern/cache_host.rs` delegating directly to `dispatch("<name>", args)` (no duplicated marshalling, no stubbing).
- Registered all 16 with explicit single-line `insert_simple!("<name>", cache_host::<name>);` rows inside `init_dispatch_table()` in `src/compiler_rust/compiler/src/interpreter_extern/mod.rs` (matching the repo-wide `insert_simple!` convention checked by `check-interpreter-extern-registry-gap.shs`, `check-non-optional-nil-return.shs`, and audit scripts).
- Verified every one of the 16 parameter/return signatures against `interpreter_run_abi.spl:926-956` and `cache_host.rs:377-456`.
- Removed `blk_interp_extern_gap_file_view_20261222` from `doc/08_tracking/bug/db/check_gates_remaining_red_2026-09-02.sdn` and added investigation log row `15`; left `status = verification_pending` and attached no partial `result=pass` receipt for `static_check_gates_linux`.

## 3. Check Results

| Check | Result | Output summary |
|---|---|---|
| `sh scripts/check/check-interpreter-extern-registry-gap.shs` | **PASS** (exit 0) | `282 symbol(s) checked, 0 new, 0 stale` (all 10 selftests OK) |
| `sh scripts/check/check-seed-extern-registry.shs` | **PASS** (exit 0) | `2850 extern(s) checked (282 compiler + 2568 lib), 0 new, 0 stale (baselined: 38 compiler + 418 lib)` |
| `sh scripts/check/check-core-lib-purity.shs` | **PASS** (exit 0) | `1837 file(s) scanned, 0 new, 0 stale` |
| `sh scripts/check/check-rules-sdl.shs --group quick` | **PASS** (exit 0) | `10 gates checked, 0 shrank, 0 skipped (ref HEAD, group quick)` |
| `sh scripts/check/check-type-walk-constructor-parity.shs` | **PASS** (exit 0) | `14 constructor(s) checked, 0 unprojected and unallowlisted` |
| `sh scripts/check/check-sffi-v2-authority.shs` | NOT RUN | Linux gate required by `static_check_gates_linux`; prior receipt on `90727ac933d145bfbdbbe693d6224f78f644f8c5` passed 40/40 guards |
| Rust `cargo test` / seed rebuild | NOT RUN | Deferred per heavy-build slot lock (`W2-2` owns sole local build slot) |

## 4. Acceptance Criteria Audit for `check_gates_remaining_red_2026-09-02`

1. `bodyless_parser_unit_spec` (`one_eligible`): **PASS** (prior `linux_aarch64` 4/4 + `windows_x86_64` 4/4).
2. `bodyless_live_cli_parity` (`all_required_routes`, route `tip-stage4-full-cli`): **PASS** (existing `rcpt_p4b_bodyless_p4_20261218`, `linux_aarch64`, `f7bbffe2a51c937170c9ffa8ba303a12a28a675d`, 8/8, 0 divergent).
3. `static_check_gates_linux` (`all_required_routes`): **OPEN / PARTIAL** — 5 of 6 required scripts pass on HEAD (including `check-interpreter-extern-registry-gap.shs` and `check-seed-extern-registry.shs`), while `check-sffi-v2-authority.shs` has not yet been re-run on Linux HEAD.

## 5. Remaining Work to Close

- Run `sh scripts/check/check-sffi-v2-authority.shs` on Linux HEAD and record a truthful receipt covering all 6 scripts in `static_check_gates_linux`.
- Build/run Rust seed unit tests (`simple-compiler --lib interpreter_extern` including `extern_drift_tests`) once the heavy-build slot is free.
