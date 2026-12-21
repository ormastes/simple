# Wave L Lane L3 — P2/P3 Tip-Seed Verification Pending Audit (2026-12-21)

- **Session ID:** `wave-l3-p2-p3-seed-vp`
- **Branch:** `work/rel100-carbon-wave-l3-p2-p3-seed-vp-20261221`
- **Base SHA (`L_BASE`):** `7657ec53edbfe98dad3e5243d9f4e5ba96b7a18b`
- **Host / Environment:** `linux_aarch64` (NVIDIA GB10 host)
- **Frozen Seed (`<tip-seed>`):** `sha256: c456d218f486bac15db7fa08b4fb7093ff9870310cc52038a72386e5c7f3649d`
- **Cargo runs / Rust source edits:** `0` (strictly zero-cargo verification lane; an accidental `cargo test` spawned indirectly by `test/03_system/compiler/stored_array_values_spec.spl` was immediately terminated and its `src/compiler_rust/target` removed — no Cargo output is used or claimed).

## Dispositions Summary

| # | Bug ID | Priority | Disposition | Policy Dry-Run | Summary |
|---|--------|----------|-------------|----------------|---------|
| 1 | `stored_array_copy_arg_passed_twice_to_storing_callee_2026-12-15` | P3 | **CLOSED (`fixed`)** | `allowed_route_complete` (rc=0) | All 11/11 strict-JIT scenarios in `stored_array_arg_passed_twice_spec.spl`, 15/15 in `value_struct_shared_array_field_spec.spl`, 5/5 in `stored_array_class_field_alias_spec.spl`, and direct `vstruct_twice=1` probe PASS on `<tip-seed>`. Prior pre-fix Windows receipt `rcpt_win_w8_stored_array_20261219` marked `stale`. No `.md` exists; `.sdn` only. |
| 2 | `push_runtime_api_gate_rebased_push_stale_base_2026-11-07` | P2 | **CLOSED (`fixed`)** | `allowed_common_global` (rc=0) | `sh scripts/check/check-push-must-pass.shs --self-test-release-base` PASS (25/25, rc=0) on `linux_aarch64`. Added 2 distinct lane-unique `_spec.spl` files for CU-015 (`push_release_base_stale_fetch_repro_spec.spl` 2/2 PASS incl. red control rc=2, `push_release_base_stale_fetch_prevention_spec.spl` 3/3 PASS with zero `W-STR-BRACE-001`/`002` warnings). |
| 3 | `sshd_password_verifier_zeroization_gap_2026-08-20` | P3 | **HOLD (`verification_pending`)** | `verification_pending` (rc=1; missing `crit_l3_b3_kdf_verifier_kat`) | `ssh_auth_password_spec.spl` now executes and passes 7/7 on `<tip-seed>` (default, interpreter, strict JIT) and `secure_memory_fill_span_prevention_spec.spl` passes 7/7 (buffer-wipe fix verified live). Held honestly because the SSH-specific KDF verifier record + KAT remain unadmitted, immutable `text` password values are not wiped, and production daemon password auth remains fail-closed. |
| 4 | `jit_lowering_module_alias_and_panic_2026-07-02` | P2 | **HOLD (`verification_pending`)** | `verification_pending` (rc=1; missing `crit_l3_b4_det_guard_no_workaround_jit`) | Live strict-JIT probes pass for module alias (`game2d_time_alias_shadow_repro.spl` `ok` rc=0; `dg.TimeState`/`dg.now()` `alias_ok det=false t=42`) and direct `panic("GAME-DET-001")` (rc=1); `game2d_time_facade_spec.spl` 1/1 PASS and `game2d_deterministic_loop_spec.spl` 11/11 PASS. Held honestly because `_det_panic` workaround remains at `src/lib/nogc_async_mut/game2d/time/det_guard.spl:31` and strict-JIT runs calling `det_guard.now()` emit `[engine-demotion] reason=hybrid-interp-splice detail=rt_time_now`. |

## Detailed Live Verification Logs

### 1. `stored_array_copy_arg_passed_twice_to_storing_callee_2026-12-15` (CLOSED `fixed`)
- `SIMPLE_BIN=<tip-seed> SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=jit <tip-seed> test test/03_system/compiler/stored_array_arg_passed_twice_spec.spl --timeout 180` -> `outcome=OK declared>=11 executed=11 passed=11 failed=0 skipped=0 blocked=0 dropped=0` (`exit=0`).
- Direct fixture `test/03_system/compiler/fixtures/stored_array_arg_passed_twice/main.spl`:
  - `SIMPLE_EXECUTION_MODE=jit`: `twice=1 aliased=1 three=11 keep_one=1 holder=1 returned=1 addret=302 fieldplace=11 returned_local=1 nested=1 iterated=31` (`exit=0`, zero `[engine-demotion]` lines).
  - `SIMPLE_EXECUTION_MODE=interpreter`: identical output (`exit=0`).
- Direct value-struct probe (`struct V: data: [i64]; struct W: a: V; b: V; mk(v, v)` with `w.b.data[0] = 9`): `vstruct_twice=1` on both `jit` and `interpreter` (`exit=0`).
- Companion existing CU-015 specs on `<tip-seed>` (`SIMPLE_EXECUTION_MODE=jit`):
  - `test/03_system/compiler/value_struct_shared_array_field_spec.spl` -> `15 total, 15 passed, 0 failed` (`exit=0`).
  - `test/03_system/compiler/stored_array_class_field_alias_spec.spl` -> `5 total, 5 passed, 0 failed` (`exit=0`).
- Prior receipt `rcpt_win_w8_stored_array_20261219` (Windows pre-fix 2026-12-05 seed `sha256: 6a41f4bb...`) marked `stale` with bare repo path `test/03_system/compiler/stored_array_arg_passed_twice_spec.spl`.
- Preserved existing `bug_effort` rows (`est_w8_verify`, `est_w8_rem`) verbatim; did not fabricate `est_init_active`.

### 2. `push_runtime_api_gate_rebased_push_stale_base_2026-11-07` (CLOSED `fixed`)
- `sh scripts/check/check-push-must-pass.shs --self-test-release-base` -> `25/25 PASS` (`exit=0`), including `failed advertised release fetch refuses rebased and new-ref stale bases: PASS` and `unfetched advanced release is fetched and stays the base (not main): PASS`.
- New CU-015 reproducer spec `test/01_unit/scripts/push_release_base_stale_fetch_repro_spec.spl` (tested with default `TMPDIR` and `TMPDIR=/tmp/`):
  - `outcome=OK declared>=2 executed=2 passed=2 failed=0 skipped=0 blocked=0 dropped=0` (`exit=0`, zero `/tmp/tmp.*` leak).
  - Runs both cases inside a `sh` wrapper with `trap 'rm -rf -- "$d"' EXIT` and `TMPDIR="$d"` so `mktemp -d` fixtures are cleaned unconditionally on exit `0`, exit `2`, or early failure; uses `dir_create_all` and a unique `pid_micros` work directory for the red-control copy; trims lines before matching `: PASS`.
  - Case 1 verifies `rc == 0`, both key PASS lines, and `> 24` PASS lines.
  - Case 2 reverts the two `0d48d24c6e0` guards in a disposable copy, runs `--self-test-release-base`, cleans up the temp copy before assertions, and verifies `rc == 2` and `failed release fetch selected a stale base: FAIL`.
- New CU-015 prevention spec `test/01_unit/scripts/push_release_base_stale_fetch_prevention_spec.spl` (tested with `TMPDIR=/tmp/`):
  - `outcome=OK declared>=3 executed=3 passed=3 failed=0 skipped=0 blocked=0 dropped=0` (`exit=0`).
  - Uses raw `r"..."` and triple-quoted `"""..."""` strings; zero `W-STR-BRACE-001` / `W-STR-BRACE-002` warnings in this file.
  - Verifies `rebased_push_published_base` fails closed on `_rebased_missing` before `_rebased_best` emission, `new_ref_closest_published_base` has no `origin/main` fallback, and `--self-test-release-base` retains the failing `published_line_fetch()` assertions.
- Preserved existing `bug_effort` row `est_init_active` verbatim.

### 3. `sshd_password_verifier_zeroization_gap_2026-08-20` (HOLD `verification_pending`)
- `SIMPLE_LIB=src <tip-seed> test test/01_unit/os/apps/sshd/ssh_auth_password_spec.spl --timeout 120` -> `7 total, 7 passed, 0 failed` (`exit=0`) in default, `interpreter`, and `jit` modes (the prior `@representation_boundary` seed blocker no longer reproduces on `<tip-seed>`).
- `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=interpreter <tip-seed> test test/01_unit/lib/crypto/secure_memory_fill_span_prevention_spec.spl --timeout 120` -> `7 total, 7 passed, 0 failed` (`exit=0`).
- Companion observation (not a criterion for this bug): `test/01_unit/os/apps/sshd/ssh_ct_auth_compare_spec.spl` reported `10 total, 6 passed, 4 failed` under interpreter mode (noted for follow-up).
- **Why HELD:** `src/os/apps/sshd/ssh_session.spl:437` keeps production daemon password auth fail-closed (`auth password disabled`), `SshPasswordVerifier` has no admitted SSH-specific KDF verifier record + KAT, and immutable `text` password fields (`SshUser.password`, `password_val`) are not wiped by `ssh_password_bytes_match_and_wipe`.
- Preserved existing `bug_effort` row `est_init_active` verbatim.

### 4. `jit_lowering_module_alias_and_panic_2026-07-02` (HOLD `verification_pending`)
- `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=jit <tip-seed> test test/01_unit/lib/nogc_async_mut/game2d/time/game2d_time_facade_spec.spl --timeout 120` -> `1 total, 1 passed, 0 failed` (`exit=0`).
- `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=jit <tip-seed> test test/03_system/engine/game2d_deterministic_loop_spec.spl --timeout 120` -> `11 total, 11 passed, 0 failed` (`exit=0`).
- Direct strict-JIT probes on `<tip-seed>`:
  - `test/fixtures/repro/game2d/game2d_time_alias_shadow_repro.spl` -> `ok` (`exit=0`).
  - Direct `panic("GAME-DET-001")` -> `panic: GAME-DET-001` (`exit=1`).
  - Module-alias type + call probe (`use std.nogc_async_mut.game2d.time.det_guard as dg`, `s: dg.TimeState`, `dg.now()`) -> `alias_ok det=false t=42`, **BUT** emits `[engine-demotion] reason=hybrid-interp-splice detail=rt_time_now`!
  - `test/fixtures/repro/game2d/game2d_det_panic_repro.spl` -> `PANIC: GAME-DET-001: wall-clock read outside callback in deterministic mode` (`exit=1`), **AND** emits `[engine-demotion] reason=hybrid-interp-splice detail=rt_time_now`.
- **Why HELD:** `_det_panic` workaround still remains at `src/lib/nogc_async_mut/game2d/time/det_guard.spl:31` (outside this zero-source-edit VP lane), and `det_guard.now()` under strict JIT still demotes via `hybrid-interp-splice` on `rt_time_now`.
- Preserved existing `bug_effort` row `est_init_active` verbatim.

## Note on Accidental Cargo Invocation

During exploration of existing companion specs for bug 1, `test/03_system/compiler/stored_array_values_spec.spl` internally spawned `cargo test` instead of invoking `<tip-seed>`. It was immediately cancelled/killed along with its child `rustc`, and the created `<worktree>/src/compiler_rust/target` directory was deleted. No Cargo build or test result is cited or relied upon anywhere in this lane.
