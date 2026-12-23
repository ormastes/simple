# trace_seed_interp_refuses_owned_process_v3_2026-11-06

- **Status:** fix-implemented-verification-pending (2026-12-23: the seed refusals now name the function and the trace specs pass on the seed; still needed: the same specs on a self-hosted binary)
- **Severity:** P2
- **Spec:** test/03_system/app/traceability/feature/trace_query_p0_spec.spl

## Finding 2026-11-08

The owned-process V3 adapter landed in PR #7214
(`src/compiler_rust/compiler/src/interpreter_extern/process_owned_v3.rs`,
`src/runtime/runtime_process_owned.c`). No further seed code change is needed;
the failure is the stale deployed `bin/simple.exe`.

Measured on Windows, same worktree at `origin/release/1.0.0`:

| binary | `trace list requirements --snapshot=git:HEAD --format=sdn` |
|---|---|
| deployed `bin/simple.exe` | `status: error, code: TRACE-QUERY-INFRASTRUCTURE, "owned process start: invalid 4-word receipt"`; spec reports `OwnedProcessV3 opaque adapter is unavailable in the interpreter` |
| seed freshly built from release head | `capture: immutable-git-tree, graph_complete: true` (rc 0); the adapter error no longer appears in the spec run |

Remaining spec failures with the fresh seed are worktree-capture/SDN errors
from a sparse, symlink-less Windows checkout, not the adapter.

**Verification needed:** redeploy the seed (`bin/simple.exe`) and re-run the
spec on a full checkout.

## Verification 2026-12-21 (`wave-g2-seed-runner-vp`)

- **Disposition:** `HOLD` (`verification_pending` at `c23de26135515b4a9963467718abc1f849deb40d`, host `linux_aarch64_gb10`, `<tip-seed>` `sha256:a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`).
- `src/compiler_rust/compiler/src/interpreter_extern/mod.rs:2212-2239` wires basic opaque lifecycle (`start`, `poll`, `input`, `cancel`, `result`, `collect`, `release`) to `process_owned_v3::*`, so `invalid 4-word receipt` / `OwnedProcessV3 opaque adapter is unavailable` no longer appeared.
- **Still failing closed (`mod.rs:2241-2274`):** `rt_process_owned_v3_capabilities_value`, `rt_process_owned_v3_set_capture_limits_value`, `rt_process_owned_v3_observation_value`, `rt_process_owned_v3_start_pinned_value`, and the four non-macOS pin helpers still route to `system::rt_process_owned_v3_adapter_unavailable` / `rt_process_owned_v3_capabilities_unavailable`.
- Live specs on `<tip-seed>` (`--mode=interpreter`):
  - `test/03_system/app/traceability/feature/trace_query_p0_spec.spl`: `3/12 PASS` (`RC=1`; 8 `TRACE-WORKTREE-CAPTURE`, `git:HEAD` `TRACE-SNAPSHOT-INCOMPLETE`).
  - `test/03_system/app/traceability/feature/trace_query_authority_spec.spl`: `2/4 PASS` (`RC=1`; `TRACE-WORKTREE-CAPTURE`).
  - `test/03_system/app/traceability/feature/trace_query_refs_spec.spl`: `0/3 PASS` (`RC=1`; `TRACE-WORKTREE-CAPTURE`).
  - `run src/app/traceability/query_main.spl list requirements --snapshot=git:HEAD --format=sdn`: `RC=2`, `TRACE-SNAPSHOT-INCOMPLETE: selected path is absent from immutable tree`.
  - Missing locator: `doc/08_tracking/trace/features/simple_traceability_sdn_slop.sdn` lists `src/lib/nogc_sync_mut/test_runner/test_db_compat.spl` (absent on disk and in `HEAD`).
- Evidence report: [doc/08_tracking/evidence/wave_g2_seed_runner_vp_2026-12-21.md](../evidence/wave_g2_seed_runner_vp_2026-12-21.md).
