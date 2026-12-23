# trace_seed_lacks_owned_process_v3_adapter_2026-11-06

- **Status:** fix-implemented-verification-pending (2026-12-23: on a Linux seed the trace gate passes only when its query children run in JIT mode; as written it failed twice, probably on the 30 s limit; still needed: the gate as written, and a redeployed Windows bin/simple.exe with the spec on it)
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
- Record specifically tracks replacing deployed Windows `bin/simple.exe` with a seed containing PR #7214 `process_owned_v3.rs`. Windows binary replacement and full-checkout rerun cannot be executed on `linux_aarch64_gb10`.
- On `<tip-seed>` (`linux_aarch64_gb10`), basic `process_owned_v3.rs` marshalling is present (no `invalid 4-word receipt`), but `test/03_system/app/traceability/feature/trace_query_p0_spec.spl` fails `3/12` (`RC=1`) because canonical declaration `doc/08_tracking/trace/features/simple_traceability_sdn_slop.sdn` lists missing locator `src/lib/nogc_sync_mut/test_runner/test_db_compat.spl` (and the index scenario requires `scripts/check/check-trace-query-p0.shs`).
- Evidence report: [doc/08_tracking/evidence/wave_g2_seed_runner_vp_2026-12-21.md](../evidence/wave_g2_seed_runner_vp_2026-12-21.md).
