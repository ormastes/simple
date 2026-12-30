# Wave O2 Evidence: Pure-Simple Fixes and Held Verification-Pending Shards (2026-12-22)

- **Lane:** O2 (`wave-f-worker`)
- **Branch:** `work/rel100-carbon-wave-o2-simple-fixes-and-vp-20261222`
- **Base SHA:** `e884b5cb2911625f48d82396a800d86e74ad9ae2`
- **Environment:** `linux_aarch64`
- **Frozen seed:** `<wave-o-base-seed>` (`sha256: a8f042a865d3ff529da55ac11b299f76e706df66f61d987166fbea1752ef39e1`)
- **Cargo invocations:** 0 (frozen seed only)

## Summary Dispositions

| Bug ID | Severity | Action | Final Status | Dry-Run Verdict |
|---|---|---|---|---|
| `nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01` | P3 | Fixed `hil_queue.spl` (`NvmeQueues` helpers + `sq_nsid` + bounds/slot checks); superseded prior `fail` receipt as `stale`; narrowed blocker to compiled self-hosted `nvme_gen_*` execution | `verification_pending` (HELD) | `verification_pending` (`rc=1`) |
| `tldr_fallback_note_prints_to_stdout_2026-12-09` | P2 | Fixed `tldr_fallback_note_stderr_spec.spl` import (`std.io_runtime.{process_run, env_get}`); superseded prior `fail` receipt as `stale`; held for Stage 2/3/4 interpret CLI | `verification_pending` (HELD) | `verification_pending` (`rc=1`) |
| `full_bootstrap_blocked_rust_inputs_changed_concurrent_sessions_2026-08-15` | P2 | Re-verified `pwd -P` + `exit 70`, hash gate (9 scripts), and symlinked repo-root `--path-check`; held for quiescent Stage-0 Cargo `--full-bootstrap` | `verification_pending` (HELD) | `verification_pending` (`rc=1`) |
| `semantic_live_execution_r100_scope_generation_mismatch_2026_12_12` | P3 | Re-verified 5 cache specs (25/25 PASS); added explicit `seed_interp` and `selfhosted_native` `bug_scope_selectors` + `crit_r100_selfhosted_native` so shard honors `blk_selfhost_release_binary_verify` | `verification_pending` (HELD) | `verification_pending` (`rc=1`) |

## Detailed Live Evidence

### 1. Fix A — `nvme_gen_spec_exceeds_runner_budget_after_rescoring_2026-09-01`

**Source fix (`examples/09_embedded/simpleos_nvme_fw/fw/hil_queue.spl`):**
- Added `sq_nsid: [i64]` to `NvmeQueues` (initialized to `1` in `nvme_queues_new()`, stored in `sq_submit()`, restored via `cmd_make_nsid()` in `sq_fetch()`) so explicit invalid namespaces (e.g. `nsid=0`) are preserved for validation as asserted by `hil_queue_selftest()`.
- Implemented `sq_effective_depth()`, `cq_effective_depth()`, `sq_can_fetch()`, and `cq_is_full()` matching `nvme_admin.spl` and `nvme_qset.spl`, capping effective depth at physical ring cap `64` and minimum backing-array lengths.
- Added invalid-slot and length-bounds guards in `sq_fetch()` (`me.sq_len > depth`, `cid_valid(cid)`) and `cq_reap()` (`me.cq_len > depth`, `cid_valid(cid)`, `cpl_status_valid(status)`), and switched ring wrap arithmetic from `% me.depth` to `% depth`.

**Live runs on `<wave-o-base-seed>`:**
- `SIMPLE_LIB=src <wave-o-base-seed> run examples/09_embedded/simpleos_nvme_fw/fw/task_pool_fail_closed_check.spl`:
  - `PASS: HIL invalid task pool rejects write (130)`
  - `PASS: HIL invalid task pool write leaves LBA untouched (0)`
  - `PASS: controller invalid task pool rejects IO write (130)`
  - `PASS: controller invalid task pool write leaves LBA untouched (0)`
  - `TASK POOL CLOSED OK` (`rc=0`; previously `rc=70`)
- `hil_queue_selftest()` via trap-cleaned temp driver script:
  - `HIL_QUEUE_SELFTEST_FAILURES=0` (73/73 assertions PASS, `rc=0`)
- `SIMPLE_LIB=src <wave-o-base-seed> test test/01_unit/app/nvme_firmware/nvme_gen_budget_prevention_spec.spl --mode=interpreter`:
  - `outcome=OK declared>=6 executed=6 passed=6 failed=0` (`rc=0`)
- `SIMPLE_LIB=src <wave-o-base-seed> test test/01_unit/app/bug/seed_timeout_directive_spec.spl --mode=interpreter`:
  - `outcome=OK declared>=1 executed=1 passed=1 failed=0` (`rc=0`)
- `SIMPLE_LIB=src <wave-o-base-seed> test test/01_unit/examples/nvme_fw_pool_hardened_spec.spl --mode=interpreter`:
  - `outcome=OK declared>=6 executed=6 passed=6 failed=0` (`rc=0`)

**Remaining gate (HELD):** `crit_m2_b4_nvme_gen_e2e_native` (`selfhosted_native`, `stage3`, `native`, `llvm`) remains `not_run` (`artifact_digest=""`) awaiting compiled self-hosted binary execution of `nvme_gen_*` specs. Prior `fail` receipt `rcpt_m2_b4_nvme_fw_fail_20261221` is marked `stale`.

### 2. Fix B — `tldr_fallback_note_prints_to_stdout_2026-12-09`

**Source fix (`test/01_unit/compiler/driver/tldr_fallback_note_stderr_spec.spl`):**
- Replaced `use std.io.{process_run, env_get}` with `use std.io_runtime.{process_run, env_get}` to resolve the Wave N2 `ambiguous call to 'env_get': 4 co-compiled definitions` error under the frozen seed.

**Live runs on `<wave-o-base-seed>`:**
- `SIMPLE_BIN=<wave-o-base-seed> SIMPLE_LIB=src <wave-o-base-seed> test test/01_unit/compiler/driver/tldr_fallback_note_stderr_spec.spl --mode=interpreter`:
  - `outcome=OK declared>=3 executed=3 passed=3 failed=0` (`rc=0`; previously `0/3 FAIL`)
- `SIMPLE_BIN=<wave-o-base-seed> SIMPLE_LIB=src <wave-o-base-seed> test test/01_unit/compiler/driver/module_tldr_lexical_sections_spec.spl --mode=interpreter`:
  - `outcome=OK declared>=11 executed=11 passed=11 failed=0` (`rc=0`)
- `sh scripts/audit/direct-env-runtime-guard.shs --working`:
  - `STATUS: PASS direct-env-runtime-guard` (`rc=0`)

**Remaining gate (HELD):** `crit_n2_tldr_stage2_cli` (`stage2_cli`, `stage2`, `interpreter`, `llvm`) remains `not_run` (`artifact_digest=""`) awaiting rebuilt Stage 2/3/4 interpret CLI verification of `test/04_smoke/selfhosted_interp_seek_argv_probe.spl`. Prior `fail` receipt `rcpt_n2_tldr_stderr_spec_fail_20261221` is marked `stale`.

### 3. Shard C — `full_bootstrap_blocked_rust_inputs_changed_concurrent_sessions_2026-08-15`

**Live checks:**
- `scripts/bootstrap/bootstrap-from-scratch.sh` retains `pwd -P` and `exit 70` consistently (lines 22-23, 46, 63, 158, 375-376, 427, 441, 1642-1643, 1702, 2344).
- `SIMPLE_BIN=<wave-o-base-seed> sh scripts/check/fast-verify-bootstrap-scripts.shs --hashes-only`:
  - `PASS — 9 protected bootstrap script(s) verified (hashes-only)` (`rc=0`)
- Symlinked repo-root `<tmp-symlink>/repo/scripts/bootstrap/bootstrap-from-scratch.sh --path-check` (cleaned up via `trap`):
  - `PATH_SUMMARY|script=bootstrap-from-scratch.sh|platform=linux|cpu=aarch64|target=aarch64-unknown-linux-gnu|mode=cold-seed|actions=25|status=PASS` (`rc=0`)

**Remaining gate (HELD):** `full_bootstrap_quiescent_symlink_run` (`stage0_full_bootstrap`, `stage0`, `native`, `cargo`) remains `not_run` (`artifact_digest=""`) because this lane forbids Cargo builds and Stage-0 full bootstrap requires a quiescent Cargo slot.

### 4. Shard D — `semantic_live_execution_r100_scope_generation_mismatch_2026_12_12`

**Live runs on `<wave-o-base-seed>` (`--mode=interpreter`):**
- `test/01_unit/compiler/cache/semantic_live_execution_r100_v1_spec.spl`: `3/3 PASS` (`rc=0`)
- `test/01_unit/compiler/cache/semantic_scope_live_owner_v2_spec.spl`: `4/4 PASS` (`rc=0`)
- `test/01_unit/compiler/cache/verified_generation_reachability_v1_spec.spl`: `11/11 PASS` (`rc=0`)
- `test/01_unit/compiler/cache/declaration_semantic_issuer_install_boundary_v1_spec.spl`: `3/3 PASS` (`rc=0`)
- `test/01_unit/compiler/cache/three_payload_worker_execution_v3_spec.spl`: `4/4 PASS` (`rc=0`)
- Total: `25/25 PASS` (note: MC/DC reports `DEGRADED` because the Rust bootstrap seed lacks probe emission; test pass/fail results are real).

**Remaining gate (HELD):** Baseline `--dry-run` falsely reported `allowed_common_global` (`rc=0`) only because the shard lacked `bug_scope_selectors` and an acceptance criterion reflecting its own blocker `blk_selfhost_release_binary_verify` (`stage_dependency`: requires re-verification on a pure-Simple self-hosted release binary). Added explicit `seed_interp` and `selfhosted_native` `bug_scope_selectors`, linked existing criteria to `seed_interp`, and added `crit_r100_selfhosted_native` (`all_required_routes`, `not_run`, `artifact_digest=""`).
