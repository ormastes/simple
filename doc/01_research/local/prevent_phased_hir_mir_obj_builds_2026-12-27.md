# Research: Preventing Phased HIR/MIR/Obj Builds (2026-12-27)

## Context

On 2026-12-27, a phased/whole-program native build (`SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`
combined with `SIMPLE_SHARD_MEM_CLAMP=0` and `SIMPLE_MIR_SHARD_COUNT=4`) contributed
to a host OOM crash (58.6 GiB RAM + 7.9 GiB swap peak) alongside `relsdk.slice`.
Default builds must always use the per-file `file -> obj` pipeline via
`simple_build_runner` / `SIMPLE_FILE_WORKERS=1`.

## Baseline on `origin/release/1.0.0` (`83116cadc75`)

Commit `5a81aa5d344` (`fix(bootstrap,release,cli): enforce file->obj only and permanently disable phased HIR/MIR/OBJ builds`)
and subsequent `release/1.0.0` commits already closed most of the original gaps:

- `native_build_phased_route_debug_gate_v1` in `src/app/cli/native_build_output_plan.spl`
  already refuses phased/sharded flags and `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM` unconditionally
  (even when `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1` is set).
- `scripts/audit/phased-build-guard.shs` already enforces `FORBIDDEN_*` unconditionally.
- Single-file probes in `scripts/bootstrap/resolve-bootstrap-compiler.shs`,
  `scripts/ci/check-round-robin-build-test-spm.shs`, `scripts/check/check-xray-native-program-e2e.shs`,
  and `scripts/check/replay-windows-ladder-providers.py` were already migrated off
  `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`.

## Remaining Gaps Closed in This Follow-Up PR

1. **Explicit `USER APPROVAL REQUIRED` diagnostics in compiler gate:**
   - Prefixed refusal messages in `src/app/cli/native_build_output_plan.spl` with
     `refused: (USER APPROVAL REQUIRED) ...` while keeping `permanently disabled`
     and exact flag/env names intact.
2. **Removed stale `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` / `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1` fallback advice:**
   - `src/app/cli/file_worker_pool_refusal.spl`
   - `src/app/cli/native_build_main.spl`
   - Updated unit specs `test/01_unit/app/cli/native_build_file_to_obj_default_policy_spec.spl`
     and `test/01_unit/app/cli/native_build_hir_cache_0_refusal_spec.spl`.
3. **Hardened PreToolUse blocker (`.claude/hooks/bash_shard_build_blocker.shs`):**
   - Removed the `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1` bypass to match `5a81aa5d344`.
   - Added blocks for `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM` (non-zero), `--parse-shards`,
     and `SIMPLE_MIR_SHARD_COUNT>=2`.
   - Admits only default `file -> obj` and direct single-unit
     `SIMPLE_FILE_WORKERS=0 SIMPLE_HIR_SHARDING=0 SIMPLE_MIR_SHARDING=0`.
   - Includes `USER APPROVAL REQUIRED` in block diagnostics; selftest expanded to
     20 denied / 7 allowed.
4. **Extended `scripts/audit/phased-build-guard.shs` & registered in `code-idiom-gates`:**
   - Extended `in_scan_scope()` and `MODE="repo"` to also scan `bin/*` wrappers
     (with a `bin/bad_wrapper` selftest fixture).
   - Registered `ci-phased-build-guard` in `config/check/must_check_gates.sdn`
     (re-sealed with XXH3 sidecar) and `.github/workflows/code-idiom-gates.yml`.
5. **Migrated last remaining Hello probe (`scripts/bootstrap/phase-ladder-step.shs`):**
   - Switched Hello build + lldb/gdb replay lines from `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`
     to `SIMPLE_FILE_WORKERS=0 SIMPLE_HIR_SHARDING=0 SIMPLE_MIR_SHARDING=0`.

## Companion PR

- `ormastes/simple-caret-suite` PR #82 (merged to `main`): migrated CI/release workflows
  off `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` and added `scripts/check/check-no-phased-build-scripts.shs`.
