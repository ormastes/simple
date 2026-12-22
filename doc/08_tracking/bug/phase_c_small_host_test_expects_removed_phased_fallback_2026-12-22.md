# Phase C small-host test expects the removed phased fallback (2026-12-22)

- **Status:** closed. **Severity:** P2.
- **Tree:** `release/1.0.0` @ `1a499dcb9c9` (originally filed at `f5de7b0a3bb`).

`sh test/01_unit/scripts/bootstrap_phase_c_small_host_single_unit_test.shs` previously exited 2 at Case 2.

## Resolution

Updated `test/01_unit/scripts/bootstrap_phase_c_small_host_single_unit_test.shs`:

- **Cases 2, 3, and 5:** assert fail-closed exit-2 refusal (`one build thread cannot run the file -> obj per-file pool`) without `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`, and keep corresponding debug-route cases with `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1` (`fixture_file_workers=0`, `fixture_single=absent`, and Case 2b expecting the two-pass MIR budget lift `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=12582913` from `phase-c-backend-commands.shs:484-505`).
- **Case 4:** asserts exit-2 refusal for explicit `SIMPLE_FILE_WORKERS=0` without `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1` (`SIMPLE_FILE_WORKERS=0 selects the phased HIR/MIR route, which is debug-only`), and keeps Case 4b with `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`.
- **Case 5:** removed obsolete `SIMPLE_PARSE_SHARDING=0` (removed env) from the active guard loop; the 7 active guards all pass both refusal and debug-route checks.
- **Case 6:** aligned with `scripts/bootstrap/lib/tree-rss-policy.shs:1441-1541` and `scripts/bootstrap/phase-c-backend-commands.shs:342-348`: verifies pre-exported `SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY=1` is admitted when small-host single-unit mode is active, and rejected (`requires the explicit diagnostic owner`) when cap > 12 GiB, `threads=2`, `SIMPLE_FILE_WORKERS=0`, or selector value is invalid (`2`).

## Verification (`linux_aarch64`)

- `sh test/01_unit/scripts/bootstrap_phase_c_small_host_single_unit_test.shs`: PASS (exit 0)
- `sh test/01_unit/scripts/bootstrap_phase_c_backend_command_contract_test.shs`: PASS (exit 0)
- `test/01_unit/scripts/phase_c_small_host_refusal_repro_spec.spl`: 1/1 PASS
- `test/01_unit/scripts/phase_c_small_host_phased_debug_prevention_spec.spl`: 2/2 PASS
