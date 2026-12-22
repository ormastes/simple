# Phase C small-host test expects the removed phased fallback (2026-12-22)

- **Status:** open. **Severity:** P2.
- **Tree:** `release/1.0.0` @ `f5de7b0a3bb`.

`sh test/01_unit/scripts/bootstrap_phase_c_small_host_single_unit_test.shs` exits 2.

Case 2 (line 110) uses a cap one KiB above the small-host limit with one thread, and expects the row to
run with `fixture_file_workers=0`. `scripts/bootstrap/phase-c-backend-commands.shs` now refuses such a
row ("one build thread cannot run the file -> obj per-file pool"); its comment dates the change to
2026-12-16. The refusal ends the test under `set -e`, so every later case is unexecuted, including the
guard list at line 146 and following that expects the same old value.

**Fix:** update those expectations to the refusal, keeping `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1` cases for
the debug route. The bootstrap owner should confirm the refusal is meant for every guard in that list.
