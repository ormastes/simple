# Native MC/DC loses evaluations and overflows the runner's output limit

**Status:** fixed. Found 2026-12-22 while working on TODO 1577.

**Symptom:** `fat32_atomic_replace_recovery_spec.spl` passes natively, but its
evidence reports `counters|25976|0`: 25,976 of 32,484 evaluations were dropped.

**Causes and fixes** (`src/app/test_runner/nogc_sync_mut/test_runner_mcdc_runtime.spl`)

- The compiler honours `SIMPLE_MCDC_OWNER_BYTES` and `SIMPLE_MCDC_GLOBAL_BYTES`,
  but the recorder in the spec always used the 1 MiB default. It now uses them.
- With 8 MiB nothing was dropped, but the evidence was 6.0 MB and the runner
  failed the spec with "child output was truncated". Only 132 of 31,956
  evaluations were distinct. Repeats are now removed; the output is 325 KB and the
  list of missing conditions is unchanged.

- 8 MiB was still too small for `fat32_atomic_replace_transaction_spec.spl`: it
  dropped 793,429 evaluations and kept 353 distinct ones, so whole files looked
  uncovered. The recorder now skips repeats while recording.
  With the default 1 MiB it now drops nothing, keeps 709 distinct evaluations and
  covers 241 of 844 conditions instead of 78.

Coverage measured with a nonzero first `counters` field is too low. The table
below was measured before the last fix; check that field before using it.

**Related, not fixed:** the shared native test cache key
(`native_compile_contract.spl`) omits `SIMPLE_MCDC_INCLUDE`,
`SIMPLE_MCDC_EXCLUDE` and the MC/DC mode, so changing the scope can reuse an old
binary. Clear cached test binaries when changing it.

**Spec:** `test/01_unit/app/test_runner/mcdc_recorder_size_spec.spl`.

## Measured FAT32 coverage

Native LLVM, aarch64 Linux, `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`,
`SIMPLE_MCDC_MODE=on`, `SIMPLE_MCDC_INCLUDE=src/os/kernel/fs/`. The available test
runner predates a fix that keeps the evidence, so the kept spec binary was run
directly and its output given to `test_mcdc_lane_main.spl`.

| Spec | Passed | Conditions covered |
|---|---|---|
| `fat32_alloc_spec.spl` | 19 of 19 | 16 of 812 |
| `fat32_atomic_replace_recovery_spec.spl` | 19 of 19 | 42 of 812 |
| Both | 38 of 38 | at least 58 of 812 |

These figures are too low. The manifest used the wrong offsets after non-ASCII
text, so many recorded evaluations were not counted. See
`mcdc_manifest_character_offsets_2026-12-22.md`.

The combined figure is a lower bound: it excludes only conditions missing from
both reports. The report tool could not merge the two runs directly, because they
came from different snapshots and their decision IDs differ.
