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

Coverage measured with a nonzero first `counters` field is too low.

**Related, not fixed:** the shared native test cache key
(`native_compile_contract.spl`) omits `SIMPLE_MCDC_INCLUDE`,
`SIMPLE_MCDC_EXCLUDE` and the MC/DC mode, so changing the scope can reuse an old
binary. Clear cached test binaries when changing it.

**Spec:** `test/01_unit/app/test_runner/mcdc_recorder_size_spec.spl`.

## Measured FAT32 coverage

2026-12-23, driver at fa5d69ef7e8. Native LLVM, aarch64 Linux,
`SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`, `SIMPLE_MCDC_MODE=on`,
`SIMPLE_MCDC_INCLUDE=src/os/kernel/fs/`. Every spec reported `counters|0|0`. The
available test runner predates a fix that keeps the evidence, so each kept spec
binary was run directly and its output given to `test_mcdc_lane_main.spl`.

| Spec | Passed | Conditions covered alone |
|---|---|---|
| `fat32_alloc_spec.spl` | 19 of 19 | 48 |
| `fat32_atomic_replace_recovery_spec.spl` | 24 of 24 | 93 |
| `fat32_atomic_replace_transaction_spec.spl` | 66 of 66 | 466 |
| `fat32_chain_walk_spec.spl` | 11 of 11 | 5 |
| `fat32_dirent_spec.spl` | 7 of 7 | 13 |
| `fat32_faults_spec.spl` | 26 of 26 | 399 |
| `fat32_mount_and_dir_ops_spec.spl` | 11 of 11 | 122 |
| `fat32_names_spec.spl` | 11 of 11 | 170 |
| `fat32_positioned_io_spec.spl` | 6 of 6 | 34 |
| `fat32_raw_lfn_validator_spec.spl` | 14 of 14 | 82 |
| `fat32_read_spec.spl` | 10 of 10 | 16 |
| `fat32_rename_spec.spl` | 6 of 6 | 77 |
| `fat32_subdir_spec.spl` | 17 of 17 | 45 |
| `fat32_write_path_spec.spl` | 25 of 25 | 136 |
| All together | 253 of 253 | 843 of 844, no exclusions |

The last condition was a redundant `or i == 0` in `fat32_name_needs_lfn`. It
could never change the result and was removed after the measurement.

`fat32_fd_table_spec.spl` does not build natively, so it is not included. It
passes in the interpreter (14 of 14).
