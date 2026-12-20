# dbfs_no_regression_spec pre-existing RED at HEAD (2026-08-26)
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

## Symptom
`bin/simple test test/integration/storage/dbfs/dbfs_no_regression_spec.spl`
at HEAD (verified via `git show HEAD:...` restored in place, 2026-08-26):

```
Results: 5 total, 2 passed, 3 failed
```

Failing scenarios:
- `stat on DBFS root returns is_dir=true` — `unwrap on Err: FsError::InvalidArg` (stat of `"/data/"` trailing-slash form)
- `open on a DBFS path returns a valid handle` — `unwrap on Err: FsError::NotFound` (`/data/README.TXT`)
- `read on DBFS returns empty content rather than erroring` — `unwrap on Err: FsError::NotFound`

The failures originate inside the shared helpers
`test/fixtures/storage/dbfs/hosted_fs_no_regression_shared.spl`, so the FAT32
sibling spec (`test/integration/storage/dbfs/fat32_no_regression_spec.spl`)
likely shares the defect class.

## Handling
Left RED per testing rules (a correct spec failing documents a real defect;
never weaken assertions). sspec-maintain modernization fix for this file was
not applied — scoring fix would be meaningless on a failing spec.

## Unblock condition
DbFsDriver hosted mount must accept trailing-slash stat of the mount root and
resolve/open hosted file paths such as `/data/README.TXT` (or the spec's
fixture expectations must be reconciled with the driver's current hosted
behavior by the feature owner).


## Hosted mount verification on 2026-12-13

The mount table has required canonical paths since `c6cd52b55745`.
`MountTable.stat` routes through `resolve` before consulting a driver. Both
hosted suites now require a directory at the canonical mount point and
`FsError.InvalidArg` for the trailing slash. They check a fresh directory is
empty and that opening README.TXT returns NotFound before creating it.
The tests close the creation handle, reopen read-only and check empty content.

The Linux compiler library interpreter passed all six DBFS examples and all
five NVFS examples in `test/02_integration/storage/dbfs`. This resolves the
three reported DBFS scenarios and the NVFS cases in the aggregate report.
Other aggregate cases remain open.
