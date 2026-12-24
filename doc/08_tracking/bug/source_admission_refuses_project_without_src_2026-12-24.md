# Source admission refuses a project that has no `src/` directory

- Status: CLOSED 2026-12-25 (retested with rc-1.0.0-rc.84)
- Severity: P2
- Owner: `src/app/cli/_CliMain/main_and_help.spl` (admission roots), `src/app/compiler_entrypoint/inventory_events.spl` (cold init)

## Symptom

`ormastes/simple-restaurant` CI, linux-x86_64, `simple-bootstrap-1.0.0-rc.81-linux-x86_64.spk`
(run https://github.com/ormastes/simple-restaurant/actions/runs/51482419769):

```
$ simple compile tests/standalone_workflow_check.spl --format=smf -o check.smf
SCV-E-ADMISSION: cold-init-listed-no-sources (the source walk returned nothing for this checkout; ...)
```

The file exists, is committed, and imports nothing. The last green run was 2026-12-18. The runs on 2026-12-20 and
2026-12-21 failed earlier, at the compiler download, so they do not show when this error started.

## Cause

Two steps, both needed for the failure to go away:

1. The full CLI admits the fixed root `src` for `compile`, `check`, `build` and `run` (and `src` plus the entry for
   `native-build`), whatever file is named. simple-restaurant has no `src`.
2. A cold listing with no rows is refused, to stop a miscompiled binary from publishing an empty inventory
   (`seed_jit_optional_unwrap_returns_enum_box_2026-09-18`). Files outside `src`, `test` and `examples/10_tooling` are
   admitted only after that listing succeeds, so naming the file directly was refused too.

The list of source families is not the cause; other paths are supported as extra roots.

## Fix

- `cli_srcless_admission_roots_v1`: when the checkout has no `src`, drop absent roots and admit the `.spl` files named
  on the command line. Projects with `src` are unchanged.
- An empty cold listing is accepted only when none of the scanned directories exists. If one exists, it is still refused.

Limit: only the named files are frozen, not files they import from other directories.
A command that names no usable file in such a project is still refused, now with `snapshot-inventory-empty`.

## Evidence (2026-12-24, seed built from this branch, Windows)

- `scv_auto_admit_spec.spl`: 3 of 4 pass without the inventory change (the new case fails with the CI message), 4 of 4 with it.
  The new case also covers a repeated cold init and a `src` directory added later.
- `full_cli_native_source_admission_spec.spl`: 10 of 10.
- `compiler_entrypoint_admit_v1` inside a simple-restaurant checkout at 3496a0194: `["src"]` is refused, the new
  selection `["tests/standalone_workflow_check.spl"]` is admitted.
- Not run: `simple compile` end to end. The seed cannot run the full CLI from source.

## Retest

With a release candidate that contains this change, dispatch `ci.yml` on `ormastes/simple-restaurant`. The compile check
must exit 0.

Done 2026-12-25: https://github.com/ormastes/simple-restaurant/actions/runs/51544181167 (rerun, at b2c2604b2) downloaded
rc-1.0.0-rc.84 for linux-x86_64 and the compile check of `tests/standalone_workflow_check.spl` exited 0.
