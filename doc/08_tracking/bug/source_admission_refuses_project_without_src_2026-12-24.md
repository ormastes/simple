# Source admission refuses a project that has no `src/` directory

- Status: OPEN
- Severity: P2
- Owner: `src/compiler/00.common/source_inventory_families_v1.spl` (`compiler_inventory_family_v1`), `src/app/compiler_entrypoint/inventory_events.spl` (cold init)

## Symptom

`ormastes/simple-restaurant` CI, linux-x86_64, `simple-bootstrap-1.0.0-rc.81-linux-x86_64.spk`
(run https://github.com/ormastes/simple-restaurant/actions/runs/51482419769):

```
$ simple compile tests/standalone_workflow_check.spl --format=smf -o check.smf
SCV-E-ADMISSION: cold-init-listed-no-sources (the source walk returned nothing for this checkout; ...)
```

The file exists, is committed, and imports nothing. The same CI passed on 2026-12-18 and fails since 2026-12-20.

## Suspected cause (from reading, not from a debugger)

`compiler_inventory_family_v1` knows only `src`, `test` and `examples/10_tooling`. The restaurant app keeps its code in
`controllers/`, `models/`, `services/`, `views/` and `tests/`, so the cold walk lists no row and is refused as empty.
The message then blames the compiler binary, which is misleading for this case.

`source_inventory_families_v1.spl` is unchanged in this respect on release/1.0.0 at 76fb49f7af2. The failure was not
rerun with a compiler built from that commit.

## Expected

An external project may use its own layout: a committed `.spl` named on the command line should be admitted. If a layout
is unsupported on purpose, the message should name the supported roots.

## Retest

With an RC newer than rc.82, dispatch `ci.yml` on `ormastes/simple-restaurant`. The compile check must exit 0.
