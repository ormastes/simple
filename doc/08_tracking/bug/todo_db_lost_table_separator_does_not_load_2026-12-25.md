# `todo_db.sdn` does not load: the blank line before `todo_work_claims` is missing

Status: verification pending, repaired 2026-12-25. Found the same day on release `865e737ea64`.

## Observed

`simple tracking check --kind=todo` ends with 1: `failed to load doc/08_tracking/todo/todo_db.sdn`. The seal verifies.

## Cause

`SdnDatabase.load` splits the file into tables at blank lines. Line 1332, the header `todo_work_claims |...|`, follows
the last `todos` row directly. It is parsed as a `todos` row with 7 of 11 fields, and a row that is too short refuses
the whole file. That refusal is correct.

A copy of the file does not load. The same copy with one blank line added before the header loads. So the fault is in
the committed data, not in the seed or a dirty checkout.

## Since when

| Merge on release/1.0.0 | Blank line |
|---|---|
| `a9fd8881385` (#20372) and before | present, except once in `52eeb0086cd` (#19873) |
| `8b0380f9ed8` (#20369, 2026-12-24 10:57) and after | missing |

Which tool wrote it is not known. The shell tools find a table by its header line and do not need the blank line, so
they do not notice.

## Repair

1. `e86a002ce1a` put the blank line back and resealed the file.
2. `83417e95a2f` makes `scripts/check/check-sdn-crc32-sealed.shs` refuse a table header glued to a row (`UNLOADABLE`).
   It runs in the required `fast-gates` job for the sealed files a pull request touches.

Specs: `test/01_unit/app/tracking/todo_db_loads_spec.spl` (the loader) and
`test/01_unit/scripts/sdn_glued_table_gate_spec.spl` (the gate).

Closing the row needs a reviewed classification and an acceptance criterion (`check-bug-close-evidence.shs`).
