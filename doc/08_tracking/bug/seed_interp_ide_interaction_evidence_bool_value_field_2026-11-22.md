# Phase 1 seed interpreter: `text?` call fails with "undefined field 'value' on bool" in IDE evidence spec (2026-11-22)

Status: CLOSED (P2) — verified 2026-12-21 on linux_aarch64 `<tip-seed>` (Wave G3).

## Symptom

`test/03_system/app/ide/feature/ide_interaction_evidence_spec.spl` (run or test, Phase 1):

```
semantic: .../ide_interaction_evidence_spec.spl:76:13: undefined field 'value':
cannot access field on value of type 'bool'
```

Line 76 is `val component = launcher_action_to_component("open_sheets")`
(`src/app/office/launcher.spl:32`, returns `text?`).

## Reduction so far

- The same call in a fresh spec/`main` with the same import list passes
  (`comp=sheets`, 2/2 examples).
- Renaming the local to `launcher_component` does not help.
- Truncating the scenario after line 75 and calling it as `val lc = ...` still fails at that
  line, so the failure depends on the state built by the preceding statements
  (`ide_interaction_evidence`, `build_launcher_ui`, `ui_access_snapshot_from_state`,
  `ui_access_find_nodes`), not on the call alone.

## Unblock condition

Reduce to a minimal repro against the seed interpreter, fix in
`src/compiler_rust` (or the pure-Simple interpreter), and re-run the spec with the next
compiler generation. The spec itself is correct and stays RED.

## Resolution (2026-12-12, Subsystem plan 1 Lane 11, `kimi-win-rel100-sub1-lane11`)

Two distinct defects combined to produce the reported symptom:

1. **Stale caller argument after `Count` migration:** commit `2323277681f`
   (2026-11-16) changed `ui_access_find_nodes(..., limit: i32)` to
   `limit: Count` (`unit Count: i64` in `src/lib/common/types.spl`), but missed
   `test/03_system/app/ide/feature/ide_interaction_evidence_spec.spl:72`, which
   still passed `false` as argument 5. `ui_access_find_nodes` forwards that
   `bool` into `ui_access_find_nodes_filtered(..., focused_only, limit)`.
2. **Record units skipped parameter validation in the seed interpreter:**
   `unit Count: i64` (without `as suffix`) lowers to a one-field `value` record
   class registered in `RECORD_UNIT_CLASSES`, but `is_unit_type("Count")` only
   checked conversion families and compound dimensions. `validate_unit!` on
   parameter binding therefore skipped `Count` entirely, letting
   `Value::Bool(false)` flow into the body and fail later at
   `access_query.spl:76` (`limit.value`) with the misleading
   `undefined field 'value': cannot access field on value of type 'bool'`
   (first surfacing at the spec's `launcher_action_to_component` call site).
   Also, `app_icon_spec_by_id` (`src/lib/common/ui/app_icon_registry.spl`) was
   private despite five cross-module importers, masking the real error behind a
   private-visibility diagnostic once visibility checking ran first.

Fixes:
- `src/compiler_rust/compiler/src/interpreter_unit.rs`: `is_unit_type` now
  recognizes registered record-unit classes (including owner-mangled
  identities), and `validate_unit_type` accepts matching record-unit values
  while rejecting mismatched units and non-unit scalars. Parameter binding,
  `let` bindings, and return validation now fail fast at the boundary with
  `expected unit type 'Count', got non-unit value of type 'bool'`.
- `test/03_system/app/ide/feature/ide_interaction_evidence_spec.spl`: pass
  `Count(value: 0)` (unlimited) instead of `false` and import `Count`.
- `src/lib/common/ui/app_icon_registry.spl`: `pub fn app_icon_spec_by_id`.

Verification (Windows x86-64, rebuilt seed from `24c435b3092` + this change):
- `cargo test -p simple-driver --test interpreter_unit_types interpreter_record_unit_param_rejects_bool`: 1/1 PASS.
- `cargo test -p simple-compiler --lib interpreter_unit::`: PASS (incl. new `record_unit_is_a_unit_type_and_rejects_bool`).
- `ide_interaction_evidence_spec.spl --mode=interpreter --clean`: 1/1 PASS (exit 0).
- Pre-existing unrelated red tests in `interpreter_unit_types.rs`
  (`interpreter_unit_value_method`, `interpreter_unit_to_string_method`,
  `interpreter_unit_float_suffix`) use bare `42_km` / `3.5_mps` without
  importing their unit scope and fail identically without this change.

## Wave G3 Verification & Closure (2026-12-21, `linux_aarch64`)

- Base: `c23de26135515b4a9963467718abc1f849deb40d`, `<tip-seed>` SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`.
- `test/03_system/app/ide/feature/ide_interaction_evidence_spec.spl --mode=interpreter`: **1/1 PASS** (`RC=0`, 818ms).
- Direct seed-interpreter boundary probe (`unit Count: i64; fn take_count(limit: Count) -> i64: limit.value; take_count(false)`): fails fast with `error: semantic: in call to take_count (declared at line 2): parameter 'limit': expected unit type 'Count', got non-unit value of type 'bool'` (`RC=1`). (Seed JIT prints `0` `RC=0` — out of scope for this `stage=seed` interpreter defect.)
- New CU-015 prevention spec `test/01_unit/compiler/interpreter/record_unit_param_rejects_bool_spec.spl`: **2/2 PASS** (`RC=0`).
- Evidence: `doc/08_tracking/evidence/wave_g3_seed_jit_interp_vp_2026-12-21.md`.
- Disposition: **CLOSED (P2)**.
