# E-TYPE-FLOAT-TEXT for a dict literal in a `{text: any}` slot

- Status: closed (verified on fresh Stage-2 `S2_V3` `be92862981`, `linux-x86_64`)
- Severity: P1: the usual form of `std.common.json` does not build. Date: 2026-12-30.
- Spec: `test/01_unit/compiler/type_infer/dict_literal_declared_any_spec.spl`

```simple
json_object({"id": json_number(42), "body": json_string("b")})
```

`json_object` declares `pairs: {text: any}`. The phase 1 compiler of da5dcbbd8e8 refuses the call:
"type mismatch: expected f64, found text". It also stops the native specs of simple-caret-suite
(`github_issue_bridge_spec.spl`, line 78). rc.89 accepts it.

## Cause

`check_expr` had no case for a dict literal with a declared value type `any`. The literal was typed alone, and
there each value must have the type of the first one.

## Fix

With a declared `any`, each value is typed on its own. An error inside a value is still reported, and
`{text: f64}` still refuses a text.

A literal without a declared type (`val d = {"a": 1.5, "b": "x"}`) is still refused. Write the type:
`val d: {text: any} = ..`.

## Stage-2 Verification (Wave 6A-7, 2026-12-30, `linux-x86_64`)

Verified on fresh Stage-2 `S2_V3` (`be92862981`, sha256 `5d36def09131bb7b267ec8e75f3e39c2e267f69724b26095f232f9d55ec8365f`): positive `std.common.json.json_object({"id": json_number(42), "body": json_string("b")})` compiles and runs natively (`BUILD_RC=0`, `RUN_RC=0`, `json={"id":42,"body":"b"}`); negative `{text: f64}` with `{"a": 1.5, "b": "x"}` is refused (`BUILD_RC=1`, `E-TYPE-FLOAT-TEXT`). Specs `dict_literal_declared_any_spec.spl` (6/6) and `dict_index_key_type_spec.spl` (8/8) PASS on `SEED`. Evidence: `doc/08_tracking/evidence/wave6a7_s2v3_tier_a1_2026-12-30.md`.
