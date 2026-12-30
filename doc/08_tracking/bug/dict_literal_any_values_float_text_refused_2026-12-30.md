# E-TYPE-FLOAT-TEXT for a dict literal in a `{text: any}` slot

- Status: verification_pending, until a compiler built from the fix compiles the program below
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
