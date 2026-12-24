# `x = Some(v)` after a nil check is rejected for a module variable declared `T?`

- Status: verification_pending (2026-12-24): fix landed on release; waits for the Stage 2 compiler-test gate to compile reverse_reference_facts.spl
- Severity: P1 (stops the Stage 2 compiler-test gate)
- Found: 2026-12-24, macOS arm64, release/1.0.0 `2f27e95dcbb`. Not platform specific.

## Symptom

`compiler_cli_build` stopped after 275 units with six errors like

```
reverse_reference_facts: 111:42: E-OPTION-UNGUARDED-ASSIGN: optional value of type 'ReverseReferenceModuleBatchV1?'
assigned to the non-optional type 'ReverseReferenceModuleBatchV1' without a presence guard
```

for legal code:

```
var cur: Bat? = None
fn seal() -> bool:
    if cur.is_none(): return false
    val b: Bat = cur.unwrap()
    cur = Some(b)          # rejected
```

A compiler built from `4fdaacc50e4` accepts it, one built from `2f27e95dcbb` does not.

## Cause

The assignment case of `inference_control.spl` takes the target's type from
`synthesize_expr`, which gives a nil-checked variable its narrowed type `T`. The
value is then an optional for a non-optional slot. Mutable locals are never
narrowed; module variables are. The checker's assignment rule did not change
between the two commits, HIR typing did. Which commit made the difference was not
bisected.

## Fix

A plain assignment compares with the declared type (`unnarrowed_optional_type`).
A compound assignment reads the variable first and keeps the narrowed type.

Spec: `test/01_unit/compiler/driver/option_unguarded_assign_advisory_gate_spec.spl`.
