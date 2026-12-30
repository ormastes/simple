# `v.0` on an `any` tuple crashes, and tuples enter `any` in two forms

- Status: verification_pending, until a compiler built from the fix runs the programs below
- Severity: P1: exit 139 in every program that reads `std.common.json` values. Date: 2026-12-30.
- Spec: `test/01_unit/compiler/50.mir/any_tuple_member_spec.spl` (calls in the MIR)

## Symptom

```
fn kind(v: any) -> text:
    v.0
fn mk() -> any?:
    ("string", "x")
fn main() -> i64:
    print kind(("string", "x"))     # candidate da5dcbbd8e8: 139; rc.87, rc.89: right
    print kind(mk())                # rc.87, rc.89: 139, also for nil
    0
```

## Cause: two faults

1. Since ed314b9d209 a call turns a tuple for an `any` parameter into a runtime tuple. `v.0` still read a
   native block. A dict, a list, a `val`, a return, an `any?` and an `any` slot of a tuple kept the native block.
2. Older, the JSON crash of rc.87 and rc.89: an `any?` went into an `any` parameter as the Option object, and a
   tuple in an `any?` or in the `any` slot of `(bool, any)` (the result of `json_parse`) as a bare address,
   which the next call tagged like a number. The payload of an `any?` is a tagged word by contract
   (`option_payload_is_any_v1`), but the place that made the Option did not tag it.

## Fix

- `v.N` looks at the word: without a tag it is a native block, everything else goes to `rt_index_get`, which
  gives nil for nil. `val (a, b) = v` and `match v` use the same read.
- Every way into `any` makes a runtime tuple: dict, list, `val`, assignment, return, `any?`, `Ok`/`Err`, an enum
  payload, an `any` slot of a tuple.
- An `any?` that goes into an `any` gives its payload, or nil.

## What ran natively

The candidate reads `v[N]` with `rt_index_get`, the read that `v.N` now uses. With tuples made by a call it gives the
right values for text, i64, f64, bool, a record, a nested tuple, a dict, a list, `(bool, any)` and nested JSON-like
values. The new code itself has not run natively.

## Limits

- A tuple out of a typed array (`[(text, i64)]`) that is passed as a `list` stays a native block. `v.0` gives its
  text; a number in it is read as a tagged word and is wrong.
- A tuple type is not converted: `-> (bool, any)` with a result of a `(bool, i64)` function keeps the plain number.
- `v.0` on an `any` that holds an integer is a wrong program and still reads that address.

Related: `2026-11-13_any_positional_tuple_read_routed_to_rt_index_get`, `native_dict_any_tuple_ptr_shift_2026-12-07`.
