# `Some(p)` with a `p: T?` in a `T?` place: two levels, read as an address

**Status:** open
**Severity:** P1
**Found:** 2026-12-25

`d = Some(p)` with `p: i64?` and `d: i64?` built an option around an option. Native code read the inner option as the value, the interpreter took an absent `p` for a present nil. The same with `val u = if c: nil else: v` and `Some(u)`, since the join has the type `T?`. Assignment, binding, field, argument, list element, `push`, dictionary value, tuple, payload, `return` and function tail were affected.

```simple
fn opt(k: i64) -> i64?:
    if k < 0: None else: Some(k)
fn main():
    val p = opt(4)
    var d: i64? = None
    d = Some(p)
    print "{d.unwrap()}"
```

```text
native, release (ce331cb4d65): an address
native, now: 4
```

## Ruling (2026-12-25)

The place has one level: `Some(p)` stores `p`, an absent `p` stays absent. Not affected: a written `T??`, `val y = Some(p)` without a type (`T??`), the `T?` of a generic that gets a `T`. `Some(nil)` in a `T?` place is absence.

## Done: step (a)

- Native: `some_of_optional_v1`, used in the slot hook, the wrapper slots and the function tail. Interpreter: `interp_one_level_v1`.
- The type checker counts each place: `[W-SOME-OF-OPTIONAL]` with file and line.
- `test/01_unit/compiler/mir/some_of_optional_place_native_spec.spl`, `test/01_unit/compiler/type_infer/some_of_optional_warning_spec.spl`.

## Open: steps (b) and (c)

- (b) Count `[W-SOME-OF-OPTIONAL]` by type over `src/`, `test/` and `examples/`, and write `p` for `Some(p)` at each place. Sites in frozen directories are recorded here, not edited.
- (c) At count 0 the warning becomes a compile error.

This row closes when (b) and (c) are done.
