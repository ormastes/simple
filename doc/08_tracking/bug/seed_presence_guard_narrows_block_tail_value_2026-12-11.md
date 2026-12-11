# Seed narrows a presence-guarded Option even when the guarded block yields it

- **Date:** 2026-12-11
- **Status:** FIXED (seed HIR lowering)
- **Severity:** P1. A seed-built Stage 2 compiler rejected every statically typed `a.concat(b)`, which blocks the Stage 2 full-CLI build.
- **Area:** `src/compiler_rust/compiler/src/hir/lower/stmt_lowering.rs` (`tail_keeps_optional_view`, `narrow_optional_local`, `lower_guarded_block`)
- **Introduced by:** `3b523374cd4` (2026-12-09, presence-guard narrowing for E-OPTION-UNGUARDED-ASSIGN parity)

## Symptom

A Stage 2 compiler built by the seed from release source fails on

```
fn main():
    val l: [i64] = [1]
    val r: [i64] = [2]
    val c = l.concat(r)
```

with `MIR lowering error: array concat element type mismatch`. It fails for
`[i64]`, `[text]`, `[bool]`, `[Foo]`, field and parameter receivers, and for
`l.concat(l)`. `l.concat([2])` passes. Stage 2 binaries built by the seed of
2026-12-02 compile the same program.

## Cause

The Simple source is correct. The seed miscompiles this statement of
`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`:

```
val right_element = match args[0].value.kind:
    case HirExprKind.ArrayLit(_, _):
        if left_element.?: left_element else: self.array_concat_element_authority_v1(...)
    case _: self.array_concat_element_authority_v1(...)
```

Since `3b523374cd4` a statement `if x.?:` narrows the Option local `x` to its
struct payload inside the guarded block (`lower_guarded_block` ->
`narrow_optional_local`, a shadow local initialised with `rt_unwrap_or_self`).
`tail_keeps_optional_view` is meant to cancel that when the block still uses
`x` as an Option, but it did not count the block's own value. Here the guarded
block is just `left_element`, so:

1. the then-arm value became the payload `HirType` instead of `HirType?`;
2. `hir_tail_if_value_type` (`expr/control.rs`) takes the then-arm type for the
   tail `if`, so the first match arm, the `match`, and `right_element` were all
   typed `HirType`;
3. the `case _` arm still stores a real `HirType?` in that local;
4. `if val actual = right_element` treats the local as a plain struct and reads
   the Option box as a `HirType`. Its `kind` matches no arm, so
   `hir_types_equal` returns false and the lowering reports a mismatch.

`l.concat([2])` takes the first arm, whose value is the narrowed payload and
agrees with the wrong static type, so it passes. The equality functions
(`enum_payload_types_alias_equal`, `hir_types_equal`) are not involved: built
by the same seed they compare `Int`, `Bool` and `Array` types correctly.

Minimal form (seed native lane prints `kind=4 span=1`, expected `kind=7 span=9`):
`test/fixtures/native_presence_guard_tail_value/main.spl`.

## Fix

`tail_keeps_optional_view` now returns true when the value of the guarded
statements is the subject itself (or a bare alias of it): the last statement
is that name, looking through a tail `if`/`elif`/`else` or `match`
(`tail_value_is_name`). The subject is then not narrowed in that block. This
covers both callers: the guarded block of `if x.?:` / the else block of an
absence test, and the statements after a diverging `if x.is_none(): return`.
Blocks that only read through the subject (`x.field`, `slot = x`) are narrowed
as before.

Positions with a declared type were never affected (`return x`, an argument
for a `T?` parameter, `val y: T? = x`, assignment to a `T?` variable).

## Evidence

- cargo: `presence_guard_keeps_option_view_when_guarded_block_yields_the_subject`
  (`hir/lower/tests/option_non_option_tests.rs`).
- specs: `test/03_system/compiler/presence_guard_block_tail_value_spec.spl`
  (reproducer) and `presence_guard_block_tail_value_general_spec.spl`
  (nested tail `if`, absence else-arm, present/absent subject, narrowing kept,
  typed concat).

## Not done

- Same miscompile class, NOT fixed here (review 2026-12-11, HIR probes):
  other joins that receive the narrowed name still type with the payload
  while sibling arms hold `T?` — `if l.?: [l] else: [other()]`
  (`Array{element: P}`), `(l, 1)` (`Tuple([P, i64])`), `Some(l)`; see the
  join typing near `stmt_lowering.rs:105-125`. Needs its own fix + specs.
- `return l` / `take(l)` inside a guard still pass the narrowed payload local
  into a `P?` slot without a wrap; it works only because the runtime tolerates
  a bare payload (`rt_unwrap_or_self`). No spec pins that.
- No fixture yet for a guarded block that both reads through the subject
  (`val z = l.kind`) and yields it, now that such a block keeps the Option
  view; nor for an absent subject whose `else` yields it.
- The four concat call sites converted to push loops in `7d5de1eb5ee`
  (PR #15964) were left as they are.
