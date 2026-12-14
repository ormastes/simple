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

## Follow-up: value uses of the narrowed name (2026-12-11)

The block-tail fix above left the same class open wherever the narrowed name
is used as a value in a slot typed from it. Seed native lane on
`test/fixtures/native_presence_guard_tail_value/general.spl` before this
follow-up: `array=7,4,4 tuple=7,4,4 some=7,4,4 mixed=16,4,4` (expected
`7,3,5` / `16,3,5`).

Root cause: narrowing rebinds the NAME to the payload shadow, so every
occurrence gets the payload type, including occurrences that are not reads
through the subject. `[l]` was `[P]`, `(l, 1)` was `(P, i64)`, `Some(l)` was
`P?`; the tail `if` takes the then-arm type, and the sibling arm's `P?` (a
boxed `Some`) was then read as a `P`.

Fix (`narrowed_value_use` and friends in `hir/lower/expr/mod.rs`,
`narrow_optional_local` in `stmt_lowering.rs`): a narrowed name has three
forms, chosen by how the occurrence is used, not by its syntax.

| use | form |
|-----|------|
| read through the name (`l.f`, `l.m()`, spread base), `slot = l`, `val a = l`, and any slot declared with a non-optional type (`return` from `-> P`, a `P` parameter of a directly named callee, an element of a `[P]`-typed array literal) | payload shadow (`P`), as before |
| slot declared `T?` (`return` from `-> P?`, a `P?` parameter of a directly named callee, `val a: P? = l`, assignment to a `P?` target, element of a `[P?]`-typed literal) | the original Option local |
| every other bare value use (untyped aggregate element, `Some(l)`, block value, method/dynamic-call argument, lambda body, interpolation) | a `P?` view local holding the unwrapped payload (`rt_unwrap_or_self`), emitted only when used |

The view keeps the static type the source declares, so joins agree with their
siblings, and carries the raw payload, so a slot that turns out to be `P`
(a method parameter, a struct field) still receives the object.

Evidence: cargo `presence_guard_value_uses_of_the_subject_keep_the_option_type`
and `presence_guard_typed_payload_slots_still_receive_the_payload`; the
`array`, `tuple`, `some`, `absence_element`, `mixed`, `returned`, `passed` and
`after_guard` rows of the general fixture and spec.

## Not done

- A bare alias (`val a = l`) still inherits the payload type, so `[a]` under
  the guard is `[P]` while a sibling arm may hold `[P?]`. Changing it would
  make `slot = a` an unguarded Option assignment.
- Arguments of method calls and of callees without a resolved signature get
  the `P?` view, not a form chosen from the parameter type.
- The four concat call sites converted to push loops in `7d5de1eb5ee`
  (PR #15964) were left as they are.

- Still open: `val r: P = if l.?: l else: d` (and the untyped `val r = if l.?: l
  else: d` followed by a tail `r` in a `-> P` function) returns the Option box as
  a `P` (JIT probe: `.x` reads `103079215111` for `Some(P(7, 8))`). Different
  cause from the function-tail case below: an expression-form `if`
  (`lower_if`, `hir/lower/expr/control.rs:1238`) lowers its arms with plain
  `lower_expr` and never narrows a guard subject, so no payload exists to pick.
- Named and method-call arguments keep the `P?` view (`expr/calls.rs:1121`
  retargets only all-positional calls of a directly named callee). This is a
  static-type difference only: the view carries the raw payload, and JIT probes
  `usep(p: l)`, `useo(p: l)`, `k.usep(l)`, `k.useo(l)` under `if l.?:` return
  the right values for `P` and `P?` parameters alike.
- Trait-payload narrowing is untested. Native AOT of the view (raw payload
  typed `P?`) and of the function-tail fix is unverified (JIT only).

## Function-tail value of a `-> P` function (fixed 2026-12-11)

`fn h(l: P?, d: P) -> P: if l.?: l else: d` returned garbage for `Some`
(`h(Some(P(x: 7, y: 8)), d)` printed `103079215111 1`), on the seed before and
after the value-use fix, for a parameter and for a local alike. The subject
being a parameter was not the cause. `tail_value_is_name`
(`stmt_lowering.rs:105`, consulted by `tail_keeps_optional_view`) treats "the
guarded block's value is the bare name" as an Option use and switches the
narrowing off -- right for an untyped join, wrong when the block is the
function's implicit return value: with no payload shadow the tail stayed the
raw Option local, and `validate_declared_return_type` accepts `P?` for `P`, so
the box was returned as the object. The explicit `return l` form was already
correct (`narrowed_value_for_slot` on the return slot).

Fix: `lower_function` records the addresses of the bare-name expression
statements that are the body's implicit return value (through tail
`if`/`elif`/`else` and `match` arms; `collect_tail_value_names`,
`Lowerer::fn_tail_value_names`) when the declared return type is a typed
non-optional slot. `tail_value_is_name` does not count those as Option uses, so
the guard narrows, and the `Node::Expression` lowering writes the name into the
return slot with `narrowed_value_for_slot`. Covers the diverging absence guard
(`if l.is_none(): return d` then a tail `l`) through the same rule.

Evidence: cargo
`presence_guard_tail_value_of_a_payload_returning_function_is_the_payload`
(fails without the fix); the `tail_payload` row of the general fixture and
spec; debug-seed JIT probes print `7 8` / `1 2` for `Some` / `None`.

## Tuple payloads (2026-12-12)

#16035 review P2: a `(i64, i64)?` subject was never narrowed
(`narrow_optional_local` accepted only struct / non-Option enum / trait
payloads, and the function-tail payload-slot rule in `lower_function` accepted
only struct / enum returns), so `if l.?: return l` from a `-> (i64, i64)` function returned the
Option local into the tuple slot, statement and tail form alike. Tuple payloads
now narrow like structs (HIR evidence: cargo
`presence_guard_narrows_a_tuple_payload`; JIT/native runtime unverified).
A tuple-target assignment (`(l, x) = (q, 1)`) now counts as a reassignment of
`l` for the narrowing skip and for the generic E1003 guard
(`assignment_target_names`).

The other review P2, "tuple-literal elements not narrowed", is the designed
`T?` view for an untyped `(l, 1)`; a typed slot `val t: (P, i64) = (l, 1)`
already receives the payload (`lower_tuple` element targets), and a name bound
by tuple destructuring narrows like any local. A projection subject
(`if t.0.?:`) is not narrowed: narrowing rebinds a local name, and `t.0` has
none; bind it first (`val a = t.0` / `val (a, b) = t`).
