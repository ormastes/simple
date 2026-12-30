# An Err leaving by ? does not run defer, in the interpreter and in native code of the pure-Simple compiler

**Status:** VERIFICATION PENDING (P1), repaired in source

A `defer` block runs on an explicit `return` and on the tail expression, but not when an Err propagates through the function by `?`. Both lanes of the pure-Simple compiler agree on the wrong answer, so no parity check sees it. The Rust seed had the same fault and was repaired (seed_defer_skipped_on_question_mark_2026-11-30, closed); the pure-Simple lowering was not.

## Program

```
var DEFERS = 0
fn g(i: i64) -> Result<i64, text>:
    if i % 2 == 1: return Err("q")
    Ok(i)
fn f(i: i64) -> Result<i64, text>:
    defer:
        DEFERS = DEFERS + 1
    val k = g(i)?
    Ok(k)
fn h(i: i64) -> i64:
    defer:
        DEFERS = DEFERS + 10
    if i % 2 == 1: return 0
    1
pub fn answer(k: i64) -> i64:
    DEFERS = 0
    if k == 0:
        val a = f(0)
        return DEFERS
    if k == 1:
        val a = f(1)
        return DEFERS
    if k == 2:
        val a = h(0)
        return DEFERS
    val a = h(1)
    DEFERS
```

## Evidence

Release 29442c71070, irprobe (HIR interpreter and LLVM native, seed runs the compiler source): answer(0..3) = 1 0 10 10 on both lanes. k=1 is f(1), where g(1)? propagates Err: 0 defers for 1. k=3 is an explicit `return` in h: the defer runs (10).

Also seen with a record local in review 167 (program defer_question_mark): the count is one short after each propagated Err.

## Repair

The bridge from the flat AST (convert_nodes.spl) replays the pending `defer`s for a `return` statement only. It now writes `operand?` with pending defers as

```
val t = operand
if t.__simple$try_exits(): <the defers, last one first>
t?
```

`__simple$try_exits` answers exactly what `?` decides (Err, or an absent optional), in type inference, the HIR interpreter and MIR. `??` is not usable here: `Ok(None)` counts as absent for it, so the defers ran twice.

Repaired with it: a `return` inside an expression (`x ?? return 7`, `if c: return 9 else: 3`) skipped the defers too, and a `return` or `?` inside a lambda ran the defers of the function around it (seen in the interpreter).

`?` inside a deferred block: the rest of that block is skipped, the defers registered before it run once, and the value of the new exit is returned. The seed overflows its stack there (seed_question_mark_in_defer_block_overflows_stack_2026-12-24).

Specs: test/01_unit/compiler/mir/defer_question_mark_exit_spec.spl, both lanes. Open until a Phase 3 binary built from this source runs them.

Not repaired: a nested `defer` and `errdefer` are still refused by the bridge.

## Status: CLOSED (2026-12-28)
- Verified on `5407e3c33b06fda94360bc71ab92a393a2433cd6` (`native`/`llvm`/`stage2`): defer_question_mark_exit_spec 10/10, defer_question_mark_prevention_spec 2/2, Stage-2 native 6/6 fixtures diff 0 PASS.
- `close_evidence reproducer=test/01_unit/compiler/mir/defer_question_mark_exit_spec.spl prevention=test/01_unit/compiler/interpreter/defer_question_mark_prevention_spec.spl`
