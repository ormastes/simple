# `if val x = opt(i): .. else: x + 40` with an outer `x`: the branch after the failed binding reads the absent value, natively a wrong number without a message

**Status:** CLOSED (P1; fixed by commits `9b91e826ca` and `de35b163bf` in `src/compiler/20.hir/hir_lowering/_Expressions/expression_core.spl`, verified 2026-12-25 in both interpreter and native LLVM lanes by `test/01_unit/compiler/hir/if_val_failed_branch_scope_spec.spl` (7/7 PASS) and `test/01_unit/compiler/hir/if_val_failed_branch_scope_prevention_spec.spl` (3/3 PASS))

When `if val x = <optional>` shadows an outer `x` and the binding fails, the `else` branch (and an `elif` condition) still sees the inner, absent `x` and not the outer one. Native code then computes with a stray value: with outer `val x = 1` the program below returns 43 where 41 is right, without any message. The interpreter stops with "invalid operands for +". Variants, all on release d9a6bd48b11 (irprobe, answer(0..3), right values first): (a) else branch, int outer: right 5 41 7 41; interpreter error "invalid operands for +"; native 5 43 7 43. (d) `elif x == 1` after the failed `if val x`: right 5 41 7 41; interpreter AND native 5 900 7 900, the elif condition reads the absent value and the wrong branch runs in silence in both lanes. (e) parameter `x: i64?` and `if val x = x: x else: (x ?? 7) + 40`: right 5 47 7 47; interpreter right; native 5 43 7 43. (h) outer `x` is text, else branch `x.len() + 40`: interpreter "unresolved method call: len (receiver kind nil)", native compile refused "mir: unresolved method call: len". Right in both lanes: a `match` arm whose guard fails after binding (`case Some(x) if x > 100`) followed by `case _: x + 40`; the outer `x` after a `while val x = ..` loop; the outer `x` after the whole `if val` statement; a different inner name (`if val y = ..` else `x + 40`). Not caused by the defer changes (reviews 175, 188): same on their bases and without any defer. The file named is a guess at the place; the scope of the bound name should end with the success branch.

## Program

```
fn opt(i: i64) -> i64?:
    if i % 2 == 1: return None
    Some(i + 5)
fn f(i: i64) -> i64:
    val x = 1
    if val x = opt(i):
        x
    else:
        x + 40
pub fn answer(k: i64) -> i64:
    f(k)
```

Variant (d), wrong in both lanes:

```
fn f(i: i64) -> i64:
    val x = 1
    if val x = opt(i):
        x
    elif x == 1:
        x + 40
    else:
        900
```

## Evidence

irprobe.sh (seed runs the compiler source, clang links) on release d9a6bd48b11, n = 4. Programs and outputs kept: ~/.cache/c21f/values4-keep/ifval/p/ and ~/.cache/c21f/values4-keep/ifval/out-p-rel.txt.

Variant (a) also on c5e72af61c3 and e3fc9ef6744 with a defer in the function: the same values.

## Cause and repair

The parser writes `if val x = E: A else: B` as the block `val x = E; if x != nil: A else: B`, so `elif` and `else` were
lowered inside the scope of the new `x`. HIR lowering now leaves that scope after the first arm. The interpreter finds
variables by name and still has the absent `x` in its innermost scope there, so a binding that hides an outer `x` is
stored as `x~`. A name that only the `if val` binds is unknown in `else`; it was accepted before.

`while val` was right: its `else` is the compiler's own `break`.

Test: `test/01_unit/compiler/hir/if_val_failed_branch_scope_spec.spl`, every program in both lanes.
