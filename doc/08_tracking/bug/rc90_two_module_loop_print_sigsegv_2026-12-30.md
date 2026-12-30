# rc.90: the compiler stops with SIGSEGV on a two-module program, in about 1 of 4 runs

- **Id:** rc90_two_module_loop_print_sigsegv_2026-12-30
- **Severity:** P1: a correct program of two small modules does not compile reliably
- **Status:** open: the cause is proven and PR #22462 (on release/1.0.0) removes it, but no compiler built from that
  source has run these programs yet

## Program

`src/b2/mb2.spl`:

```
pub fn f(s: text) -> text:
    for i in 0..2:
        print s
    s
```

`src/b2/main.spl`:

```
use b2.mb2.{f}

fn main() -> i64:
    print f("a b")
    0
```

`simple compile src/b2/main.spl --format=native -o out`, each run in a new git repository with an empty cache folder.

## Measured, linux-aarch64, 2026-12-31

| Compiler | `simple-runtime` sha256 | Setting | Runs | Crashes |
|---|---|---|---|---|
| rc.87 | 1b179e5c153fa089 | default | 20 | 0 |
| rc.89 | e5be950cce95f4f5 | default | 20 | 0 |
| rc.90 | 91ad01a917c94341 | default | 20 | 6 |
| rc.90 | 91ad01a917c94341 | `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=1000000` | 20 | 5 |
| rc.90, `unit_value_done_v1` changed | fe91443a2b0092cc | default | 40 | 0 |

The loop is not needed: without it (`print s` once) rc.90 crashed in 9 of 20 runs. An earlier series of 8 runs had shown
no crash.

With 12 modules like `mb2.spl` in one build: rc.90 crashes in 6 of 6 runs, the changed rc.90 in 0 of 6, rc.87 in 0 of 4.

"Changed" is a copy of the rc.90 binary in which only the machine code of `unit_value_done_v1` is replaced: it sets the
length of the two lists instead of storing a slice. This is what PR #22462 does in source with `pop()`. It is a
diagnosis, not a compiler to use.

## Cause

It is the fault of native_build_sigsegv_function_checkpoint_with_call_values_2026-12-30 at a second place: the end of a
**module**. It does not need more than 16 functions in a module.

1. While `b2.main` is lowered, `unit_value_done_v1` (`src/compiler/50.mir/_MirLoweringExpr/expr_call_return_v1.spl`,
   lines 226-229 at rc.90, new in commit 5a0b92b5808) stores a slice in the module global `_mir_value_call_keys_v1`.
   The slice is a new list that belongs to the transient scope of the module.
2. `lower_module_transient_scoped` (`src/compiler/50.mir/_MirLowering/module_lowering.spl`) ends that scope with
   `transient_array_scope_end_v1()`. Nothing promoted the list, so it is released. The global still refers to it.
3. While `b2.mb2` is lowered, `unit_value_expect_parts_v1` reads the length of the released list. When it is not 0,
   `unit_value_settle_v1` reads its elements.

A debugger showed the stored slice, the end of the scope that releases it (length 0 before, 281474838432432 after) and
the next reads. All 4 crashes caught in the debugger are at the same instruction, `unit_value_settle_v1+4940`, called
from `lower_expr` in the `for` of `b2.mb2`; the data address of the list was 49, 1, 0 and 3. Whether a run crashes
depends on what the allocator has put in the released memory.

The repaired form was also traced, in the changed rc.90: over both module scopes the two lists keep their list object,
they grow from 4 to 32 places while a scope is open, and the next module pushes into the grown list without an error.
The storage of a list belongs to the list object, not to the scope.

## The second value of the known fault

The record named above left open which of its two values is read after its release. Both are. In the changed rc.90,
which repairs only the two lists, 1 of 20 compiles of the program below, with `src/lib` of 8072a308b8f, stopped with `array index out of bounds: index is 26 but length is 3`; rc.87 passed 20 of 20. The
debugger showed the error in `rsf_ensure_body_flags_v1` (3 of 3 cases), and in the case that was traced
`rsf_body_flags_cache` was made at the start of the module, released by `checkpoint_fn_transient_scope_v1` and then
used. It is reset for every module, so it needs the checkpoint. PR #22462 promotes it.

The program imports a module with more than 16 functions:

```
use std.nogc_async_mut.sffi.transient.{transient_scope_begin, transient_scope_pause, transient_scope_end}

var keys: [text] = []
var places: [text] = []

fn open_one(key: text, place: text) -> i64:
    val open = keys.len()
    keys = keys.push(key)
    places = places.push(place)
    open

fn done_all(open: i64):
    val target = if open < 0: 0 else: open
    while keys.len() > target:
        val _ = keys.pop()
    while places.len() > target:
        val _ = places.pop()

fn work(round: i64) -> i64:
    var hits = 0
    val outer = open_one("outer {round}", "place {round}")
    for i in 0..40:
        val open = open_one("k {round} {i}", "p {i}")
        if keys[keys.len() - 1] == "k {round} {i}": hits = hits + 1
        if i % 3 == 0: done_all(open)
    done_all(outer)
    hits

fn main() -> i64:
    var bad = 0
    for round in 0..200:
        if not transient_scope_begin(): print "no scope"
        val hits = work(round)
        val _p = transient_scope_pause()
        if not transient_scope_end(): print "no end"
        if hits != 40 or keys.len() != 0 or places.len() != 0: bad = bad + 1
    print "bad rounds {bad}"
    0
```

Built with rc.87 it prints `bad rounds 0`: lists shortened with `pop()` stay correct over 200 scopes. With the slices of
commit 5a0b92b5808 in `done_all` it stops with `array index out of bounds`.

## Other places

Checked by reading `src/compiler/50.mir` at 8072a308b8f. Every field of `MirLowering` that is not a number or bool is in
the promotion list of `transient_owner.spl`; at rc.90 only `rsf_body_flags_cache` was missing. No other module global is shortened with a slice. One other
module global keeps a list of a closed scope: `_rsf_last_copied_struct_inner_tree_v1`
(`_MirLowering/returned_struct_free_structs_v1.spl`), also in rc.89. `confirm_param_bind_let_v1` copies it for every
`val`, but uses the copy only when the list was set just before. The copy goes through `rt_array_copy`, which checks
that the list is registered. No crash was seen from it, and it is not changed.

## Test

`test/02_integration/compiler/backend/mir_checkpoint_call_values_native_spec.spl`, case "compile when a loop in each of
them runs a call", with `SIMPLE_NATIVE_COMPILER` set to a self-hosted compiler: fails with rc.90, passes with rc.87 and
with the changed rc.90. The same modules through `native-build` passed once with rc.90, so the test uses `compile`.

## Not known

- Whether a compiler built from the current release/1.0.0 passes. Close this row when it passes the test above.
- Whether the crashes on linux-x86_64 in CI are this fault. No x86_64 crash was examined.
