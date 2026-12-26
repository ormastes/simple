# `PLACE.m(args)` with a mutating method: native loses an assignment made by the argument and pushes into a list that is gone; the interpreter takes the index after the arguments

**Status:** VERIFICATION_PENDING (P1)

Decision 49 (decisions-open-rows.md) fixes one order for every lane: (1) the place is fixed first, left to right, each part once, owner and every index or key value; (2) the arguments run; (3) the content of the place is read and the method works on it. Three programs break it, answer(0..3) through irprobe, right value first. (a) Native, P1: `h.xs.push(replace_all(h))` where the argument does `h.xs = [40, 41, 42]` (h a class instance): right 4125 (list [40, 41, 42, 2]); native 2003, it pushes onto the list read before the argument ran and stores that back, so the assignment is lost without a message. The same with `h.xs = []`: right 1002, native 2003. The interpreter is right from a0c67258bcf (review 190) on; before it gave 2003 as well. (b) Interpreter: `rows[G].push(bump(k))` where bump raises the module-level G from 0 to 1: right 211 (the push goes to rows[0]); interpreter 121 on b594d3ccc61 and a0c67258bcf, it takes the element G names after the call; native right. (c) Native: `ROWS[1].push(drop_last(k))` where the argument pops the module-level ROWS to one element: right is the ordinary stop "array index out of bounds"; the interpreter stops so; native returns 11, it pushed into the list that is gone. The same order holds for dict keys and for `PLACE op= value`; those were not run. The file named is a guess at the native place; the interpreter part is in src/compiler/70.backend/backend/interpreter_control.spl (copyout_stable_index treats a module-level index as not stable and then stores by the later value).

## Programs

(a)

```
class Holder:
    xs: [i64]
    n: i64
fn replace_all(h: Holder) -> i64:
    h.xs = [40, 41, 42]
    2
fn code(xs: [i64]) -> i64:
    var s = xs.len() * 1000
    for x in xs:
        s = s + x
    s
pub fn answer(k: i64) -> i64:
    val h = Holder(xs: [1], n: 0)
    h.xs.push(replace_all(h))
    code(h.xs)
```

(b)

```
var G = 0
fn bump(d: i64) -> i64:
    G = G + 1
    d + 10
pub fn answer(k: i64) -> i64:
    G = 0
    var rows: [[i64]] = [[1], [2], [3]]
    rows[G].push(bump(k))
    rows[0].len() * 100 + rows[1].len() * 10 + G
```

(c)

```
var ROWS: [[i64]] = []
fn drop_last(d: i64) -> i64:
    ROWS.pop()
    d
pub fn answer(k: i64) -> i64:
    ROWS = [[1], [2]]
    ROWS[1].push(drop_last(k))
    ROWS.len() * 10 + ROWS[0].len()
```

## Evidence

irprobe.sh, n = 4. (a) native on release d9a6bd48b11 and on a0c67258bcf, interpreter on both: programs ~/.cache/c21f/values4-keep/rev190/p6/arg_replaces_whole.spl and arg_clears.spl, outputs out-p6-rel.txt and tipcheck.log. (b), (c): ~/.cache/c21f/values4-keep/rev190/p2/idx_global_changed_by_arg.spl and arg_drops_receiver_element.spl, outputs out-p2-tip.txt and out-p2-base.txt.

All commits measured are before 05c83916153; the fields read through a parameter in these programs are the first field of their type, so the offset-0 fallback cannot change the values.

## Fix & Verification (2026-12-26, Lane C39)

- **Interpreter (`src/compiler/70.backend/backend/interpreter_control.spl`, `src/compiler/70.backend/backend/interpreter_places.spl`)**:
  - Pin module-level indices/keys on receiver places in `eval_builtin_method` for `Array`, `Dict`, `Struct`, `Object`, and `__plus_merge__` (not just `Struct`), and pass the pinned place to `eval_desugared_plus_merge`, `receiver_after_args_checked`, and every `write_back` call.
  - Propagate place-read errors (such as `"array index out of bounds"`) from `receiver_after_args_checked` on mutating builtin methods, and refresh `Value.Object` receivers after arguments run.
  - Fix `PLACE op= value` compound assignment in `exec_assign_stmt` to pin the place (root + computed/module-level indices/keys) before evaluating the RHS.
- **MIR Lowering (`src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl`, `src/compiler/50.mir/mir_lowering_stmts.spl`)**:
  - Split mutating-method place lowering into Decision 49 steps: `prepare_wb_place_v1` fixes the place (`wb_base` and `wb_index`/`wb_field_idx`) before arguments run with a provenance-only template temp when `args.len() > 0`; `emit_wb_receiver_load_v1` reads the current place content AFTER arguments run (emitting `emit_bounds_check_for_index` before `rt_array_get` on runtime array indices, and reloading pure-place bases and bare module globals).
  - Applied across `push`/`append`, `insert`, `remove`, `extend`/`merge`/`__plus_merge__`, `write_span`/`fill_span`, dict `remove`/`delete`/`set`/`clear`, and resolved/unresolved user methods (`InstanceMethod`, `TraitMethod`, `FreeFunction`, custom owner, UFCS).
  - Fixed `Assign` with `op.?` (`PLACE op= value`) in `mir_lowering_stmts.spl` to fix `Field`/`Index` place operands before lowering the RHS and reuse them in `lower_assign_with_fixed_place_v1`.
- **Specs**:
  - Reproducer: `test/01_unit/compiler/50.mir/mutating_call_place_order_repro_spec.spl` (7/7 PASS)
  - Prevention: `test/01_unit/compiler/backend/mutating_call_place_order_prevention_spec.spl` (6/6 PASS)
  - Existing regressions: `interpreter_call_write_kept_spec.spl` (7/7 PASS), `interpreter_call_root_once_spec.spl` (22/22 PASS), `typed_u64_push_layout_spec.spl` (5/5 PASS)
- **Remaining gate**: Stage-2 / P4 native binary rebuild and native executable replay of cases (a), (b), (c).
