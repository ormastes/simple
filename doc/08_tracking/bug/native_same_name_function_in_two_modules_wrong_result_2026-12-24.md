# Native: a function gives a wrong result when another module has a function of the same name that returns a list

**Status:** verification_pending

- Severity: P1 (silent wrong value). Repaired in source, no real build yet.
- Found 2026-12-24, wrong with rc.78, with a Phase 3 binary of source 55ee3c4b00e and on release e476f608be1.

## What happens

`main` has a private `calc() -> i64: 3`. Another module has a private function
or a method `calc() -> [i64]`. The build ends with rc 0. In `main`:

| form | i64 | u32 |
|---|---|---|
| `calc() + calc()`, `calc() + 1` | 0 | 0 |
| `"{calc()}"` | empty | empty |
| `val a = calc()`, `val a: i64 = calc()`, then `a` / `a + a` | empty / 0 | right |
| `calc() == 3`, `if`, `not`, argument, field, returned value | right | right |

A text lost the result of `f() + "x"`, a bool printed `<value:0x1>` or 0, an f64
printed empty, a u64 printed `<value:0xffffffffffffffff>`. The order of the
modules, and `pub` or private, made no difference. Right in the measured forms:
a scalar method, a record, an option, a `Result`. With source 55ee3c4b00e a
tuple read at the call (`val t = f()`, `t.0`) aborted with "array index out of
bounds"; on e476f608be1 the tuple is right.

## Cause

The module prescan registers the result shape "list" under the bare function
name too, for all modules. The reader looked up the bare name of the called
function, so it got the row of the other function and marked the result as a
list.

## Repair

The reader takes the row "list" only when the row of the called function itself,
found by its link name, also says "list" (`callee_return_shape_v1`). The element
kind is looked up by the link name as well. The bare name remains only for a
call whose link is not known. Spec:
`test/01_unit/compiler/mir/same_name_result_native_spec.spl`.

## Where the compiler was hit

`src/lib/common/plugin/load_plan_receipt.spl:109` puts `_join(..)` (text) into
a sum of texts. `_join` in `database/pure_sql/_PureDatabase/select_plan.spl`
returns a list. In a build with both, plans with different content get the same hash, so
a changed plan is not noticed. The spec builds this module with a list `_join`
and compares the hashes; that test is red without the repair.

The other call places found by a text scan of the files the compiler can reach
(5601 files, about 60 lines) use forms that are right. `native_mmap_file`
returns a tuple in one loader module and a list in another; its callers only
pass the tuple on, which is right also with source 55ee3c4b00e.

## Functions that link under their bare name (review 177)

An `extern fn` and an `@export("C")` function have the bare name as their link
name, so the check above found the row of the other function and took it for
the callee's own. `extern fn labs(n: i64) -> i64` beside `fn labs(..) -> [i64]`
in another module gave 0 for `labs(-3) + labs(-3)`; an exported `u32`, `f64`,
`text` or `bool` function was as wrong, and so was a plain scalar function
beside an exported list function. Now the declaration of the called function
decides as well: a declared result that is no list never takes the row "list"
(`callee_declares_no_list_v1`). Test "keeps `extern` and exported functions
apart" of the same spec.

Pairs in src, text scan (scalar extern or export against a list function):
`rt_array_new`, `rt_thread_join`, `sys_malloc`, `readdir`. Every caller on the
scalar side passes the value on or compares it, so none was wrong.

## Open

- Not proven in a real build: that needs a compiler that contains the repair.
- The text scan can miss an unusual function header or a re-exported import.
