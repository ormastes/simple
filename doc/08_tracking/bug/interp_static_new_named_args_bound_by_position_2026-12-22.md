# Interpreter: named arguments of a static new are bound by position

Status: closed

Found 2026-12-22. P1 (silent wrong value), open.

```simple
struct P:
    a: i64
    static fn new(a: i64 = 0, b: i64 = 0, c: i64 = 0) -> P:
        P(a: a * 100 + b * 10 + c)
fn main():
    print "{P.new(a: 1, c: 5).a}"
```

The interpreter prints 150: `c: 5` lands in `b`. Strict JIT prints 105, and the
interpreter does too when the function has any name other than `new`.

Cause, by reading: the branch `method == "new" && classes.contains_key(..)` in
`src/compiler_rust/compiler/src/interpreter_method/mod.rs` evaluates the
arguments into a plain list and calls `exec_function_with_values`, which drops
the names. Not fixed in this lane.

## 2026-12-22 Fix Applied (Kept `open` Pending Rebuilt Seed Deployment)

- `src/compiler_rust/compiler/src/interpreter_call/mod.rs`: re-exported `evaluate_arguments_with_places` and `exec_function_with_values_and_writeback` and updated `eval_and_exec_static_overload` to use them instead of `exec_function_with_values`.
- `src/compiler_rust/compiler/src/interpreter_method/mod.rs`: updated `method == "new" && classes.contains_key(module_name.as_str())` to use `evaluate_arguments_with_places` and `exec_function_with_values_and_writeback` so named arguments (and `mut` writeback) are preserved.
- Added regression test `static_new_and_make_preserve_named_argument_binding` in `src/compiler_rust/compiler/tests/interpreter_constructor_test.rs` covering `P.new(a: 1, c: 5)`, reordered names, positional+named mix, non-`new` `P.make`, and single-evaluation of side-effecting args.
- Status stays `open` until a rebuilt seed binary is deployed and re-verified end-to-end.

## Closure

- **Closed:** `2026-12-22` (`wave3-lane16`, `allowed_common_global`) at `281ffe32a40cd575a29b23fbd61797b1e33b0a72` on rebuilt LLVM-23 Rust seed `54b8a10607f0438d74ca022099a329fcb4dd664d05558f03435d5aff7665750b`.
- **Verification:** `static_new_and_make_preserve_named_argument_binding` 1/1 PASS, 4-lane probe byte-identical across `interpreter`, strict `jit`, `cranelift` native, and `llvm` native (`new=105 rev=207 mix=309 make=105 dur=2592005000042`), `interp_static_new_named_args_repro_spec.spl` `1/2` before -> `2/2` PASS after, `interp_static_new_named_args_prevention_spec.spl` `2/2` PASS.
- **Evidence:** `doc/08_tracking/evidence/vp_close_wave3_lane16_2026-12-22.md`.
