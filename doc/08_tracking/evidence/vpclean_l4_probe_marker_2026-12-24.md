# Diagnostic probe and the Rust seed, 2026-12-24

Lane vpclean-l4, linux_aarch64. Row `diagnostic_probe_cannot_confirm_a_refusal_by_a_rust_seed_2026-12-24`. Closed.

Seed `seed-rel-4741e5d`, sha256 `3165b851551b9dd259f617314fd6e2aaaac9d4d7cf94415d54deef340207207d`. Tree `b0db3f29ab8185405ba4e5bd81b947a7028e9efd`.

## Specs before a repair

`SIMPLE_LIB=src SIMPLE_BINARY=$S $S test <spec> --mode=interpreter`

| Spec | Executed | Passed | Failed | Log sha256 |
|---|---|---|---|---|
| `bool_param_literal_admission_spec` | 6 | 1 | 5 | `14e778a57dd6d917` |
| `impl_duplicate_method_spec` | 2 | 0 | 2 | `0a6734ce21c31658` |
| `let_literal_type_mismatch_spec` | 3 | 0 | 3 | `aa6163c8d1454b5e` |
| `enum_param_rejects_callable_value_spec` | 10 | 1 | 9 | `089cfcc8770b71fb` |
| `strict_backend_mode_probe_spec` (the helper) | 6 | 6 | 0 | `8be3e059a660cefc` |

One failure of the bool spec is a fault of the seed, not of the probe: `x.?` of an absent optional in the JIT.

## Output of the seed, environment of the probe

Log sha256 `1c29a8b5c1eee6a9`.

| Source | Interpreter | JIT |
|---|---|---|
| duplicate method | 1, `error: semantic: duplicate method` | 1, strict line |
| text literal for `i64`, `f64` | 1, `error: semantic: type mismatch: cannot initialize` | 1, strict line |
| `take_bool(42)` | 1, `error: semantic: in call to … type mismatch:` | 1, strict line |
| class as an enum value (typed `val`, call argument) | 1, `error: semantic: … type mismatch:` | 1, strict line |
| accepted program | 0 | 0 |
| index out of range after a `print` | 1, `error: semantic: array index out of bounds`, stdout `before` | the same as the interpreter |
| syntax error | 1, `error: compile failed: parse:` | the same as the interpreter |
| `exit(3)` after a `print` | 3, no error line | 3, no error line |
| missing file | 1, `error[E0001]: cannot read file:` | the same as the interpreter |

Strict line: `error: SIMPLE_JIT_STRICT: HIR lowering error: <message>; refusing to fall back to the interpreter`.
The index error without a `print` gives the same line and exit 1, stdout empty, in both modes.

`process_run_bounded` returns exit code -1 for a child killed by SEGV or ABRT, and -1 with `Process timed out` at the end
of stderr for a timeout (run with `/bin/sh` children on the same seed).

## Repair

`seed_refusal_confirmed` in `test/helpers/strict_backend_mode_probe.spl`: seed banner, exit exactly 1, empty stdout, one
error line. JIT: the strict line. Interpreter: `error: semantic: ` with `type mismatch: ` in the message or
``duplicate method ` `` at its start. The markers and their readers are unchanged.

Limit: in the interpreter a type mismatch raised at run time before any output also counts.

## Specs after the repair

Same seed and command, test files of commit `59f967ce505c53768e71637f35c0fd9d3e6bf1ed`.

| Spec | Executed | Passed | Failed | Log sha256 |
|---|---|---|---|---|
| `bool_param_literal_admission_spec` | 6 | 5 | 1 | `0dd74cccbfaa44a7` |
| `impl_duplicate_method_spec` | 2 | 2 | 0 | `21436904fc74ee94` |
| `let_literal_type_mismatch_spec` | 3 | 3 | 0 | `32a04c5cf73a8b90` |
| `enum_param_rejects_callable_value_spec` | 10 | 10 | 0 | `9a7cfb2e92410008` |
| `strict_backend_mode_probe_spec` (6 old, 9 new) | 15 | 15 | 0 | `dc9648f411d2959d` |

Still red: "accepts `x.?` existence probes with presence semantics on both lanes", a fault of the seed, row
`seed_jit_refuses_absent_presence_test_at_bool_parameter_2026-12-24`.

## Direct run of that fault

`test/fixtures/repro/vpclean_l4/bool_param_absent_presence_test.spl`: interpreter `got=false`, exit 0. JIT exit 1:
``error[E1003] type mismatch: argument 1 of `take_bool` is declared as `bool` but one arm of its value is `nil` ``.
