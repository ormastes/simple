# seed_run_main_tail_if_print_coerced_to_exit_code_2026-11-06

- Severity: P2
- Component: Rust seed parser (`src/compiler_rust/parser/src/stmt_parsing/control_flow.rs`)
- Status: CLOSED (P2)

## Symptom

```
fn main():
    val c = 1 < 2
    if c: print "a" else: print "b"
```

`bin/simple.exe run x.spl` prints `a`, then exits 1 with
`error: semantic: type mismatch: cannot convert string to int`. With `c` false
nothing is printed and it fails the same way. The JIT also reports
`GlobalLoad: unresolved identifier 'print'`.

## Root cause

It looked like main's tail value being coerced to the exit code, but the cause is
in the parser. In the statement-form inline `if` (`parse_if`, inline-expression
arm), the then-branch goes through `parse_expression_or_assignment`, which
handles no-paren calls. The `else:` branch went through plain
`parse_expression()` (control_flow.rs:371). That parsed `print` as a bare
identifier, so the `if` ended there and `"b"` was left over as a separate
statement. That string became main's last statement, and so main's value, and
run's int exit-code conversion then failed on it.

Paren calls (`print("b")`), block forms and `match` arms with no-paren calls
were not affected.

## Fix

The else-branch expression goes through `parse_with_no_paren_calls`, the same
way the then-branch does. With that change a print/unit tail produces nil, and
the exit code is 0.

## Tests

`src/compiler_rust/parser/tests/inline_if_no_paren_else.rs`:
- repro: the tail inline if/else with no-paren `print` is one statement, and both arms are `Call`
- prevention: a non-tail inline if (the next statement is kept), an inline if nested in a block if, a unit fn call tail and a paren tail, an `-> i64` main whose int tail stays `Integer`, a bare text tail that stays strings, and a match tail with no-paren print arms

## Verify after seed redeploy

`bin/simple.exe run` on the snippet above must print `a` and exit 0, and
with `c = 1 > 2` it must print `b` and exit 0.

## 2026-12-21 Verification & Closure (`wave-f1-seed-rt-vp`, `linux_aarch64`)

- **Verdict:** `CLOSED (P2)` (`fixed`, `configuration_specific` / `reviewed`, `primary: stage=seed`) on `release/1.0.0` @ `5d24f4bb5adc0b2b5603f99ced9dfc4e1a86f7d1`.
- **Seed binary:** `<tip-seed>` (SHA-256 `a9bafa3a887e5b404833def296a388fc7d18c2f382d51c12838879195aca476c`).
- **Live probes (`SIMPLE_ENGINE_RECEIPT=1`):**
  - `1 < 2`: interpret -> `a`, exit `0` (`engine=interpreter demoted=no`); JIT -> `a`, exit `0` (`engine=cranelift-jit demoted=no`).
  - `1 > 2`: interpret -> `b`, exit `0` (`engine=interpreter demoted=no`); JIT -> `b`, exit `0` (`engine=cranelift-jit demoted=no`).
- **Specs:**
  - `test/01_unit/compiler/parser/inline_if_no_paren_else_print_spec.spl`: `3/3 PASS` (`RC=0`, covers true/false/non-tail in both interpret & JIT).
  - `test/01_unit/compiler/parser/inline_if_as_cast_else_spec.spl`: `13/13 PASS` (`RC=0`).
  - `test/01_unit/compiler/50.mir/inline_if_else_logical_chain_spec.spl`: `6/6 PASS` (`RC=0`).
- **CU-015 close evidence:** `reproducer=test/01_unit/compiler/parser/inline_if_no_paren_else_print_spec.spl`, `prevention=test/01_unit/compiler/parser/inline_if_as_cast_else_spec.spl`.
- **Evidence doc:** `doc/08_tracking/evidence/wave_f1_seed_rt_vp_2026-12-21.md`.
