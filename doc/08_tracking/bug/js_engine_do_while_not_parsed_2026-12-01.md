# JS engine: `do { ... } while (cond);` is never parsed as a loop

Status: RESOLVED (verified 2026-12-17 on `origin/release/1.0.0` @ `17287913dbf`). Engine: `src/lib/nogc_sync_mut/js/engine/` (parser).
Found while writing `js_step_budget_spec.spl` for the step-watchdog fix.

## Symptom

`var i = 0; do { i = i + 1; } while (i < 3); var r = i;` leaves `r` at `0`.
Chromium gives `3`. `execute()` returns `Ok`.

## Cause

`parser.spl` never builds `JsStatement.DoWhile`. The only places that mention
`do` treat it as a word that may precede a regex literal. The interpreter has
`exec_do_while` (`interpreter_exec.spl`), which nothing reaches.

## Measurements

- **Binary:** seed `f43f68c218e`, sha256 `f5e6d28ee6bb6585074b52a0df7f78b71a8f5f56245076a87e1403166aad822a`.
- **Mode:** `simple run` (JIT), base `16ac9bee262` and the watchdog branch give the same result.

| script | `r` | Chromium |
|---|---|---|
| `var i = 0; do { i = i + 1; } while (i < 3); var r = String(i);` | `0` | `3` |
| `var i = 0; do { i++; } while (i < 3); var q = 5; var r = i;` | `0` | `3` |

## Related spec

`test/01_unit/lib/common/web/browser_session_security_boundary_spec.spl`
("bounds hostile do-while script execution") runs `do { ... } while (true);`.
Without a `DoWhile` node that script is not a do-while loop, so the test does
not exercise `exec_do_while`.

## Next step

Parse `do <statement> while (<expr>)` into `JsStatement.DoWhile` (optional
trailing `;`), then add a do-while case of more than 100,000 iterations to
`js_step_budget_spec.spl`: `exec_do_while` no longer has a per-loop cap.

## Resolution (2026-12-17 verification)

- Parser and AST lowering are implemented in `src/lib/nogc_sync_mut/js/engine/parser.spl` (`_js_parser_starts_with_keyword(stmt, "do")` and `_js_parser_do_while_statement`), executing through `exec_do_while` in `src/lib/nogc_sync_mut/js/engine/interpreter_exec.spl`.
- Regression coverage is in place in `test/01_unit/lib/nogc_sync_mut/js/engine/js_step_budget_spec.spl` (`"runs more than 100,000 iterations of one do-while loop"`, including `do { i++; } while (i < 100005)` and braceless `do i++; while (i < 3)`).
- Re-verified on Windows x86_64 `origin/release/1.0.0 @ 17287913dbf` via `simple_test_runner.exe test\01_unit\lib\nogc_sync_mut\js\engine\js_step_budget_spec.spl --mode=interpreter` (seed `src/compiler_rust/target/bootstrap/simple.exe`): **13 passed, 0 failed** (`411066ms`).
