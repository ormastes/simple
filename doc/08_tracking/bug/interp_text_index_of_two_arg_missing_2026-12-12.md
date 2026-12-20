# Interpreter: two-arg `text.index_of(needle, start)` unresolved (browser launch crash)

- Date: 2026-12-12
- Status: FIXED in source; takes effect after the next compiler redeploy

## Symptom
`bin/simple run src/app/browser/main.spl` compiles, then fails:
`unresolved method call: index_of (receiver kind text) at
src/lib/gc_async_mut/gpu/browser_engine/simple_web_html_layout_renderer_foundation_values.spl:104:15`.
A minimal three-line program reproduces it:
`"abcabc".index_of("b", 2)` and `.find("b", 2)` fail the same way.

## Root cause
The pure-Simple backend interpreter (`src/compiler/70.backend/backend/interpreter_control.spl`)
handles text `index_of`/`find` only with one argument. In its two-argument branch it
handled only `(Int, Int)` (substring/slice) and `(String, String)` (replace). The
compiled lane already lowers the two-argument `(String, Int)` form to `rt_text_find`
(`method_calls_literals.spl`), and the browser helper `html_find_from` was switched to
that native form for performance. So the interpreter and the compiler disagreed: the
interpreter lacked a builtin the compiler had. Nothing was missing from the imports, and
no std function had been renamed.

## Fix
Added a `(Value.String, Value.Int)` arm for `index_of` / `find` / `find_str` that
returns `s.index_of(needle, start)`. The call site is unchanged.

## Verification
The deployed `bin/simple` (built 2026-12-07) bakes the interpreter into the binary,
so the fix is inactive until a redeploy. On the deployed binary the repro still fails.
After a redeploy, re-run the 3-line repro and the browser launch.
