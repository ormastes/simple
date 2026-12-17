# Interpreted core parser stalls (~7.5 GB) on `build_mode.spl` (extern fn inside a match arm) (2026-12-17)

Status: RESOLVED (verified on `origin/release/1.0.0`, regression spec added)

## Symptom
Running the core parser under the interpreter stalls and grows to ~7.5 GB RSS
on the 55-line `src/compiler/80.driver/build_mode.spl`. No parse error and no
verdict is produced; the process has to be killed.

## Suspected trigger
`build_mode.spl` is the only small file in that directory that declares an
`extern fn` inside a `match` arm (line ~42, `extern fn rt_time_now_iso() -> text`
under `match self.timestamp:` at line ~38). Sibling files of similar size parse
normally, so the nested `extern fn` declaration in a match-arm body is the
leading suspect (parser loop on an item-level keyword in statement position that
never advances the token cursor).

## Repro idea (not run; memory is contended)
1. Copy `build_mode.spl` to a scratch dir and run the parse-only worker on it
   alone (`bin/simple src/app/check/parse_tree_main.spl <list-with-that-file>`),
   under `ulimit -v` / a hard timeout.
2. Bisect: replace the match-arm `extern fn` with a call to a module-level
   `extern fn`. If the stall disappears the trigger is confirmed.
3. Reduce to a 6-line fixture (`match x:` / `case a:` / `extern fn f() -> text`)
   and add it as a parser spec.

## Expected
Either a clean parse or a bounded parse error; never unbounded growth. Fix at the
parser (advance or reject on `extern` in statement position), or hoist the extern
to module level as a stopgap only if the parser fix is deferred.

## Resolution (2026-12-17)
No longer reproduces on `origin/release/1.0.0` (after `9ac303ece34` switched
`CoreLexer` to in-place advance per token, eliminating quadratic per-token
`source_chars` array copies in the core parser):
- `src/app/check/parse_tree_main.spl` on `src/compiler/80.driver/build_mode.spl`
  returns `PARSE-OK` / `PARSE-DONE 1` (`rc=0`, `3.5s` via seed, `8.8s` via
  `bin/simple.exe`).
- `src/app/check/parse_tree_main.spl` across all 231 files in
  `src/compiler/80.driver/*.spl` returns `PARSE-DONE 231` (`rc=0`, `8.6s`).
- Added regression spec `test/01_unit/compiler/frontend/nested_extern_in_match_spec.spl`
  covering both the minimal nested `extern fn` inside a `match` arm and
  `src/compiler/80.driver/build_mode.spl` via `parse_module_silent_checked`.
