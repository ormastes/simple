# Interpreted core parser stalls (~7.5 GB) on `build_mode.spl` (extern fn inside a match arm) (2026-12-17)

Status: OPEN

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
