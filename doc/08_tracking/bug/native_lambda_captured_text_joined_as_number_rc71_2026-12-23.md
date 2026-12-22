# rc.71 native: a lambda that joins a captured text prints a number

**Status:** OPEN (P1): reproduced on rc.71; current release source not checked with a compiler built from it
**Date:** 2026-12-23
**Found by:** RW-13 lane (theme work), which measured the forms below

```simple
fn call1(f: fn(text) -> text) -> text:
    f("<")

fn cap_param(a: text) -> text:
    call1(\s: s + a + ">")       # cap_param("abc") gives <2660625407281>, expected <abc>
```

There is no error and the exit code is 0.

## Condition

The text is a captured local or parameter, and the lambda uses it with `+` or `"{name}"`.

| Form | rc.71 native |
|---|---|
| captured parameter; captured local from a literal, a `text` annotation, a call, or a copy of a module value | wrong |
| captured text on the left, the right, or both sides of `+` | wrong |
| `"{loc} {a}"` in a block passed to a function | wrong |
| module-level text used in an `it` block, typed or not | wrong |
| module-level text used by a lambda inside a function | right |
| `.len()`, `==`, or passing the captured text on as an argument | right |
| captured i32 or untyped int with `+ 1` | right |

`it` blocks are probably hit because file-level blocks are lambdas in the module's start code, where file-level
values count as captured. That is an inference.

**Workaround:** join in a named function. Copying the text to a local before the lambda does not help.

## Cause: not established

`lower_lambda_value_for_type` in `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` reads each
capture with `rt_closure_get_capture` as an i64 and then restores its type. The source of tag
`rc-1.0.0-rc.71` already has a step for text (`if self.local_is_str(source_local)`, then
`mark_tagged_text_local`), and so do rc.74 to rc.82 and release/1.0.0. The rc.71 binary still gives the wrong
result. Either the binary was not built from that source, or the step does not take effect. Neither was tested.

A lambda that captures an f64 is refused on rc.71 with "cannot materialize lambda for its declared function
slot". Release source has handled f64 captures since 1c754f326995d (2026-12-22). That was read, not run.

## Product places

A scan of 21364 files under `src` without tests (1103 lambdas, at 03f3414349505) found 20 places, all
`\_: Err("replay not wired: {backend_name}")`. The error message shows a number instead of the backend name:

- `src/app/debug/nogc_async_mut/remote/feature/register_replay.spl` lines 13, 18, 23, 28, 33, 38, 43, 48, 53, 58
- `src/app/debug/nogc_sync_mut/remote/feature/register_replay.spl`, the same lines

Not measured, so not covered by the scan: fields and method results of captured values, copies made inside the
lambda, Option payloads, and captured lists with `+` (`src/lib/nogc_async_mut/io/buffer.spl:187`).

## To close

Build and run the forms above with a compiler built from release/1.0.0. If they are right, add them as a native
fixture. If not, start at the text step named above.
