# `simple lint` dies on any `pub fn` returning a struct (2026-10-03)

**Status:** open. Found on the Windows phase-1 seed built from `88ecaa21054`.

## Repro

```simple
struct P:
    x: i64

pub fn a(n: i64) -> P:
    P(x: n)
```

`simple lint p3.spl` -> `error: semantic: cannot iterate over this type: Nil`
(rc=1). Without `pub` the same file lints clean; `pub fn` returning `i64`
lints clean.

## Impact
Every file that declares (or transitively imports a module that declares) a
public function returning a struct cannot be linted: on origin `main`,
`src/app/llm_caret/cs_main.spl` and `src/os/apps/smux/smux_remote.spl` both fail
this way, and so do `src/os/apps/smux/api.spl` and `vt_screen.spl`. The lint
verdict for those files is therefore "not evaluated", not "clean".

## Next step
Find the rule that walks a public signature's return type (it gets `nil` for a
user struct's field list) in `src/compiler/90.tools/lint/` or the lint
entry's public-API pass, and make it handle a struct return type.

## Fix verification 2026-12-11 (release/1.0.0 @ ba39f22f819, Linux x86-64, seed built from this commit)

Status: FIXED on current tree. The 2026-11-12 primitive-API rewrite (semantic_api
exported-graph checker, src/compiler/35.semantics/lint/semantic_api/) replaced the
crash-prone shallow walk; the `cannot iterate over this type: Nil` no longer occurs.

Verified with the exact repro (`struct P { x: i64 }` + `pub fn a(n: i64) -> P`):
`simple lint` now reports a normal MC-API-001 finding for the bare `i64` param
(exit 1, no crash). The named 2026-10-03 impact files all lint to completion
without the Nil iterate error:
- src/app/llm_caret/cs_main.spl — completes
- src/os/apps/smux/smux_remote.spl — completes (3 errors, 122 warnings, all ordinary lint findings)
- src/os/apps/smux/api.spl — completes (ordinary findings, e.g. NIL-UNSAFE-001 warnings)

DB status moved open -> fixed 2026-12-11.
