# Trailing `match` / `if-else` in a nested `if` body is silently discarded

Date: 2026-12-03. Status: open (diagnostic gap; semantics are by design).

## Symptom

`browser_dom_keyboard_key(49, true)` in
`src/lib/gc_async_mut/web/browser_session_runtime.spl` returned
"Unidentified" instead of "!". The shifted-digit `match` sat as the last
statement of an `if` body, and the author expected it to be the function's value.
PR #14016 worked around it by moving the `match` into
`_browser_dom_shifted_digit_key` (comment near line 1855: "A bare trailing
`match` inside an `if` body is a discarded statement value.") and calling it
with an explicit `return` (line ~1879).

## Minimal repro

```
fn f(k: i64, s: bool) -> text:
    if k >= 48 and k <= 57:
        if not s:
            return "plain"
        match k:
            48: ")"
            49: "!"
            _: "("
    "fallback"

fn g(k: i64, s: bool) -> text:      # if/else instead of match
    if k >= 48 and k <= 57:
        if not s:
            return "plain"
        if k == 49:
            "!"
        else:
            "("
    "fallback"

fn h(k: i64, s: bool) -> text:      # explicit return
    if k >= 48 and k <= 57:
        if not s:
            return "plain"
        return match k:
            48: ")"
            49: "!"
            _: "("
    "fallback"

fn d(k: i64) -> text:               # if/else as the LAST expression
    if k == 49:
        "!"
    else:
        "x"

fn m(k: i64) -> text:               # match as the LAST expression
    match k:
        49: "!"
        _: "x"
```

Run with the seed
(`/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple run`, under
`systemd-run --user --scope -q -p MemoryMax=8G`), interpreter fallback:

```
f(49,true)=fallback
g(49,true)=fallback
h(49,true)=!
d(49)=!
m(49)=!
```

## Observed vs expected

- Observed: `f` and `g` return "fallback". The nested `match` and the nested
  `if/else` are both dropped, so the problem is not specific to `match`.
- A user expecting "!" is wrong under the language rules (below). `h`, `d`
  and `m` behave as expected.

## Semantics finding

The syntax quick reference only says "Implicit return" for a function whose
last expression is the value (`syntax_quick_reference.md` ~line 865). It
says nothing about nested blocks. A block's value becomes the function's value
only when that block is the function body's final expression. Here the outer
`if` is NOT last: `"fallback"` follows it, so the `if` is a statement and its
body value is dropped. This is by design and is consistent with the control
flow: execution falls out of the `if` and reaches `"fallback"`. This was
verified only empirically on the seed interpreter; the compiler sources were
not read. The real defect is that the drop is silent: a value-producing
`match` or `if/else` in statement position, whose arms have a non-unit type, is
discarded with no diagnostic. The two-arm-plus-`_` match in `f` is exhaustive
and non-unit, so it looks like an intended result.

## Proposed fix

Prefer a lint or warning over a semantics change (changing it would alter
fall-through for existing code):

1. Add a warning, e.g. `UNUSED-VALUE-001`: a `match` or `if/else` in statement
   position (not last in its enclosing function, not assigned, not returned)
   whose branches all produce a non-unit value. Message: "value of this
   `match` is discarded; use `return match ...` or bind it".
2. Optional second case: the same expression is the final statement of an `if`
   body, while the function declares a non-unit return type and the `if`
   itself is followed by more statements.
3. Docs: add to the Implicit return section that only the function body's final
   expression is the value, and that nested trailing expressions need `return`.

## Workaround site

`src/lib/gc_async_mut/web/browser_session_runtime.spl`:
`_browser_dom_shifted_digit_key` (~line 1857) and its caller
`browser_dom_keyboard_key` (~line 1879), introduced by PR #14016. It can be
re-inlined as `return match ...` if desired, but no change is needed.

## Resolution (2026-12-04)

Diagnostic added as lint rule `discarded_value` (code `DISCARDED-VALUE-001`,
warning): `src/compiler/35.semantics/lint/discarded_value.spl`, wrapper
`src/compiler/90.tools/lint/rules/discarded_value_rule.spl`, spec
`test/01_unit/compiler/lint/discarded_value_spec.spl`. It is a conservative
text heuristic: it fires only when every branch of a statement `match` or
`if/elif/else` is a single-line literal (string, number, true/false), all
enclosing blocks up to the `fn` are if/elif/else/for/while blocks, and more
code follows. A construct followed by an enclosing `else`/`elif` is skipped
(it may be the final value). Case 2 (typed non-literal arms) and the
syntax-reference doc note are not done.

### Phase 2 (2026-12-04): pure-value arms

Case 2 is now covered for arms that are clearly values: names, field access
(`p.name`), f-string / interpolated strings, arithmetic or comparison of
literals and names, array and tuple literals, and struct literals with named
args. Calls, method calls, `print`, assignments, `return`, `break`/`continue`,
`pass*` placeholders, indexing and multi-line arms never fire. The existing
guards (final expression, bound/returned value, arm-body nesting, following
`else`/`elif`) are unchanged. Spec grew from 13 to 21 cases (the old "calls or names" case was split: names now flag).

Repo scan (seed run, all 20,860 tracked `src/**/*.spl`, vendor excluded): the
first widened pass produced exactly 1 hit,
`src/compiler/70.backend/backend/interpreter_aop_weave.spl:300`, a false
positive (`case Ok(_): pass_do_nothing` is a deliberate no-op placeholder
name). The rule now skips names starting with `pass`; the scan then reports 0
hits. No new real bug found in `src/`.
