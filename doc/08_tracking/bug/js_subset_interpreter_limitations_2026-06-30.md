# Browser-session JS subset interpreter limitations

- **Date:** 2026-06-30
- **Component:** `src/lib/nogc_sync_mut/js/engine/` (interpreter_exec / interpreter_eval / parser)
- **Status:** RESOLVED (2026-11-30, p3-v3) — all four engine defects fixed, including class EXPRESSIONS (see "Class expressions fixed" at bottom)
- **Severity:** Medium — forces workarounds in the ES-module transform
  (`src/lib/gc_async_mut/web/browser_session_modules.spl`).

## Summary

While fixing ES-module re-export support in `BrowserSession`, four independent
defects were found in the browser-session JS interpreter subset. Each was worked
around in the module transform layer rather than fixed in the engine (the engine
is large and shared; transform reshapes were lower risk). They should be fixed in
the engine so the transform can emit natural code.

All repros below use a **fresh `BrowserSession` + single `eval_script`** (chained
evals on one session give unreliable results — separate issue / harness caveat).
The reported value is the actual eval result.

## Defect 1 — member assignment inside an if/block body does not persist

```js
var o = {}; if (true) { o.a = 9; } o.a   // => undefined (expected 9)
var o = {}; if (true) o.a = 9; o.a       // => undefined (expected 9)
```

A plain `o.a = 9` at top level works, and member assignment inside a *function*
body works (`(function(){ g.a = 9; })(); g.a` => 9). Only assignments performed
inside an `if`/block statement body are lost. Looks like object-store mutations
made via `exec_if` / `Block` (`interpreter_exec.spl`) are not propagated back.

## Defect 2 — `class` + `new` + `this.member` broken

```js
class C { constructor(){ this.k = 7; } } var c = new C(); c.k   // => undefined
var B = class { constructor(){ this.k = 7; } }; new B().k        // => undefined
```

But a **function-expression constructor** works:

```js
var F = function(){ this.k = 7; }; var f = new F(); f.k          // => 7
```

So class declarations / class expressions instantiated via `new` do not bind
`this` members; only function-expression constructors do.

## Defect 3 — declared function/class names unusable as values

```js
function greet(n){ return 'hi ' + n; } var m = {}; m.default = greet; m.default('x') // => undefined
function g(n){ return n+1; } var x = g; x(4)                                          // => undefined
```

A function **expression** bound to a `var` is fine:

```js
var f = function(n){ return n+1; }; f(4)   // => 5
```

So a hoisted `function`/`class` declaration cannot be referenced by bare name as
a first-class value.

## Defect 4 — ternary mis-parses as assignment RHS

```js
var t = {}; t.x = true ? 5 : 9; t.x        // => true  (expected 5)
```

`t.x = cond ? a : b` assigns the *condition* value rather than the selected
branch — the `? a : b` tail is dropped. (`t.x = t.b || 5` logical-or works
correctly, => 5.)

## Workarounds applied (commit e0e4ddfa9aab)

The module transform now emits only forms the subset supports:
- function/class exports → `var X = function(...){...}` expressions (Defects 2, 3).
- `export * from` precedence guard → `X = X || dep.X` instead of
  `if (X == undefined) X = dep.X` (Defect 1).
- Ternary avoided entirely (Defect 4).

### Known semantic deviation from the workaround

`export *` precedence via `X = X || dep.X` differs from strict ES semantics: a
**falsy** local export (`0`, `""`, `false`, `null`) of the same name as a star
re-export would be wrongly overwritten by the dependency's value. The five system
tests only exercise truthy export values, so they pass; a correct fix needs
Defect 1 resolved so an `undefined`-guard can be used.

## Verification 2026-11-25 (work/p3-bao-20261125) — all four defects FIXED

All four defects were re-probed against current source with
`SIMPLE_LIB=src bin/simple.exe test <probe> --mode=interpreter` (pinned
tracked binary, worktree base fcd95d41d60), via `BrowserSession` exactly as
the original repros, in two harness shapes (doc-exact single
`eval_script("<expr>")` returning the value directly, and the repo's
established open_html + `eval_script("out")` pattern):

- Defect 1 `var o = {}; if (true) { o.a = 9; } o.a` => `9` (was `undefined`)
- Defect 2 `class C { constructor(){ this.k = 7; } } var c = new C(); c.k` => `7` (was `undefined`)
- Defect 3 `function g(n){ return n+1; } var x = g; x(4)` => `5` (was `undefined`)
- Defect 4 `var t = {}; t.x = true ? 5 : 9; t.x` => `5` (was `true`)

8/8 probe examples green. Status: RESOLVED in the engine. Follow-up not done
here (transform cleanup, not an engine defect): the ES-module transform's
`X = X || dep.X` star-export workaround noted above can now be revisited to
restore strict falsy-local precedence semantics, since Defect 1 is fixed.

## Triage 2026-11-30 (lane p3-y2): transform guard fixed, class expressions remain

The defects were probed through the engine directly (`JsParser` plus
`JsInterpreter`, no BrowserSession), using a seed built from
`work/p3-y2-20261130` (`C:/dev/lanes/p3-y2-simple.exe test ...`). The probes are
now committed as
`test/01_unit/lib/nogc_sync_mut/js/engine/js_subset_limitations_spec.spl`. The
2026-11-25 probes were never committed.

| Probe | Result |
|---|---|
| Defect 1: `var o = {}; if (true) { o.a = 9; } ...`, both block and bare `if` | `9` — fixed |
| Defect 2a: `class C { constructor(){ this.k = 7; } } var c = new C(); c.k` | `7` — fixed |
| Defect 2b: `var B = class { constructor(){ this.k = 7; } }; new B().k` (also `var b = new B(); b.k`) | **`TypeError: Cannot read properties of undefined` — NOT fixed** |
| Defect 3: `function g(n){...} var x = g; x(4)` and `m.default = greet` | `5`, `hi x` — fixed |
| Defect 4: `t.x = true ? 5 : 9` | `5` — fixed |

**Smallest concrete gap, fixed:** the `export * from` precedence workaround in
`src/lib/gc_async_mut/web/browser_session_modules.spl`. It emitted
`X = X || dep.X`, which overwrote falsy local exports. Now that Defect 1 is
fixed, it emits `if (X === undefined) X = dep.X;`. The new spec pins the guard
semantics on the engine: an absent export is filled, and `0`, `''`, `false` and
`null` locals are kept (5/5 green). The transform text assertion is in
`test/01_unit/lib/common/web/browser_session_modules_spec.spl:52` (green). That
spec still has one unrelated red example, `:56` "normalizes module symbols...",
which fails with `semantic: variable 'ignored' not found` because the Simple
string `'{ignored}'` is interpolated. That failure is in the spec and is not
caused by this change.

**Remaining gap, kept open:** the parser has no class-expression form.
`_js_parser_class_statement` (`parser.spl:360`) handles only a statement that
starts with `class`. Neither `parser.spl:155` nor `:184` produces a value for
`class {...}` in expression position, so `var B = class {...}` binds
`undefined`. The fix is a `JsExpr` class-expression node that lowers to the same
constructor/method `FnDecl` set that `ClassDecl` registers, plus a spec example
for both probe forms. The module transform does not rely on class expressions,
because it lowers `export default class` to a function expression. So this gap
does not block module loading.

The BrowserSession-level module scenarios in
`test/01_unit/lib/common/web/browser_session_spec.spl` (`:1091`-`:1148`) remain
red for a separate reason that is already noted there (`TypeError: undefined is
not a function` during fixture evaluation). They were not re-run here: browser
work is postponed.

## Class expressions fixed (2026-11-30, lane p3-v3)

`src/lib/nogc_sync_mut/js/engine/parser.spl` now parses `class [Name] [extends P] {...}`
in expression position (`_js_parser_class_expression`, plus the matching
`_js_parser_primary_end` arm so the whole class body is one primary). It reuses
the class-declaration lowering unchanged: the expression becomes an immediately
called function `(() => { class Name {...}; return Name; })()`, so
`exec_class_decl` builds the prototype/constructor exactly as for a declaration,
and the class's own name stays local to that function scope (JS semantics). An
anonymous class gets the internal name `__class_expr__`. No new AST variant was
needed; function expressions are already lowered to `ArrowFunction` the same way.

Evidence (`C:/dev/keep/seeds/simple-local-20261127l.exe test ...`):

- `test/01_unit/lib/nogc_sync_mut/js/engine/js_subset_limitations_spec.spl`: 9/11
  with the parser change stashed, **11/11** with it. New examples: both Defect 2b
  probe forms (`new B().k`, `var b = new B(); b.k` -> `7`), a named class
  expression with a method, `class extends P` as an expression, and the class
  name not leaking (`typeof Inner` -> `undefined`).
- `test/01_unit/lib/nogc_sync_mut/js/engine/es2015_parser_prevention_spec.spl`: 3/4
  stashed, **4/4** with it (anonymous + named-extending class expressions under `new`).
