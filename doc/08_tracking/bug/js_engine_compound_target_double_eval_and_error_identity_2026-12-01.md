# nogc JS engine: compound-assignment target evaluated twice; Error identity by name (2026-12-01)

Status: OPEN. Engine: `src/lib/nogc_sync_mut/js/engine/` (JsInterpreter / JsRuntime).
Found in review of PR #13171. Oracle: node v22. Both were already wrong on base `bfec7a07140`.

## 1. Compound assignment re-evaluates its target

`parser.spl` desugars `t op= v` to `Assignment(t, Binary(op, t, v))`, so a target
with side effects runs them twice. This applies to every compound operator, including `+=`.

| program | node | engine |
|---|---|---|
| `var a=[1,2], i=0; a[i++] += 10; a+';'+i` | `11,2;1` | `1,11;2` |
| `var a=[1,2], i=0; a[i++] \|= 8; a+';'+i` | `9,2;1` | `1,9;2` |

`x ||= y` / `&&=` / `??=` also always perform the store. A short-circuited store is
not observable here (`const k=1; k ||= 2` gives `1`, which matches node) until accessors exist.

Fix direction: evaluate the object and key once, then read, combine and write. This
needs a dedicated AST shape or an interpreter-side compound node.

## 2. Error family shares one function; identity comes from names

`interpreter_object.spl` binds `Error`, `TypeError`, `RangeError`,
`ReferenceError` and `SyntaxError` to ONE function id. Two consequences:

| program | node | engine |
|---|---|---|
| `new Error('x') instanceof TypeError` | `false` | `true` |
| `new TypeError('t') instanceof RangeError` | `false` | `true` |
| `var E = TypeError; new E('q').name` | `TypeError` | `Error` |
| `var MyError = Error; new MyError().name` | `Error` | `MyError` |

There is also no `Error.prototype`: `toString` and `stack` are missing, so
`String(new Error('x'))` gives `[object Object]` where node gives `Error: x`.

Fix direction: give each Error type its own function id and a prototype
object carrying `name`, `message: ''` and `toString`, linked through `__proto__`.

Not covered here: `new Date()` / `new Map()` still evaluate to non-objects.
