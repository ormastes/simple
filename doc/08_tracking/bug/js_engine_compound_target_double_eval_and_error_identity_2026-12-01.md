# nogc JS engine: compound-assignment target evaluated twice; Error identity by name (2026-12-01)

Status: FIXED (2026-12-01, branch `work/js-engine-bug-followups-20261201`). Engine: `src/lib/nogc_sync_mut/js/engine/` (JsInterpreter / JsRuntime).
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

## Resolution (2026-12-01)

1. The parser now marks a compound assignment as `Assignment(t, Binary("op=", t, v))`.
   `eval_assignment` recognises the marked op (`_js_compound_base_op`) and
   `_eval_compound_assignment` evaluates the target's object and key once,
   then reads and writes through `Literal` nodes. `a[i++] += 10` gives
   `11,2;1` and `a[i++] |= 8` gives `9,2;1`, matching node.
2. `Error`, `TypeError`, `RangeError`, `ReferenceError` and `SyntaxError` are
   distinct functions, each with a prototype registered in `class_proto_*`
   (hidden `name`; subtypes link `__proto__` to `Error.prototype`, which has
   hidden `message: ''` and a native `toString`, `NATIVE_ERROR_TO_STRING`).
   Instances get a hidden `__proto__`, so `Object.keys`/`JSON.stringify` are
   unchanged. `instanceof` walks the chain; thrown runtime errors (strings)
   still answer by name. `String(new Error('x'))` is `Error: x`,
   `new Error('x') instanceof TypeError` is `false`, and
   `var E = TypeError; new E('q').name` is `TypeError`.

Spec: `js_parser_depth_spec.spl`, "evaluates a compound assignment target
once" and "gives each Error type its own constructor and a toString".
Still open: `new Date()` / `new Map()` are non-objects; `||=`/`&&=`/`??=`
still always store; `stack` is absent.

## Review follow-up (Fable FIX-FIRST on PR #13213)

Per-type Error prototypes made `instanceof` walk the chain, so subclasses
had to be linked to them:
- `exec_class_decl` resolves `extends X` in the global value table as well
  (builtins live there), so `class MyError extends Error {}` and
  `var M = class extends Error {}` link to `Error.prototype`.
- `super(args)` is now evaluated: a builtin Error parent sets the hidden
  `message`; a script parent runs with the same `this`. A class without its
  own constructor calls `super(...args)` implicitly. Not covered: a script
  parent's own `super(...)` call (the parent runs without a super binding).
- `F.prototype` reads a class/Error prototype, else a default prototype object
  (hidden `constructor`) created on first read for script functions. `new F`
  and `instanceof F` use it. `Object.create(proto)` is implemented (no
  descriptor argument).
- `delete F.x` removes a function's own property.

Function and class prototype objects are rooted for the interpreter's
lifetime, like `self.functions` itself, so a property graph hung on a function
that becomes unreachable is retained.

Round 2: `new F` creates a script function's default prototype when the
`prototype` slot is absent, so reading `F.prototype` later no longer
unlinks earlier instances. A stored non-object `prototype` (`null`, `5`)
reads back unchanged, and `new` then links to no prototype. Bound functions
have no `prototype`. Constructors reached through `super()` get their own
super binding (bound in `_invoke_function_with_this`), and a parent with no own
constructor forwards `super(args)` to its parent, so three-level chains reach
the grandparent.

Round 3: `new` links an instance through a hidden `__proto__` slot, so
`Object.keys`, `for-in`, `Object.values/entries` and `JSON.stringify` no
longer list it, for plain-function and class instances alike. The
constructor-to-prototype lookup is now an array indexed by function id
(`class_proto_by_fn`), not a scan over all classes.
