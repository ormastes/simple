# JS engine: function properties alias unrelated objects' properties

Status: FIXED (2026-12-01, branch `work/js-engine-bug-followups-20261201`). The bug predates PR #13141, which only stopped `in` from reading the aliased store.

In the subset JS engine (`src/lib/nogc_sync_mut/js/engine/`), function ids index `self.functions`, and object ids index the object store. The two are separate tables that share one numeric space. `_get_obj_id` maps `JsValue.Function(id)` to the same `id` ([interpreter_types.spl:375](../../../src/lib/nogc_sync_mut/js/engine/interpreter_types.spl#L375)). Property reads and writes on a function value therefore go to whichever object has that id ([interpreter_eval_member.spl:181](../../../src/lib/nogc_sync_mut/js/engine/interpreter_eval_member.spl#L181)).

## Reproduction

Interim seed `f43f68c218e`, bare `JsInterpreter` (the `run_js` harness in `test/01_unit/lib/nogc_sync_mut/js/engine/js_parser_depth_spec.spl`). Oracle: node v22.14.0.

| Probe | engine | node |
|---|---|---|
| six `{q:1}` objects, then `function g0..g3(){}`; `[g0,g1,g2,g3].map(f => String(f.q))` | `undefined,1,1,1` | `undefined,undefined,undefined,undefined` |
| 40 `{q:i}` objects, then 40 `function(){}`; count of `'q' in f` (at `24f216f7bad`, before the `in` fix) | 38 | 0 |

Writes alias too: `fn.x = 1` stores `x` on the object that shares the function's id.

## Mitigation before the fix (superseded)

`'k' in fn` answers only the properties every function has (`length`, `name`, `call`, `apply`, `bind`, and `prototype` for non-arrows). It does not consult the store. As a result, `fn.x = 1; 'x' in fn` is `false` (node: `true`) until functions get their own property key space.

## Fix direction

Give each function its own property-store id: allocate an object when the function value is created, or lazily on its first property write. Then route `_get_obj_id(Function)` through that mapping, not the raw function id.

## Resolution (2026-12-01)

Each function now owns a separate property object, allocated on its first
property write and recorded in `JsInterpreter.fn_prop_fns` / `fn_prop_ids`
(GC-rooted in `collect_garbage`, together with `class_proto_ids`, which were not rooted before). `_js_prop_id` / `_js_prop_id_w`
(`interpreter_eval_member.spl`) map a value to its store id; they replace
`_get_obj_id` at member read/write, computed read, member-call receiver,
`Object.keys/values/entries/assign/freeze/isFrozen`, and `in`. `'k' in fn`
again consults the function's own properties, so `fn.x = 1; 'x' in fn` is
`true` (node: `true`). Spec: `js_parser_depth_spec.spl`, "keeps function
properties apart from object properties".

Not yet routed: other `_get_obj_id(Function)` callers (array callbacks, async, wasm, typed
arrays) still map a function to its raw id. They were not audited one by one;
`delete fn.x` and `for (k in fn)` were not checked against node.
