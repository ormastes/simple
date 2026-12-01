# JS engine: `new F()` carries a fixed per-call cost added by PR #13213

Status: OPEN. Engine: `src/lib/nogc_sync_mut/js/engine/` (JsInterpreter).
Found by the Fable round-4 review of PR #13213 and measured while writing PR #13260.

## Symptom

`new P(i)` with `function P(x){ this.x = x; }` is slower after #13213 by about
4.5 s of a 23–25 s run (about 19 %). The slowdown is the same whether or not
other constructors are in use.

## Measurements

- **Binary:** seed `f43f68c218e`, sha256 `f5e6d28ee6bb6585074b52a0df7f78b71a8f5f56245076a87e1403166aad822a`.
- **Run shape:** one run is 12 evals of 3000 `o = new P(i)`, timed as wall-clock seconds and including test startup. "50 constructors" means 50 other plain functions, each used with `new` once before the loop.
- **Conditions:** variants alternated in ABC/CBA order on a shared host at load 3–6.

| `new P(i)` | pre-#13213 (`0ec534d056b`) | release (#13213 merged) | fn-id index only | PR #13260 |
|---|---|---|---|---|
| 50 constructors, sweep 1 | 24.26 27.89 24.80 24.43 24.43 26.66 (median 24.6) | 34.24 29.65 30.18 29.70 30.21 33.14 (30.2) | 28.74 28.69 31.52 42.56 33.07 29.77 (30.6) | — |
| 0 constructors, sweep 1 | 28.53 22.88 23.03 22.50 (22.9) | 27.57 30.46 27.14 26.92 (27.4) | 27.14 26.52 27.29 30.53 (27.2) | — |
| 50 constructors, sweep 2 | 38.32 25.26 29.84 24.75 (27.5) | 43.17 30.27 31.20 33.80 (32.5) | — | 36.82 29.99 31.00 29.38 (30.5) |

Noise between runs of the same variant is 2–3 s, close to the gap itself.

## Ruled out

- **Linear property-store scan** (`fn_prop_fns`): PR #13260 indexes the store by function id, and at 50 constructors the time does not move (30.2 s vs 30.6 s).
- **Constructor count:** the gap is already present with 0 constructors.
- **Whole-store fallback scans:** `object_store.scan_ops` is 0 on both pre and head, for 1500 and 3000 `new P` iterations and for a 3000-iteration `o = {x: i}` loop.
- **Hidden `__proto__` link per instance:** an experiment with `_link_proto_hidden` returning early still took 27.0–30.9 s, against 24.8–25.2 s for pre.

## Suspected fixed costs

- **Prototype lookups on every `new`:** `_fn_new_proto_id` does two text-keyed lookups (`find_prop_slot(store, "prototype")` and `get_object_property(store, "prototype")`), each of which formats a `"{id}:prototype"` key.
- **Checks on every member access and assignment:** `eval_member` compares `property == "prototype"`, `eval_assignment` matches the value for a compound `Binary`, and `_js_prop_id` / `_js_prop_id_w` match on the value.
- **One more slot per instance:** each `new` appends a hidden `__proto__` slot and its slot-index entries (`prop_slot_index`, plus a copy of the `obj_slot_index` slot array).
- **Super lookup:** `_class_parent_fn` runs in `eval_new` and in `_invoke_function_with_this`. It is O(1) for non-class functions after `class_proto_by_fn`.

## Next step

1. **Cache each constructor's prototype id** in an array indexed by function id, filled by `_fn_new_proto_id` and cleared when `F.prototype` is assigned. `new` then skips both text lookups.
2. **Localize with counters, not 30 s wall-clock runs:** count per-`new` dictionary lookups and slot appends (like `scan_ops`), or time 100k+ iterations in a single process, so the 2–3 s run noise doesn't hide the effect.
3. **Re-time against pre-#13213** at 0 and 50 constructors, alternating variants, with the binary's sha256 recorded.
