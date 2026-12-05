# JS engine: `new F()` carries a fixed per-call cost added by PR #13213

Status: FIXED (PR from work/js-new-fixed-cost-20261201, see "Resolution"). Engine: `src/lib/nogc_sync_mut/js/engine/` (JsInterpreter).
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
- **Hidden `__proto__` link per instance:** an experiment with `_link_proto_hidden` returning early still took 27.0–30.9 s, against 24.8–25.2 s for pre. **Corrected 2026-12-01:** that run kept the two prototype lookups. With the lookups cached, skipping the link brings the first five 3000-iteration evals back to base (2661–3125 ms against 2677–3032 ms), so the hidden slot WAS the remaining cost; see "Resolution".

## Suspected fixed costs

- **Prototype lookups on every `new`:** `_fn_new_proto_id` does two text-keyed lookups (`find_prop_slot(store, "prototype")` and `get_object_property(store, "prototype")`), each of which formats a `"{id}:prototype"` key.
- **Checks on every member access and assignment:** `eval_member` compares `property == "prototype"`, `eval_assignment` matches the value for a compound `Binary`, and `_js_prop_id` / `_js_prop_id_w` match on the value.
- **One more slot per instance:** each `new` appends a hidden `__proto__` slot and its slot-index entries (`prop_slot_index`, plus a copy of the `obj_slot_index` slot array).
- **Super lookup:** `_class_parent_fn` runs in `eval_new` and in `_invoke_function_with_this`. It is O(1) for non-class functions after `class_proto_by_fn`.

## Next step

1. **Cache each constructor's prototype id** in an array indexed by function id, filled by `_fn_new_proto_id` and cleared when `F.prototype` is assigned. `new` then skips both text lookups.
2. **Localize with counters, not 30 s wall-clock runs:** count per-`new` dictionary lookups and slot appends (like `scan_ops`), or time 100k+ iterations in a single process, so the 2–3 s run noise doesn't hide the effect.
3. **Re-time against pre-#13213** at 0 and 50 constructors, alternating variants, with the binary's sha256 recorded.

## Resolution (2026-12-01)

**Counters first.** Each counter was a store/interpreter field bumped on entry, added on scratch copies only and never committed. The script was 1000 iterations of `o = new P(i); s = s + o.x;`, on one `JsRuntime`, counted after setup. Counts per iteration were identical at 0 and at 50 constructors.

| per `new P(i)` | pre-#13213 | release | this fix (final) |
|---|---|---|---|
| `find_prop_slot` | 5 | 7 | 5 |
| ... of which a `prop_slot_index.get` (text key) | 5 | 7 | 0 (short-object list scan) |
| `obj_slot_index.get` while indexing slots | 1 | 2 | 0 (array indexed by id) |
| `get_object_property` | 4 | 5 | 4 |
| `_find_class_proto` | 1 | 3 | 1 |
| `sync_prop_slots` calls | 2 | 4 | 3 |
| slots appended / indexed | 1 | 2 | 2 (hidden `__proto__` kept) |
| `eval_expression` / `exec_statement` | 17 / 3 | 17 / 3 | 17 / 3 |

**Root cause of the size.** The bug record's "19 %" was measured over 36,000 instances. Over 102,000 instances in one runtime, release took about twice as long as pre-#13213. The cost grows with the store because of a seed interpreter defect: `Dict.get` / `contains_key` on a field costs O(dict size) (`seed_dict_field_get_linear_in_size_2026-12-01.md`). Every `find_prop_slot` did one such `get`, and so did every slot `sync_prop_slots` indexed. The extra hidden slot per instance doubled both the dict and the number of gets per `new`.

**Changes.**
1. `ctor_proto_slot_by_fn` caches, per function id, the SLOT that holds a plain constructor's `prototype` property, not its value. Every hit checks that the slot still belongs to the function's property object under key `prototype`, then reads its current value. **Correction (Fable review of #13285):** a first version cached the prototype id and cleared it in `_fn_prop_id(fn, true)`, on the claim that every write goes through there. `Object.create(F)` aliases the function's property object as a plain object, so `o.__proto__.prototype = X` bypassed the clear (`new F().k` gave `undefined` where pre-#13213 gives `3`). A cached id was also not a GC root. Validating on hit covers every write path, because writes update the slot in place; removal or GC compaction moves the slot and fails the check. No prototype id is held outside the store. Pinned in `js_parser_depth_spec` ("sees a prototype replaced through an Object.create alias of the function"), which was red before the change.
2. `eval_new` computes the class prototype once; `_class_parent_fn` runs only for classes.
3. `_link_proto_hidden` drops its redundant leading sync, and `append_hidden_slot` pushes its flag.
4. `ObjectStore` keeps per-object slot lists and counts in arrays indexed by object id instead of a `Dict<text, [i64]>`. Ids from 1 up to `next_id` + slot count are listed. Any other id sets `unlisted_slot_count`, and lookups then fall back to the old paths. `find_prop_slot` scans an object's own list when it holds at most 8 slots, and falls back to the dict for longer objects and to the store scan when out of sync.

**Wall clock, 102k `new`.** Seed sha256 `f5e6d28ee6bb6585074b52a0df7f78b71a8f5f56245076a87e1403166aad822a`. One run is 34 evals of 3000 `o = new P(i); s = s + o.x;` in one process; every run returned the correct sum 152949000. The last sweep alternated sides AB, BA, AB over 3 rounds on a shared host at load 5–6.5. Times are seconds.

| sweep | pre-#13213 (`0ec534d056b`) | release (`2b5a67b6bd2`) | variant |
|---|---|---|---|
| 1, 0 ctors / 50 ctors | 139.7 / 147.4 | 278.1 / 282.2 | cache only, before the pushed flag (`a0a389f4afc`): 179.4 / 179.4 |
| 2, 0 ctors / 50 ctors | 152.8 / 148.9 | — | cache commit (`d93b4c4f863`): 185.4 / 236.2 |
| 3, 0 ctors | 124.8 145.2 146.1 (median 145.2) | — | final (`d93b4c4` + store): 92.8 92.2 94.3 (median 92.8) |
| 3, 50 ctors | 124.2 145.4 142.4 (median 142.4) | — | final: 93.0 92.7 93.0 (median 93.0) |

**Small stores, paired.** 5 alternating pairs of 2 evals of 3000, unprofiled:

| | eval 0 (ms) | eval 1 (ms) | max RSS |
|---|---|---|---|
| pre-#13213 | 2562 2596 2567 2595 2581 | 2643 2666 2665 2718 2664 | 304.8–305.1 MB |
| final fix | 2739 2778 2728 2790 2766 | 2742 2783 2729 2790 2766 | 306.5–309.0 MB |

The fix still costs about 7 % (about 180 ms per 3000 `new`, about 60 µs each) on a nearly empty store. That is the hidden `__proto__` slot plus slot-list upkeep: with the link skipped, eval 0 was 2661 ms. Pre-#13213 grows by about 80–90 ms per eval (unprofiled 16-eval series: 2540 ms to 3914 ms). The fix stays flat at about 2.70–2.79 s, so it overtakes pre-#13213 after 2 to 3 evals (6k to 9k instances). At the record's original 12-eval shape the two series give about 33 s for the fix against about 37 s for pre-#13213.

**Correctness.**
- **Specs, run one at a time under `MemoryMax=12G`:** `js_parser_depth_spec` 41/41, i.e. 39 plus a relink case and a slot-list case. `object_store_slot_index_spec` 6/6, `object_store_scan_bounds_spec` 4/4, `interpreter_object_single_owner_spec` 1/1, `browser_session_wasm_host_spec` 107/107, `es2015_conformance_spec` 38/38.
- **Same failures as release:** `es5_conformance_spec` is 47/54 and `interpreter_vars_spec` 18/21, with the identical failing cases on release.
- **Snippets:** 21 JS snippets give identical output on release and on the fix, with `scan_ops` 0 and `unlisted_slot_count` 0. They cover `delete F.prototype`, `F.prototype = 5` / `null`, `Object.freeze(F)`, bound functions, classes, Error types, objects of 10 and 40 properties, arrays, and GC id reuse.
