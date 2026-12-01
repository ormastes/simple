# Seed interpreter: `Dict.get` / `contains_key` on a class field costs O(dict size)

Status: OPEN. Component: Rust seed interpreter (Dict method call on a field receiver).
Found while fixing `js_engine_new_fixed_cost_regression_after_13213_2026-12-01.md`.

## Symptom

In the interpreter, `self.d.get(k)` and `self.d.contains_key(k)` inside a `me`
method get slower as the dict grows. Indexing the same field with `self.d[k]`,
inserting with `self.d[k] = v`, and array push or indexed reads and writes all
stay flat. A missing key read with `self.d[k]` gives `nil`, so it is not a
safe-code substitute for `get`.

## Measurements

- **Binary:** seed `f43f68c218e`, sha256 `f5e6d28ee6bb6585074b52a0df7f78b71a8f5f56245076a87e1403166aad822a`.
- **Mode:** interpreter. The benchmark module drops to the interpreter on purpose (`[jit-fallback] ... whole module dropped to the interpreter`).
- **Shape:** a class `Box` holds the field and is reached through an `Owner.b` field, like `JsInterpreter.object_store`. Each block is 5000 calls, and every call adds one new key, so the dict grows by 5000 entries per block.

| operation inside `me` on `self.<field>` (ms per block of 5000) | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|
| `d[k] = i` (`Dict<text, i64>`) | 36 | 36 | 36 | 36 | 35 | 37 |
| `d[k] = i`, then `d.get(k) ?? -1` (`Dict<text, i64>`) | 53 | 65 | 77 | 91 | 105 | 125 |
| `ds[k] = [i]` (`Dict<text, [i64]>`) | 37 | 37 | 37 | 37 | 37 | 38 |
| `ds[k] = [i]`, then `ds.get(k) ?? []` | 67 | 80 | 95 | 109 | 125 | 152 |
| `ds[k] = [i]`, then `ds.contains_key(k)` | 50 | 62 | 76 | 88 | 103 | 124 |
| `ds[k] = [i]`, then `ds[k]` | 45 | 45 | 45 | 44 | 45 | 45 |
| `lists.push([])`, then read, push, and write `lists[i]` twice (`[[i64]]`) | 43 | 43 | 42 | 43 | 43 | 43 |

## Scope of the measurement

Only a dict reached through a nested field (`owner.b.d`, called from a `me`
method on `b`) was measured. A local `Dict` and a top-level field were not.

## Impact

Before the fix, the JS engine's `ObjectStore` did a `Dict.get` on every property
lookup (`find_prop_slot`) and on every slot it indexed (`sync_prop_slots`). So
each property access cost O(store size), and a loop that creates objects slowed
down from one eval to the next. PR for `js_engine_new_fixed_cost_regression_after_13213_2026-12-01`
moves the per-object slot lists to an array indexed by object id and scans short
objects' own lists. Long objects, and any other `Dict.get` on a large field
dict, still pay this cost.

## Next step

Find why a method call on a dict field receiver scales with its size; likely
candidates are a copy of the receiver or a linear key walk. Fix it in the seed,
and re-run the table above.

## Reproducer

Run it with the seed as `simple micro.spl`. `force_interp` keeps the module in the interpreter (`err.message` on an untyped value fails JIT lowering).

```simple
use std.nogc_sync_mut.io_runtime.{time_now_monotonic_ms}
use std.nogc_sync_mut.js.engine.runtime.{js_runtime_with_default_logger}

class Box:
    d: Dict<text, i64>

impl Box:
    me dget_int(i: i64):
        self.d["{i}:x"] = i
        val v = self.d.get("{i}:x") ?? -1     # grows with size
        if v < -5:
            print("x")

class Owner:
    b: Box

impl Owner:
    me step(i: i64):
        self.b.dget_int(i)

fn main():
    force_interp()
    var o = Owner(b: Box(d: {}))
    var line = "get:"
    var i = 0
    var blk = 0
    while blk < 6:
        val t0 = time_now_monotonic_ms()
        var j = 0
        while j < 5000:
            o.step(i)
            i = i + 1
            j = j + 1
        line = line + " {time_now_monotonic_ms() - t0}"
        blk = blk + 1
    print(line)

fn force_interp():
    var rt = js_runtime_with_default_logger("m")
    match rt.eval("1"):
        Ok(_): pass_dn
        Err(e): print("ERR {e.message}")
```
