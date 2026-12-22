# rc.71 native: Dict get with f64 values is wrong on a hit and on a miss

- Status: fix-implemented-verification-pending (source on release/1.0.0 carries the change; no binary built from it was run for this record)
- Severity: P1
- Observed: 2026-12-22 on rc.71 `simple.exe native-build` (llvm, x86_64-pc-windows-gnu, entry closure), sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older, see option_narrow_trait_field_assign_empty_owner_2026-11-29

## Repro

```
fn main() -> i64:
    var d: Dict<text, f64> = {}
    d["k"] = 1.5
    print "{d.get("k") ?? -1.0} {d.get("z") ?? -1.0}"
    0
```

Expected `1.5 -1.0`; prints about 1e-300 and 0.0. `if val v = d.get("k")` and
`if val Some(v) = d.get("k")` also give about 1e-300. `Dict<text, i64>` and
`Dict<text, text>` were correct in the same program.

`native_dict_f64_get_nil_sentinel_collides_with_stored_3_2026-08-17` covers the miss
case and a stored 3.0 for the seed. The wrong value on a hit is not described there.

## State on release/1.0.0

`d.get(k)` over f64 returns a real Option handle through `dict_get_f64_option_handle`
(owner decision 2026-12-07, TODO 889). That function is absent in the rc.71 and rc.75
sources and present in 8340099bede6e and later.

## Workaround on rc.71

Test with `d.has(k)` and read `d[k]`. Measured in a native build on
the same day: `d["k"]` prints 1.5 with a text key, `e[7]` prints 2.5 with an i64 key,
and `e[7] = (if e.has(7): e[7] else: 0.0) + 1.0` gives 3.5. With the i64 key,
`e.get(7) ?? 0.0` is wrong as well: 2.5 stored, plus 1.0, gave 1.0.
