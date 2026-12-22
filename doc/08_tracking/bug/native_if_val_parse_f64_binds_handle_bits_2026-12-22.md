# Native if val over text.parse_f64 binds the box address instead of the number

- Status: open
- Severity: P1
- Observed: 2026-12-22 on rc.71 `simple.exe native-build` (llvm, x86_64-pc-windows-gnu, entry closure), sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older, see option_narrow_trait_field_assign_empty_owner_2026-11-29

## Repro

```
fn main() -> i64:
    if val v = "1.5".parse_f64():
        print "{v}"
    0
```

Prints about 9.3e-300. The same for "0.94", "-0.25", "2", "0", ".5" and " 1.5 ",
directly or through a local. Invalid text ("abc", "", "12ms") takes the else arm
correctly. There is no diagnostic.

Correct on the same binary: `parse_f64() ?? d`, `is_some()` then `?? d`, `.?` then
`unwrap()`, `to_f64()`, `!= nil` then `!`, and `if val` over a function whose last
expression is `parse_f64()`.

## Cause

`parse_f64` returns a boxed runtime float or nil. `if val` lowers to `.?` plus a nil
test. The ExistsCheck arm fixes the result type at i64 for a float payload, so
`runtime_option_scalar_payload` decodes the word as an integer, which leaves a box
address unchanged. The present edge then reads those bits as f64.

The float case needs `rt_value_as_float`, with the f64 bits carried in the i64 slot.

## State on release/1.0.0

Not fixed, from reading `expr_dispatch.spl`: for `Optional(Float)` the ExistsCheck
result type is still i64, and `runtime_option_scalar_payload_for_inner` special-cases
only bool on that path. No binary built from current source was run.

`99899f38ec8a` repaired the `Some(v)` pattern forms only; its spec
`text_parse_alias_match_decode_spec.spl` covers `match` and `if val Some(v)`, not the
plain `if val v`.

## Workaround

`val p = t.parse_f64()`, then `if p.is_some():` and `p ?? 0.0`.
