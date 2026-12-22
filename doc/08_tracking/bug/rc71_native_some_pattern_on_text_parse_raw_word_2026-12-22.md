# rc.71 native: a Some pattern on text.parse_i64 gives 8 times the value

- Status: fix-implemented-verification-pending (source on release/1.0.0 carries the change; no binary built from it was run for this record)
- Severity: P1
- Observed: 2026-12-22 on rc.71 `simple.exe native-build` (llvm, x86_64-pc-windows-gnu, entry closure), sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older, see option_narrow_trait_field_assign_empty_owner_2026-11-29

## Repro

```
fn main() -> i64:
    if val Some(n) = "2".parse_i64():
        print "{n}"
    0
```

Prints 16. Also measured: "12" gives 96 and "-3" gives -24 with `parse_int`, the same
through a local. With `parse_f64` and `parse_float` the bound value is about 9.3e-300.
`match` is wrong in the same way. Invalid text takes the None arm correctly.

In the browser renderer this affected `parse_supported_nonnegative_px`
(`simple_web_html_layout_renderer_declarations.spl:654`): CSS px values times 8.

## Cause

The Some-pattern lowering unwrapped the Option word but did not decode the tagged
runtime value. An integer keeps its 3-bit shift; a float keeps its box address.

## State on release/1.0.0

`99899f38ec8a` (2026-12-17) routes these through
`runtime_option_scalar_payload_for_inner`, with
`test/01_unit/compiler/50.mir/text_parse_alias_match_decode_spec.spl`. The function is
absent in the rc.71 and rc.75 sources and present in 8340099bede6e and later.

## Workaround on rc.71

`if val n = t.parse_i64()`, measured correct. For floats use `is_some()` then `??`.
