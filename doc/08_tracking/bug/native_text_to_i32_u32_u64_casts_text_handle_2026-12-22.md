# Native text.to_i32, to_u32 and to_u64 return the text handle, not the number

- Status: open
- Severity: P1
- Observed: 2026-12-22 on rc.71 `simple.exe native-build` (llvm, x86_64-pc-windows-gnu, entry closure), sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older, see option_narrow_trait_field_assign_empty_owner_2026-11-29

## Repro

```
fn main() -> i64:
    val t = "300"
    print "{t.to_i64()} {t.to_i32()} {t.to_u32()} {t.to_u64()}"
    0
```

Measured with "300":

| call | result |
|---|---|
| `to_i64()` | 300 |
| `to_i32()` | -1493926351 |
| `to_u32()` | 2801040945 |
| `to_u64()` | 1750852730417 |
| `to_i16()`, `to_i8()`, `to_u16()` | build error: unsupported LLVM value conversion from ptr |

There is no diagnostic for the three wrong ones. `parts[0].to_i32()` and
`t.trim().to_i32()` are wrong in the same way.

## Cause

The narrowing arm in `method_calls_literals.spl` (from about line 6922, `"to_i32"`
at 6941) handles text only for `to_u8`. The other names cast the receiver local,
which for text is its handle.

`mir_text_to_f64_casts_text_handle_2026-11-06` (closed) is the same fault for the
float conversions.

## State on release/1.0.0

Not fixed: the arm is unchanged from rc.71. From reading the source; no binary
built from current source was run.

## Workaround

`t.to_i64().to_i32()`, measured correct.

## Prevention

Cover every narrowing name on a text receiver, on a local, an array element and a
call result. `to_i16`, `to_i8` and `to_u16` should get the same decision as `to_i32`.
