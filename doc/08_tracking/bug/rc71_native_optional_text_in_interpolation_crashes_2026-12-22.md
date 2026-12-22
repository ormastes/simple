# rc.71 native: an optional text in an interpolated text prints garbage or crashes

- Status: open
- Severity: P1
- Observed: 2026-12-22 on rc.71 `simple.exe native-build` (llvm, x86_64-pc-windows-gnu, entry closure), sha256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f, tag commit 8d226d6a95bd; the binary itself looks older, see option_narrow_trait_field_assign_empty_owner_2026-11-29

## Repro

```
fn maybe(s: text) -> text?:
    if s == "":
        return nil
    Some(s)

fn main() -> i64:
    val q = maybe("abc")
    print "SOME plain {q}"
    print "SOME exists {q.?}"
    0
```

The build succeeds. The program prints `SOME plain (false, )` and then ends with an
access violation on the second print (exit code 139).

A nil value fails in the same way: with `val z = maybe("")`, a program that assigned
`val b = z.?` and printed `{b}` crashed at that point. Another lane hit it first with
`"has_error={gl.?}"` on a nil `text?`, exit 0xC0000005.

`.?` returns `T?`, not a Boolean
(`exists_check_on_optional_i64_returns_payload_2026-08-01`), so the second print should
show the same text as the first form does for a present value.

## Cause, from the other lane's disassembly

The object code calls `rt_is_some`, stores the original option word, reads one byte
through that word as if it were a pointer to a Boolean, and passes the byte to
`rt_raw_bool_to_string`. For nil the word is 3, so it reads address 3.

The `(false, )` from the plain form has not been traced.

## Not known

- Other payload types (i64, f64, records).
- Whether current source does the same; no newer binary was run.

## Workaround

Bind the payload first (`if val m = q:`) and interpolate `m`. Not measured for this record.
