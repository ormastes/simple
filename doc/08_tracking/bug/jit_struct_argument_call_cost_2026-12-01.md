# JIT: a call that passes a small struct costs 100 to 1,200 ns

- **Filed-on:** 2026-12-01
- **Area:** compiler / seed JIT (`simple run`), seed `f43f68c218e`
- **Priority:** P2 (performance)
- **Status:** open

## Symptom

A function that takes a struct by value and reads one field costs two orders
of magnitude more than the same read on a bare value. It sets the floor for
every `JsString` operation (`src/lib/common/js/types/js_string.spl`, five
fields) and misses that design's target of "ASCII `unit_at` no slower than
`char_code_at`".

## Measurements

Seed `f43f68c218e` (56,124,544 bytes, 2026-11-27), `simple run` on the JIT,
under `systemd-run --user --scope -p MemoryMax=12G`, host load average about
60, so ranges are wide.

| Call | ns per call |
|---|---|
| `t.char_code_at(i)` on ASCII `text`, no wrapper | 6 to 15 |
| `js_string_unit_at(s, i)` on an ASCII `JsString` (one `byte_at` behind a 5-field struct argument) | 110 to 281 (medians over four runs, three sizes) |
| `js_string_length(s)` (returns a field) | 223 to 1,203 (reviewer's control on PR #13385) |
| `at64(b, i)`: `b.u[i]` behind a 2-field struct argument, `[i64]` | 286 to 1,286 |
| `at16(b, i)`: the same with `[u16]` | 295 to 1,385 |

The cost does not grow with the length of the array or text inside the struct
(131,072 elements: 432 to 536 ns), so the payload is not copied per call.
What the time is spent on has not been profiled.

## Reproduction

The `at64` and `at16` rows come from this program (`simple run file.spl`; it
prints six lines, sizes 1,024 / 16,384 / 131,072 up and then down; the ranges
in the table are the minimum and maximum of the six `index ns/op` values):

```simple
extern fn rt_time_now_unix_micros() -> i64

struct U16Box:
    u: [u16]
    n: i64

struct I64Box:
    u: [i64]
    n: i64

fn at16(b: U16Box, i: i64) -> i64:
    b.u[i] as i64

fn at64(b: I64Box, i: i64) -> i64:
    b.u[i]

fn bench(n: i64):
    var a16: [u16] = []
    var a64: [i64] = []
    var i = 0
    while i < n:
        a16.push((0xD800 + (i % 1024)) as u16)
        a64.push(0xD800 + (i % 1024))
        i = i + 1
    val b16 = U16Box(u: a16, n: n)
    val b64 = I64Box(u: a64, n: n)
    val reps = 100000
    var s16 = 0
    var s64 = 0
    var j = 0
    val t0 = rt_time_now_unix_micros()
    while j < reps:
        s16 = s16 + at16(b16, (j * 7919 + 13) % n)
        j = j + 1
    val t1 = rt_time_now_unix_micros()
    j = 0
    while j < reps:
        s64 = s64 + at64(b64, (j * 7919 + 13) % n)
        j = j + 1
    val t2 = rt_time_now_unix_micros()
    j = 0
    var c16: [u16] = []
    while j < 10:
        c16 = a16 + a16
        j = j + 1
    val t3 = rt_time_now_unix_micros()
    j = 0
    var c64: [i64] = []
    while j < 10:
        c64 = a64 + a64
        j = j + 1
    val t4 = rt_time_now_unix_micros()
    print "n={n} index ns/op u16={(t1 - t0) * 1000 / reps} i64={(t2 - t1) * 1000 / reps} concat us/op u16={(t3 - t2) / 10} i64={(t4 - t3) / 10} chk={s16 == s64} {c16.len()} {c64.len()}"

fn main():
    bench(1024)
    bench(16384)
    bench(131072)
    bench(131072)
    bench(16384)
    bench(1024)
```

The `js_string_unit_at` and `char_code_at` rows are the `unit_at` column of the
performance table in PR #13385 (1,000 reads at index `(j * 7919 + 13) % n` of
a string built by doubling `"a"` to 1,024, 16,384 and 131,072 characters, four
runs in alternating order). Check stderr for `falling back to interpreter`: a
fallback run is about 100 times slower and is not this measurement.

## Not known

- Whether the self-hosted compiler has the same cost.
- Whether it is per struct argument, per field, or per call frame.

## Affected

`JsString` (PR #13385) and any value type passed by value on a hot path.
Step 2 of `doc/05_design/lib/text_i18n/web_utf8_text_and_js_code_unit_string.md` (open point 2)
keeps ASCII strings off `JsString` for this reason.
