# JIT: `text.len()` on non-ASCII text costs O(n) on every call

- **Filed-on:** 2026-12-01
- **Area:** runtime / seed JIT (`simple run`), seed `f43f68c218e`
- **Priority:** P2 (performance)
- **Status:** open

## Symptom

`t.len()` (code points) on a non-ASCII `text` takes time proportional to the
text on every call, not only the first. The runtime documents the count as
cached after the first call (`rt_string_char_count`,
`src/runtime/runtime_native.c:5715`). ASCII text is constant time.

## Measurements

Seed `f43f68c218e` (56,124,544 bytes, 2026-11-27), `simple run` on the JIT (no
interpreter fallback), under `systemd-run --user --scope -p MemoryMax=12G`,
host load average 43 to 56. `fn old_len(t: text) -> i64: t.len()` called
20,000 times on the same value; ns per call, median [min..max] of four runs:

| Text | 1,024 chars | 16,384 chars | 131,072 chars |
|---|---|---|---|
| ASCII (`a`) | 10 [6..14] | 10 [6..14] | 6 [6..6] |
| BMP (`é`, 2 bytes) | 932 [265..1,134] | 5,073 [3,478..15,086] | 31,320 [28,994..95,157] |
| astral (`😀`, 4 bytes) | 1,325 [472..2,136] | 17,254 [7,934..31,470] | 82,684 [69,315..169,306] |

About 0.12 to 0.16 ns per byte at the largest size.

## Not known

- Whether the count is recomputed, or the text is copied when it is passed to
  the function and the copy has no cached count. Not profiled.
- Whether the interpreter lane and the self-hosted compiler behave the same.

## Effect

JS `.length` on a non-ASCII string cost 50 to 80 us per access at 131,072
characters before step 2 of
`doc/05_design/lib/text_i18n/web_utf8_text_and_js_code_unit_string.md`. Because
scanning the 8-slot ring before the ASCII check regressed ASCII hot paths by
up to 12.9%, `js_text_unit_*` now runs the O(1) ASCII check (`byte_len() ==
len()`) first; once a non-ASCII string misses the ASCII check and enters the
ring, `js_text_unit_*` caches its `JsString` index, though checking `len()`
first still pays this seed JIT recount cost on large non-ASCII strings.

## Reproduction

```simple
extern fn rt_time_now_unix_micros() -> i64

fn rep(unit: text, n: i64) -> text:
    var s = unit
    while s.len() < n:
        s = s + s
    s

fn old_len(t: text) -> i64:
    t.len()

fn bench(label: text, t: text):
    var a = 0
    var j = 0
    val t0 = rt_time_now_unix_micros()
    while j < 20000:
        a = a + old_len(t)
        j = j + 1
    val t1 = rt_time_now_unix_micros()
    print "{label} chars={t.len()} len_ns={(t1 - t0) * 1000 / 20000}"

fn main():
    for n in [1024, 16384, 131072]:
        bench("ascii", rep("a", n))
        bench("bmp", rep("é", n))
        bench("astral", rep("😀", n))
```
