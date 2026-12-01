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

## Not known

- Whether the self-hosted compiler has the same cost.
- Whether it is per struct argument, per field, or per call frame.

## Affected

`JsString` (PR #13385) and any value type passed by value on a hot path.
Step 2 of `doc/05_design/lib/text_i18n/web_utf8_text_and_js_code_unit_string.md` (open point 2)
keeps ASCII strings off `JsString` for this reason.
