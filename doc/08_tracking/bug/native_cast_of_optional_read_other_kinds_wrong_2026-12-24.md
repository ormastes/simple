# Native: a cast of `xs.last()` is still wrong for enums, texts and unit types

**Status:** verification_pending (source fixed; pending rebuilt Stage 2/3/4 self-hosted compiler native replay)
**Severity:** P1, silent wrong value
**Found:** 2026-12-24 in review 146, native LLVM, linux aarch64; the same before and after the repair of `native_cast_of_optional_read_gives_discriminant_2026-12-24`

| Program | Native | Expected |
|---|---|---|
| `[Shade.Mid, Shade.Dark]`, `(xs.last() as i64)` | 0 | the discriminant of `Dark` |
| `["5", "7"]`, `i64(xs.last())` | 0 | 7 |
| `[5, 7]`, `(xs.last() as text)` | an empty text | `7` |
| `unit Pct: i64 where 0..101`, `[5, 7]`, `(xs.last() as Pct)` | an address (212202344110865) | 7 |

That repair opens the option only for a number or bool element with a number or
bool target. These four still hand the option itself to the conversion.

The self-hosted interpreter refuses the enum, `i64(..)` and unit cases with an error
(`interp_cast_of_get_option_refused_2026-12-24` holds the interpreter side).
