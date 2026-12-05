# Seed: `text.to_int().unwrap_or(d)` returns a wrong value (280 -> 35)

- **Date:** 2026-12-04
- **Status:** FIXED in seed `bec67a7cec4` (redeploy; no new Rust change needed)
- **Severity:** Medium (silent wrong value in probe tools); interim-seed-only
- **Area:** Rust interim seed builtin `text.to_int` / Option-method dispatch on its
  result. Not located in `src/lib`: `to_int` on text is a seed builtin there. No
  file:line found; no cause is claimed.

## Symptom

A probe tool parsed "280" with `.to_int().unwrap_or(d)` and got 35.

## Minimal repro (reproduced)

```simple
fn main():
    for s in ["280", "35", "0", "-5", "12x", ""]:
        val a = s.to_int().unwrap_or(7)
        print("[{s}] unwrap_or(7)={a}")
```

Binary: Rust interim seed, SEED runs, source tree origin/release/1.0.0 `26e6b08d069`.

`/home/yoon/.cache/simple-interim-seed/f43f68c218e/simple run`:

```
[280] unwrap_or(7)=35
[35] unwrap_or(7)=<special:4>
[0] unwrap_or(7)=0
[-5] unwrap_or(7)=<special:2305843009213693951>
[12x] unwrap_or(7)=0
[] unwrap_or(7)=0
```

`/home/yoon/.cache/simple-interim-seed/920f2c1f1c3/simple run`: refuses the module:

```
error: HIR lowering error: Unsupported feature: error[SPL-PAT-001]: Option method `unwrap_or` requires an optional receiver; found `i64`
```

(the same message appears as a `[jit-fallback]` warning first, then a hard error.)

Control, same inputs without `unwrap_or` (`val n = s.to_int(); print(n)`), both
seeds: `280, 35, 0, -5, 0, 0`. So on both seeds `text.to_int()` returns a plain
`i64` (0 on parse failure, `"12x"` -> 0, `""` -> 0), NOT an Option.

## Observed vs expected

- Expected (owner decision 2026-12-04): `text.to_int` returns `Option<i64>`;
  `"280".to_int().unwrap_or(d)` is 280, `"12x"` and `""` give `d`.
- Observed on f43f68c218e: `unwrap_or` is applied to a bare `i64`. The wrong values
  are consistent with the int being read as a tagged RuntimeValue shifted right by 3:
  280 >> 3 = 35, 35 >> 3 = 4, and -5 prints as a `<special:...>` garbage payload.
  (Observation of the numbers only, not a confirmed mechanism.) The newer seed
  920f2c1f1c3 catches the same misuse at compile time instead.
- Not reproduced as a separate bug beyond this: the value is wrong only because the
  builtin still returns `i64`. Landing `to_int -> Option` in the seed (PR #14153 changed
  the `.spl` callers, see `git log` `work/text-to-int-option-20261204`) should remove it.

## Status

Open until a seed redeploy carries the Option-returning builtin; then re-run the
repro (every input should print 280/35/0/-5/7/7).

## Resolution 2026-12-04

No new Rust change was needed. The release/1.0.0 sources already return `Option`
(#14139/#14153: `interpreter_method/string.rs`, `interpreter_helpers/method_dispatch.rs`,
HIR `to_int` -> `parse_int` typed `i64?`). Seed f43f68c218e predated them. A seed built
from release `286f3f83cd8` + `bec67a7cec4` is deployed at
`~/.cache/simple-interim-seed/bec67a7cec4/simple` (features `vulkan,cuda`, sha256
`d27edd2ef82c6046...a921d0`). bin/simple was NOT repointed.

The repro above, run under `run` on the new seed, prints `280, 35, 0, -5, 7, 7`. In
`test/01_unit/lib/text_to_int_option_spec.spl`, f43f68c218e passes 4 of 13 and the new
seed passes 13 of 13. The spec includes the new `unwrap_or` cases.

Callers in src/lib and src/app: 550 `.to_int()` lines. 17 are not handled as an Option
right away. All 17 are numeric receivers, comments, or already typed `i64?`, so none
expects a bare i64. Two `== nil` readers of the Option were changed to `.is_none()`:
`src/lib/common/json/path_ops.spl:55` and `src/app/cli/query_sem_query.spl:351`.
