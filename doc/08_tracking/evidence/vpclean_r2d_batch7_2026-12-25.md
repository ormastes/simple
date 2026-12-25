# Verification-pending rows, lane D, batch 7 (2026-12-25, linux_aarch64)

Tests and one row; no product code changed. S2C, the seed and the commands are those of `vpclean_r2d_batch2_2026-12-24.md`.

`a.sort_by(c.cmp)` ends in `missing argument for parameter x`. This is older than batch 6: S2C, built from `52511d7e419`, says the same,
also for `map` and `any`. This is current behaviour; whether a method name is a value is the owner's question, so nothing was repaired.
`a.sort_by(\x, y: c.cmp(x, y))` works.

A method name given as a callback, `method_name_as_callback.spl` and `method_name_as_filter.spl` in `vpclean_r2d/`:

| Engine | `map`, `any`, `all` | `filter` |
|---|---|---|
| Seed, `--mode=interpreter` | refused, names `x` | refused, names `x` |
| Seed, `--mode=jit` (also seed `fedbe46a312a`, run by the reviewer) | `[]`, `true`, `true`, exit code 0 | `[]`, exit code 0 |
| S2C `run` | refused, names `x` | refused, names `x` (interpreter source, spec) |
| S2C LLVM | unresolved method call | builds, ends with signal 11 |
| S2C Cranelift | unresolved method call | verifier error |

`interpreter_array_fill_sort_by_spec`, interpreter source run by the seed: 14 of 14. New: `set`, `fill_span` and an index store on `[i16]`,
`[u32]` and `[f32]`, and the callback forms.
