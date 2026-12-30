# Verification-pending rows, lane D, batch 6 (2026-12-25, linux_aarch64)

Repair `505876d45be7c7aff03216bd58526228e78ef4af`, self-hosted interpreter. S2C, the seed and the commands `run`, `llvm` and `cranelift` are those of
`vpclean_r2d_batch2_2026-12-24.md`. No row is closed: no compiler contains the repair yet.

`sort_by` with a one-parameter function, fixture `vpclean_r2d/sort_by_key_function.spl`, input `[3, 1, 2]`:

| Engine | Result |
|---|---|
| S2C `run`, before the repair | `[3, 1, 2]`, exit code 0 |
| Seed, `--mode=interpreter` | `[2, 1, 3]`, exit code 0; not repaired |
| Seed, `--mode=jit` | `Array.sort_by` not found |
| S2C `native-build`, LLVM and Cranelift | unresolved method call `sort_by` |

`set` and `fill_span` on a `[u8]`: the measurements are in `vpclean_r2d_batch5_2026-12-25.md` (`narrow_array_set.spl`).

Specs, interpreter source run by the seed with `test <spec> --mode=interpreter`:

| Spec | Before | After |
|---|---|---|
| `interpreter_array_fill_sort_by_spec` | 11 of 13 | 13 of 13 |
| `interpreter_array_reverse_spec` | not run | 16 of 16 |
| `interpreter_narrow_cast_store_spec` | not run | 14 of 14 |
| `selfhosted_vpclean_shapes_prevention_spec` | not run | 4 of 4 |

The two red examples were the one-parameter function and the narrow `set` and `fill_span`. Two new examples cover receivers batch 5
had not tested, and pass without a further repair: a field of `self` inside a method, a module variable, `[f32]`, `[text]` and `[any]`.

`query_api.spl` was changed but not run: `workspace_symbols_never_returns_results_2026-12-25`.
