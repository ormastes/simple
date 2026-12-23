# LLVM plugin cast on a newer Rust seed, 2026-12-24

Lane vpclean-l4, linux_aarch64. Row `llvm_plugin_pipeline_optional_raw_cast_2026-11-09`.

**Seed.** sha256 `3165b851551b9dd259f617314fd6e2aaaac9d4d7cf94415d54deef340207207d`, source `4741e5d498210cf3829bc51e7d5a07866a07a9d1` (release/1.0.0, clean tree),
`cargo build --release --bin simple` with default features (no `llvm`), clang 23, lld 23. The source has
`a0cfc0b7959` and `7b363626840`.

**Commands,** in the tree of the same commit, `$S` is the seed:

- `SIMPLE_JIT_STRICT=1 SIMPLE_LIB=src SIMPLE_BINARY=$S $S test <spec> --mode=interpreter`; the spec starts its program in the strict JIT
- `SIMPLE_LIB=src SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_STRICT=1 $S run <fixture>`

| Run | Result | Log sha256 |
|---|---|---|
| `llvm_plugin_optional_raw_cast_spec.spl` | 1 of 1 | `cac0b195f3caa00b` |
| `llvm_plugin_optional_raw_cast_prevention_spec.spl` | 2 of 2 | `ef52c39566b1a64b` |
| `optional_raw_cast_accepted.spl` | exit 0, prints `true` | `236d424d7b8c0d1b` |
| `optional_raw_cast_refused.spl` | exit 1, ERR-01. The log first has a `[jit-fallback] HIR lowering error` line; strict mode then stops with "refusing to fall back to the interpreter" | `2e0f1888c3d9b490` |

**Not run.** The Rust unit test `llvm_pipeline_optional_destination_keeps_narrow_unsafe_boundary`; the row asked
for it or for the runs above. No Stage 2 newer than `e5941fe64de1` was built: log 14 of the row says why its
receipts still stand.
