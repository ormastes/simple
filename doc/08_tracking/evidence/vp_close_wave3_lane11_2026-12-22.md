# Wave 3 Lane 11 — `verification_pending` Bug Closure & Verification Evidence (2026-12-22)

- **Base SHA (`origin/release/1.0.0`):** `8b8688a54ecbddd987175c1a7c90b8d733437b8f` (post-`#19651`)
- **Host:** Linux `aarch64` (`MemoryMax=4G -p MemorySwapMax=0` per `simple` invocation)
- **Stage 2 (`rc-1.0.0-rc.78` `linux-aarch64` `PHASE=1`):** `bin/simple-runtime` SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08` (`compile <src> --format=native --backend=cranelift -o <out>`)
- **Local Rust seed (`bin/simple`):** SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`

## Summary

| Bug ID | Sev | Outcome | Key Evidence |
|---|---|---|---|
| `llvm_external_declare_prototype_spec_blockid_ambiguous_2026-12-22` | P3 | **closed** | Pure-Simple fix landed in PR `#19647` (`dfbc125a68b`, `compiler_codegen` `2.0.0`): renamed `BlockId` -> `MirTestBlockId` in `src/compiler/70.backend/backend/mir_test_builder_full.spl` and re-exports. Verified `test/01_unit/compiler/backend/llvm_external_declare_prototype_spec.spl` 3/3 PASS, `test/01_unit/compiler/backend/mir_builder_intensive_spec.spl` 4/4 PASS, `test/01_unit/compiler/backend/mir_instruction_complete_spec.spl` 4/4 PASS. |
| `selfhosted_bare_sqrt_call_unresolved_2026-12-22` | P2 | held (`verification_pending`) | Seed `test/01_unit/compiler/hir/free_math_builtin_lowering_spec.spl` 7/7 PASS (`12.4s`). `rc.78` Cranelift compile of `bare_sqrt.spl` still reproduces the pre-fix bug (`COMPILE_RC=1`: `unresolved name: sqrt at bare_sqrt.spl:2:13`), confirming `rc.78` predates PR `#19616`. |
| `native_build_threads1_specs_vs_fail_closed_pool_2026-12-22` | P2 | held (`verification_pending`) | Static audit across `test/` confirms 0/36 unescaped `native-build --threads 1` `.spl` specs remain (`returned_array_len_zero_native_spec.spl:24` is docstring-only; line 90 sets `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1`). Held pending live Stage-2/3 native compiler runs and Windows verification. |

## Exact Commands Run

- Seed interpreter specs (`SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G -p MemorySwapMax=0 timeout 90 bin/simple test <spec> --mode=interpreter`):
  - `test/01_unit/compiler/backend/llvm_external_declare_prototype_spec.spl`: 3/3 PASS (`RC=0`)
  - `test/01_unit/compiler/backend/mir_builder_intensive_spec.spl`: 4/4 PASS (`RC=0`)
  - `test/01_unit/compiler/backend/mir_instruction_complete_spec.spl`: 4/4 PASS (`RC=0`)
  - `test/01_unit/compiler/hir/free_math_builtin_lowering_spec.spl`: 7/7 PASS (`RC=0`, `12.4s`)
- `rc.78` Cranelift probe: `bare_sqrt.spl` -> `SQRT_RC78_COMPILE_RC=1` (`unresolved name: sqrt at bare_sqrt.spl:2:13`)
- Static audit: `grep -rn "\-\-threads 1" test/ | grep "native-build" | grep -v "SIMPLE_BOOTSTRAP_WHOLE_PROGRAM" | grep "\.spl:" | grep -v "test/05_perf/"` -> only docstring line `test/01_unit/compiler/mir/returned_array_len_zero_native_spec.spl:24`
