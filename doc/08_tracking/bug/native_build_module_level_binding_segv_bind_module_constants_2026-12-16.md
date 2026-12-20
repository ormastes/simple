# Stage 2 native-build SEGV in `HmInferContext._bind_module_constants`

- **Bug ID:** `native_build_module_level_binding_segv_bind_module_constants_2026-12-16`
- **Status:** `closed`
- **Severity:** P2
- **Canonical Shard:** [db/native_build_module_level_binding_segv_bind_module_constants_2026-12-16.sdn](db/native_build_module_level_binding_segv_bind_module_constants_2026-12-16.sdn)
- **Source:** [src/compiler/30.types/type_infer/inference_control.spl](../../../src/compiler/30.types/type_infer/inference_control.spl)

## Summary

Pure-Simple Stage-2 native builds previously crashed with SIGSEGV (exit 139) in `HmInferContext._bind_module_constants` when `SIMPLE_MCDC_MODE=on` or module-level `val`/`var` bindings were present. Checking `self.env.contains_key(const_.name)` before binding avoids reading fields from nil map lookup values (#17771/#17775).

## Verification (`2026-12-17`, `linux_aarch64`, Stage-2 `9320c88e`)

- `test/03_system/compiler/module_level_binding_native_build_system_spec.spl` (with `SIMPLE_QUALIFIED_RUNTIME=/dev/shm/plan15-p3p4/producers/stage2-admitted-9320c88e/simple`): **2 total, 2 passed, 0 failed**.
- `test/03_system/compiler/arm_debug_spy_acceptance/aop_acceptance_spec.spl` (with `SIMPLE_QUALIFIED_RUNTIME=/dev/shm/plan15-p3p4/producers/stage2-admitted-9320c88e/simple`): **2 total, 2 passed, 0 failed**.
- Direct Stage-2 LLVM builds with `SIMPLE_MCDC_MODE=on`:
  - `test/fixtures/module_level_binding_native/main.spl`: exit `0` (`k=3`, `hits=7`).
  - `test/fixtures/arm_debug_spy_acceptance/aop_native_smoke.spl`: exit `0` (`AOP_RESULT=42`, `UNTOUCHED_RESULT=10`, `AOP_TRACE=before_high,before_low,body:21,after_ok`).
