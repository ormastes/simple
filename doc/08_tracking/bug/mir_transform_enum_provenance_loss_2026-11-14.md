# MIR transforms erased enum declaration provenance

Status: CLOSED (P1). All eight MIR transform owners plus XRay/AOP/opt drivers preserve `enum_semantic_declarations`; integration/prevention specs and ARM64 native checks pass. Severity: P1 (semantic metadata lost before
serialization/fingerprinting and downstream consumers).

Eight function-transform owners rebuilt `MirModule` without its existing
`enum_semantic_declarations` field. The constructor default silently replaced
retained declarations with an empty array. These passes do not own enum
redefinition. Preserve the original field exactly, as XRay policy already does.

Affected sources:
- `src/compiler/80.driver/driver_pipeline_aop.spl`
- `src/compiler/50.mir/mir_debug_trace_injection.spl`
- `src/compiler/60.mir_opt/mir_opt/_AutoVectorize/recipe.spl`
- `src/compiler/60.mir_opt/mir_opt/_AutoVectorize/rewrite.spl`
- `src/compiler/60.mir_opt/mir_opt/_Inline/driver.spl`
- `src/compiler/60.mir_opt/mir_opt/simd_lowering.spl`
- `src/compiler/60.mir_opt/mir_opt/storage_projection_lowering.spl`
- `src/compiler/60.mir_opt/mir_opt/typed_storage_view_producer.spl`

Validation: admitted pure-Simple producer SHA
`855f48d3c9f9d915be2c8d732d4da3186caa0fb49f55ba3c780a47a1bb7efd42`
compiled 183 actual production MIR type records and the eight exact constructor
expressions with `--runtime-bundle core-c`. Native execution passed 24 checks:
each expression retains owner/source/runtime/variant fields, preserves the
empty default, and its old omitted-field counterpart reproduces metadata loss.
Compile/run exited zero. `/tmp/aop-enum-native-20261114/` retains extraction,
source hashes and logs. This proves construction behavior, not complete passes.

The actual AOP/debug/SIMD/vectorization integration regression is
`test/02_integration/compiler/mir_transform_enum_provenance_spec.spl` (UNRUN).
No full compiler/lib/MCP smoke or phase3 qualification is claimed. The separate
new initializer metadata field remains its feature owner's integration work.

## 2026-12-17 Verification Update (CLOSED, Linux ARM64)

Verified at `1b2a8358d5b1af9cfb5c8f779d744de83a12e4c7` on `linux_aarch64`:
- Source review confirmed all 8 transform owners (`driver_pipeline_aop.spl`, `mir_debug_trace_injection.spl`, `_AutoVectorize/recipe.spl`, `_AutoVectorize/rewrite.spl`, `_Inline/driver.spl`, `simd_lowering.spl`, `storage_projection_lowering.spl`, `typed_storage_view_producer.spl`) plus `mir_aop_injection.spl`, `mir_opt/mod.spl`, and `driver_xray_policy.spl` preserve `enum_semantic_declarations`.
- `test/02_integration/compiler/mir_transform_enum_provenance_spec.spl`: `3 total, 3 passed, 0 failed` (`simple-seed-tip test --no-session-daemon`).
- `test/02_integration/compiler/mir_transform_enum_provenance_prevention_spec.spl`: `3 total, 3 passed, 0 failed` (`simple-seed-tip test --no-session-daemon`).
- Stage-2 native ARM64 LLVM (`--opt-level=speed`, `688ed16b4a9a8e315a0dcb3582c4cc1cf48022cb4654666d505862ebea690c69`) and Cranelift (`3ec2866d081e5ef2146c98a850683bc88c5501eae3cfc9e5e44dc8fbf85e9a9e`) ELFs for `test/fixtures/compiler/mir_transform_enum_provenance/main.spl` compiled/linked/executed (`mir-transform-enum-provenance-ok`, `exit=0`).
