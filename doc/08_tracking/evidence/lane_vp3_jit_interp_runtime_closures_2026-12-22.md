# Lane VP-3 — JIT / Interpreter / Runtime Verification-Pending Audit & Closures (2026-12-22)

- **Lane:** `lane-vp-3`
- **Base commit (`BASE_SHA`):** `205bda09dc5ef79bfad6f29845e0e35584c1748b`
- **Host:** `linux_aarch64`
- **Seed binary:** `bin/local/simple` (`Simple Language v1.0.0-rc.1`, `build-commit: 380c1296513a66266a61d2ea6f57e28aea4a4a12`)
- **Seed SHA-256 (`artifact_digest`):** `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`
- **Execution guard:** `SIMPLE_LIB=src systemd-run --user --scope -p MemoryMax=4G timeout 180`

## Disposition Summary

| Bug ID | Severity | Prior Status | New Status | Key Verification & Disposition Basis |
|---|---|---|---|---|
| `compiler_interpreter_integration_real_gaps_found_2026-09-06` | P3 | `verification_pending` | **`verification_pending`** | `division_by_zero_span_diagnostic_spec.spl` 2/2 PASS + `core_interp_div_zero_span_and_circular_val_spec.spl` 8/8 PASS (10/10 PASS). Kept `verification_pending` honestly: default JIT `run` still fails `underscore_private_fn_import_visibility_spec.spl` (1/2) and `circular_value_import_detection_spec.spl` (2/3), and deployed pure-Simple Stage-2/3/4 `bin/simple` verification remains unavailable on this host. |
| `BUG-CRANELIFT-F32-ENUM-PAYLOAD-ZERO-20261210` | P2 | `verification_pending` | **`closed`** (`fixed`) | Strict Cranelift JIT: `f32_enum_payload_tail_match_jit_spec.spl` 4/4 PASS + `f32_payload_merge_shapes_jit_spec.spl` 6/6 PASS. Parity: `float_backend_parity_spec.spl` 6/6 PASS. Cranelift native AOT (`compile --native --backend=cranelift`): live ARM64 ELF binary prints `1.25 0.5` (`rc=0`) and new `f32_enum_payload_cranelift_native_spec.spl` passes 2/2. All lanes verified. |
| `jit_comprehension_fallback_interprets_whole_program_2026-11-06` | P2 | `verification_pending` | **`closed`** (`fixed`) | Rebuilt `bin/local/simple` (`380c1296513a66266a61d2ea6f57e28aea4a4a12`): `dict_comprehension_repro_spec.spl` 2/2 PASS, `dict_comprehension_prevention_spec.spl` 2/2 PASS, `jit_list_comprehension_spec.spl` 3/3 PASS (`--mode=jit`), `comprehension_eval_order_and_shadow_spec.spl` 5/5 PASS, live strict-JIT `DictComprehension` (`SIMPLE_JIT_STRICT=1`) prints `jit=true` + `2,20,40,1,5,11,21,99`, and new `jit_dict_comprehension_import_spec.spl` passes 2/2 (`backend=jit` on inline + imported comprehensions). |
| `jit_interpreter_script_main_global_split_2026-12-16` | P3 | `verification_pending` | **`verification_pending`** | `jit_interpreter_script_module_global_spec.spl` 6/6 PASS + `jit_interpreter_entry_context_spec.spl` 6/6 PASS (12/12 PASS). Kept `verification_pending` honestly: executing a Cranelift-compiled callee reading/writing a module global through `JitInterpreterBackend.process_module` and compiling `jit_interpreter.spl` requires a self-hosted Stage-2/3/4 native binary linking the self-hosted Cranelift JIT backend (`bin/local/simple` has only the Soft JIT stub). |
| `p1_qualified_check_result_constructor_selects_lean_owner_2026_11_30` | P2 | `verification_pending` | **`verification_pending`** | `qualified_namespace_struct_owner_spec.spl` 3/3 PASS + `test/01_unit/compiler/verification/tool_checker_spec.spl` 3/3 PASS + `test/00_formal_verification/compiler/tool_checker_spec.spl` 11/11 PASS (17/17 PASS). Kept `verification_pending` honestly: live probe restoring `checker.CheckResult(file_results: [ok, bad]).summary()` passes in default/JIT `run` (`rc=0`) on `bin/local/simple`, but fails in `--mode=interpreter` (`rc=1`, `error: semantic: ambiguous type CheckResult`; `SIMPLE_DBG_COLLISION=1` shows `resolve_namespace_class` misses on flattened `import ... as checker` and falls back to `resolve_class_in_scope`), and retiring `ProofCheckResult` in `src/compiler/90.tools/verify/checker.spl` + P1/Stage-2 native verification remain pending. |
| `mir_runtime_call_origin_ambiguity_2026-07-17` | P2 | `verification_pending` | **`verification_pending`** | Pure-Simple MIR/interpreter/backend specs all PASS 34/34 (`mir_call_origin_spec.spl` 15/15, `call_origin_identity_spec.spl` 4/4, `llvm_runtime_call_origin_spec.spl` 4/4, `c_wasm_call_origin_spec.spl` 5/5, `call_origin_isel_spec.spl` 6/6). Kept `verification_pending` honestly: compiling `test/fixtures/compiler/native_runtime_generic_call_origin_collision_repro.spl` via `bin/local/simple compile --native --backend=cranelift` succeeds (`rc=0`, 29,512-byte ARM64 ELF) but crashes with `SIGSEGV` (`rc=139`) at runtime because `src/compiler_rust/compiler/src/codegen/shared.rs:161` declares local `rt_array_new` unmangled in Cranelift `ObjectModule` (overwriting `runtime_funcs["rt_array_new"]`), and self-hosted Stage-2/3/4 Cranelift+LLVM `native-build` AOT verification is unavailable on this host. |

---

## 1. `compiler_interpreter_integration_real_gaps_found_2026-09-06` (`verification_pending`)

### Executed Checks (`linux_aarch64`, `bin/local/simple`)

| Spec | Mode | Result | RC |
|---|---|---|---|
| `test/01_unit/compiler/95.interp/interpreter/division_by_zero_span_diagnostic_spec.spl` | `--no-db --mode=interpreter` | **2/2 PASS** | 0 |
| `test/01_unit/compiler/frontend/core_interp_div_zero_span_and_circular_val_spec.spl` | `--no-db --mode=interpreter` | **8/8 PASS** | 0 |
| `test/01_unit/compiler/95.interp/interpreter/underscore_private_fn_import_visibility_spec.spl` | `--no-db --mode=interpreter` (child `simple run` defaults to JIT) | 1/2 FAIL | 1 |
| `test/01_unit/compiler/95.interp/interpreter/circular_value_import_detection_spec.spl` | `--no-db --mode=interpreter` (child `simple run` defaults to JIT) | 2/3 FAIL | 1 |

### Blocker Recorded

- Default JIT `run` (`exec_core.rs`) does not yet mirror the interpreter module loader's `_`-prefixed same-dir sibling export visibility check (gap 4) or circular top-level `val` import detection (gap 5), and deployed pure-Simple Stage-2/3/4 `bin/simple` verification is unavailable on this host (`cargo test` rebuild of `simple-compiler` exceeds the `MemoryMax=4G timeout 180` worker cap).

---

## 2. `BUG-CRANELIFT-F32-ENUM-PAYLOAD-ZERO-20261210` (`closed`)

### Executed Checks (`linux_aarch64`, `bin/local/simple`)

| Spec / Probe | Mode / Flags | Result | RC |
|---|---|---|---|
| `test/01_unit/compiler/95.interp/interpreter/f32_enum_payload_tail_match_jit_spec.spl` | `--no-db`, `SIMPLE_JIT_THRESHOLD=0 SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1` | **4/4 PASS** | 0 |
| `test/01_unit/compiler/95.interp/interpreter/f32_payload_merge_shapes_jit_spec.spl` | `--no-db`, `SIMPLE_JIT_THRESHOLD=0 SIMPLE_JIT_STRICT=1 SIMPLE_JIT_SPEC_ENTRY=1` | **6/6 PASS** | 0 |
| `test/01_unit/compiler/95.interp/interpreter/float_backend_parity_spec.spl` | `--no-db --mode=interpreter` (child interpreter + JIT parity probes) | **6/6 PASS** | 0 |
| `test/01_unit/compiler/95.interp/interpreter/f32_enum_payload_cranelift_native_spec.spl` | `--no-db --mode=interpreter` (`compile --native --backend=cranelift` standalone ELF execution) | **2/2 PASS** | 0 |
| Live Cranelift native probe (`pay(E.A(1.25))` / `pay(E.B)`) | `compile --native --backend=cranelift` (35,888-byte ARM64 PIE ELF) | **`1.25 0.5`** | 0 |

### CU-015 Close Evidence

- `reproducer=test/01_unit/compiler/95.interp/interpreter/f32_enum_payload_tail_match_jit_spec.spl`
- `prevention=test/01_unit/compiler/95.interp/interpreter/f32_enum_payload_cranelift_native_spec.spl`

---

## 3. `jit_comprehension_fallback_interprets_whole_program_2026-11-06` (`closed`)

### Executed Checks (`linux_aarch64`, `bin/local/simple`)

| Spec / Probe | Mode / Flags | Result | RC |
|---|---|---|---|
| `test/01_unit/language/dict_comprehension_repro_spec.spl` | `--no-db --mode=interpreter` | **2/2 PASS** | 0 |
| `test/01_unit/language/dict_comprehension_prevention_spec.spl` | `--no-db --mode=interpreter` | **2/2 PASS** | 0 |
| `test/01_unit/language/jit_list_comprehension_spec.spl` | `--no-db --mode=interpreter` (child `run --mode=jit` `backend=jit` probes) | **3/3 PASS** | 0 |
| `test/01_unit/language/comprehension_eval_order_and_shadow_spec.spl` | `--no-db --mode=interpreter` | **5/5 PASS** | 0 |
| `test/01_unit/language/jit_dict_comprehension_import_spec.spl` | `--no-db --mode=interpreter` (child `run --mode=jit` inline + imported list/dict comprehensions) | **2/2 PASS** | 0 |
| Live strict-JIT `DictComprehension` probe | `SIMPLE_EXECUTION_MODE=jit SIMPLE_JIT_THRESHOLD=0 SIMPLE_JIT_STRICT=1` (`run --mode=jit`) | **`jit=true`, `2,20,40,1,5,11,21,99`** | 0 |

### CU-015 Close Evidence

- `reproducer=test/01_unit/language/jit_dict_comprehension_import_spec.spl`
- `prevention=test/01_unit/language/dict_comprehension_prevention_spec.spl`

---

## 4. `jit_interpreter_script_main_global_split_2026-12-16` (`verification_pending`)

### Executed Checks (`linux_aarch64`, `bin/local/simple`)

| Spec | Mode | Result | RC |
|---|---|---|---|
| `test/01_unit/compiler/backend/jit_interpreter_script_module_global_spec.spl` | `--no-db --mode=interpreter` | **6/6 PASS** | 0 |
| `test/01_unit/compiler/backend/jit_interpreter_entry_context_spec.spl` | `--no-db --mode=interpreter` | **6/6 PASS** | 0 |

### Blocker Recorded

- Executing a Cranelift-compiled callee reading or writing a module global through `JitInterpreterBackend.process_module` (`src/compiler/70.backend/backend/jit_interpreter.spl`) and compiling `jit_interpreter.spl` itself requires a full self-hosted Stage-2/3/4 native compiler binary linking the self-hosted Cranelift JIT backend (`bin/local/simple` seed-run hits `Soft JIT backend cannot compile raw serialized MIR payload`).

---

## 5. `p1_qualified_check_result_constructor_selects_lean_owner_2026_11_30` (`verification_pending`)

### Executed Checks (`linux_aarch64`, `bin/local/simple`)

| Spec / Probe | Mode | Result | RC |
|---|---|---|---|
| `test/01_unit/compiler/interpreter/qualified_namespace_struct_owner_spec.spl` | `--no-db --mode=interpreter` | **3/3 PASS** | 0 |
| `test/01_unit/compiler/verification/tool_checker_spec.spl` | `--no-db --mode=interpreter` | **3/3 PASS** | 0 |
| `test/00_formal_verification/compiler/tool_checker_spec.spl` | `--no-db --mode=interpreter` | **11/11 PASS** | 0 |
| Restored `checker.CheckResult(file_results: [ok, bad]).summary()` live probe | `run` (default JIT) | **PASS** (`Files checked: 2`, `Model proven: 1`, `Failed: 1`) | 0 |
| Restored `checker.CheckResult(file_results: [ok, bad]).summary()` live probe | `run --mode=interpreter` (`SIMPLE_DBG_COLLISION=1`) | **FAIL** (`error: semantic: ambiguous type CheckResult`) | 1 |

### Blocker Recorded

- Restoring `CheckResult` (retiring `ProofCheckResult` in `src/compiler/90.tools/verify/checker.spl:68`) passes in default/JIT mode on `bin/local/simple` (`380c1296513a66266a61d2ea6f57e28aea4a4a12`), but still fails in `--mode=interpreter` when imported via `import ... as checker` without `use ...{CheckResult}` (`SIMPLE_DBG_COLLISION=1`: `[DBG WALK] name=CheckResult owner=<entry> hit=false` -> `resolve_class_in_scope` `ambiguous type CheckResult`), and P1/Stage-2 native verification + redeployed seed binary remain pending.

---

## 6. `mir_runtime_call_origin_ambiguity_2026-07-17` (`verification_pending`)

### Executed Checks (`linux_aarch64`, `bin/local/simple`)

| Spec / Probe | Mode / Flags | Result | RC |
|---|---|---|---|
| `test/01_unit/compiler/interp/mir_call_origin_spec.spl` | `--no-db --mode=interpreter` | **15/15 PASS** | 0 |
| `test/01_unit/compiler/mir/call_origin_identity_spec.spl` | `--no-db --mode=interpreter` | **4/4 PASS** | 0 |
| `test/01_unit/compiler/backend/llvm_runtime_call_origin_spec.spl` | `--no-db --mode=interpreter` | **4/4 PASS** | 0 |
| `test/01_unit/compiler/backend/c_wasm_call_origin_spec.spl` | `--no-db --mode=interpreter` | **5/5 PASS** | 0 |
| `test/01_unit/compiler/backend/native/call_origin_isel_spec.spl` | `--no-db --mode=interpreter` | **6/6 PASS** | 0 |
| `test/fixtures/compiler/native_runtime_generic_call_origin_collision_repro.spl` | `compile --native --backend=cranelift` | Compiles (`rc=0`), **runtime `SIGSEGV`** | 139 |
| `test/fixtures/compiler/native_runtime_generic_call_origin_collision_repro.spl` | `compile --native --backend=llvm` | `native backend 'llvm' is not available in this build` | 1 |

### Blocker Recorded

- Pure-Simple MIR (`src/compiler/50.mir/mir_call_ownership.spl`, `method_calls_literals.spl:8512` `MirCallOrigin.Runtime`), `MirInterpreter`, and pure-Simple LLVM/Cranelift/C-Wasm/ISel IR specs all pass (34/34), but the Rust bootstrap seed's Cranelift AOT backend (`src/compiler_rust/compiler/src/codegen/shared.rs:161`) declares local `rt_array_new` unmangled in `ObjectModule`, colliding with `declare_runtime_functions`'s `rt_array_new` `FuncId` and causing `SIGSEGV` (`rc=139`) at runtime on `native_runtime_generic_call_origin_collision_repro.spl`; full self-hosted Stage-2/3/4 Cranelift + LLVM `native-build` AOT verification is also unavailable on this host.
