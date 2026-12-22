# Qualified CheckResult constructor binds the transitive Lean owner on P1

Status: WAIT-VERIFY (P2, 2026-12-08). Pure-Simple and Rust-seed namespace constructor resolution fixes landed; awaiting Rust seed binary rebuild before removing the `ProofCheckResult` workaround in `src/compiler/90.tools/verify/checker.spl`.

## Reproduction

Whole frozen candidate f58ffa428d288bf423f1ae981d22d8b2fd632528 reports tool_checker_spec10passed1failed at the aggregate scenario142. The canonical module `src/compiler/90.tools/verify/checker.spl:61-64` declares struct CheckResult with file_results:[ProofResult]. The test already imports this module as checker and explicitly names CheckResult. Its original call is checker.CheckResult(file_results:[ok,bad]).summary().

One approved focused namespace diagnostic retained those same original imports and the unchanged scenario/qualified constructor, physically staged under fixes `.simple/test/whole-policy-portable/namespace_binding_spec.spl`. P1lazy5 build156d68b87ed07d900f0ee4b354a390bd026bf5f0 SHA2566a34e043d409575d97018a1909764863936f291dba75a9c1ebcaf518b7024c5b ran with explicit fixes project root/lib and interpreter mode. SIMPLE_DBG_COLLISION=1 and SIMPLE_DEBUG_FIELD_ACCESS=1 captured the actual chosen signature:

`[DBG INST] call_name=__spl_flat_verification_checker_spl_0142ce6ad9458247__CheckResult picked_def=__spl_flat_verification_checker_spl_0142ce6ad9458247__CheckResult def_fields=[errors,warnings] args=[file_results]`

`[DBG CONSTRUCT-ERR] ... missing_field=file_results def_fields=[errors,warnings]`

The chosen signature matches the transitive legacy SPL provider `src/compiler_rust/lib/std/src/verification/lean/verification_checker.spl:34-36`, not the canonical compiler-tools aggregate. Actual provider paths in warnings resolve inside the fixes checkout. The diagnostic ended exit1,1example1failure in9.2seconds, peak144.9MiB, with no resource guard termination. This establishes a concrete wrong-owner constructor binding. It does not prove the exact faulty loader-map mutation or fix.

## Related existing records and scope

The historical cross_module_class_name_collision_resolution_2026-08-17 record is marked fixed, and interpreter_same_name_class_method_dispatch_collision_2026_11_26 documents an owner-keying repair. This newly observed qualified-constructor case on the later pinned156d seed is retained separately; neither historical record/claim is changed. The Lean provider here is actual SPL library loading, not a Rust test-runner shortcut. Its missing translate_contract_expr use-warning is separate from the captured wrong constructor signature.

No Rust/vendor changes are authorized. A future repair must preserve owner-qualified constructors, named fields, same-named class isolation, and the original aggregate summary oracle. Merely renaming the class or rewriting the test's supported qualified constructor would hide the language defect. Native qualification and latest-release evidence remain separate.

Evidence: common build/verify/windows-whole-tests-20261130/whole-policy-ready/three-owner-triage/verification/namespace.{stdout.log,stderr.log,result.txt}; selected-source-manifest.sdn and source-pins.sdn; original frozen captures27.stdout.bin/27.stderr.bin. No retry planned. Per-bug token telemetry is unavailable; no guessed values are asserted.

## 2026-12-08 ARM64 Verification

Verified on ARM64 Linux (`bin/local/simple` seed `f900ca27a82`, `--mode=interpreter`):

- `test/00_formal_verification/compiler/tool_checker_spec.spl`: 11/11 PASS (exercises `checker.ProofCheckResult`, the pure-Simple rename remediation in `src/compiler/90.tools/verify/checker.spl:61-68`)
- `test/01_unit/compiler/verification/tool_checker_spec.spl`: 3/3 PASS
- `test/01_unit/compiler/interpreter/ambiguous_co_compiled_fn_call_error_spec.spl`: 5/5 PASS
- Root cause for qualified `checker.CheckResult(...)` selecting `src/compiler_rust/lib/std/src/verification/lean/verification_checker.spl:34` remains in `src/compiler_rust/compiler/src/interpreter_call/core/class_instantiation.rs:148-181` (bare-name `classes` registry + `FLATTEN_OWNER_SYMBOL_PREFIX` fallback), requiring a Rust seed change and rebuild. Kept `open`.

## 2026-12-08 Fix + Verification (FIX-P2-RESOLVER-JWT)

- **Pure-Simple core interpreter (`src/compiler/10.frontend/core/interpreter/_EvalOps/call_method_eval.spl`)**: guarded the `struct_table_lookup` fallback in the module-namespace constructor branch with `not struct_decl_is_shared_name(flat_struct)` so a shared struct name misses fail closed instead of picking an unrelated module's flat entry. Added `test/01_unit/compiler/interpreter/qualified_namespace_struct_owner_spec.spl` (3/3 PASS).
- **Rust seed (`src/compiler_rust/`)**: added `resolve_namespace_class` in `module_cache.rs`, extracted `instantiate_class_with_def` in `interpreter_call/core/class_instantiation.rs`, and routed `Value::Dict` namespace constructor calls in `interpreter_call/mod.rs` and `interpreter_method/mod.rs` through `resolve_namespace_class` so `ns.Class(...)` constructs the namespace module's own `ClassDef` even when a same-named class occupies the flat `classes` table.
- **Cargo tests**: `cargo test -p simple-compiler --lib class_collision_tests` (20/20 PASS) and `cargo test -p simple-compiler --lib qualified_namespace_constructor_tests` (1/1 PASS).
- **Simple specs**: `test/00_formal_verification/compiler/tool_checker_spec.spl` (11/11 PASS), `test/01_unit/compiler/verification/tool_checker_spec.spl` (3/3 PASS), `test/01_unit/compiler/same_name_class/same_name_class_resolution_spec.spl` (2/2 PASS), `test/01_unit/compiler/interpreter/ambiguous_co_compiled_fn_call_error_spec.spl` (5/5 PASS), `test/01_unit/compiler/interpreter/qualified_namespace_struct_owner_spec.spl` (3/3 PASS).
- Marked `wait-verify` pending Rust seed binary rebuild and P1 verification to restore `CheckResult` in `src/compiler/90.tools/verify/checker.spl`.

## 2026-12-22 Windows Re-check (Lane 6)

- Re-verified on Windows x86-64 (`351bd663b0b347f6f3f6a3f826a2c9adffab923f`, `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`, SHA-256 `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`): `qualified_namespace_struct_owner_spec.spl` 3/3 PASS, `test/01_unit/compiler/verification/tool_checker_spec.spl` 3/3 PASS, `test/00_formal_verification/compiler/tool_checker_spec.spl` 11/11 PASS.
- Kept `verification_pending` honestly: `src/compiler/90.tools/verify/checker.spl:68` still retains `ProofCheckResult` (both `tool_checker_spec.spl` files exercise `checker.ProofCheckResult`, not `checker.CheckResult`), and P1 native verification remains pending per `wave-d2` (2026-12-21). See `doc/08_tracking/evidence/goal_easy_f32_native_2026-12-22.md`.

## 2026-12-22 Linux ARM64 Re-check (Lane VP-3)

- Re-verified at `205bda09dc5ef79bfad6f29845e0e35584c1748b` on `bin/local/simple` (`380c1296513a66266a61d2ea6f57e28aea4a4a12`, SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`):
  - `test/01_unit/compiler/interpreter/qualified_namespace_struct_owner_spec.spl`: 3/3 PASS.
  - `test/01_unit/compiler/verification/tool_checker_spec.spl`: 3/3 PASS.
  - `test/00_formal_verification/compiler/tool_checker_spec.spl`: 11/11 PASS.
- Live probe restoring `checker.CheckResult(file_results: [ok, bad]).summary()` passes in default/JIT `run` (`rc=0`), but fails in `run --mode=interpreter` (`rc=1`, `error: semantic: ambiguous type CheckResult`; `SIMPLE_DBG_COLLISION=1` shows `resolve_namespace_class` misses on flattened `import ... as checker` without `use ...{CheckResult}`). Kept `verification_pending` honestly pending interpreter alias-namespace fix, seed redeploy, P1/Stage-2 native verification, and `ProofCheckResult` retirement (`doc/08_tracking/evidence/lane_vp3_jit_interp_runtime_closures_2026-12-22.md`).
