# Qualified CheckResult constructor binds the transitive Lean owner on P1

Status: OPEN (P2). No compiler/runtime fix, namespace rename, syntax workaround, or development tag is applied.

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
