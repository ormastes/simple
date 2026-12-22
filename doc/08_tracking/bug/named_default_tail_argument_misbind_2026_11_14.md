# Named arguments skip omitted defaults and bind the wrong slot

**Status:** CLOSED (2026-12-22; verified on linux_x86_64, see the last section)
Owner: codex-named-tail-20261114. Date: 2026-11-14. Updated: 2026-12-13.

Actual native RED is retained at
`/home/yoon/dev/simple-runtime-value-arity-20261114/build/target-profile/named-tail-minimal`.
Producer SHA256: `855f48d3c9f9d915be2c8d732d4da3186caa0fb49f55ba3c780a47a1bb7efd42`.
Its receipt records the exact immutable producer path and command. Compile
succeeded in 5.161 seconds, peak tree RSS 77459456 bytes; the executable returned
1 because `named_tail("head", q: "sentinel")` returned an empty string. The
function declares one required text parameter followed by sixteen defaulted
text parameters, ending in `q`. The explicit all-positional cache identity
probe succeeds; this is not a wide ABI limit.

The actual call-lowering owner evaluates free-call arguments in source order
and also passes them in that order. HIR checks names but does not normalize
the argument slots. MIR then appends defaults after the supplied operand count.
The named tail value lands in the second parameter and the tail gets its
default. The same mechanism affects middle slots and smaller arities.

Repair must retain source-order evaluation of supplied expressions, bind each
operand to its declared slot, and evaluate defaults only for missing slots in
declaration scope. Duplicate/unknown names and missing required slots must be
diagnosed before argument effects. No signature expansion or positional-only
caller workaround closes this bug. Existing declaration-default remapping,
type coercion, ownership, generic inference and extern ABI adaptation remain
owned by their established lowering paths.

Required evidence: small middle/tail cases, reversed named effects, typed
parameters and declaration-scoped defaults, negative duplicate/unknown/missing
cases, and a native real-call fixture. Projection execution alone is not a
rebuilt compiler or full bootstrap qualification. No fix or closure claimed.

## Bounded repair evidence

The actual new slot planner source was copied byte-for-byte into a tracked
private Git projection, then compiled and executed with the same pinned pure
producer. Compile exit 0, run exit 0, 4.941 seconds, peak tree RSS 77918208
bytes. Sparse/reversed mappings and duplicate/unknown/missing/excess rejection
passed. Planner SHA256:
`20ad33841eb8beeaec5d2cbcdb62eb03a9625ed258929f5432ca4e4b81f2855d`.
Receipt and logs:
`/tmp/simple-named-default-tail-20261114/build/named-default-slot-evidence/`.
An initial source-admission rejection from an untracked projection root is
retained separately; the retry corrected provenance without changing source.

This is planner evidence only. It does not execute the edited compiler's MIR
integration or demonstrate argument evaluation order at a real repaired call.
The full-call regression fixture remains UNRUN on a repaired compiler. The
declaration repository path uses the existing declaration-scoped default
frame. The legacy bootstrap path permits only scope-free primitive literals
for omitted named-call defaults; other defaults fail before supplied argument
lowering instead of borrowing caller lexical identities. Omitted defaults on
foreign/runtime calls are explicitly refused pending ABI qualification.
Existing HIR restrictions on some mixed positional/named calls remain intact;
this patch does not claim complete named-call language coverage or new method,
variadic, spread, or indirect-call support.

## Scoped earlier-parameter default binding repair (2026-12-13)

- Root cause on `rc-1.0.0-rc.74` for `test/fixtures/compiler/named_default_slot_binding_repro.spl`
  (`earlier(5, c: 7)` on `fn earlier(a: i64, b: i64 = a + 1, c: i64 = 0) -> i64`):
  `complete_named_call_operands_v1` lowered `b`'s default `a + 1` in caller scope
  where earlier parameter `a` was unbound (producing `MIR lowering error: undefined variable a at line 10:29`),
  and `mir_named_default_is_admitted_v1` rejected earlier-parameter references on the bootstrap path.
- Implemented in:
  - `src/compiler/50.mir/_MirLowering/named_call_arguments_v1.spl` (`MirNamedDefaultScopeV1` isolation, sequential parameter binding for `params[0..index-1]`, caller-local non-leakage, clean restore of `local_symbol_*` / `local_hir_type_*` / `runtime_value_local_ids`)
  - `src/compiler/50.mir/_MirLowering/declaration_default_bindings_v1.spl` (`materialize_default_constant_v1`, typed constant materialization in `declaration_default_bind_parameter_v1`)
  - `src/compiler/50.mir/_MirLowering/resident_default_global_owner.spl` (`mir_named_default_is_admitted_with_earlier_v1`, `bind_resident_default_global_with_params_v1`, `bind_resident_default_expr_with_params_v1`)
  - `test/01_unit/compiler/50.mir/named_default_earlier_param_scope_spec.spl`
- Verification evidence (source-tree MIR + LLVM pipeline, pre-Stage-3/4-rebuild):
  - `w3_1_driver.spl` lowered `test/fixtures/compiler/named_default_slot_binding_repro.spl` with `0` HIR errors and `0` MIR errors (`30919` bytes LLVM IR), verified via `opt -passes=verify`, compiled with `llc` + `clang`, and executed natively with exit status `0` (max RSS `1592` KiB).
  - Negative isolation checks confirmed caller `val x = 99` does not leak into `bad(y = x)` on either `module_fn_params` or bootstrap paths, and forward-parameter defaults fail closed.
  - `test/01_unit/compiler/50.mir/named_default_earlier_param_scope_spec.spl`: `4/4` PASS; `test/01_unit/compiler/mir/named_default_builtin_none_spec.spl`: `14/14` PASS.
- Remaining gate: rebuilt Stage 3/4 producer CLI integration run (`rc-74` predates this fix), so status stays `fix-implemented-verification-pending`.

## 2026-12-18 Windows Verification (Lane 4, `Simple v1.0.0-rc.1`)

- **Host / Binary:** `windows_x86_64`, `source_sha=9767541118618aa891bf2b684ce41f355148a056`, `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`SIMPLE_LIB=src`, `SIMPLE_EXECUTION_MODE` unset)
- **Measured results:**
  - `test/01_unit/compiler/50.mir/named_default_earlier_param_scope_spec.spl`: TIMEOUT (`242.81s`, >240s bound)
  - `test/01_unit/compiler/mir/named_default_builtin_none_spec.spl`: TIMEOUT (`242.6s`, >240s bound)
- **Disposition:** Reverted to `verification_pending` (2026-12-19, Wave C W12): `9cc907f4cd1` modified `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` after `c1f6d40415a5`, invalidating the `c1f6d40415a5` `STAGE2_TIP` native receipt (`wavec_w2_bug3_native_stage2` marked `stale`). `SEED_TIP` unit specs re-passed at `8f9e1dfeaa0` (`8/8`, `14/14`, `2/2` PASS); Stage-2 binary rebuilt `>= 9cc907f4cd1` is required to re-verify `test/fixtures/compiler/named_default_slot_binding_repro.spl`.

## 2026-12-22 verification (linux_x86_64)

Closed. named_default_slot_binding_repro.spl native-build --backend llvm BUILD_EXIT=0 RUN_EXIT=0; named_default_earlier_param_scope_spec.spl 8/8 PASS; named_default_builtin_none_spec.spl 14/14 PASS. All 83 lines 9cc907f4cd1 added to switch_operators_calls.spl are present in the Stage 2 source; the only later change to that file up to 0a0c1ef6725 is an 8-line memo of is_class_erased_container_owner_v1 in struct construction (erased_owner_state), which does not touch argument binding.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
