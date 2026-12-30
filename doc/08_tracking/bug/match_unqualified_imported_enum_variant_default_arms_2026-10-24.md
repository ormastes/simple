# match_unqualified_imported_enum_variant_default_arms

Status: CLOSED (FIXED, 2026-12-22 lane-vp-2)

Symptom: B5b: match has multiple wildcard/binding default arms (binding Clocked in VhdlBackend.compile_process); variants of re-exported VhdlProcessKind are treated as bindings.

Workaround (tagged `@workaround bug=match_unqualified_imported_enum_variant_default_arms_2026-10-24`): qualify case patterns VhdlProcessKind.X (src/plugins/backend_vhdl/vhdl_backend.spl). Also vhdl_design_catalog.spl: Ret(nil) -> Ret(None) (nil into optional payload outside unsafe is a real source error).

Root fix location: src/compiler/50.mir/_MirLowering/module_lowering.spl and _MirLoweringExpr/expr_dispatch.spl: resolve bare variant patterns through re-exported (export use) enums.

### 2026-11-05 frontend-match lane
Compiler-side fix present (register_module_enum_inventory_v1; lexical import variant registration; module_enum_inventory_spec 5/5). Remaining: seed Rust interpreter does not match a bare payload-variant arm (`case Clocked:`), so match_bare_payload_variant_arms_spec fails on bin/simple.exe with "missing return in non-unit function"; JIT with a main is correct. Workaround revert needs stage3.

## 2026-11-05 — FIXED (mirp2 family A)
Root fix landed in 02e4b499e4a (expr_dispatch.spl bare payload-variant arm upgrade). Native evidence: s3_fable44.exe (2026-11-05 15:15 build), s3sanity run_case `mirp2a_enum` (enum ==/!= on payload-free enums, list membership by ==, payload-variant match, bare payload-variant arms) -> `CHECKS=10`, rc=0. Durable spec: test/01_unit/compiler/50.mir/enum_eq_and_match_lowering_spec.spl (interpreter 3/3).
The VHDL call site keeps the qualified `VhdlProcessKind.X(_)` form as ordinary code; its @workaround tag is removed.
Residual (not MIR, seed interpreter / family E): `bin/simple.exe run test/01_unit/compiler/match_bare_payload_variant_arms_spec.spl` still fails with "missing return in non-unit function 'name_of'" — the Rust seed treats bare payload-variant arms as bindings.

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `test/01_unit/compiler/50.mir/enum_eq_and_match_lowering_spec.spl`: `PASS` (`rc=0`, `3/3 ... ok`, `139.43s`).
- `test/01_unit/compiler/match_bare_payload_variant_arms_spec.spl`: `FAIL` (`rc=1`, `137.79s`, `HIR lowering error: enum pattern is missing its declared payload`, `E-HIR-MATCH-UNHANDLED-PATTERN`).
- **Reason kept `verification_pending`:** `match_bare_payload_variant_arms_spec.spl` fails HIR lowering under Stage-4 Windows `simple.exe run`.

## 2026-12-22 Closure Verification (`lane-vp-2`, `linux_aarch64`)

- **Verdict:** `closed` (`fixed`) at `4b3236b16c81a6b0fa080fab1c7c4aceb0b94710`.
- Fixed pure-Simple HIR `lower_declared_enum_pattern` in `src/compiler/20.hir/hir_lowering/_Expressions/expression_components.spl` to admit payload-less qualified enum arms (`case ProcKind.Comb:`) as payload-ignoring discriminant tests while keeping wrong-arity `Some(payload)` rejection intact (`stale_arity_enum_pattern_pure_spec.spl` `1/1 PASS`, `stale_arity_enum_pattern_spec.spl` `6/6 PASS`, `generic_enum_pattern_owner_substitution_spec.spl` `9/9 PASS`).
- `test/01_unit/compiler/match_bare_payload_variant_arms_spec.spl`: `4/4 PASS` (interpreter and JIT).
- `test/01_unit/compiler/50.mir/module_enum_inventory_spec.spl`: `7/7 PASS` (pure-Simple HIR + MIR).
- `test/01_unit/compiler/50.mir/enum_eq_and_match_lowering_spec.spl`: `3/3 PASS` (interpreter and JIT).
- Compiled and executed native AArch64 LLVM ELF (`sha256: dbcb91660be6c08fad8ac794b9aa7061466db73a22b47a89777dd3a5040fffbd`) via pure-Simple `MirToLlvm` + `opt -passes=verify` + `llc` + `clang` + `libsimple_runtime.a` (`BUG4_NATIVE_RC=0`, `exit=0`).
