# enum_payload_type_mismatch_tuple_pattern_binders

Status: CLOSED (FIXED, 2026-12-22 lane-vp-2)

Symptom: HirTypeKind.Function/Layer/Tensor/Tuple payload mismatch in type_infer/inference_control.spl (infer_compose/parallel/layer_connect/matmul/broadcast_op) plus for-in over I64: binders from tuple-pattern 'case (Function(a,b,_), Function(c,d,_))' carry no static type.

Workaround (tagged `@workaround bug=enum_payload_type_mismatch_tuple_pattern_binders_2026-10-24`): rebind each binder to a typed local (src/compiler/30.types/type_infer/inference_control.spl).

Root fix location: src/compiler/50.mir/_MirLoweringExpr/enum_constructor_payload.spl and tuple-subject variant-pattern binder typing in src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl: derive binder types from the variant payload declaration.

### 2026-11-04 triage (c28-w1b) — not reproducible on the interpreter, stays open
`test/01_unit/compiler/mir/tuple_pattern_binder_and_if_match_type_spec.spl` (tuple-binder cases, 3/3 pass) lowers
`match (x, y): case (Ty.Function(a,b,_), Ty.Function(c,d,_))` in qualified, bare and mixed spellings through HIR+MIR
with binders used as typed values (`a.len() + b`): no fatal MIR error. The failure needs the native stage2/3 build
(HirTypeKind payloads from another module in `inference_control.spl`). Verification: revert the typed-local rebinds
in `inference_control.spl` and run a stage3 compile. Workaround kept.

## 2026-12-18 Verification Check (`lane-3-win-verify`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held) on `release/1.0.0` @ `9767541118618aa891bf2b684ce41f355148a056`.
- **Runner:** `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe run` (`Simple v1.0.0-rc.1`, Stage-4 interpreter, `SIMPLE_EXECUTION_MODE` unset).
- `test/01_unit/compiler/50.mir/enum_tuple_pattern_binder_payload_typing_spec.spl`: `TIMEOUT` (`rc=-124` at `240s`, `242.69s`).
- `test/01_unit/compiler/mir/tuple_pattern_binder_and_if_match_type_spec.spl`: `TIMEOUT` (`rc=-124` at `240s`, `241.83s`).
- **Reason kept `verification_pending`:** Both specs timed out on Stage-4 Windows `simple.exe run`, and P4/Stage-3 LLVM native rebuild verification remains pending.

## 2026-12-22 Closure Verification (`lane-vp-2`, `linux_aarch64`)

- **Verdict:** `closed` (`fixed`) at `4b3236b16c81a6b0fa080fab1c7c4aceb0b94710`.
- `0` workarounds remain in `src/compiler/30.types/type_infer/inference_control.spl`.
- `test/01_unit/compiler/50.mir/enum_tuple_pattern_binder_payload_typing_spec.spl`: `4/4 PASS` (extended with `MirToLlvm` `@rt_array_get(` verification for `pf[0]`/`pg[0]` in tuple-pattern enum arms).
- `test/01_unit/compiler/mir/tuple_pattern_binder_and_if_match_type_spec.spl`: `5/5 PASS`.
- Compiled and executed native AArch64 LLVM ELF (`sha256: cbb7b5b06670be085535070d721f1976b58d8533e6b5113fe436da98ba788c79`) via pure-Simple `MirToLlvm` + `opt -passes=verify` + `llc` + `clang` + `libsimple_runtime.a` on the exact `TK.Function([TT], TT, [i64])` `pf[0]`/`pg[0]` SIGSEGV reproducer (`BUG3_NATIVE_RC=0`, `exit=0`).
