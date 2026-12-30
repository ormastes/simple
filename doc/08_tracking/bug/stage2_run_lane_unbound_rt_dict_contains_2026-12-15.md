# Stage 2 `run` lane has no binding for `rt_dict_contains`

- **Severity:** P2 (HIR lowering cannot run interpreted on Stage 2)
- **Found:** 2026-12-15, lane `work/followup-small-fixes-20261215`
- **Component:** `src/compiler/20.hir/hir_symbol_table_methods.spl:12` (extern), `:104`, `:402` (calls); binding belongs in the backend interpreter extern dispatch (`src/compiler/70.backend/backend/interpreter_*.spl`)
- **Status:** verification_pending

## Symptom

On `stage2_relctl_7a44eb2` (release, contains d627f885eb6), any spec that drives
`SymbolTable.define` through the HIR interpreter stops with:

```
Interpret error in ...: unbound extern function: rt_dict_contains (no runtime binding) at :12:8
```

Seen in `interpreter_mut_param_copyout_spec.spl` (1575 s, 5.99 GB) and in the
lexical-define cases of `test/01_unit/compiler/hir/symbol_table_define_option_reader_spec.spl`
(164 s). The location has no file name; `:12:8` is the extern declaration in
`hir_symbol_table_methods.spl`.

## Cause

`binding_version_v1` (`hir_symbol_table_methods.spl:104`, added by 590c68f5db0) and
`:402` call the free extern `rt_dict_contains`. `src/compiler/70.backend` binds the
name only for the LLVM lane; the HIR interpreter's extern dispatch has no arm, and
an unbound extern raises (owner rule 2026-12-04). Before the
`hir_symbol_define_option_get_compared_to_nil_2026-12-15` fix the same specs died
earlier, at `hir_types.spl:522`, so this was hidden.

## Fix direction

Bind `rt_dict_contains` in the backend interpreter extern dispatch (dict value +
key -> bool), as d627f885eb6 did for `rt_enum_discriminant`. Not done in the
filing lane: `70.backend/backend/interpreter_*.spl` is owned by another in-flight lane.
It blocks Stage 2 verification of `stage2_run_lane_unbound_rt_enum_discriminant_2026-12-15`.

## Fix

Bound `rt_dict_contains` in `src/compiler/70.backend/backend/interpreter_run_abi.spl`
(`interpreter_run_abi_typed`) using `backend_dict_key_encode_v1` on `Value.Dict`
entries (and returning `false` for non-dict / unencodable keys, while rejecting wrong
arity). Covered by `test/01_unit/compiler/backend/interpreter_dict_contains_spec.spl`
(`5/5` pass in `--mode=interpreter`); status set to `verification_pending` until a
rebuilt Stage-2 binary runs end-to-end verification.

## 2026-12-22 verification (linux_x86_64)

Still `verification_pending`. A script calling rt_dict_contains with a present and an absent key prints contains=10 on Stage 2 (bound and correct). interpreter_dict_contains_spec.spl was killed at the 4G memory cap (exit 143) before any case ran.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.
