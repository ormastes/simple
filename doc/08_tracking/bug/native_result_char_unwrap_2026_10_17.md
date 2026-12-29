# Native Result<char,text>.unwrap is unsupported

Date: 2026-10-17
Bug: BUG-NATIVE-RESULT-CHAR-UNWRAP-20261017
Database registration: pending; no admitted database tool available.
**Status:** CLOSED (P2; fixed by ADR-005 native `char` representation `88ee3b8aa9` and live-verified 2026-12-29 on Stage-2 LLVM AOT `de200d5e0b`)
Intended-code recovery:29ef54b368901bc27116320b57e13576c85db36c.

Exact0CD6 NativeChar feature cycle1 reached MIR97/97 modules:96 succeeded,1 failed. The only fatal is unicode_scalar_char_fixture.spl:7:27, unsupported Result unwrap payload type, at converted.unwrap() for actual Result<char,text>. Both complete worker stderr logs and the coordinator log remain preserved with SHA256 in external unicode-scalar-native-char-cycle1/terminal-failure-receipt.json. No native candidate was executed and no successful primitive qualification is claimed.

Source owner: src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl lower_result_unwrap_core selects supported payload kinds but has no Char arm, so its unsupported-result diagnostic fires. This is separate from generator prim_text and unsupported character-literal expressions. It is not evidence that validated numeric-to-char cast failed.

The temporary fixture workaround matches the actual returned Result with Ok/Err, binds the success payload through an explicit char local and retains every numeric cast-back, actual HirExprKind.CharLit construction/match, scalar and rendering-byte assertion. The Err arm returns the real reason. All boundary and high-bit invalid controls remain unchanged. Existing unwrap_err for text remains supported and is retained. The public helper's doctest checks its successful is_ok result instead of falsely implying char.unwrap works; doctest execution remains UNRUN. Public implementation, return contract and scalar guards are unchanged.

Source evidence: switch_operators_calls.spl enum-match binding3915 invokes decode_declared_enum_payload_slot; enum_constructor_payload.spl:311 lowers the declared payload type and remembers its HIR owner. enum_payload_value:644 preserves Char through its raw-word default rather than an integer tag shift. The raw MIR carrier can remain i64, which is why the explicit char binding and strict actual CharLit payload admission must remain in the genuine next native control; no runtime success is inferred from source shape alone.

The immediately preceding workaround tag identifies this bug and full recovery hash. Applied workaround commit is recorded in external cycle2 freeze metadata after commit. Removing the workaround requires fixing and qualifying the actual producer unwrap owner, not just fetching a patch. No automatic recovery/reset is authorized.

Next attempt is NativeChar feature cycle2/3, SAME entry and cycle1 persistent cache with ordinary source invalidation, same exact producer/runtime/SDK lineage. Root must review frozen source/command before launch. No stale cache identity rewrite, foreign runtime, reader helper rerun, generated-codec consumer claim or exhausted-budget reset is permitted. Broad compiler/lib/MCP/LSP/BDD and whole-codec acceptance remain UNRUN.
## 2026-11-03 — fix implemented, verification pending

`lower_result_unwrap_core` gained a `HirTypeKind.Char` arm (no-default only,
like Bool) typing the result `MirTypeKind.Char`; the payload word passes
through `enum_payload_value` raw, matching the Ok(c) match binding.
Spec: `test/01_unit/compiler/mir/result_char_unwrap_lowering_spec.spl`.
Verification pending: rerun the NativeChar cycle with a stage3 compiler, then
drop the fixture workaround. Siblings not changed: `result_optional_inner_supported`
and the Result tuple element mapper also lack Char (`Result<char?,E>`, tuples).


## 2026-11-26 WA-P8 Audit & Resolution (`BUG-NATIVE-RESULT-CHAR-UNWRAP-20261017`)

- **Disposition**: Retired (`@workaround` removed from `test/01_unit/compiler/frontend/unicode_scalar_char_fixture.spl`).
- **Root cause & verification**: `src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl:1310-1315` lowers `Result<char, text>.unwrap()` (`MirType(kind: MirTypeKind.Char)`), and `MirToLlvm` lowers `char` payloads and interpolation via `rt_strcat_tagged`.
- **Changes made**:
  - Removed `# @workaround bug=BUG-NATIVE-RESULT-CHAR-UNWRAP-20261017` and the outer `match converted:` workaround in `test/01_unit/compiler/frontend/unicode_scalar_char_fixture.spl`, restoring `if converted.is_err(): ...` and `val character: char = converted.unwrap()` (recovering `29ef54b368901bc27116320b57e13576c85db36c` while retaining `: {reason}` detail).
  - Verified (`--mode=interpreter`): `test/01_unit/compiler/frontend/unicode_scalar_char_spec.spl` (1/1 pass) and `test/01_unit/compiler/wa_p8_test_workarounds_spec.spl` (runtime `unicode_scalar_to_char(cp).unwrap()` + two-module HIR/MIR/`mir_verify_module`/LLVM lowering `"hir=0 mir=0 mirv=0 llvm=0 void=0"` with `rt_strcat_tagged`). Note: native Stage2 execution of `unicode_scalar_char_native.spl` was not run in the `--mode=interpreter` seed environment (`native-build` disabled). `bug_db.sdn` left untouched to preserve `.sdn` CRC32 seals.

## 2026-12-22 verification (linux_x86_64)

Returned to open. Val c: char = mk(1).unwrap() on Result<char, text> now builds, but the value is wrong at run time: interpolating c prints char= with nothing after it, c == 'A' ends in SIGSEGV (exit 139), and match Ok(c) also prints an empty value. A plain char local prints A. The Char arm of lower_result_unwrap_core is in the compiler source used, so this is a remaining payload decode defect.

Compiler source `3197bf1c1ab590d5eab8c6421a7bed2d05eb3b73`; details in `doc/08_tracking/evidence/rel100_bug_verify_2026-12-22.md`.

## 2026-12-29 verification and closure (linux_x86_64)

Closed as fixed. Commit `88ee3b8aa9` (2026-12-26) landed ADR-005 native `char` representation (`MirTypeKind.Char` unboxed `i32` / boxed `RT_CHAR` `TAG_SPECIAL`) across MIR lowering and runtime text conversion, and is compiled into the Stage-2 native compiler (`de200d5e0bd1efb3d1fc730e710e35bc090655a4`, sha256 `9ef49f3ad0dfdead886a8eb68e6da45e0ec177fb14d6b40b4d779c48d5268bcf`).

Live Stage-2 LLVM AOT verified `test/fixtures/repro/verify_sweep2/b04_char.spl` (`PASS char-unwrap`, `PASS u8-to-i64`, exit 0) and every scenario from the 2026-12-22 reopen note (`val c: char = mk(1).unwrap()`, `"{c}"`, `c == 'A'`, `'A' == c`, `match Ok(ch)`, `match Err(e)`, untyped unwrap, `unwrap_or`, `??`, `?`, `Result<char, text>` interpolation, `Result<char?, text>`, `unwrap_err`, non-ASCII scalars, enum round-trip, generic `wrap<T>`). Specs: `test/01_unit/compiler/50.mir/result_char_unwrap_repro_spec.spl` (1/1 PASS), `test/01_unit/compiler/50.mir/result_char_unwrap_prevention_spec.spl` (1/1 PASS), `test/01_unit/compiler/mir/result_char_unwrap_lowering_spec.spl` (1/1 PASS), `test/01_unit/compiler/frontend/unicode_scalar_char_spec.spl` (1/1 PASS). Details in `doc/08_tracking/evidence/wave5f13a_result_char_and_interp_width_2026-12-29.md`.
