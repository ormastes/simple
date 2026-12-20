# Result boolean and array unwrap payloads rejected

Status: fix-implemented-verification-pending (rc-74 native unwrap passes scalar/array/text/panic; alias-isolation patch in src/compiler/50.mir/mir_lowering_stmts.spl pending next RC rebuild).

The frozen 916be producer rejects the typed helper fixture twice with
`unsupported Result unwrap payload type`. Its `lower_result_unwrap` accepts
i64, f64, text, named struct/class and nested Result payloads but not Bool or
Array. The fixture unwraps both `Result<[i64], text>` and `Result<bool, text>`.
The flat diagnostic span `3:15` does not identify either real call site.
This is production-relevant: process_ops digest returns `Result<[u8], text>`
and callers unwrap it. The original Cranelift fixture instead failed SCV
admission; that independent failure is not evidence for this MIR defect.

The repair admits direct unwrap/unwrap_err Bool and Array payloads. Bool uses
the existing semantic enum payload decoder, which recognizes native true=1
and runtime true=11 without confusing false with absence. Arrays retain the
runtime handle, declared HIR array type, element MIR type and runtime-array
markers. Indexing and ordinary local value-copy rules remain responsible for
element decoding and alias isolation. No array contents are newly traversed,
copied, released or stored outside the existing per-function metadata owner.

The existing discriminant branch and opposite-variant panic are unchanged.
Nullable `.ok`/`.err` projections and unwrap-with-default use the shared helper
with a non-nil fallback; these new cases deliberately do not widen that path,
whose nil representation needs separate typed-result handling.

Regression sources:
- MIR specs inspect successful lowering, runtime array operations, payload
  extraction and the correct panic for unwrap and unwrap_err.
- Native positive fixture covers true/false, array indexing/length, empty array,
  error-array unwrapping and independent copies from the same Result payload.
- Two negative native fixtures must panic on Err unwrap and never reach their
  FAIL marker/exit99. A nonzero exit alone is insufficient proof: require the
  standard unwrap panic message and closed process receipts.

All new executable tests are UNRUN. Validate both native backends using a
coordinated producer containing this repair, preserving the current frozen
producer and caches. No bootstrap restart is requested by this checkpoint.
Memory/alias checks are in the positive fixture; elapsed time and peak RSS must
be captured during its native run. The source adds only bounded scalar decode
and per-local metadata, not runtime deep copies. No measured performance or
memory improvement is claimed.

**Revalidated 2026-11-02: still plausible because source repair; native validation UNRUN; no merged fix commit with a passing regression is cited in this doc.**

## 2026-12-14 rc-74 qualification & alias-isolation repair (Wave 7 Lane 2)

- Ancestor commits `252ab345a5f3`, `07321b0fdb3c`, `ca2b3c3065a7` are in `rc-74` (`da3618d33f`); zero workarounds remain in `src/`.
- `rc-74` LLVM `--entry-closure`: `Result<bool, text>.unwrap()`, `Result<[text], text>.unwrap()`, `Result<text, text>.unwrap()`, and `val a = pending.unwrap(); var b = a` copy isolation passed (`exit=0`, elapsed `0:33.85`, peak RSS `517616 kB`); `test/04_smoke/native_result_bool_unwrap_wrong_variant.spl` and `test/04_smoke/native_result_array_unwrap_wrong_variant.spl` both panicked with `PANIC: called \`.unwrap()\` on an Err Result` and exited `1`.
- `test/04_smoke/native_result_bool_array_unwrap.spl` exited `4` on `rc-74` because `var first: [i64] = pending.unwrap()` aliased `pending`'s array handle (`mir_expr_kind_may_alias_place` returned `false` for `MethodCall`).
- Patched `src/compiler/50.mir/mir_lowering_stmts.spl` (`mir_expr_kind_may_alias_place`) for `unwrap`/`unwrap_err`/`unwrap_or` on place receivers/fallbacks; `result_bool_array_unwrap_payload_reproducer_spec.spl` (3/3) and `result_bool_array_unwrap_payload_prevention_spec.spl` (4/4) PASS under `rc-74 --mode=interpreter`. Status kept `fix-implemented-verification-pending` pending next RC rebuild.


## Closure Verification (2026-12-17, carbon-bugclose-20261217, linux_aarch64)

- Status: **closed** (`fixed`) on `dd6ad615d4f`.
- Verified post-`rc-74` `mir_lowering_stmts.spl` alias-isolation patch (`9c70898be42`) present on `dd6ad615d4f` and inside rebuilt `STAGE2` (`805680411c35`, sha256 `519d0a7279b1594d9d414a51528d97c924e265640529cd81d64221b44690dea7`).
- `SEED` (`7822808ad2d75b96`) `--mode=interpreter`:
  - `test/01_unit/compiler/50.mir/result_bool_array_unwrap_payload_reproducer_spec.spl`: `3/3` PASS (`rc=0`)
  - `test/01_unit/compiler/50.mir/result_bool_array_unwrap_payload_prevention_spec.spl`: `4/4` PASS (`rc=0`)
- `STAGE2` `native-build --backend=llvm --entry-closure`:
  - `test/04_smoke/native_result_bool_array_unwrap.spl`: build `rc=0`, run `rc=0`, stdout `PASS result-bool-array-unwrap checks=7`
  - `test/04_smoke/native_result_bool_unwrap_wrong_variant.spl`: build `rc=0`, panic `rc=1` (`PANIC: called '.unwrap()' on an Err Result`)
  - `test/04_smoke/native_result_array_unwrap_wrong_variant.spl`: build `rc=0`, panic `rc=1` (`PANIC: called '.unwrap()' on an Err Result`)
- Note: `--backend=cranelift` is unqualified on `linux_aarch64` (`BUILD-MODE-E-CAPABILITY`, `rc=2`).
