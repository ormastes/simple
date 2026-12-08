# Native single-scalar validation rejects ASCII in the character wire probe

Canonical ID: `native_text_scalar_validation_failure_2026_10_18`.
Status: wait-verify (2026-12-08 ARM64 audit; `tagged_text_value_arg_indices` fix landed in `src/compiler/50.mir/text_extern_abi.spl`, Stage-3 native isolation pending).

The genuine public native build of source `b4ac2495d01a25dbc564c6dff12621fe61c87897`
using compiler `b441c88d477950d2118edf04ddaae1eefb9b5e91942dc821836d108ba776f1ab`
compiled and linked successfully. Its executable returned 13: the expression
`text_is_valid_utf8("a") and text_codepoint_len("a") == 1` evaluated false.
The earlier empty/two-character rejection controls did not fail. Character
conversion checks occur later and were NOT reached. This does not isolate
which validation helper failed or establish an ABI root cause.

The executable SHA-256 is
`dc964eba555dd441a3141e07d4e838b4c876b11bafe8c72c6c3bd9e3cc2a8251`.
Evidence remains at `C:/dev/p4char`: `result.env`, `guard.env`, compiler logs,
retained objects and capsule receipts. The guard completed with exit 13,
quiescent process tree and peak RSS 2,283,604 KiB. Compilation also emitted
an invalid-array-handle diagnostic; the generated program's stderr was empty.
No successful character conversion or complete codec repair is claimed.

The provisional probe workaround reuses the existing pure `utf8_decode_one`
and `utf8_encode_one` owners. It accepts exactly one decoded scalar only when
re-encoding reproduces every original byte. This distinguishes malformed
sequences replaced by the decoder from a genuinely encoded U+FFFD. It does
not change the production SIMD validation API. Workaround native verification
is pending; its commit and actual result must be recorded before closure.

Intended recovery: investigate the real text/SIMD facade and native calling
convention, then require ASCII, BMP, astral, empty, multiple-scalar and invalid
UTF-8 controls through the public helpers. Restore the original probe helper
from the recovery commit only after that regression passes. Compiler/runtime
UTF-8 ownership lane is the background fix owner, currently unassigned.

## 2026-10-18: second focused native attempt

Workaround commit `6e8d05eee4817157e34b64ce6a091f3a4bf665c4` passed the
genuine native probe with the same immutable compiler. Evidence at
`C:/dev/p4char2/result.env` records compile exit 0 and run exit 0; stdout is
`CHAR_WIRE_ASCII_VALID=true` followed by `CHAR_WIRE_SCALAR_CAST_PASS`.
Executable SHA-256:
`89c5d579e40e5b43b40dac6fbd9597a911a3301fd1e51017e9813fa7121c0973`.
The guard records peak RSS 2,540,840 KiB and a complete, quiescent process tree.
This qualifies the pure validator plus typed scalar conversion and enum
extraction for the fixture cases. It does not resolve the original public
validation API failure, or qualify the production CharLit codec.

## 2026-11-04 triage (n88b, opus-n88b): deferred, needs stage3 isolation

Public helpers (`src/lib/common/encoding/utf8.spl:252,262`) call externs `rt_text_count_codepoints_cached`
/ `rt_text_validate_utf8` declared `-> i64` / `-> bool`, while the C owners in
`src/runtime/runtime_simd_utf8.c:653,680` return raw `int64_t` (1/0, count). Hypothesis, UNPROVEN:
the native extern return convention (`bool` vs raw int64, tagged vs raw count) mismatches, making
`text_is_valid_utf8("a") and text_codepoint_len("a") == 1` false. Isolate under stage3 by printing each
helper separately for "a"; the seed interpreter does not exercise the native extern ABI. Status stays open.


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Concur with the 2026-11-04 disposition: the extern-return-convention hypothesis
(`bool`/tagged vs raw int64 for `rt_text_validate_utf8` /
`rt_text_count_codepoints_cached`) needs stage3 native isolation to prove; the
seed interpreter does not exercise the native extern ABI, and this lane has no
admitted self-hosted native compiler. No in-lane change.

## WA Src Lane 4 Audit (2026-11-26)
- `src/compiler/50.mir/text_extern_abi.spl` fixes `tagged_text_value_arg_indices` for `rt_text_validate_utf8` / `rt_text_count_codepoints_cached` (`test/01_unit/compiler/mir/text_scalar_validation_tagged_abi_spec.spl`).
- `hc_char_bytes_valid(bytes: [i64]) -> bool` in `src/compiler/20.hir/hir_codec_support.spl` validates `[i64]` byte slices rather than `text` (`utf8_decode_one` / `utf8_encode_one` contract exercised by `hir_codec_char_spec.spl` and `char_wire_codec/main.spl`, and `simd.rs` in the seed interpreter unconditionally returns `true` for `rt_text_validate_utf8`). Therefore the stale `# @workaround bug=native_text_scalar_validation_failure_2026_10_18 ...` tag on `hc_char_bytes_valid` was retired while preserving the pure `[i64]` implementation and design comment.
- `test/fixtures/repro/compiler/char_wire_scalar_cast/main.spl` keeps its `# @workaround` repro probe tag pending Stage 3 native isolation.

## WA-W2-3 Fixtures Audit (2026-11-26)
- **Classification:** `ROOT-FIXED+STAGE2-GATED` for `test/fixtures/repro/compiler/char_wire_scalar_cast/main.spl:8`.
- Confirmed `tagged_text_value_arg_indices` (`src/compiler/50.mir/text_extern_abi.spl`) routes `rt_text_validate_utf8` and `rt_text_count_codepoints_cached` cleanly (`hir=0 mir=0 llvm=0 void=0`).
- Kept `test/fixtures/repro/compiler/char_wire_scalar_cast/main.spl` and its `# @workaround` tag intact, 100% consistent with Wave 1 PR `#11791` (`be176d9d3b4`) and `test/01_unit/compiler/wa_src_lane4_workaround_audit_spec.spl:85-86`.

## ARM64 Linux Verification (2026-12-08)

- `test/01_unit/compiler/mir/text_scalar_validation_tagged_abi_spec.spl` (`--mode=interpreter`): `4 total, 4 passed, 0 failed` (`outcome=OK`).
- `test/01_unit/compiler/wa_src_lane4_workaround_audit_spec.spl` (`--mode=interpreter`): `5 total, 4 passed, 1 failed` (`char_wire_scalar_cast` `# @workaround` check present; 1 failure in unrelated WA-S4 item).
- Status `wait-verify`: Stage-3 native isolation of `test/fixtures/repro/compiler/char_wire_scalar_cast/main.spl` remains pending.
