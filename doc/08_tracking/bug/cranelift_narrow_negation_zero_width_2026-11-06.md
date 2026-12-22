# Cranelift: unary minus on i8/i16/i32 emits a narrow zero against an I64 lane value (2026-11-06)

**Status:** closed.

Run 11 (base `e4c8830efc7`, Stage 2 sha256 `7daae128...`) row `compiler_cli_build` failed codegen in
`app.office.sheets.data_ops._compare_row_cells` and `app.office.sheets.query._row_key_compare`:

    inst454 (v351 = isub.i32 v350, v349  ; v350 = 0): arg 1 (v349) has type i64, expected i32

Both negate an `i32` comparison result (`-cmp`).

## Cause

`cl_translate_unaryop` (`src/compiler/70.backend/backend/cranelift_codegen_adapter.spl`, `Neg`
integer arm) created the zero with `mir_type_to_cl(operand_type)` (I32 for an `i32` operand),
while this backend keeps every integer SSA value as I64. `isub.i32 0, <i64>` fails the verifier.

## Fix

The zero is I64. For a signed narrow operand (I8/I16/I32) the I64 difference is reduced to the
declared width and sign-extended back, so negating the minimum wraps at that width
(`-(-2^31) == -2^31`). Unsigned narrow results are still canonicalized by the existing
`cl_canonicalize_unsigned_narrow` at the call site.

## Evidence

Fixture `test/fixtures/compiler/cranelift_narrow_negation/negate_narrow.spl`, phase-C argv
(`native-build <entry> --backend=cranelift --low-memory`, `SIMPLE_FILE_WORKERS=0 SIMPLE_BOOTSTRAP=1`, 16G cgroup):
- red, run-11 Stage 2: `isub.i32`/`isub.i16 0, v ... arg 1 has type i64`, exit 1.
- green, Stage 2 rebuilt by the seed from this change (sha256 `a76e87bb...`): builds and prints
  `-1 1 -1 -2147483648 7 -128 -32768 -300`, all as expected.
- same rebuilt Stage 2: entries `data_ops.spl` and `query.spl` pass codegen (stop only at the link, no `main`).

Same defect class as draft PR #7256 (`cranelift_signed_negation_uniform_i64_2026-11-06`, another
session, not landed); this change is self-contained and does not depend on it.

## Related open bug (review finding)

`cranelift_signed_narrow_binop_no_wrap_2026-11-06` (P3, open): the BinOp call site canonicalizes
only unsigned narrow results, so a signed i32 `add`/`sub`/`mul` overflow is not sign-wrapped.
After this fix `-x` wraps at the declared width while `0 - x` does not. Not a bootstrap blocker.

## Signed BinOp candidate (2026-11-07)

`cranelift_signed_narrow_binop_no_wrap_2026-11-06` now has a source candidate;
native qualification remains pending. The ordinary `BinOp` arm previously
applied only `cl_canonicalize_unsigned_narrow` after its I64 arithmetic. Signed
I8/I16/I32 results therefore retained overflow bits, exposed by widening casts
that are no-ops in this backend.

The candidate extracts the existing signed unary-negation normalization into
`cl_canonicalize_signed_narrow` and also applies it to ordinary BinOp results:
reduce to the declared width, then sign-extend to I64. Unsigned normalization
is unchanged. Exact signed narrow destination matching leaves float, pointer,
Bool and 64-bit destinations unchanged. `CheckedBinOp` is separate and unchanged;
this candidate does not claim checked-overflow support.

New fixture `test/fixtures/compiler/cranelift_narrow_binop/wrap_signed.spl`
contains 15 authored checks: add/sub/mul overflow for all three signed widths,
minimum negation via subtraction, nonoverflow negative arithmetic, unsigned
wrap/sign distinction, floating arithmetic and a wide-integer control.
Each arithmetic helper widens the expression directly with `.to_i64()`.
An annotated narrow `let` is deliberately absent: `mir_lowering_stmts.spl`
emits an additional narrowing cast for that form, potentially masking the
missing BinOp normalization. The existing CRC32 unsigned-width regression
likewise observes arithmetic results through widening, not a narrowing let.
No compiler build or runtime test was run for this candidate.

Required qualification: a self-hosted producer containing the candidate must
native-build the fixture with `--backend=cranelift`, execute the emitted binary,
and observe exit 0 plus `PASS signed narrow binop checks=15`. Replay the existing
`cranelift_narrow_negation/negate_narrow.spl` fixture because unary normalization
now shares the helper. Preserve producer identity, compile log and executable
output. Source inspection and whitespace checks alone are not a runtime PASS.

## Verification 2026-12-14 (w6-lane2, `simple-bootstrap-1.0.0-rc.74-linux-aarch64`)

- Pinned RC binary digest: `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`, ancestor commit: `da3618d33f3e1bd44482cfab9abe8398bf0c1505`.
- Fix commit `e4c8830efc` verified ancestor of `da3618d33f`. Zero `@workaround` / `# WORKAROUND` markers remain for this bug in `src/`.
- `native-build --entry-closure --backend cranelift` on `test/fixtures/compiler/cranelift_narrow_negation/negate_narrow.spl`: FAIL (`exit=1`, `86.79s`, peak RSS `612852` kB) — `worker exit status -134; runtime NAMED TRAP 'spl_cranelift_new_aot_module_config_v2' fired` (producer trap stub).
- `native-build --entry-closure --backend cranelift` on `test/fixtures/compiler/cranelift_narrow_binop/wrap_signed.spl`: FAIL (`exit=1`, `31.11s`, peak RSS `297940` kB) — same `spl_cranelift_new_aot_module_config_v2` producer trap stub.
- Control `native-build --entry-closure --backend llvm` on `test/fixtures/compiler/cranelift_narrow_negation/negate_narrow.spl`: PASS (build `exit=0`, `36.51s`, peak RSS `314944` kB; run `exit=0`, `0.00s`, peak RSS `1092` kB, stdout `-1`, `1`, `-1`, `-2147483648`, `7`, `-128`, `-32768`, `-300`).
- Status remains `fix-implemented-verification-pending` (`verification_pending`) because the required native `--backend cranelift` checks cannot execute on `rc-74`.
- 2026-12-15 (Wave 10 Lane 2): Authored 2nd distinct integration prevention spec `test/02_integration/compiler/backend/cranelift_narrow_negation_spec.spl` alongside `cranelift_narrow_cast_spec.spl`; queued in `p4_manifest.json` for rebuilt pure-Simple `P4` producer (`--backend cranelift`).

## Verification 2026-12-22 (wave3-lane5, `rc-1.0.0-rc.78` `linux-aarch64`)

- **Status:** closed (fixed).
- **Evidence:** [vp_close_wave3_lane5_2026-12-22.md](../evidence/vp_close_wave3_lane5_2026-12-22.md)
- Disassembly of `rc.78` `bin/simple-runtime` (SHA-256 `737153014fed8853d82bcb003a9786ddc26317362cd1adb2531edc4f75829a08`) confirms `spl_cranelift_new_aot_module_config_v2` links the real Rust Cranelift AOT bridge (`simple_compiler::codegen::cranelift_sffi::strict_abi_text` + `target_lexicon`), not `src/runtime/runtime_cranelift_bridge_stub.c`.
- `compile test/fixtures/compiler/cranelift_narrow_negation/negate_narrow.spl --format=native --backend=cranelift`: `COMPILE_RC=0`, `RUN_RC=0`, stdout `-1`, `1`, `-1`, `-2147483648`, `7`, `-128`, `-32768`, `-300`. Emitted ARM64 disassembly for `negate_i8`/`negate_i16`/`negate_i32` shows `mov x4, #0; sub x4, x4, x0; sxt{b,h,w} x0, w4; ret`.
- Prevention spec `test/01_unit/compiler/70.backend/cranelift_narrow_negation_prevention_spec.spl`: 2/2 PASS (`--mode=interpreter`, seed SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`). Zero `@workaround` markers.
- **Follow-up finding (separate bug `cranelift_signed_narrow_binop_no_wrap_2026-11-06`):** `test/fixtures/compiler/cranelift_narrow_binop/wrap_signed.spl` exits `1` on `rc.78` Cranelift (`add8(127, 1)` returns `128`, not `-128`).
