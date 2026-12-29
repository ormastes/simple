# Wave 5F-13a Live Verification Evidence (2026-12-29)

Host: `linux_x86_64`
Base `origin/release/1.0.0`: `1b92b958896516f2631107d4a3af10c527f66a75`
Stage-1 native compiler (`TIP_BIN`, `/home/yoon/dev/wt-tip-stage1-file-obj/build/bootstrap/stage1/simple`, pure seed-native `file -> obj`, no `stage2-provenance.receipt` — `stage1`, not `stage2`): source `de200d5e0bd1efb3d1fc730e710e35bc090655a4`, sha256 `9ef49f3ad0dfdead886a8eb68e6da45e0ec177fb14d6b40b4d779c48d5268bcf`
Fresh Rust seed (`SEED`): sha256 `bb5668539aaa64c751060858f82138a55f6cb5c2dfca253e6be86461ea6ed395`

## 1. `BUG-NATIVE-RESULT-CHAR-UNWRAP-20261017` (closed, fixed)

### Root cause and resolution lineage
- The 2026-12-22 reopen occurred on a pre-ADR-005 Stage-2 build (`3197bf1c1ab5`) where `char` was conflated with text handles (`native_char_value_is_text_handle_2026-12-23`), causing `val c: char = mk(1).unwrap()` to interpolate as empty, `c == 'A'` to fail with SIGSEGV (exit 139), and `match Ok(c)` to print empty.
- Commit `88ee3b8aa9` (2026-12-26) landed ADR-005 native `char` representation (`MirTypeKind.Char` unboxed `i32` code point / boxed `RT_CHAR` `TAG_SPECIAL` across `method_calls_option_result_v1.spl`, `expr_runtime_decode_v1.spl`, `expr_equality_and_boxing_v1.spl`, `expr_string_interp_v1.spl`, `enum_constructor_payload.spl`, and `src/runtime/runtime_native.c`), which is compiled into `TIP_BIN` (`de200d5e0bd1efb3d1fc730e710e35bc090655a4`).

### Live `TIP_BIN` Stage-1 LLVM AOT verification
- `TIP_BIN native-build --entry test/fixtures/repro/verify_sweep2/b04_char.spl --entry-closure --backend llvm`: built exit 0, ran exit 0, printed `PASS char-unwrap` and `PASS u8-to-i64`.
- `TIP_BIN native-build --entry build/tmp_probes/probe_result_char_core.spl --entry-closure --backend llvm` (every scenario from the 2026-12-22 reopen note plus prevention matrix): built exit 0, ran exit 0 with zero SIGSEGV:
  - `val c: char = mk(1).unwrap()` -> `interp=A`, `c == 'A'` (`true`), `'A' == c` (`true`), `c != 'A'` (`false`), `c != 'B'` (`true`), `c < 'B'` (`true`), `c as i64` (`65`), `c.ord()` (`65`), `c.to_text()` (`A`).
  - Untyped `val cu = mk(1).unwrap()` -> `A`, `cu == 'A'` (`true`), `65`.
  - Direct `mk(1).unwrap()` interpolation and `== 'A'` -> `A`, `true`.
  - `match mk(1): case Ok(ch):` -> `A`, `ch == 'A'` (`true`), `65`; `match mk(0): case Err(e):` -> `bad`.
  - `unwrap_or`, `??`, `?`, `"{mk(1)}|{mk(0)}"` (`Result::Ok(A)|Result::Err(bad)`), `Result<char?, text>.unwrap()`, `Result<i64, char>.unwrap_err()`, `unicode_scalar_to_char` (`A`, `é` 233, `한` 54620, `😀` 128512, NUL 0, surrogate Err), `CharLit(char)` enum round-trip, and generic `wrap<T>` -> all passed.

### Automated spec results
- `test/01_unit/compiler/50.mir/result_char_unwrap_repro_spec.spl`: 1/1 PASS (native LLVM IR + C runtime with `M_PERTURB`).
- `test/01_unit/compiler/50.mir/result_char_unwrap_prevention_spec.spl`: 1/1 PASS (native LLVM IR + C runtime with `M_PERTURB`).
- `test/01_unit/compiler/mir/result_char_unwrap_lowering_spec.spl`: 1/1 PASS.
- `test/01_unit/compiler/frontend/unicode_scalar_char_spec.spl`: 1/1 PASS.

## 2. `native_interpolation_width_hole_prints_as_written_2026-12-26` (closed, fixed)

### Root cause and resolution lineage
- Owner decision (2026-12-22, tracked in `python_style_format_specs_literal_on_self_hosted_2026-12-23`, closed 2026-12-29): `{x:?}` is Simple's only interpolation format specifier; Python-style width/alignment/padding/precision specs (`{a:>16}`, `{s:<6}`, `{s:^6}`, `{n:05}`, `{x:.2f}`, ...) are not Simple syntax and are kept literal while emitting `W-STR-BRACE-001` naming `std.common.format` (`format_right`, `format_left`, `format_zero_pad`, ...).
- The 2026-12-26 report observed the seed interpreter padding `[{a:>16}]` to `[   Result::Ok(7)]` on a pre-2026-12-23 `bin/local/simple` seed binary. Both the Rust seed (`src/compiler_rust/parser/src/expressions/primary/literals.rs`, 2026-12-23) and the self-hosted frontend (`src/compiler/10.frontend/core/string_interpolation_expand.spl`, 2026-12-27 Wave 4E `07127fe7fd`, compiled into `TIP_BIN` `de200d5e0bd1efb3d1fc730e710e35bc090655a4`) now enforce the exact same single rule.
- Separate tracking note: promoting `W-STR-BRACE-001` from warning to hard compile error remains tracked under `string_interp_malformed_brace_warning_to_error_2026-11-09` (corpus codemod prerequisite).

### Live 4-lane parity verification
All four execution lanes produced identical warnings (`W-STR-BRACE-001` naming `std.common.format`) and identical stdout:
- Fresh `SEED --mode=interpreter` on `test/fixtures/compiler/result_interp/report.spl`: emitted `W-STR-BRACE-001` for `{a:>16}`, printed `width: [{a:>16}]`, exit 0.
- Fresh `SEED --mode=jit` on width/alignment probe: emitted `W-STR-BRACE-001` for `{s:>6}`, `{s:<6}`, `{s:^6}`, `{n:05}`, `{a:>16}`, printed all five literally, exit 0.
- `TIP_BIN` Stage-1 interpreter on width/alignment probe: emitted `warning[W-STR-BRACE-001]` naming `std.common.format`, printed all five literally, exit 0.
- `TIP_BIN` Stage-1 LLVM AOT (`native-build --backend llvm`) on `test/fixtures/compiler/result_interp/report.spl` and `probe_rev_and_fmt.spl`: emitted `warning[W-STR-BRACE-001]` naming `std.common.format`, printed `width: [{a:>16}]`, and rendered explicit `std.common.format` calls (`format_right("{a}", 16)` -> `[   Result::Ok(7)]`, `format_right("hi", 6)` -> `[    hi]`, `format_left("hi", 6)` -> `[hi    ]`, `format_zero_pad("42", 5)` -> `[00042]`) identically to `SEED`, exit 0.

### Automated spec results
- `test/01_unit/compiler/50.mir/interp_width_hole_parity_repro_spec.spl`: 3/3 PASS.
- `test/01_unit/compiler/50.mir/interp_width_hole_parity_prevention_spec.spl`: 2/2 PASS.
- `test/01_unit/compiler/frontend/python_format_spec_warning_spec.spl`: 3/3 PASS.
- `test/01_unit/compiler/mir/result_in_interpolation_native_spec.spl`: 2/2 PASS.
