# Bare unary line after a complete statement silently continues it

- **ID:** `bare_unary_line_continuation_silent_wrong_value_2026-12-12`
- **Severity:** P2
- **Status:** open (call sites fixed; the parser change below is still to do)
- **Found by:** PR #16486 (`native_build_bootstrap_exits0_without_output_binary_2026-12-12`)

## Symptom

Owner decision 2026-11-29 says a line that starts with an operator, at the same
indent as the previous line, continues the previous line. A bare unary line
such as `-1`, `-x`, `-(1 << 60)` or `&self.f` is lexed as a binary operator and
glued onto the line above it. No diagnostic is emitted:

- `if b >= 97 and b <= 102: return b - 87` then `-1` parses as
  `return b - 87 - 1`. So `hex('a')` returns 9 instead of 10, and a non-hex
  byte falls through to a nil return instead of -1. Measured on the seed:
  `url_decode_utf8("%6a")` returned `"i"` instead of `"j"`.
- A docstring followed by `-(1 << 60)` parses as `"""doc""" - (1 << 60)` and
  fails at run time with `semantic: type mismatch: cannot convert string to int`
  (`min_immediate_int()`).
- `restore(...)` then `-1` became `restore(...) - 1` in the native-build exit
  path (PR #16486).
- `val _c = cancel(lease)` then `-3` becomes `val _c = cancel(lease) - 3`, and
  the function's value is lost.

## Decision (Fable, D-cont, option 3 narrowed)

Both front ends must report a **hard parse error** in this case: a same-indent
line that starts with a unary-capable operator **directly attached** to its
operand (`-1`, `-x`, `+x`, `*p`, `&x`), after a token that can end an
expression. Suggested message: `ambiguous: write 'return -1' for a new
statement or '- 1' to continue`. A **spaced** operator (`- 1`, `+ x`) still
continues the previous line, as the 2026-11-29 rule says.

## Fixed here (call sites)

Each site got an explicit `return`. Found by an awk scan of all tracked `.spl`
files: a same-indent bare-unary line after a non-operator-terminated line,
an inline `if …: return X`, or a docstring, with comment lines skipped.

| site | before | after |
|---|---|---|
| `src/lib/nogc_sync_mut/web_framework/form_parser.spl:265` (`_fp_hex_val`) | 'a'..'f' gave 9..14, non-hex gave nil | 10..15, -1 |
| `src/lib/nogc_sync_mut/http_server/types.spl:470` (`_http_types_hex_nibble`) | same hex shape | fixed |
| `src/lib/gc_async_mut/gpu/browser_engine/script/dom_api.spl:647` (`_hex_val_byte`) | same hex shape | fixed |
| `src/lib/nogc_sync_mut/http_client/github_artifact_endpoint_v1.spl:105` | same hex shape | fixed |
| `src/compiler/80.driver/driver_build/unit_offload_classifier_v1.spl:228` | 'A'..'F' off by one, other bytes nil | fixed |
| `src/lib/nogc_sync_mut/io/darwin_seatbelt_contain_owner_v1.spl:272` | `0 - raw_code - 1`, -1/-2 gave nil | fixed |
| `src/lib/nogc_sync_mut/sosix/contain_canary_probe_linux.spl:44` | live pid gave `pid - 1`, dead gave nil | fixed |
| `src/lib/nogc_sync_mut/spipe/domain_readers.spl:345` | blake3 gave 63, unknown gave nil | fixed |
| `src/lib/common/processing/db_existence_join_u32_word_abi.spl:121` | phase 6 gave 1, others nil | fixed |
| `src/lib/{nogc_sync_mut,gc_async_mut,nogc_async_mut}/runtime_value.spl:520` (`min_immediate_int`) | "cannot convert string to int" | `-(1 << 60)` |
| `src/os/kernel/net/tls_shim.spl:496,504,517,556,564,572` | docstring `- 1` error | -1 |
| `src/os/kernel/net/driver_shim.spl:179` | docstring `- 1` error | -1 |
| `src/compiler_rust/lib/std/src/core_nogc/bump.spl:232` | docstring `& self.checkpoint` | `return &self.checkpoint` |
| `examples/09_embedded/simpleos_nvme_fw/fw_rv32/nand_slot_drift_check.spl:80` | last slot off by one | fixed |
| `scripts/check/check-office-cli-tui-ui-access.spl:93` | match gave `expected - 1` | fixed |
| `test/01_unit/lib/nogc_sync_mut/sosix/linux_containment_v1_spec.spl:58` | `val _c = … - 3` | `return -3` |
| `test/02_integration/compiler/native_backend_e2e_spec.spl:81` | riscv64 gave 242 | fixed |
| `test/02_integration/compiler/sffi_hir_call_rows_spec.spl:62` | `fail(…) - 1` | fixed |
| `test/05_perf/text/sfnt_parse_rss_spec.spl:40` | '9' gave 8 | fixed |

Red to green specs:
- `test/01_unit/lib/nogc_sync_mut/web_framework/form_parser_hex_nibble_spec.spl`
  (red: `expected i to equal j`)
- `test/01_unit/lib/nogc_sync_mut/runtime_value/immediate_int_bounds_spec.spl`
  (red: `cannot convert string to int`)

Left alone on purpose:
- `test/01_unit/compiler/if_chain_arm_value_spec.spl:31,70` and
  `test/01_unit/statement_leading_sign_operator_spec.spl:29` pin the current
  continuation behaviour (`15` / `-1` == 14). They must flip to the new parse
  error when the parser change lands.
- `src/app/cli/main_cli_migration.spl:23,32,43,51` uses `-g name = …` flag
  syntax inside a `cli` block. The new diagnostic must not fire on that DSL.
- `test/fixtures/repro/verify_sweep/b3_multi.spl:4` is a dict-literal key `-1:`.

## Remaining parser work (needs a seed redeploy)

1. Pure-Simple lexer: `src/compiler/10.frontend/core/lexer_struct.spl:462`
   `line_starts_binary_op` (caller at :514). When the operator is unary-capable
   and directly attached to its operand, and the previous token can end an
   expression, emit the hard error instead of continuing.
2. Rust seed: `src/compiler_rust/parser/src/expressions/binary.rs:47`
   `parse_binary_multi!`, the leading-continuation arm through
   `peek_through_newlines_and_indents`. Same rule. `*`/`&` also need the
   deref/borrow parse sites.
3. Flip `src/compiler_rust/parser/src/multiline_shapes_test.rs:167-168`, which
   pins unspaced `*p = v` after an expression line as `g(1) * p`. Under the
   new rule that case is the parse error.
4. Run a census with the new diagnostic over `src/`, `test/`, `examples/`,
   `scripts/` and `tools/`. Fix whatever the awk scan above missed.

## Other follow-ups (Fable)

- Bool arithmetic (`true - 1`) should be a type error. Today it type-checks,
  which hides this class of bug when the glued left side is a bool.
- In the native-build worker path (`src/app/cli/native_build_main.spl`,
  `run_native_build_worker` at :3913, about lines 4211-4220), use the same output-exists check through the restore function
  with `file_is_regular_no_follow`, instead of a separate check.

## 2026-12-30: the two parsers differ after a block value

After `val at = if e > 0:` / `4` / `else:` / `5`, a line at the column of `val`
(run with the seed, `e = 1`; self-hosted checked by statement count):

| line | seed | self-hosted |
|---|---|---|
| `-1`, `- 1` | joined, `at` is 3 | new statement, `at` is 4 |
| `+ 1` | joined, 5 | new statement, 4 |
| `* 2`, `& 1`, `[0]`, `..9` | joined | new statement |
| `== 4`, `< 9`, `and true`, `as i64`, `\|> f` | joined | parse error |

The self-hosted reading follows the rule that a dedent to the statement's own
column begins a new statement. The seed is not changed.
No `.spl` file in the checkout (57,030 scanned) has a line starting with a sign
after a block value, so nothing of ours depends on the difference today.
