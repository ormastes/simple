# W2 Rust-Seed Parser & CLI P2 Evidence Receipt (2026-12-27)

**Lane:** `W2-SEED-PARSER-CLI-P2`
**Host:** Linux x86_64
**Base branch / SHA:** `origin/release/1.0.0` at `39a27eacf5`
**Work branch:** `work/rel100-w2-seed-parser-cli-p2-20261227`
**Tracker discipline:** Single-writer rule preserved (`doc/08_tracking/bug/bug_db.sdn` and `doc/08_tracking/bug/db/*.sdn` untouched).

---

## Summary & Recommended Dispositions

| Bug ID | Root Cause | Fix | Recommended Disposition |
|--------|------------|-----|-------------------------|
| `seed_restriction_option_equals_form_value_not_parsed_2026-12-24` | `parse_sandbox_config` matched restriction flags with raw `starts_with` (enabling empty sandbox on `--opt=val` and falsely matching `--memory-limit-bytes`) and only parsed 2-arg form; `filter_internal_flags` did not strip `--opt=val`. | Exact match (`--opt` or `--opt=val`) + unified value parsing in `cli/sandbox.rs`; strip sandbox `--opt=val` in `filter_internal_flags` (`arg_parsing.rs`) while preserving longer names. | **CLOSE** |
| `seed_one_line_elif_skip_read_as_a_name_2026-12-25` | Statement-position `parse_if` delegated `elif`/`else if` after an inline expression body (`if a: print(1)`) to `parse_if_expr()`, which only accepted `return`/`break`/`continue` and fell through to `Expr::Identifier("skip")`. | Added `parse_if_expr_in_stmt()` (`allow_skip_stmt = true`) for statement-position `elif`/`else if` continuations while keeping expression-position `parse_if_expr()` (`allow_skip_stmt = false`) refusing unbound `skip` as a statement (`val x = if a: 1 else: skip`). | **CLOSE** |
| `seed_reads_coalesce_with_other_precedence_2026-12-25` | Rust seed parsed `??` in `postfix.rs` calling `parse_pipe` on RHS (diverging on comparisons, shifts, `in`/`not in`/`is`, `and`/`or`/`|>`, arithmetic, bit ops, ranges, `*p`, and missing left-operator refusal). `std.common.parser` (`src/lib/common/parser/parser_expr.spl`) also placed `??` below `or`. | Moved `??` to `parse_coalesce` in `binary.rs` (right-associative, between `parse_shift` and `parse_range`), added `parse_not` above `parse_equality`, tracked grouping paren spans (`last_paren_span`) to refuse unparenthesized operator expressions on LHS except `*p`, and aligned `src/lib/common/parser/parser_expr.spl` (plus bumped/resealed `simple_common` to `3.61.1`). | **CLOSE** |

---

## Bug 1: `seed_restriction_option_equals_form_value_not_parsed_2026-12-24`

### Findings & Fix
- **Files modified:**
  - `src/compiler_rust/driver/src/cli/sandbox.rs`: replaced raw `starts_with("--<opt>")` detection with exact-boundary `is_sandbox_flag` (`arg == flag || arg.starts_with("<flag>=")`) and `split_sandbox_value_option` so both `--opt value` and `--opt=value` parse into `SandboxConfig`, extended `parse_memory_size` to accept `K`/`KB`/`M`/`MB`/`G`/`GB`, and ensured longer option names (`--memory-limit-bytes`, `--read-only-mode`, `--time-limit-ms`, etc.) return `None`.
  - `src/compiler_rust/driver/src/cli/commands/arg_parsing.rs`: added `is_sandbox_equals_flag` to `filter_internal_flags` so `--<sandbox-opt>=<val>` does not leak into user program args while longer names like `--memory-limit-bytes` pass through intact.
  - `src/compiler_rust/driver/tests/sandbox_fail_closed_tests.rs`: added compiled driver integration tests `equals_form_restriction_option_parses_and_fails_closed` and `longer_prefix_option_name_does_not_enable_sandbox`.

### Verification Evidence
- **Rust unit & integration tests:**
  - `cargo test -p simple-driver --lib cli::sandbox::tests`: `4 passed; 0 failed`
  - `cargo test -p simple-driver --lib cli::commands::arg_parsing::tests`: `9 passed; 0 failed`
  - `cargo test -p simple-driver --lib compile_options::tests`: `23 passed; 0 failed`
  - `cargo test -p simple-driver --test sandbox_fail_closed_tests`: `5 passed; 0 failed`
- **SSpec passing paths (`--mode=interpreter --no-db`, with `SIMPLE_SEED_BIN` set to rebuilt seed):**
  - `test/01_unit/compiler/seed/seed_restriction_option_equals_form_repro_spec.spl`: `executed=3 passed=3 failed=0`
  - `test/01_unit/compiler/seed/seed_restriction_option_equals_form_prevention_spec.spl`: `executed=3 passed=3 failed=0`
  - `test/01_unit/compiler/seed/seed_sandbox_setup_error_repro_spec.spl`: `executed=4 passed=4 failed=0`
  - `test/01_unit/compiler/seed/seed_sandbox_setup_error_prevention_spec.spl`: `executed=4 passed=4 failed=0`

---

## Bug 2: `seed_one_line_elif_skip_read_as_a_name_2026-12-25`

### Findings & Fix
- **Files modified:**
  - `src/compiler_rust/parser/src/expressions/helpers.rs`: split `parse_if_expr()` (`allow_skip_stmt = false`) and `parse_if_expr_in_stmt()` (`allow_skip_stmt = true`) sharing `parse_if_expr_inner(allow_skip_stmt)`. When `allow_skip_stmt && self.check(&TokenKind::Skip) && !self.skip_is_name`, both inline `elif` and inline `else` branches parse `skip` via `parse_item()` as `Expr::DoBlock(vec![Node::Skip(...)])` and reconcile deferred dedents. Expression-position `val x = if a: 1 else: skip` keeps `allow_skip_stmt = false` so unbound `skip` is not accepted as a valueless statement.
  - `src/compiler_rust/parser/src/stmt_parsing/control_flow.rs`: routed statement-position inline-expression `if` `elif` and `else if` continuations to `parse_if_expr_in_stmt()`.
  - `src/compiler_rust/parser/tests/contextual_keyword_identifiers.rs`: added `one_line_elif_skip_after_call_is_statement_when_unbound` and `one_line_elif_skip_stays_variable_when_bound_or_in_value_if_expr`.

### Verification Evidence
- **Rust unit & integration tests:**
  - `cargo test -p simple-parser --lib`: `537 passed; 0 failed`
  - `cargo test -p simple-parser --test contextual_keyword_identifiers`: `21 passed; 0 failed`
  - `cargo test -p simple-parser --test control_flow`: `0 failed` (all passed)
- **SSpec passing paths (`--mode=interpreter --no-db`, with `SIMPLE_SEED_BIN` set to rebuilt seed, covering both interpreter and strict JIT):**
  - `test/01_unit/compiler/seed/seed_one_line_elif_skip_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/compiler/seed/seed_one_line_elif_skip_prevention_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/bugs/skip_is_a_name_while_bound_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/03_system/feature/usage/parser_skip_basic_spec.spl`: `executed=10 passed=10 failed=0`

---

## Bug 3: `seed_reads_coalesce_with_other_precedence_2026-12-25`

### Findings & Fix
- **Files modified:**
  - `src/compiler_rust/parser/src/parser_impl/core.rs` & `src/compiler_rust/parser/src/expressions/primary/collections.rs`: added `last_paren_span: Option<(usize, usize)>` recording exact `(open_start, close_end)` byte offsets of grouping parentheses `(expr)` (excluding unit-suffixed groups), distinguishing `(x + a) ?? b` / `((x + a)) ?? b` from `(x) + a ?? b` / `x + (a) ?? b` / `(a) + (b) ?? c`.
  - `src/compiler_rust/parser/src/expressions/postfix.rs`: removed `TokenKind::DoubleQuestion` from `parse_postfix` and from postfix leading-newline peek (leaving `TokenKind::As`).
  - `src/compiler_rust/parser/src/expressions/binary.rs`: added `parse_not` between `parse_and` and `parse_equality` (preserving `TokenKind::Not` in `parse_unary` for operand positions), placed `parse_shift` between `parse_comparison` and `parse_coalesce`, and implemented right-associative `parse_coalesce` between `parse_shift` and `parse_range` with:
    - refusal of unparenthesized `Expr::Binary`, `Expr::Range`, and `Expr::Unary` (except `UnaryOp::Deref`, so `*p ?? b` parses as `(*p) ?? b`), using the canonical diagnostic naming both `x + (a ?? b)` and `(x + a) ?? b`;
    - preservation of leading/trailing multi-line continuations and `expr ?? return X` (`Expr::UnwrapOrReturn`);
    - non-continuation across a `Dedent` boundary (`if c:\n    a\nelse:\n    b\n?? d`).
  - `src/compiler_rust/parser/tests/coalesce_precedence.rs`: added 9 regression tests mirroring `test/01_unit/compiler/parser/coalesce_precedence_spec.spl`.
  - `src/lib/common/parser/parser_expr.spl` (Bug 3 investigation log #3): moved `parse_shift` and right-associative `parse_coalesce` to the same canonical precedence with token-slice outer-paren verification (`slice_is_outer_paren`) and identical left-operator refusal (allowing `*p ?? b`).
  - `config/build/carbon_lib_packs.sdn` + `config/build/carbon_lib_packs.xxh3_f5228d9791349bcf.csm`: bumped `simple_common` patch `3.61.0` -> `3.61.1` and resealed.

### Verification Evidence
- **Rust unit & integration tests:**
  - `cargo test -p simple-parser --lib`: `537 passed; 0 failed` (including `coalesce_diverging_fallback_test` 4/4)
  - `cargo test -p simple-parser --test coalesce_precedence`: `9 passed; 0 failed`
  - `cargo test -p simple-parser --test if_val_and_condition_refused`: `3 passed; 0 failed`
  - `cargo test -p simple-parser --test leading_comparison_continuation`: all passed
- **SSpec passing paths (`--mode=interpreter --no-db`, with `SIMPLE_SEED_BIN` set to rebuilt seed):**
  - `test/01_unit/compiler/seed/seed_coalesce_precedence_repro_spec.spl`: `executed=2 passed=2 failed=0`
  - `test/01_unit/compiler/parser/coalesce_precedence_spec.spl`: `executed=11 passed=11 failed=0`
  - `test/01_unit/lib/common/parser/common_parser_coalesce_precedence_spec.spl`: `executed=5 passed=5 failed=0`
  - `test/01_unit/lib/common/parser/common_parser_expressions_spec.spl`: `executed=11 passed=11 failed=0`
  - `test/01_unit/lib/common/parser/common_parser_number_and_not_spec.spl`: `executed=11 passed=11 failed=0`
  - `test/01_unit/compiler/10.frontend/parser_cast_coalesce_repro_spec.spl`: `executed=4 passed=4 failed=0`
  - `test/01_unit/compiler/10.frontend/parser_cast_coalesce_prevention_spec.spl`: `executed=4 passed=4 failed=0`
