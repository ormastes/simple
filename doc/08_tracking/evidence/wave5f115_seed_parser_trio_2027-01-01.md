# Wave 5f115 Seed Parser Trio Closure Evidence (2027-01-01)

- Branch: `work/fix-seed-parser-trio-wave5f115-20261231`
- Base (`origin/release/1.0.0`): `d61852c02f8d938e6e650e6c2b72d8beb455b6d9`
- Code + tests commit (`source_sha`): `728740ebc4f2b9df5af4c8ed129eff20604c36f5`
- Tightened runtime spec commit (`source_sha` for Bug 2/3 specs): `1f65fb0c7483140e6b6178347c79b58fd30ebdd7`
- Rebuilt release seed binary (`src/compiler_rust/target/release/simple`): `sha256:4fed574a9eeef018fe98047e0043dd28bc10b104aa329fd23fd2b8c983d95327`
- Signed Stage 2 binary (`/home/yoon/dev/bootstrap-stage2-tip-v4/stage2/x86_64-unknown-linux-gnu/simple`): `sha256:970cac46e3870774fe6b69be11c50df26cb298dad2046173b39dc462d5b06fe1`
- Host environment: `linux-x86_64`

## 1. `closer_after_nested_if_or_for_block_refused_2026-12-24`

### Root Cause
In the Rust seed parser, `parse_block_body_inner` (`src/compiler_rust/parser/src/parser_impl/core.rs`) and `parse_if_expr_inner` (`src/compiler_rust/parser/src/expressions/helpers.rs`) looped until `Dedent` or `Eof`. When a nested `if`/`elif`/`else`, `for`, `while`, or `loop` block sat inside an anonymous `fn(...) -> T:` call argument with a closing delimiter (`)`, `]`, `}`, `,`) on its last line, the lexer had not yet flushed a `Dedent` token, so the inner block loop handed `RParen` to `parse_item()`, failing with `Unexpected token: expected expression, found RParen`.

### Fix
- Added `Lexer::has_enclosing_forced_brackets(&self)` in `src/compiler_rust/parser/src/lexer/mod.rs` returning true only when `force_indent_bracket_depths` contains a depth greater than 0 (so top-level blocks and top-level unbracketed lambdas stay false and continue to reject stray closers).
- Updated `parse_block_body_inner` (`src/compiler_rust/parser/src/parser_impl/core.rs`) and both block arms of `parse_if_expr_inner` (`src/compiler_rust/parser/src/expressions/helpers.rs`) to stop cleanly on `RParen | RBracket | RBrace | Comma` after at least one statement when `in_enclosing_brackets` is true, pop only that block's indent via `self.lexer.pop_indent()`, skip spurious `W-STMT-END-001` hints at that boundary, and leave the delimiter for the enclosing block/call/collection.
- Updated `parse_match` (`src/compiler_rust/parser/src/stmt_parsing/control_flow.rs`) to also pop indent on enclosing-list `Comma` when `has_enclosing_forced_brackets()` is true.

### Verification
- Rust integration tests (`src/compiler_rust/parser/tests/anonymous_fn_closer_boundaries.rs`): **13/13 PASS** (including nested `if`/`else`, nested `for`, nested `while`, nested `if`/`elif`/`else` inside `for`, nested `if`-expression, double closer `))`, comma after nested block, zero `W-STMT-END-001` hints, and 5 negative tests confirming top-level stray `)`/`]`/`}` remain rejected).
- Reproducer spec (`test/01_unit/compiler/seed/seed_closer_after_nested_if_or_for_repro_spec.spl`): **3/3 PASS** on rebuilt release seed.
- Prevention spec (`test/01_unit/compiler/seed/seed_closer_after_nested_if_or_for_prevention_spec.spl`): **3/3 PASS** on rebuilt release seed (covering interpreter, strict Cranelift JIT with `SIMPLE_JIT_STRICT=1` and zero `[jit-fallback]`, and negative rejection of top-level stray `)`).
- Existing regression specs:
  - `test/01_unit/compiler/parser/parser_anonymous_fn_block_call_arg_spec.spl`: **10/10 PASS**
  - `test/01_unit/bugs/seed_anonymous_fn_closer_prevention_spec.spl`: **1/1 PASS**
- Seed native compilation (`simple compile --native test/fixtures/compiler/seed_anonymous_fn_closer/nested_blocks.spl`): **PASS**, stdout `none,ok,10,5,5,107,42,42`.
- Signed `S2_V4` verification (`SIMPLE_FILE_WORKERS=1`):
  - `S2_V4 run test/fixtures/compiler/seed_anonymous_fn_closer/nested_blocks.spl`: **PASS**, stdout `none,ok,10,5,5,107,42,42`.
  - `S2_V4 native-build --entry test/fixtures/compiler/seed_anonymous_fn_closer/nested_blocks.spl --source test/fixtures/compiler/seed_anonymous_fn_closer`: **PASS**, linked and ran with stdout `none,ok,10,5,5,107,42,42`.
  - `S2_V4 run` negative check on top-level stray `)`: **PASS** (rejected with `[parser_error] line 4:9: unexpected token in expression: ) ')'`).

## 2. `seed_cfg_on_export_use_follows_host_not_target_2026-12-26`

### Root Cause and Hardening
`selected_by_arch_pass` in `src/compiler_rust/parser/src/cond_compile.rs` was previously narrowed so `export` lines were left to the compiler arch pass (`cfg_strip`) only when containing ` from `, dropping `export use`. After `export use` was re-admitted, we further hardened `selected_by_arch_pass` to inspect comment-stripped keyword tokens (`words`) rather than fragile `"export use "` / `" from "` substrings so arbitrary spacing, tabs, and `pub export use` are handled uniformly without affecting non-import `export` items.

### Verification
- `src/compiler_rust/parser/src/cond_compile.rs` unit test `arch_cfg_on_export_use_variants_is_left_to_the_compiler_pass`: **PASS** across `x86_64`, `aarch64`, and `riscv64`.
- `cargo test -p simple-compiler --lib` for 2 targeted `cfg_strip` export-use tests (`cfg_gated_export_use_follows_the_target_not_the_host` and `cfg_gated_top_level_use_and_export_use_strip_inactive_arches`): **2/2 PASS** across each of 4 target-arch envs (default env, `SIMPLE_TARGET_ARCH=x86_64`, `SIMPLE_TARGET_ARCH=aarch64`, and `SIMPLE_TARGET_ARCH=riscv64`; 8 total runs).
- Reproducer spec (`test/01_unit/compiler/seed/seed_cfg_export_use_target_repro_spec.spl`): **2/2 PASS** on rebuilt release seed (live runtime execution across default, `x86_64`, `aarch64`, and `riscv64` env overrides in default and strict JIT modes).
- Prevention spec (`test/01_unit/compiler/seed/seed_cfg_export_use_target_prevention_spec.spl`): **2/2 PASS** on rebuilt release seed (live runtime execution of both `main.spl` and spaced/tabbed `spaced_main.spl` across interpreter and strict JIT with `SIMPLE_JIT_STRICT=1`, zero `[jit-fallback]`, and all cross-arch env overrides).

## 3. `seed_parser_integration_tests_seven_failing_2026-12-23`

### Root Cause and Resolution
Running `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-parser --no-fail-fast` on `origin/release/1.0.0` showed `error_recovery_test` (20/20) and `kernel_relocation_consumers_strict_parse` (1/1) already passing, leaving 5 failing integration tests across 2 targets:
1. `leading_operator_indent_gate` (4 failing tests): still expected attached same-indent `-1` to parse as subtraction. Per the explicit disambiguation rule in `consume_leading_binary_operator` (`src/compiler_rust/parser/src/expressions/binary.rs`, pinned by `multiline_shapes_test.rs`), an attached unary-looking operator at the same indent is refused with `ambiguous leading operator`, while a spaced operator (`- 1`) continues as binary `Sub` and explicit `return -1` stays separate. Updated all 4 tests to assert both halves of the contract (rejecting attached `-1` with `ambiguous leading operator` AND verifying spaced `- 1` continues as `Sub`).
2. `test_decorator_helpers::test_multiple_decorators` (1 failing test): expected `slow` to be counted in `func.decorators`, whereas `KNOWN_ATTRIBUTE_NAMES` in `src/compiler_rust/parser/src/parser_impl/attributes.rs` classifies `slow` as a test-metadata attribute (`func.attributes`). Updated `test_multiple_decorators` to assert both `slow` in `func.attributes` alongside `property_test` in `func.decorators` AND two non-attribute decorators (`property_test` + `custom_tag`) landing in `func.decorators`.

### Verification
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-parser --no-fail-fast`: **84 targets, 1591 passed, 0 failed, 2 ignored** (100% green across lib, all integration test targets, and doc-tests; specifically `leading_operator_indent_gate.rs` **11/11 PASS**, `test_decorator_helpers.rs` **10/10 PASS**, `error_recovery_test.rs` **20/20 PASS**, `kernel_relocation_consumers_strict_parse.rs` **1/1 PASS**).
- Reproducer spec (`test/01_unit/compiler/seed/seed_parser_leading_op_and_attr_repro_spec.spl`): **2/2 PASS** on rebuilt release seed (including `property_test` + `slow` together).
- Prevention spec (`test/01_unit/compiler/seed/seed_parser_integration_contract_prevention_spec.spl`): **3/3 PASS** on rebuilt release seed across interpreter and strict JIT (invoking `spaced_after_blank("f")`, `deeper_sub()`, and `dedented_neg(2)` asserting `14,5,-1`).
