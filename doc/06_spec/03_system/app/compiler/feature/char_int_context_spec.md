# Char Integer-Context Diagnostic Acceptance Specification

> Acceptance slice of the ADR-005 char integer-context diagnostic (`W-CHAR-INT-CONTEXT` / `E-CHAR-INT-CONTEXT`) for compiler maintainers and library authors. `text[i]` yields a `char`; a char has no implicit integer value. Scenarios CI-ACC-01 to CI-ACC-05 lower small programs through the real frontend and HIR lowering and inspect the reported diagnostics.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Char Integer-Context Diagnostic Acceptance Specification

Acceptance slice of the ADR-005 char integer-context diagnostic (`W-CHAR-INT-CONTEXT` / `E-CHAR-INT-CONTEXT`) for compiler maintainers and library authors. `text[i]` yields a `char`; a char has no implicit integer value. Scenarios CI-ACC-01 to CI-ACC-05 lower small programs through the real frontend and HIR lowering and inspect the reported diagnostics: the silent-zero shapes (`s[i].to_i64()`, `h * 31 + s[i]`) are reported, the explicit forms (`.ord()`, `as i64`, `char_code_at`, `byte_at`) are not, the error mode is fatal, and the default mode is `error` following the ADR-005 Phase 3 promotion (`TODO 1236`).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | `text_index_char_int_context_warning_to_error_2026-11-03` |
| Coverage | `src/compiler/20.hir/exhaustiveness/char_int_context.spl` (80%) |
| Bug Record | `doc/08_tracking/bug/text_index_char_int_context_warning_to_error_2026-11-03.md` |
| Unit Verify TC | `test/01_unit/compiler/hir/char_int_context_spec.spl` |
| Source | `test/03_system/app/compiler/feature/char_int_context_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

`text[i]` yields a `char`. Arithmetic on it (`h * 31 + s[i]`, `c + 1`) and integer-parse conversions (`s[0].to_i64()`, `s[0].to_u8()`) silently evaluate to zero if treated as integers. HIR lowering diagnoses these shapes as fatal `E-CHAR-INT-CONTEXT` by default (promoted after ADR-005 Phase 3 / `TODO 1236`) or as recovered `W-CHAR-INT-CONTEXT` under explicit `SIMPLE_CHAR_INT_CONTEXT=warn` (still forced to error under `SIMPLE_SAFETY_PROFILE=critical|verified`). Explicit conversions (`.ord()`, `as i64`, `char_code_at`, `byte_at`) and text slice concatenation (`s[0..2] + "x"`) remain silent in error mode.

### Operator Workflow

Run:

```sh
bin/simple test test/03_system/app/compiler/feature/char_int_context_spec.spl
```

Each scenario writes a one-function program, lowers it through `parse_full_frontend` and `HirLowering.lower_module` with `SIMPLE_CHAR_INT_CONTEXT` set, and counts diagnostics carrying `W-CHAR-INT-CONTEXT` or `E-CHAR-INT-CONTEXT`.

### Compatibility and Limitations

The default mode is `error` (promoted in `ci_default_mode()` at `src/compiler/20.hir/exhaustiveness/char_int_context.spl` line 26 after the ADR-005 Phase 3 receipt passed with zero stage3 hits; bug `text_index_char_int_context_warning_to_error_2026-11-03` / `TODO-F5-FLIP`). Explicit `SIMPLE_CHAR_INT_CONTEXT=warn` remains available outside `critical`/`verified` safety profiles. CI-ACC-05 pins the promoted `error` default and overrides. Arithmetic `+` is reported only against a known integer, because `+` is also text concatenation.

### Verification Guidance and Troubleshooting

A count of `0` where `1` is expected means the operand was not recognised as a `char` (check that the index base resolves to `text` and the index is not a range). A warning where an error is expected means the `SIMPLE_CHAR_INT_CONTEXT` environment variable or safety profile precedence was not honoured.

## Examples

```simple
expect(char_int_report_count("    val x = s[0].to_i64()\n", "warn", false)).to_equal(1)
expect(char_int_report_count("    val x = s.char_code_at(0)\n", "error", true)).to_equal(0)
```

**Requirements:** `text_index_char_int_context_warning_to_error_2026-11-03`
**Bug Record:** `doc/08_tracking/bug/text_index_char_int_context_warning_to_error_2026-11-03.md`
**Unit Verify TC:** `test/01_unit/compiler/hir/char_int_context_spec.spl`

## Scenarios

### char integer-context diagnostic

#### CI-ACC-01 reports an integer parse of an indexed char

- lower `s[0].to_i64()` in warn mode
   - Expected: `char_int_report_count("    val x = s[0].to_i64()\n", "warn", false)` equals `1`
- lower `s[0].to_u8()` in warn mode
   - Expected: `char_int_report_count("    val x = s[0].to_u8()\n", "warn", false)` equals `1`

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("lower s[0].to_i64() in warn mode")
expect(char_int_report_count("    val x = s[0].to_i64()\n", "warn", false)).to_equal(1)
step("lower s[0].to_u8() in warn mode")
expect(char_int_report_count("    val x = s[0].to_u8()\n", "warn", false)).to_equal(1)
```

</details>

#### CI-ACC-02 reports the checksum shape h * 31 + s[i]

- lower the checksum accumulation
   - Expected: `char_int_report_count("    val x = h * 31 + s[i]\n", "warn", false)` equals `1`

<details>
<summary>Executable SSpec</summary>

Runnable source: 2 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("lower the checksum accumulation")
expect(char_int_report_count("    val x = h * 31 + s[i]\n", "warn", false)).to_equal(1)
```

</details>

#### CI-ACC-03 accepts explicit code-point and byte accessors

- lower the replacement forms in error mode
   - Expected: `char_int_report_count("    val x = s[i].ord()\n", "error", true)` equals `0`
   - Expected: `char_int_report_count("    val x = s[i] as i64\n", "error", true)` equals `0`
   - Expected: `char_int_report_count("    val x = s.char_code_at(0)\n", "error", true)` equals `0`
   - Expected: `char_int_report_count("    val x = h ^ s.byte_at(i).to_u64()\n", "error", true)` equals `0`
   - Expected: `char_int_report_count("    val x = s[0..2] + \"x\"\n", "error", true)` equals `0`

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("lower the replacement forms in error mode")
expect(char_int_report_count("    val x = s[i].ord()\n", "error", true)).to_equal(0)
expect(char_int_report_count("    val x = s[i] as i64\n", "error", true)).to_equal(0)
expect(char_int_report_count("    val x = s.char_code_at(0)\n", "error", true)).to_equal(0)
expect(char_int_report_count("    val x = h ^ s.byte_at(i).to_u64()\n", "error", true)).to_equal(0)
expect(char_int_report_count("    val x = s[0..2] + \"x\"\n", "error", true)).to_equal(0)
```

</details>

#### CI-ACC-04 is fatal in error mode

- lower `s[i].to_i64()` with `SIMPLE_CHAR_INT_CONTEXT=error`
   - Expected: `char_int_report_count("    val x = s[i].to_i64()\n", "error", true)` equals `1`
   - Expected: `char_int_report_count("    val x = s[i].to_i64()\n", "error", false)` equals `0`
- check the message carries the fix-it hint
   - Expected: `ci_message("error", 2, 13, "to_i64")` contains `help: use \`.ord()\``

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("lower s[i].to_i64() with SIMPLE_CHAR_INT_CONTEXT=error")
expect(char_int_report_count("    val x = s[i].to_i64()\n", "error", true)).to_equal(1)
expect(char_int_report_count("    val x = s[i].to_i64()\n", "error", false)).to_equal(0)
step("check the message carries the fix-it hint")
expect(ci_message("error", 2, 13, "to_i64")).to_contain("help: use `.ord()`")
```

</details>

#### CI-ACC-05 enforces error by default after ADR-005 Phase 3 promotion

- lower with the mode unset
   - Expected: `char_int_report_count("    val x = s[i].to_i64()\n", "", true)` equals `1`
   - Expected: `char_int_report_count("    val x = s[i].to_i64()\n", "", false)` equals `0`
- check the single switch point and overrides
   - Expected: `ci_default_mode()` equals `error`
   - Expected: `ci_mode_resolve("warn", "")` equals `warn`
   - Expected: `ci_mode_resolve("warn", "critical")` equals `error`

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("lower with the mode unset")
expect(char_int_report_count("    val x = s[i].to_i64()\n", "", true)).to_equal(1)
expect(char_int_report_count("    val x = s[i].to_i64()\n", "", false)).to_equal(0)
step("check the single switch point and overrides")
expect(ci_default_mode()).to_equal("error")
expect(ci_mode_resolve("warn", "")).to_equal("warn")
expect(ci_mode_resolve("warn", "critical")).to_equal("error")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |

## Related Documentation

- **Requirements:** `text_index_char_int_context_warning_to_error_2026-11-03`
- **Bug Record:** `doc/08_tracking/bug/text_index_char_int_context_warning_to_error_2026-11-03.md`
- **Unit Verify TC:** `test/01_unit/compiler/hir/char_int_context_spec.spl`
- **Source Module:** `src/compiler/20.hir/exhaustiveness/char_int_context.spl`

</details>
