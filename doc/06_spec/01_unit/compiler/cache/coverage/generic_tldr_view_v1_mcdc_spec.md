# MC/DC coverage: generic_tldr_view_v1.spl

> Purpose: drive every decision of

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 74 | 74 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# MC/DC coverage: generic_tldr_view_v1.spl

Purpose: drive every decision of

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/cache/coverage/generic_tldr_view_v1_mcdc_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: drive every decision of
`src/compiler/00.common/cache_contract/generic_tldr_view_v1.spl` (the
generic template TLDR section codec, concrete view accessors, canonical keys,
bound fingerprints and changed-facet rows) to MC/DC. Every compound decision
drives each condition to independently flip the outcome; every
single-condition decision takes both outcomes.

Audience: compiler engineers changing the generic-instance TLDR wire form,
and reviewers of the generic-instance plan (S3-F10) coverage gate.

Scope: the public codec and key functions of that one module. Private
helpers (`_read_frame_v1`, `_count_v1`) are driven through
`generic_template_section_decode_v1` with hand-framed inputs. Producing
sections from real source is covered by `../generic_tldr_view_v1_spec.spl`.

## Assumptions and preconditions

Inputs are built in memory; no disk is touched. A sealed section is
`frame(sha256(body)) + body`, and every frame is `<decimal length>:<bytes>`.

## Operator workflow

1. Run `bin/simple test test/01_unit/compiler/cache/coverage/generic_tldr_view_v1_mcdc_spec.spl`.
2. Measure decision/condition coverage with
   `SIMPLE_EXECUTION_MODE=interpreter SIMPLE_COVERAGE=1 SIMPLE_COVERAGE_OUTPUT=<f> <seed> run <this spec>`
   (doc/07_guide/infra/testing/coverage.md).

## Lifecycle

Research: doc/01_research/local/generic_rr_hir_variant_obj.md
Plan: doc/03_plan/generic_formal_verification_hardening_plan_tldr.md
Architecture: doc/04_architecture/generic_rr_hir_variant_obj.md
Design: doc/05_design/compiler/cache/generic_instance_tldr_trace.md

## Compatibility and limitations

Unsupported: the L110-111 `digest_v1_new` nil arm, which a well-formed
sha256 never reaches (recorded as the one gap below). Only the V1 wire
schema is accepted; a V2 entry is refused, never down-converted.

## Verification guidance and troubleshooting

Each scenario title names the source line, the condition and the outcome it
drives, so a coverage gap maps back to one scenario. If a decode scenario
fails with an unexpected error text, compare the hand-framed input against
the frame layout above first; recovery is to rebuild the input through
`fr()` and `sealed()`, never to loosen the expected error.

Requirement ids: REQ-GEN-COV-GTV-001 through REQ-GEN-COV-GTV-074, one per
scenario.

## Decision inventory

| Line | Decision | Conditions | Covering its |
|------|----------|------------|--------------|
| 97 | `oo.field_index == index` | c1 | L97 T / F |
| 110-111 | `digest_v1_new` Some / nil | arm | Some by L139 its; nil = GAP (sha256 always well-formed) |
| 139 | `i < value_keys.len()` | c1 | L139 (0 and n iterations) |
| 167 | `ff.generic` | c1 | L167 T / F |
| 187 | `not inserted and ee < oo` | c1 inserted, c2 less | L187 TT / c1 F / c2 F |
| 191 | `not inserted` | c1 | L191 T / F |
| 200 | `lo <= hi` | c1 | L200 (empty section, hits) |
| 203 | `s == symbol_id` | c1 | L203 T / F |
| 205 | `s < symbol_id` | c1 | L205 T / F |
| 219 | `i < len and digits < 12` | c1, c2 | L219 c1 F / c2 F / TT |
| 221 | `code == 58` | c1 | L221 T (every valid frame) / F (digit) |
| 223 | `code < 48 or code > 57` | c1, c2 | L223 c1 T / c2 T / FF |
| 228 | `digits==0 or i>=len or ch!=58 or end>len` | c1..c4 | L228 c1 / c2 / c3 / c4 / all F |
| 242 | `len == 0 or len > 12` | c1, c2 | L242 c1 / c2 / FF |
| 248 | `code < 48 or code > 57` | c1, c2 | L248 c1 / c2 / FF |
| 259 | `pos < data.len()` | c1 | L259 (empty input, multi-frame) |
| 261 | `t.len() != 2` | c1 | L261 T / F |
| 265 | `toks.len() < 3 or toks[1] != MAGIC` | c1, c2 | L265 c1 / c2 / FF |
| 268 | `n < 0` | c1 | L268 T / F |
| 273 | `e < n` | c1 | L273 (n=0, n=2) |
| 274 | `k + 6 > toks.len()` | c1 | L274 T / F |
| 277 | `np < 0 or overflow` | c1, c2 | L277 c1 / c2 / FF |
| 287 | `nf < 0 or overflow` | c1, c2 | L287 c1 / c2 / FF |
| 293 | `toks[b+2] == "1"` | c1 | L167 T / F (round trip) |
| 300 | `k != toks.len()` | c1 | L300 T / F |
| 303 | `digest != toks[0]` | c1 | L303 T / F |
| 306-307 | `not (prev < cur)` | c1 | L307 T (unsorted, duplicate) / F |

Totals: 27 decisions, 41 conditions/arm outcomes; 1 gap (L111 nil arm).
Bug suspects: none asserted. `generic_args_id_v1` now fails closed ("") on a
kind/value length mismatch; covered by `../generic_args_id_length_guard_spec.spl`.

## Scenarios

### MC/DC concrete view accessors

#### generic_tldr_view_v1.spl:97 c1 T override replaces the template field type

- Given the scenario: generic_tldr_view_v1.spl:97 c1 T override replaces the template field type
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: concrete_tldr_field_type_key(v, 0) equals `i64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-001
step("Given the scenario: generic_tldr_view_v1.spl:97 c1 T override replaces the template field type")
val v = view_with([ConcreteTldrOverrideV1(field_index: 0, type_key: "i64")])
step("Then the observed values match the oracle")
expect(concrete_tldr_field_type_key(v, 0)).to_equal("i64")
```

</details>

#### generic_tldr_view_v1.spl:97 c1 F non-matching override falls through to template

- Given the scenario: generic_tldr_view_v1.spl:97 c1 F non-matching override falls through to template
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: concrete_tldr_field_type_key(v, 1) equals `i64`
   - Expected: concrete_tldr_field_type_key(view_with([]), 0) equals `T#0`
   - Expected: concrete_tldr_field_count(v) equals `2)  # oracle: the template declares value and count`
   - Expected: concrete_tldr_field_name(v, 1) equals `count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-002
step("Given the scenario: generic_tldr_view_v1.spl:97 c1 F non-matching override falls through to template")
val v = view_with([ConcreteTldrOverrideV1(field_index: 0, type_key: "i64")])
step("Then the observed values match the oracle")
expect(concrete_tldr_field_type_key(v, 1)).to_equal("i64")
expect(concrete_tldr_field_type_key(view_with([]), 0)).to_equal("T#0")
expect(concrete_tldr_field_count(v)).to_equal(2)  # oracle: the template declares value and count
expect(concrete_tldr_field_name(v, 1)).to_equal("count")
```

</details>

### MC/DC canonical keys

#### generic_tldr_view_v1.spl:139 c1 zero and n iterations give distinct tagged ids

- Given the scenario: generic_tldr_view_v1.spl:139 c1 zero and n iterations give distinct tagged ids
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: none == one is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-003
step("Given the scenario: generic_tldr_view_v1.spl:139 c1 zero and n iterations give distinct tagged ids")
val none = generic_args_id_v1([], [])
val one = generic_args_id_v1([GENERIC_PARAM_KIND_TYPE], ["i64"])
step("Then the observed values match the oracle")
expect(none).to_start_with("sha256:")
expect(one).to_start_with("sha256:")
expect(none == one).to_equal(false)
```

</details>

<details>
<summary>Advanced: generic_tldr_view_v1.spl:139 c1 ordered loop distinguishes reversed arguments</summary>

#### generic_tldr_view_v1.spl:139 c1 ordered loop distinguishes reversed arguments

- Given the scenario: generic_tldr_view_v1.spl:139 c1 ordered loop distinguishes reversed arguments
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_args_id_v1(k, ["i64", "f64"]) == generic_args_id_v1(k, ["f64", "i64"]) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-004
step("Given the scenario: generic_tldr_view_v1.spl:139 c1 ordered loop distinguishes reversed arguments")
val k = [GENERIC_PARAM_KIND_TYPE, GENERIC_PARAM_KIND_TYPE]
step("Then the observed values match the oracle")
expect(generic_args_id_v1(k, ["i64", "f64"]) == generic_args_id_v1(k, ["f64", "i64"])).to_equal(false)
```

</details>


</details>

### MC/DC section build (insertion sort)

#### generic_tldr_view_v1.spl:187 c1c2 TT smaller symbol inserts before larger

- Given the scenario: generic_tldr_view_v1.spl:187 c1c2 TT smaller symbol inserts before larger
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: syms(build_generic_template_section_v1([entry("b"), entry("a")])) equals `["a", "b"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-005
step("Given the scenario: generic_tldr_view_v1.spl:187 c1c2 TT smaller symbol inserts before larger")
step("Then the observed values match the oracle")
expect(syms(build_generic_template_section_v1([entry("b"), entry("a")]))).to_equal(["a", "b"])
```

</details>

#### generic_tldr_view_v1.spl:187 c1 F already-inserted entry is not inserted twice

- Given the scenario: generic_tldr_view_v1.spl:187 c1 F already-inserted entry is not inserted twice
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: syms(build_generic_template_section_v1([entry("b"), entry("c"), entry("a")])) equals `["a", "b", "c"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-006
step("Given the scenario: generic_tldr_view_v1.spl:187 c1 F already-inserted entry is not inserted twice")
step("Then the observed values match the oracle")
expect(syms(build_generic_template_section_v1([entry("b"), entry("c"), entry("a")]))).to_equal(["a", "b", "c"])
```

</details>

#### generic_tldr_view_v1.spl:187 c2 F larger symbol is not inserted early

- Given the scenario: generic_tldr_view_v1.spl:187 c2 F larger symbol is not inserted early
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: syms(build_generic_template_section_v1([entry("a"), entry("b")])) equals `["a", "b"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-007
step("Given the scenario: generic_tldr_view_v1.spl:187 c2 F larger symbol is not inserted early")
step("Then the observed values match the oracle")
expect(syms(build_generic_template_section_v1([entry("a"), entry("b")]))).to_equal(["a", "b"])
```

</details>

#### generic_tldr_view_v1.spl:191 c1 T appends at end and F skips append

- Given the scenario: generic_tldr_view_v1.spl:191 c1 T appends at end and F skips append
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: syms(tail) equals `["a", "z"]`
   - Expected: front.entries.len() equals `2)  # oracle: two entries were built`
   - Expected: front.digest equals `tail.digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-008
step("Given the scenario: generic_tldr_view_v1.spl:191 c1 T appends at end and F skips append")
val tail = build_generic_template_section_v1([entry("a"), entry("z")])
step("Then the observed values match the oracle")
expect(syms(tail)).to_equal(["a", "z"])
val front = build_generic_template_section_v1([entry("z"), entry("a")])
expect(front.entries.len()).to_equal(2)  # oracle: two entries were built
expect(front.digest).to_equal(tail.digest)
```

</details>

### MC/DC section lookup (binary search)

#### generic_tldr_view_v1.spl:200 c1 F empty section returns -1 without probing

- Given the scenario: generic_tldr_view_v1.spl:200 c1 F empty section returns -1 without probing
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_template_section_lookup_v1(build_generic_template_section_v1([]), "a") equals `-1)  # oracle: -1 is the documented miss sentinel`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-009
step("Given the scenario: generic_tldr_view_v1.spl:200 c1 F empty section returns -1 without probing")
step("Then the observed values match the oracle")
expect(generic_template_section_lookup_v1(build_generic_template_section_v1([]), "a")).to_equal(-1)  # oracle: -1 is the documented miss sentinel
```

</details>

#### generic_tldr_view_v1.spl:203 c1 T hits every index

- Given the scenario: generic_tldr_view_v1.spl:203 c1 T hits every index
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: generic_template_section_lookup_v1(s, "a") equals `0)  # oracle: a sorts first`
   - Expected: generic_template_section_lookup_v1(s, "b") equals `1)  # oracle: b sorts second`
   - Expected: generic_template_section_lookup_v1(s, "c") equals `2)  # oracle: c sorts third`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-010
step("Given the scenario: generic_tldr_view_v1.spl:203 c1 T hits every index")
val s = build_generic_template_section_v1([entry("c"), entry("a"), entry("b")])
step("Then the observed values match the oracle")
expect(generic_template_section_lookup_v1(s, "a")).to_equal(0)  # oracle: a sorts first
expect(generic_template_section_lookup_v1(s, "b")).to_equal(1)  # oracle: b sorts second
expect(generic_template_section_lookup_v1(s, "c")).to_equal(2)  # oracle: c sorts third
```

</details>

#### generic_tldr_view_v1.spl:205 c1 T and F both steer to a miss

- Given the scenario: generic_tldr_view_v1.spl:205 c1 T and F both steer to a miss
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: generic_template_section_lookup_v1(s, "e") equals `-1)  # oracle: -1 is the documented miss sentinel`
   - Expected: generic_template_section_lookup_v1(s, "a") equals `-1)  # oracle: -1 is the documented miss sentinel`
   - Expected: generic_template_section_lookup_v1(s, "c") equals `-1)  # oracle: -1 is the documented miss sentinel`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-011
step("Given the scenario: generic_tldr_view_v1.spl:205 c1 T and F both steer to a miss")
val s = build_generic_template_section_v1([entry("b"), entry("d")])
step("Then the observed values match the oracle")
expect(generic_template_section_lookup_v1(s, "e")).to_equal(-1)  # oracle: -1 is the documented miss sentinel
expect(generic_template_section_lookup_v1(s, "a")).to_equal(-1)  # oracle: -1 is the documented miss sentinel
expect(generic_template_section_lookup_v1(s, "c")).to_equal(-1)  # oracle: -1 is the documented miss sentinel
```

</details>

### MC/DC section decode: frame reader

#### generic_tldr_view_v1.spl:167 c1 generic flag T and F survive round trip (L293)

- Given the scenario: generic_tldr_view_v1.spl:167 c1 generic flag T and F survive round trip (L293)
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: d.ok is true
   - Expected: d.section.entries[0].fields[0].generic is true
   - Expected: d.section.entries[0].fields[1].generic is false
   - Expected: d.section.digest equals `s.digest`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-012
step("Given the scenario: generic_tldr_view_v1.spl:167 c1 generic flag T and F survive round trip (L293)")
val s = build_generic_template_section_v1([entry("pkg.Box")])
val d = decode(generic_template_section_encode_v1(s))
step("Then the observed values match the oracle")
expect(d.ok).to_equal(true)
expect(d.section.entries[0].fields[0].generic).to_equal(true)
expect(d.section.entries[0].fields[1].generic).to_equal(false)
expect(d.section.digest).to_equal(s.digest)
```

</details>

#### generic_tldr_view_v1.spl:219 c1 F input ends inside the length prefix

- Given the scenario: generic_tldr_view_v1.spl:219 c1 F input ends inside the length prefix
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode("12").error equals `malformed frame`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-013
step("Given the scenario: generic_tldr_view_v1.spl:219 c1 F input ends inside the length prefix")
step("Then the observed values match the oracle")
expect(decode("12").error).to_equal("malformed frame")
```

</details>

#### generic_tldr_view_v1.spl:219 c2 F twelve-digit cap stops the scan (L228 c3)

- Given the scenario: generic_tldr_view_v1.spl:219 c2 F twelve-digit cap stops the scan (L228 c3)
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode("1234567890123:x").error equals `malformed frame`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-014
step("Given the scenario: generic_tldr_view_v1.spl:219 c2 F twelve-digit cap stops the scan (L228 c3)")
step("Then the observed values match the oracle")
expect(decode("1234567890123:x").error).to_equal("malformed frame")
```

</details>

#### generic_tldr_view_v1.spl:223 c1 T byte below '0' is malformed

- Given the scenario: generic_tldr_view_v1.spl:223 c1 T byte below '0' is malformed
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode("/:x").error equals `malformed frame`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-015
step("Given the scenario: generic_tldr_view_v1.spl:223 c1 T byte below '0' is malformed")
step("Then the observed values match the oracle")
expect(decode("/:x").error).to_equal("malformed frame")
```

</details>

#### generic_tldr_view_v1.spl:223 c2 T byte above '9' is malformed

- Given the scenario: generic_tldr_view_v1.spl:223 c2 T byte above '9' is malformed
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode("a:x").error equals `malformed frame`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-016
step("Given the scenario: generic_tldr_view_v1.spl:223 c2 T byte above '9' is malformed")
step("Then the observed values match the oracle")
expect(decode("a:x").error).to_equal("malformed frame")
```

</details>

#### generic_tldr_view_v1.spl:228 c1 T empty length prefix is malformed

- Given the scenario: generic_tldr_view_v1.spl:228 c1 T empty length prefix is malformed
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(":x").error equals `malformed frame`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-017
step("Given the scenario: generic_tldr_view_v1.spl:228 c1 T empty length prefix is malformed")
step("Then the observed values match the oracle")
expect(decode(":x").error).to_equal("malformed frame")
```

</details>

#### generic_tldr_view_v1.spl:228 c4 T declared length past end is malformed

- Given the scenario: generic_tldr_view_v1.spl:228 c4 T declared length past end is malformed
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode("5:ab").error equals `malformed frame`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-018
step("Given the scenario: generic_tldr_view_v1.spl:228 c4 T declared length past end is malformed")
step("Then the observed values match the oracle")
expect(decode("5:ab").error).to_equal("malformed frame")
```

</details>

#### generic_tldr_view_v1.spl:228 all F well-formed empty section decodes (L221 T, L259)

- Given the scenario: generic_tldr_view_v1.spl:228 all F well-formed empty section decodes (L221 T, L259)
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: d.ok is true
   - Expected: d.section.entries.len() equals `0)  # oracle: the sealed body declares zero entries`
   - Expected: d.error equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-019
step("Given the scenario: generic_tldr_view_v1.spl:228 all F well-formed empty section decodes (L221 T, L259)")
val d = decode(sealed(empty_body()))
step("Then the observed values match the oracle")
expect(d.ok).to_equal(true)
expect(d.section.entries.len()).to_equal(0)  # oracle: the sealed body declares zero entries
expect(d.error).to_equal("")
```

</details>

#### generic_tldr_view_v1.spl:259 c1 F empty input fails closed

- Given the scenario: generic_tldr_view_v1.spl:259 c1 F empty input fails closed
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: d.ok is false
   - Expected: d.error equals `bad magic`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-020
step("Given the scenario: generic_tldr_view_v1.spl:259 c1 F empty input fails closed")
val d = decode("")
step("Then the observed values match the oracle")
expect(d.ok).to_equal(false)
expect(d.error).to_equal("bad magic")
```

</details>

### MC/DC section decode: header and counts

#### generic_tldr_view_v1.spl:265 c1 T fewer than three tokens is bad magic

- Given the scenario: generic_tldr_view_v1.spl:265 c1 T fewer than three tokens is bad magic
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1)).error equals `bad magic`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-021
step("Given the scenario: generic_tldr_view_v1.spl:265 c1 T fewer than three tokens is bad magic")
step("Then the observed values match the oracle")
expect(decode(fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1)).error).to_equal("bad magic")
```

</details>

#### generic_tldr_view_v1.spl:265 c2 T wrong magic alone is bad magic

- Given the scenario: generic_tldr_view_v1.spl:265 c2 T wrong magic alone is bad magic
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(fr("d") + fr("other/v1") + fr("0")).error equals `bad magic`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-022
step("Given the scenario: generic_tldr_view_v1.spl:265 c2 T wrong magic alone is bad magic")
step("Then the observed values match the oracle")
expect(decode(fr("d") + fr("other/v1") + fr("0")).error).to_equal("bad magic")
```

</details>

#### generic_tldr_view_v1.spl:242 c1 T empty entry count is rejected (L268 T)

- Given the scenario: generic_tldr_view_v1.spl:242 c1 T empty entry count is rejected (L268 T)
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("")).error equals `bad entry count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-023
step("Given the scenario: generic_tldr_view_v1.spl:242 c1 T empty entry count is rejected (L268 T)")
step("Then the observed values match the oracle")
expect(decode(fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("")).error).to_equal("bad entry count")
```

</details>

#### generic_tldr_view_v1.spl:242 c2 T thirteen-digit count is rejected

- Given the scenario: generic_tldr_view_v1.spl:242 c2 T thirteen-digit count is rejected
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("1234567890123")).error equals `bad entry count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-024
step("Given the scenario: generic_tldr_view_v1.spl:242 c2 T thirteen-digit count is rejected")
step("Then the observed values match the oracle")
expect(decode(fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("1234567890123")).error).to_equal("bad entry count")
```

</details>

#### generic_tldr_view_v1.spl:248 c1 T count byte below '0' is rejected

- Given the scenario: generic_tldr_view_v1.spl:248 c1 T count byte below '0' is rejected
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("-1")).error equals `bad entry count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-025
step("Given the scenario: generic_tldr_view_v1.spl:248 c1 T count byte below '0' is rejected")
step("Then the observed values match the oracle")
expect(decode(fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("-1")).error).to_equal("bad entry count")
```

</details>

#### generic_tldr_view_v1.spl:248 c2 T count byte above '9' is rejected

- Given the scenario: generic_tldr_view_v1.spl:248 c2 T count byte above '9' is rejected
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("1x")).error equals `bad entry count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-026
step("Given the scenario: generic_tldr_view_v1.spl:248 c2 T count byte above '9' is rejected")
step("Then the observed values match the oracle")
expect(decode(fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("1x")).error).to_equal("bad entry count")
```

</details>

#### generic_tldr_view_v1.spl:274 c1 T entry header shorter than six tokens

- Given the scenario: generic_tldr_view_v1.spl:274 c1 T entry header shorter than six tokens
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(data).error equals `truncated entry`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-027
step("Given the scenario: generic_tldr_view_v1.spl:274 c1 T entry header shorter than six tokens")
val data = fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("1") + fr("a") + fr("s") + fr("v") + fr("g") + fr("l")
step("Then the observed values match the oracle")
expect(decode(data).error).to_equal("truncated entry")
```

</details>

#### generic_tldr_view_v1.spl:277 c1 T non-numeric param count

- Given the scenario: generic_tldr_view_v1.spl:277 c1 T non-numeric param count
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(data).error equals `bad param count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-028
step("Given the scenario: generic_tldr_view_v1.spl:277 c1 T non-numeric param count")
val data = fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("1") + head("a", "x") + fr("0")
step("Then the observed values match the oracle")
expect(decode(data).error).to_equal("bad param count")
```

</details>

#### generic_tldr_view_v1.spl:277 c2 T param count exceeds remaining tokens

- Given the scenario: generic_tldr_view_v1.spl:277 c2 T param count exceeds remaining tokens
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(data).error equals `bad param count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-029
step("Given the scenario: generic_tldr_view_v1.spl:277 c2 T param count exceeds remaining tokens")
val data = fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("1") + head("a", "1") + fr("0")
step("Then the observed values match the oracle")
expect(decode(data).error).to_equal("bad param count")
```

</details>

#### generic_tldr_view_v1.spl:287 c1 T non-numeric field count

- Given the scenario: generic_tldr_view_v1.spl:287 c1 T non-numeric field count
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(data).error equals `bad field count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-030
step("Given the scenario: generic_tldr_view_v1.spl:287 c1 T non-numeric field count")
val data = fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("1") + head("a", "0") + fr("x")
step("Then the observed values match the oracle")
expect(decode(data).error).to_equal("bad field count")
```

</details>

#### generic_tldr_view_v1.spl:287 c2 T field count exceeds remaining tokens

- Given the scenario: generic_tldr_view_v1.spl:287 c2 T field count exceeds remaining tokens
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(data).error equals `bad field count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-031
step("Given the scenario: generic_tldr_view_v1.spl:287 c2 T field count exceeds remaining tokens")
val data = fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("1") + head("a", "0") + fr("1") + fr("f")
step("Then the observed values match the oracle")
expect(decode(data).error).to_equal("bad field count")
```

</details>

#### generic_tldr_view_v1.spl:277 c1c2 FF and L287 FF hand-framed entry decodes (L273 n iterations)

- Given the scenario: generic_tldr_view_v1.spl:277 c1c2 FF and L287 FF hand-framed entry decodes (L273 n iterations)
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: d.ok is true
   - Expected: d.section.entries[0].symbol_id equals `a`
   - Expected: d.section.entries[0].params[0].binder_id equals `a#0`
   - Expected: d.section.entries[0].fields[0].generic is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-032
step("Given the scenario: generic_tldr_view_v1.spl:277 c1c2 FF and L287 FF hand-framed entry decodes (L273 n iterations)")
val body = fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("1") + head("a", "1") + fr("type") + fr("a#0") + fr("T") + fr("1") + fr("f") + fr("a#0") + fr("0") + fr("0") + fr("")
val d = decode(sealed(body))
step("Then the observed values match the oracle")
expect(d.ok).to_equal(true)
expect(d.section.entries[0].symbol_id).to_equal("a")
expect(d.section.entries[0].params[0].binder_id).to_equal("a#0")
expect(d.section.entries[0].fields[0].generic).to_equal(false)
```

</details>

### MC/DC section decode: trailer, digest, order

#### generic_tldr_view_v1.spl:300 c1 T trailing token after entries

- Given the scenario: generic_tldr_view_v1.spl:300 c1 T trailing token after entries
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(sealed(empty_body()) + fr("extra")).error equals `trailing data`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-033
step("Given the scenario: generic_tldr_view_v1.spl:300 c1 T trailing token after entries")
step("Then the observed values match the oracle")
expect(decode(sealed(empty_body()) + fr("extra")).error).to_equal("trailing data")
```

</details>

#### generic_tldr_view_v1.spl:303 c1 T sealed digest mismatch

- Given the scenario: generic_tldr_view_v1.spl:303 c1 T sealed digest mismatch
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(fr("bogus") + empty_body()).error equals `section digest mismatch`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-034
step("Given the scenario: generic_tldr_view_v1.spl:303 c1 T sealed digest mismatch")
step("Then the observed values match the oracle")
expect(decode(fr("bogus") + empty_body()).error).to_equal("section digest mismatch")
```

</details>

#### generic_tldr_view_v1.spl:307 c1 T unsorted index with a valid digest

- Given the scenario: generic_tldr_view_v1.spl:307 c1 T unsorted index with a valid digest
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(sealed(unsealed_body([entry("b"), entry("a")]))).error equals `section index not sorted/unique`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-035
step("Given the scenario: generic_tldr_view_v1.spl:307 c1 T unsorted index with a valid digest")
step("Then the observed values match the oracle")
expect(decode(sealed(unsealed_body([entry("b"), entry("a")]))).error).to_equal("section index not sorted/unique")
```

</details>

#### generic_tldr_view_v1.spl:307 c1 T duplicate symbol with a valid digest

- Given the scenario: generic_tldr_view_v1.spl:307 c1 T duplicate symbol with a valid digest
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(sealed(unsealed_body([entry("a"), entry("a")]))).error equals `section index not sorted/unique`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-036
step("Given the scenario: generic_tldr_view_v1.spl:307 c1 T duplicate symbol with a valid digest")
step("Then the observed values match the oracle")
expect(decode(sealed(unsealed_body([entry("a"), entry("a")]))).error).to_equal("section index not sorted/unique")
```

</details>

#### generic_tldr_view_v1.spl:307 c1 F sorted multi-entry section decodes

- Given the scenario: generic_tldr_view_v1.spl:307 c1 F sorted multi-entry section decodes
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: d.ok is true
   - Expected: syms(d.section) equals `["a", "b"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-037
step("Given the scenario: generic_tldr_view_v1.spl:307 c1 F sorted multi-entry section decodes")
val s = build_generic_template_section_v1([entry("b"), entry("a")])
val d = decode(generic_template_section_encode_v1(s))
step("Then the observed values match the oracle")
expect(d.ok).to_equal(true)
expect(syms(d.section)).to_equal(["a", "b"])
```

</details>

### MC/DC V1 wire schema guards

#### generic_tldr_view_v1.spl:414 T encode refuses an entry that is not V1 schema

- Given a section whose only entry declares the V2 language schema
- Then the V1 encoder emits nothing, so a V2 entry never rides the V1 wire form
   - Expected: generic_template_section_encode_v1(GenericTemplateSectionV1(entries: [v2], digest: "")) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-060
step("Given a section whose only entry declares the V2 language schema")
val v2 = GenericTemplateEntryV1(symbol_id: "a", source_digest: "src:a", visibility_root: "vis:pub",
    active_guard_root: "guard:empty", language_schema: GENERIC_TLDR_VIEW_SCHEMA_V2,
    params: [param(0, "T", "a")], fields: [field("value", "T#0", true)])
step("Then the V1 encoder emits nothing, so a V2 entry never rides the V1 wire form")
expect(generic_template_section_encode_v1(GenericTemplateSectionV1(entries: [v2], digest: ""))).to_equal("")
```

</details>

#### generic_tldr_view_v1.spl:479 T decode rejects an entry whose schema token is not V1

- Given a well-sealed section whose entry header carries a foreign schema token
- Then decoding fails closed naming the schema, before any count is read
   - Expected: decode(sealed(body)).error equals `unsupported entry schema`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-061
step("Given a well-sealed section whose entry header carries a foreign schema token")
val body = fr(GENERIC_TEMPLATE_SECTION_MAGIC_V1) + fr("1") + fr("a") + fr("s") + fr("v") + fr("g") + fr("lang/v1") + fr("0") + fr("0") + fr("0") + fr("")
step("Then decoding fails closed naming the schema, before any count is read")
expect(decode(sealed(body)).error).to_equal("unsupported entry schema")
```

</details>

### MC/DC generic bounds validity

#### generic_tldr_view_v1.spl:189 c1 T negative binder index is invalid

- Given the scenario: generic_tldr_view_v1.spl:189 c1 T negative binder index is invalid
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_bounds_valid_v1(bentry("a", [bnd(-1, "Eq")], "")) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-038
step("Given the scenario: generic_tldr_view_v1.spl:189 c1 T negative binder index is invalid")
step("Then the observed values match the oracle")
expect(generic_bounds_valid_v1(bentry("a", [bnd(-1, "Eq")], ""))).to_equal(false)
```

</details>

#### generic_tldr_view_v1.spl:189 c2 T binder index past the params is invalid

- Given the scenario: generic_tldr_view_v1.spl:189 c2 T binder index past the params is invalid
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_bounds_valid_v1(bentry("a", [bnd(1, "Eq")], "")) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-039
step("Given the scenario: generic_tldr_view_v1.spl:189 c2 T binder index past the params is invalid")
step("Then the observed values match the oracle")
expect(generic_bounds_valid_v1(bentry("a", [bnd(1, "Eq")], ""))).to_equal(false)
```

</details>

#### generic_tldr_view_v1.spl:189 c3 T empty bound key is invalid

- Given the scenario: generic_tldr_view_v1.spl:189 c3 T empty bound key is invalid
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_bounds_valid_v1(bentry("a", [bnd(0, "")], "")) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-040
step("Given the scenario: generic_tldr_view_v1.spl:189 c3 T empty bound key is invalid")
step("Then the observed values match the oracle")
expect(generic_bounds_valid_v1(bentry("a", [bnd(0, "")], ""))).to_equal(false)
```

</details>

#### generic_tldr_view_v1.spl:189 FFF in-range keyed bounds are valid

- Given the scenario: generic_tldr_view_v1.spl:189 FFF in-range keyed bounds are valid
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_bounds_valid_v1(bentry("a", [bnd(0, "Eq"), bnd(0, "Ord")], "")) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-041
step("Given the scenario: generic_tldr_view_v1.spl:189 FFF in-range keyed bounds are valid")
step("Then the observed values match the oracle")
expect(generic_bounds_valid_v1(bentry("a", [bnd(0, "Eq"), bnd(0, "Ord")], ""))).to_equal(true)
```

</details>

### MC/DC bound fingerprint canonical order

#### generic_tldr_view_v1.spl:196/214/220 bound order does not change the fingerprint

- [B, C, A]: A is inserted before B, C stays after it; [A, B, C] appends each bound
   - Expected: bfp([bnd(0, "B"), bnd(0, "C"), bnd(0, "A")]) equals `bfp([bnd(0, "A"), bnd(0, "B"), bnd(0, "C")])`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-042
step("[B, C, A]: A is inserted before B, C stays after it; [A, B, C] appends each bound")
expect(bfp([bnd(0, "B"), bnd(0, "C"), bnd(0, "A")])).to_equal(bfp([bnd(0, "A"), bnd(0, "B"), bnd(0, "C")]))
```

</details>

#### generic_tldr_view_v1.spl:212/218 T duplicate bounds collapse

- Given the scenario: generic_tldr_view_v1.spl:212/218 T duplicate bounds collapse
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: bfp([bnd(0, "A"), bnd(0, "A"), bnd(0, "B")]) equals `bfp([bnd(0, "A"), bnd(0, "B")])`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-043
step("Given the scenario: generic_tldr_view_v1.spl:212/218 T duplicate bounds collapse")
step("Then the observed values match the oracle")
expect(bfp([bnd(0, "A"), bnd(0, "A"), bnd(0, "B")])).to_equal(bfp([bnd(0, "A"), bnd(0, "B")]))
```

</details>

#### generic_tldr_view_v1.spl:214 binder index orders before bound key

- Given the scenario: generic_tldr_view_v1.spl:214 binder index orders before bound key
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: bfp([bnd(1, "A"), bnd(0, "Z")]) equals `bfp([bnd(0, "Z"), bnd(1, "A")])`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-044
step("Given the scenario: generic_tldr_view_v1.spl:214 binder index orders before bound key")
step("Then the observed values match the oracle")
expect(bfp([bnd(1, "A"), bnd(0, "Z")])).to_equal(bfp([bnd(0, "Z"), bnd(1, "A")]))
```

</details>

#### generic_tldr_view_v1.spl:232 no bounds is a distinct fingerprint

- Given the scenario: generic_tldr_view_v1.spl:232 no bounds is a distinct fingerprint
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: bfp([]) == bfp([bnd(0, "A")]) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-045
step("Given the scenario: generic_tldr_view_v1.spl:232 no bounds is a distinct fingerprint")
step("Then the observed values match the oracle")
expect(bfp([]) == bfp([bnd(0, "A")])).to_equal(false)
```

</details>

### MC/DC changed facets

#### generic_tldr_view_v1.spl:279 TT identical entries change nothing

- Given the scenario: generic_tldr_view_v1.spl:279 TT identical entries change nothing
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_template_changed_facets_v1(Some(e), Some(e)).len() equals `0)  # oracle: identical entries differ in no facet`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-046
step("Given the scenario: generic_tldr_view_v1.spl:279 TT identical entries change nothing")
val e = bentry("a", [bnd(0, "Eq")], "body1")
step("Then the observed values match the oracle")
expect(generic_template_changed_facets_v1(Some(e), Some(e)).len()).to_equal(0)  # oracle: identical entries differ in no facet
```

</details>

#### generic_tldr_view_v1.spl:258 T / 279 c2 F body-only edit changes only the body facet

- Given the scenario: generic_tldr_view_v1.spl:258 T / 279 c2 F body-only edit changes only the body facet
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: facet_names(rows) equals `[GENERIC_FACET_BODY_V1]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-047
step("Given the scenario: generic_tldr_view_v1.spl:258 T / 279 c2 F body-only edit changes only the body facet")
val rows = generic_template_changed_facets_v1(Some(bentry("a", [], "body1")), Some(bentry("a", [], "body2")))
step("Then the observed values match the oracle")
expect(facet_names(rows)).to_equal([GENERIC_FACET_BODY_V1])
```

</details>

#### generic_tldr_view_v1.spl:259 T bound-only edit changes only the bound facet

- Given the scenario: generic_tldr_view_v1.spl:259 T bound-only edit changes only the bound facet
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: facet_names(rows) equals `[GENERIC_FACET_BOUND_V1]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-048
step("Given the scenario: generic_tldr_view_v1.spl:259 T bound-only edit changes only the bound facet")
val rows = generic_template_changed_facets_v1(Some(bentry("a", [], "b")), Some(bentry("a", [bnd(0, "Eq")], "b")))
step("Then the observed values match the oracle")
expect(facet_names(rows)).to_equal([GENERIC_FACET_BOUND_V1])
```

</details>

#### generic_tldr_view_v1.spl:259 F signature-only edit changes only the signature facet

- Given the scenario: generic_tldr_view_v1.spl:259 F signature-only edit changes only the signature facet
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: facet_names(generic_template_changed_facets_v1(Some(old_e), Some(new_e))) equals `[GENERIC_FACET_SIGNATURE_V1]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-049
step("Given the scenario: generic_tldr_view_v1.spl:259 F signature-only edit changes only the signature facet")
val old_e = bentry("a", [], "b")
val new_e = GenericTemplateEntryV1(symbol_id: "a", source_digest: "src:a", visibility_root: "vis:pub",
    active_guard_root: "guard:empty", language_schema: GENERIC_TLDR_VIEW_SCHEMA_V1,
    params: [param(0, "T", "a")], fields: [field("value", "i64", false)], bounds: [], body_digest: "b")
step("Then the observed values match the oracle")
expect(facet_names(generic_template_changed_facets_v1(Some(old_e), Some(new_e)))).to_equal([GENERIC_FACET_SIGNATURE_V1])
```

</details>

#### generic_tldr_view_v1.spl:279 c1 F / 282 F / 285 T genesis rows carry no old fingerprint

- Given the scenario: generic_tldr_view_v1.spl:279 c1 F / 282 F / 285 T genesis rows carry no old fingerprint
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: facet_names(rows) equals `[GENERIC_FACET_BODY_V1, GENERIC_FACET_BOUND_V1, GENERIC_FACET_SIGNATURE_V1]`
   - Expected: rows[0].old_fingerprint.is_none() is true
   - Expected: rows[0].new_fingerprint.is_some() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-050
step("Given the scenario: generic_tldr_view_v1.spl:279 c1 F / 282 F / 285 T genesis rows carry no old fingerprint")
val rows = generic_template_changed_facets_v1(None, Some(bentry("a", [], "b")))
step("Then the observed values match the oracle")
expect(facet_names(rows)).to_equal([GENERIC_FACET_BODY_V1, GENERIC_FACET_BOUND_V1, GENERIC_FACET_SIGNATURE_V1])
expect(rows[0].old_fingerprint.is_none()).to_equal(true)
expect(rows[0].new_fingerprint.is_some()).to_equal(true)
```

</details>

#### generic_tldr_view_v1.spl:282 T / 285 F removal rows carry no new fingerprint

- Given the scenario: generic_tldr_view_v1.spl:282 T / 285 F removal rows carry no new fingerprint
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: rows.len() equals `3)  # oracle: body, bound and signature facets`
   - Expected: rows[0].old_fingerprint.is_some() is true
   - Expected: rows[0].new_fingerprint.is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-051
step("Given the scenario: generic_tldr_view_v1.spl:282 T / 285 F removal rows carry no new fingerprint")
val rows = generic_template_changed_facets_v1(Some(bentry("a", [], "b")), None)
step("Then the observed values match the oracle")
expect(rows.len()).to_equal(3)  # oracle: body, bound and signature facets
expect(rows[0].old_fingerprint.is_some()).to_equal(true)
expect(rows[0].new_fingerprint.is_none()).to_equal(true)
```

</details>

#### generic_tldr_view_v1.spl:279 absent on both sides changes nothing

- Given the scenario: generic_tldr_view_v1.spl:279 absent on both sides changes nothing
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_template_changed_facets_v1(None, None).len() equals `0)  # oracle: nothing on either side`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-052
step("Given the scenario: generic_tldr_view_v1.spl:279 absent on both sides changes nothing")
step("Then the observed values match the oracle")
expect(generic_template_changed_facets_v1(None, None).len()).to_equal(0)  # oracle: nothing on either side
```

</details>

### MC/DC section decode: bounds

#### generic_tldr_view_v1.spl:461 T / 464 FFF entry with bounds round-trips

- Given the scenario: generic_tldr_view_v1.spl:461 T / 464 FFF entry with bounds round-trips
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: d.ok is true
   - Expected: d.section.entries[0].bounds.len() equals `2)  # oracle: Eq and Ord were encoded`
   - Expected: d.section.entries[0].bounds[1].bound_key equals `Ord`
   - Expected: d.section.entries[0].body_digest equals `body`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-053
step("Given the scenario: generic_tldr_view_v1.spl:461 T / 464 FFF entry with bounds round-trips")
val s = build_generic_template_section_v1([bentry("a", [bnd(0, "Eq"), bnd(0, "Ord")], "body")])
val d = decode(generic_template_section_encode_v1(s))
step("Then the observed values match the oracle")
expect(d.ok).to_equal(true)
expect(d.section.entries[0].bounds.len()).to_equal(2)  # oracle: Eq and Ord were encoded
expect(d.section.entries[0].bounds[1].bound_key).to_equal("Ord")
expect(d.section.entries[0].body_digest).to_equal("body")
```

</details>

#### generic_tldr_view_v1.spl:454 T entry ends before the bound count

- Given the scenario: generic_tldr_view_v1.spl:454 T entry ends before the bound count
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(raw_section("")).error equals `truncated entry`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-054
step("Given the scenario: generic_tldr_view_v1.spl:454 T entry ends before the bound count")
step("Then the observed values match the oracle")
expect(decode(raw_section("")).error).to_equal("truncated entry")
```

</details>

#### generic_tldr_view_v1.spl:457 c1 T non-numeric bound count

- Given the scenario: generic_tldr_view_v1.spl:457 c1 T non-numeric bound count
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(raw_section(fr("x") + fr(""))).error equals `bad bound count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-055
step("Given the scenario: generic_tldr_view_v1.spl:457 c1 T non-numeric bound count")
step("Then the observed values match the oracle")
expect(decode(raw_section(fr("x") + fr(""))).error).to_equal("bad bound count")
```

</details>

#### generic_tldr_view_v1.spl:457 c2 T bound count exceeds remaining tokens

- Given the scenario: generic_tldr_view_v1.spl:457 c2 T bound count exceeds remaining tokens
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(raw_section(fr("2") + fr("0") + fr("Eq") + fr(""))).error equals `bad bound count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-056
step("Given the scenario: generic_tldr_view_v1.spl:457 c2 T bound count exceeds remaining tokens")
step("Then the observed values match the oracle")
expect(decode(raw_section(fr("2") + fr("0") + fr("Eq") + fr(""))).error).to_equal("bad bound count")
```

</details>

#### generic_tldr_view_v1.spl:464 c1 T negative bound index

- Given the scenario: generic_tldr_view_v1.spl:464 c1 T negative bound index
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(raw_section(fr("1") + fr("-1") + fr("Eq") + fr(""))).error equals `bad bound`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-057
step("Given the scenario: generic_tldr_view_v1.spl:464 c1 T negative bound index")
step("Then the observed values match the oracle")
expect(decode(raw_section(fr("1") + fr("-1") + fr("Eq") + fr(""))).error).to_equal("bad bound")
```

</details>

#### generic_tldr_view_v1.spl:464 c2 T bound index past the params

- Given the scenario: generic_tldr_view_v1.spl:464 c2 T bound index past the params
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(raw_section(fr("1") + fr("1") + fr("Eq") + fr(""))).error equals `bad bound`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-058
step("Given the scenario: generic_tldr_view_v1.spl:464 c2 T bound index past the params")
step("Then the observed values match the oracle")
expect(decode(raw_section(fr("1") + fr("1") + fr("Eq") + fr(""))).error).to_equal("bad bound")
```

</details>

#### generic_tldr_view_v1.spl:464 c3 T empty bound key

- Given the scenario: generic_tldr_view_v1.spl:464 c3 T empty bound key
- Then the observed values match the oracle
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: decode(raw_section(fr("1") + fr("0") + fr("") + fr(""))).error equals `bad bound`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-059
step("Given the scenario: generic_tldr_view_v1.spl:464 c3 T empty bound key")
step("Then the observed values match the oracle")
expect(decode(raw_section(fr("1") + fr("0") + fr("") + fr(""))).error).to_equal("bad bound")
```

</details>

### MC/DC V2 entry validity

#### generic_tldr_view_v1.spl:553-586 T a complete V2 struct entry is valid, also without a body

- Given a V2 struct entry with one parameter, field and bound, and the same entry with no body
- Then both are valid
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: v2_valid(with_body) is true
   - Expected: v2_valid(no_body) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-062
step("Given a V2 struct entry with one parameter, field and bound, and the same entry with no body")
val with_body = v2s("pkg.Box")
val no_body = v2("pkg.Box", "struct", [v2p("pkg.Box", 0, "T")], [field("value", "T#0", true)], [], "")
step("Then both are valid")
expect(v2_valid(with_body)).to_equal(true)
expect(v2_valid(no_body)).to_equal(true)
```

</details>

#### generic_tldr_view_v1.spl:554-563 T each header field broken makes the entry invalid

- Given the valid entry with exactly one header field broken at a time
- Then the valid entry is accepted and none of the broken ones is
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: v2_valid(ok) is true
   - Expected: v2_valid(c) is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 34 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-063
val ok = v2s("pkg.Box")
step("Given the valid entry with exactly one header field broken at a time")
var cases: [GenericTemplateEntryV1] = []
var e = ok
e.language_schema = GENERIC_TLDR_VIEW_SCHEMA_V1
cases.push(e)
e = ok
e.declaration_kind = "trait"
cases.push(e)
e = ok
e.symbol_id = ""
cases.push(e)
e = ok
e.visibility_root = ""
cases.push(e)
e = ok
e.source_digest = "not-a-digest"
cases.push(e)
e = ok
e.instantiation_digest = "not-a-digest"
cases.push(e)
e = ok
e.body_digest = "not-a-digest"
cases.push(e)
e = ok
e.active_guard_root = "not-a-guard"
cases.push(e)
val fn_with_field = v2("pkg.f", "function", [v2p("pkg.f", 0, "T")], [field("value", "T#0", true)], [], "")
cases.push(fn_with_field)
step("Then the valid entry is accepted and none of the broken ones is")
expect(v2_valid(ok)).to_equal(true)
for c in cases:
    expect(v2_valid(c)).to_equal(false)
```

</details>

#### generic_tldr_view_v1.spl:568-586 T each parameter, field and bound rule broken makes the entry invalid

- Given entries whose parameters, fields or bounds break one rule each
- Then none is accepted, while a const parameter is
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: v2_valid(c) is false
   - Expected: v2_valid(const_param) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-064
val sym = "pkg.Box"
step("Given entries whose parameters, fields or bounds break one rule each")
val bad_index = v2(sym, "struct", [GenericParamV1(index: 1, kind: GENERIC_PARAM_KIND_TYPE, binder_id: sym + "#0", display_name: "T")], [], [], "")
val bad_kind = v2(sym, "struct", [GenericParamV1(index: 0, kind: "lifetime", binder_id: sym + "#0", display_name: "T")], [], [], "")
val bad_binder = v2(sym, "struct", [GenericParamV1(index: 0, kind: GENERIC_PARAM_KIND_TYPE, binder_id: "other#0", display_name: "T")], [], [], "")
val empty_name = v2(sym, "struct", [v2p(sym, 0, "")], [], [], "")
val dup_name = v2(sym, "struct", [v2p(sym, 0, "T"), v2p(sym, 1, "T")], [], [], "")
val empty_field = v2(sym, "struct", [v2p(sym, 0, "T")], [field("", "T#0", true)], [], "")
val empty_type = v2(sym, "struct", [v2p(sym, 0, "T")], [field("value", "", true)], [], "")
val dup_field = v2(sym, "struct", [v2p(sym, 0, "T")], [field("value", "T#0", true), field("value", "i64", false)], [], "")
val empty_bound = v2(sym, "struct", [v2p(sym, 0, "T")], [], [bnd(0, "")], "")
val far_bound = v2(sym, "struct", [v2p(sym, 0, "T")], [], [bnd(3, "Eq")], "")
val cases = [bad_index, bad_kind, bad_binder, empty_name, dup_name, empty_field, empty_type, dup_field, empty_bound, far_bound]
val const_param = v2(sym, "struct", [GenericParamV1(index: 0, kind: GENERIC_PARAM_KIND_CONST, binder_id: sym + "#0", display_name: "N")], [], [], "")
step("Then none is accepted, while a const parameter is")
for c in cases:
    expect(v2_valid(c)).to_equal(false)
expect(v2_valid(const_param)).to_equal(true)
```

</details>

### MC/DC V2 identity and facets

#### generic_tldr_view_v1.spl:601-610 T an invalid entry has no summary or TemplateId

- Given a valid entry and the same entry with the V1 schema
- Then only the valid entry has a summary digest and a tagged TemplateId
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: generic_template_summary_digest_v2(bad) equals ``
   - Expected: generic_template_id_v2(bad) equals ``


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-065
step("Given a valid entry and the same entry with the V1 schema")
var bad = v2s("pkg.Box")
bad.language_schema = GENERIC_TLDR_VIEW_SCHEMA_V1
step("Then only the valid entry has a summary digest and a tagged TemplateId")
expect(generic_template_summary_digest_v2(bad)).to_equal("")
expect(generic_template_id_v2(bad)).to_equal("")
expect(generic_template_id_v2(v2s("pkg.Box"))).to_start_with("sha256:")
```

</details>

#### generic_tldr_view_v1.spl:611-646 bound order and duplicates do not change the V2 bound facet

- Given the same bounds listed in different orders, with a duplicate
- Then the bound fingerprints match, and a different bound set differs
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: a.bound_fingerprint equals `b.bound_fingerprint`
   - Expected: a.bound_fingerprint == generic_template_facets_v2(fewer).unwrap().bound_fingerprint is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-066
val sym = "pkg.Map"
val ps = [v2p(sym, 0, "K"), v2p(sym, 1, "V")]
step("Given the same bounds listed in different orders, with a duplicate")
val shuffled = v2(sym, "struct", ps, [], [bnd(1, "Ord"), bnd(0, "Hash"), bnd(1, "Clone"), bnd(0, "Eq"), bnd(0, "Hash")], "")
val sorted = v2(sym, "struct", ps, [], [bnd(0, "Eq"), bnd(0, "Hash"), bnd(1, "Clone"), bnd(1, "Ord")], "")
val fewer = v2(sym, "struct", ps, [], [bnd(0, "Eq")], "")
val a = generic_template_facets_v2(shuffled).unwrap()
val b = generic_template_facets_v2(sorted).unwrap()
step("Then the bound fingerprints match, and a different bound set differs")
expect(a.bound_fingerprint).to_equal(b.bound_fingerprint)
expect(a.bound_fingerprint == generic_template_facets_v2(fewer).unwrap().bound_fingerprint).to_equal(false)
```

</details>

#### generic_tldr_view_v1.spl:648-674 invalid sides fail closed and valid sides report changed facets

- Given changed-facet requests with an invalid old side, an invalid new side, nothing, and a body edit
- Then invalid sides are errors and the body edit changes only the body facet
   - Exec capture: after_step
   - Evidence: execution result verified by 5 expected checks
   - Expected: generic_template_facets_v2(bad).unwrap_err() equals `invalid v2 template`
   - Expected: bad_old.unwrap_err() equals `invalid v2 template`
   - Expected: bad_new.unwrap_err() equals `invalid v2 template`
   - Expected: nothing.unwrap().len() equals `0)  # oracle: nothing on either side`
   - Expected: facet_names(body.unwrap()) equals `[GENERIC_FACET_BODY_V1]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 17 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-067
var bad = v2s("pkg.Box")
bad.symbol_id = ""
val old_e = v2s("pkg.Box")
var new_e = v2s("pkg.Box")
new_e.body_digest = sha256_text("body-2")
step("Given changed-facet requests with an invalid old side, an invalid new side, nothing, and a body edit")
val bad_old = generic_template_changed_facets_v2(Some(bad), Some(old_e))
val bad_new = generic_template_changed_facets_v2(Some(old_e), Some(bad))
val nothing = generic_template_changed_facets_v2(None, None)
val body = generic_template_changed_facets_v2(Some(old_e), Some(new_e))
step("Then invalid sides are errors and the body edit changes only the body facet")
expect(generic_template_facets_v2(bad).unwrap_err()).to_equal("invalid v2 template")
expect(bad_old.unwrap_err()).to_equal("invalid v2 template")
expect(bad_new.unwrap_err()).to_equal("invalid v2 template")
expect(nothing.unwrap().len()).to_equal(0)  # oracle: nothing on either side
expect(facet_names(body.unwrap())).to_equal([GENERIC_FACET_BODY_V1])
```

</details>

### MC/DC V2 section build and encode

#### generic_tldr_view_v1.spl:714-753 build sorts entries and refuses invalid or duplicate entries

- Given five entries out of order, an invalid entry, and a duplicate
- Then the section is sorted and both refusals are reported
   - Exec capture: after_step
   - Evidence: execution result verified by 3 expected checks
   - Expected: syms(built) equals `["a", "b", "c", "d", "e"]`
   - Expected: invalid.unwrap_err() equals `invalid v2 template`
   - Expected: dup.unwrap_err() equals `invalid or oversized v2 section`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-068
step("Given five entries out of order, an invalid entry, and a duplicate")
val built = build_generic_template_section_v2([v2s("e"), v2s("b"), v2s("d"), v2s("a"), v2s("c")]).unwrap()
var bad = v2s("x")
bad.declaration_kind = "trait"
val invalid = build_generic_template_section_v2([bad])
val dup = build_generic_template_section_v2([v2s("a"), v2s("a")])
step("Then the section is sorted and both refusals are reported")
expect(syms(built)).to_equal(["a", "b", "c", "d", "e"])
expect(invalid.unwrap_err()).to_equal("invalid v2 template")
expect(dup.unwrap_err()).to_equal("invalid or oversized v2 section")
```

</details>

#### generic_tldr_view_v1.spl:755-758 encode refuses a section whose seal does not match

- Given a built section with its digest replaced
- Then the original encodes and the resealed one is refused
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: good.is_ok() is true
   - Expected: generic_template_section_encode_v2(s).unwrap_err() equals `invalid v2 section seal`


<details>
<summary>Executable SSpec</summary>

Runnable source: 8 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-069
step("Given a built section with its digest replaced")
var s = build_generic_template_section_v2([v2s("a")]).unwrap()
val good = generic_template_section_encode_v2(s)
s.digest = sha256_text("other")
step("Then the original encodes and the resealed one is refused")
expect(good.is_ok()).to_equal(true)
expect(generic_template_section_encode_v2(s).unwrap_err()).to_equal("invalid v2 section seal")
```

</details>

### MC/DC V2 section decode

#### generic_tldr_view_v1.spl:805-862 a sealed V2 section round-trips

- Given the encoded section of two entries
- Then it decodes with both entries, bounds and generic flags intact
   - Exec capture: after_step
   - Evidence: execution result verified by 4 expected checks
   - Expected: d.ok is true
   - Expected: syms(d.section) equals `["a", "b"]`
   - Expected: d.section.entries[0].fields[0].generic is true
   - Expected: d.section.entries[0].bounds[0].bound_key equals `Eq`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-070
step("Given the encoded section of two entries")
val wire = v2_wire([v2s("b"), v2s("a")])
val d = generic_template_section_decode_v2(wire)
step("Then it decodes with both entries, bounds and generic flags intact")
expect(d.ok).to_equal(true)
expect(syms(d.section)).to_equal(["a", "b"])
expect(d.section.entries[0].fields[0].generic).to_equal(true)
expect(d.section.entries[0].bounds[0].bound_key).to_equal("Eq")
```

</details>

#### generic_tldr_view_v1.spl:768-795 malformed frames are refused by the byte reader

- Given frames with a non-digit, a leading zero, nine digits, no digits, no colon, and a length past the end
- Then every one is refused as an invalid frame
   - Exec capture: after_step
   - Evidence: execution result verified by 1 expected check
   - Expected: generic_template_section_decode_v2(data).error equals `invalid v2 UTF8 frame`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-071
step("Given frames with a non-digit, a leading zero, nine digits, no digits, no colon, and a length past the end")
val inputs = ["a:x", "/:x", "01:x", "123456789:x", ":x", "12", "5:ab"]
step("Then every one is refused as an invalid frame")
for data in inputs:
    expect(generic_template_section_decode_v2(data).error).to_equal("invalid v2 UTF8 frame")
```

</details>

#### generic_tldr_view_v1.spl:812-815 magic and entry count are checked

- Given too few tokens, a foreign magic, and empty, zero-padded, six-digit and over-limit counts
- Then the magic and count refusals are reported
   - Exec capture: after_step
   - Evidence: execution result verified by 6 expected checks
   - Expected: v2_err(m) equals `v2 magic required`
   - Expected: v2_err(fr("d") + fr("other/v2") + fr("0")) equals `v2 magic required`
   - Expected: v2_err(m + fr("")) equals `invalid v2 entry count`
   - Expected: v2_err(m + fr("01")) equals `invalid v2 entry count`
   - Expected: v2_err(m + fr("123456")) equals `invalid v2 entry count`
   - Expected: v2_err(m + fr("99999")) equals `invalid v2 entry count`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-072
step("Given too few tokens, a foreign magic, and empty, zero-padded, six-digit and over-limit counts")
val m = fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V2)
step("Then the magic and count refusals are reported")
expect(v2_err(m)).to_equal("v2 magic required")
expect(v2_err(fr("d") + fr("other/v2") + fr("0"))).to_equal("v2 magic required")
expect(v2_err(m + fr(""))).to_equal("invalid v2 entry count")
expect(v2_err(m + fr("01"))).to_equal("invalid v2 entry count")
expect(v2_err(m + fr("123456"))).to_equal("invalid v2 entry count")
expect(v2_err(m + fr("99999"))).to_equal("invalid v2 entry count")
```

</details>

#### generic_tldr_view_v1.spl:819-852 every per-entry count and flag is checked

- Given entries truncated or malformed at each count and the generic flag
- Then each refusal names the field that failed
   - Exec capture: after_step
   - Evidence: execution result verified by 9 expected checks
   - Expected: v2_err(truncated) equals `truncated v2 entry`
   - Expected: v2_err(v2_head("x") + fr("0")) equals `invalid v2 binder count`
   - Expected: v2_err(v2_head("1") + fr("0")) equals `invalid v2 binder count`
   - Expected: v2_err(v2_head("0") + fr("x") + fr("0")) equals `invalid v2 field count`
   - Expected: v2_err(v2_head("0") + fr("1") + fr("f")) equals `invalid v2 field count`
   - Expected: v2_err(v2_head("0") + fr("1") + fr("f") + fr("T") + fr("2") + fr("0") + tail4) equals `invalid v2 generic flag`
   - Expected: v2_err(v2_head("0") + fr("0") + fr("x") + tail4) equals `invalid v2 bound count`
   - Expected: v2_err(v2_head("0") + fr("0") + fr("1") + tail4) equals `invalid v2 bound count`
   - Expected: v2_err(v2_head("0") + fr("0") + fr("1") + fr("0") + fr("Eq") + tail4) equals `invalid v2 bound index`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-073
step("Given entries truncated or malformed at each count and the generic flag")
val tail4 = fr("b") + fr("k") + fr("s") + fr("i")
val truncated = fr("d") + fr(GENERIC_TEMPLATE_SECTION_MAGIC_V2) + fr("1") + fr("a")
step("Then each refusal names the field that failed")
expect(v2_err(truncated)).to_equal("truncated v2 entry")
expect(v2_err(v2_head("x") + fr("0"))).to_equal("invalid v2 binder count")
expect(v2_err(v2_head("1") + fr("0"))).to_equal("invalid v2 binder count")
expect(v2_err(v2_head("0") + fr("x") + fr("0"))).to_equal("invalid v2 field count")
expect(v2_err(v2_head("0") + fr("1") + fr("f"))).to_equal("invalid v2 field count")
expect(v2_err(v2_head("0") + fr("1") + fr("f") + fr("T") + fr("2") + fr("0") + tail4)).to_equal("invalid v2 generic flag")
expect(v2_err(v2_head("0") + fr("0") + fr("x") + tail4)).to_equal("invalid v2 bound count")
expect(v2_err(v2_head("0") + fr("0") + fr("1") + tail4)).to_equal("invalid v2 bound count")
expect(v2_err(v2_head("0") + fr("0") + fr("1") + fr("0") + fr("Eq") + tail4)).to_equal("invalid v2 bound index")
```

</details>

#### generic_tldr_view_v1.spl:853-860 trailing frames and a broken seal are refused

- Given a valid wire with an extra frame, and one whose digest token is replaced
- Then both are refused
   - Exec capture: after_step
   - Evidence: execution result verified by 2 expected checks
   - Expected: v2_err(wire + fr("x")) equals `trailing v2 frames`
   - Expected: v2_err(wire.replace(seal, sha256_text("other"))) equals `invalid v2 section seal or canonical form`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-GEN-COV-GTV-074
step("Given a valid wire with an extra frame, and one whose digest token is replaced")
val wire = v2_wire([v2s("a")])
val seal = build_generic_template_section_v2([v2s("a")]).unwrap().digest
step("Then both are refused")
expect(v2_err(wire + fr("x"))).to_equal("trailing v2 frames")
expect(v2_err(wire.replace(seal, sha256_text("other")))).to_equal("invalid v2 section seal or canonical form")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 74 |
| Active scenarios | 74 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-GEN-COV-GTV-001`
- `REQ-GEN-COV-GTV-074`
- `REQ-GEN-COV-GTV-002`
- `REQ-GEN-COV-GTV-003`
- `REQ-GEN-COV-GTV-004`
- `REQ-GEN-COV-GTV-005`
- `REQ-GEN-COV-GTV-006`
- `REQ-GEN-COV-GTV-007`
- `REQ-GEN-COV-GTV-008`
- `REQ-GEN-COV-GTV-009`
- `REQ-GEN-COV-GTV-010`
- `REQ-GEN-COV-GTV-011`
- `REQ-GEN-COV-GTV-012`
- `REQ-GEN-COV-GTV-013`
- `REQ-GEN-COV-GTV-014`
- `REQ-GEN-COV-GTV-015`
- `REQ-GEN-COV-GTV-016`
- `REQ-GEN-COV-GTV-017`
- `REQ-GEN-COV-GTV-018`
- `REQ-GEN-COV-GTV-019`
- `REQ-GEN-COV-GTV-020`
- `REQ-GEN-COV-GTV-021`
- `REQ-GEN-COV-GTV-022`
- `REQ-GEN-COV-GTV-023`
- `REQ-GEN-COV-GTV-024`
- `REQ-GEN-COV-GTV-025`
- `REQ-GEN-COV-GTV-026`
- `REQ-GEN-COV-GTV-027`
- `REQ-GEN-COV-GTV-028`
- `REQ-GEN-COV-GTV-029`
- `REQ-GEN-COV-GTV-030`
- `REQ-GEN-COV-GTV-031`
- `REQ-GEN-COV-GTV-032`
- `REQ-GEN-COV-GTV-033`
- `REQ-GEN-COV-GTV-034`
- `REQ-GEN-COV-GTV-035`
- `REQ-GEN-COV-GTV-036`
- `REQ-GEN-COV-GTV-037`
- `REQ-GEN-COV-GTV-060`
- `REQ-GEN-COV-GTV-061`
- `REQ-GEN-COV-GTV-038`
- `REQ-GEN-COV-GTV-039`
- `REQ-GEN-COV-GTV-040`
- `REQ-GEN-COV-GTV-041`
- `REQ-GEN-COV-GTV-042`
- `REQ-GEN-COV-GTV-043`
- `REQ-GEN-COV-GTV-044`
- `REQ-GEN-COV-GTV-045`
- `REQ-GEN-COV-GTV-046`
- `REQ-GEN-COV-GTV-047`
- `REQ-GEN-COV-GTV-048`
- `REQ-GEN-COV-GTV-049`
- `REQ-GEN-COV-GTV-050`
- `REQ-GEN-COV-GTV-051`
- `REQ-GEN-COV-GTV-052`
- `REQ-GEN-COV-GTV-053`
- `REQ-GEN-COV-GTV-054`
- `REQ-GEN-COV-GTV-055`
- `REQ-GEN-COV-GTV-056`
- `REQ-GEN-COV-GTV-057`
- `REQ-GEN-COV-GTV-058`
- `REQ-GEN-COV-GTV-059`
- `REQ-GEN-COV-GTV-062`
- `REQ-GEN-COV-GTV-063`
- `REQ-GEN-COV-GTV-064`
- `REQ-GEN-COV-GTV-065`
- `REQ-GEN-COV-GTV-066`
- `REQ-GEN-COV-GTV-067`
- `REQ-GEN-COV-GTV-068`
- `REQ-GEN-COV-GTV-069`
- `REQ-GEN-COV-GTV-070`
- `REQ-GEN-COV-GTV-071`
- `REQ-GEN-COV-GTV-072`
- `REQ-GEN-COV-GTV-073`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `522e8277eb7b9977ef3bd4d8bb7f01e3d8aef1029af8c0ff536c8d9790a5ba02`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `522e8277eb7b9977ef3bd4d8bb7f01e3d8aef1029af8c0ff536c8d9790a5ba02`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `522e8277eb7b9977ef3bd4d8bb7f01e3d8aef1029af8c0ff536c8d9790a5ba02`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **100/100**; effective score: **100/100**; blockers: **0**.

SSpec documentization score: 100/100
source: 01_unit/compiler/cache/coverage/generic_tldr_view_v1_mcdc_spec.spl
mirror: doc/06_spec/01_unit/compiler/cache/coverage/generic_tldr_view_v1_mcdc_spec.md (current)
findings: 0 blockers: 0
  narrative=100 structure=100 oracle=100
  traceability=100 evidence=100 coverage=100 maintainability=100
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
<!-- sspec-maintain:scorecard:end -->
