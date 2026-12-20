# Regex Candidate Verify Range Prevention Specification

> 1. expect(regex_matches_at)
> 2. expect(regex_is_match_compiled)

<!-- sdn-diagram:id=regex_candidate_verify_range_prevention_spec.arch -->
<details class="sdn-source">
<summary>SDN source</summary>

```sdn id=regex_candidate_verify_range_prevention_spec.arch hash=sha256:auto render=ascii
@layout dag
@direction LR

regex_candidate_verify_range_prevention_spec -> std
```

</details>

<details class="sdn-ascii" open>
<summary>Diagram</summary>

```ascii generated-from=regex_candidate_verify_range_prevention_spec.arch hash=sha256:auto
# run: simple md-diagram-update
```

</details>
<!-- sdn-diagram:end -->

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Regex Candidate Verify Range Prevention Specification

## Scenarios

### Regex Candidate Verify Range Prevention

#### verifies lowercase range [a-z]+ at candidate offsets

1. regex_compile(r"[a-z]+")
2. regex_matches_at at offsets 0, 3, -1, 8, 99
3. regex_is_match_compiled on matching and non-matching inputs


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val re = regex_compile(r"[a-z]+")
expect(regex_matches_at(re, "alpha123", 0)).to_equal(true)
expect(regex_matches_at(re, "123abc45", 3)).to_equal(true)
expect(regex_matches_at(re, "123abc45", 0)).to_equal(false)
expect(regex_matches_at(re, "123abc45", -1)).to_equal(false)
expect(regex_matches_at(re, "123abc45", 8)).to_equal(false)
expect(regex_matches_at(re, "123abc45", 99)).to_equal(false)
expect(regex_is_match_compiled(re, "ID=xyz")).to_equal(true)
expect(regex_is_match_compiled(re, "UPPER_ONLY")).to_equal(false)
```

</details>

#### verifies hex range [0-9a-f]+ across candidate offsets

1. regex_compile(r"[0-9a-f]+")
2. regex_matches_at at offsets 0, 2, 1, -1, 11, 64
3. regex_is_match_compiled on hex and non-hex inputs


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val hex_re = regex_compile(r"[0-9a-f]+")
expect(regex_matches_at(hex_re, "deadbeef", 0)).to_equal(true)
expect(regex_matches_at(hex_re, "0xdeadbeef!", 2)).to_equal(true)
expect(regex_matches_at(hex_re, "0xdeadbeef!", 1)).to_equal(false)
expect(regex_matches_at(hex_re, "0xdeadbeef!", -1)).to_equal(false)
expect(regex_matches_at(hex_re, "0xdeadbeef!", 11)).to_equal(false)
expect(regex_matches_at(hex_re, "0xdeadbeef!", 64)).to_equal(false)
expect(regex_is_match_compiled(hex_re, "tag=09af")).to_equal(true)
expect(regex_is_match_compiled(hex_re, "ghij")).to_equal(false)
```

</details>

#### verifies mixed uppercase, digit, underscore, and hyphen range [A-Z0-9_-]+

1. regex_compile(r"[A-Z0-9_-]+")
2. regex_matches_at at offsets 0, 3, -1, 13, 50
3. regex_is_match_compiled on identifier and lowercase inputs


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val ident_re = regex_compile(r"[A-Z0-9_-]+")
expect(regex_matches_at(ident_re, "REQ-42_OK", 0)).to_equal(true)
expect(regex_matches_at(ident_re, "id:REQ-42_OK!", 3)).to_equal(true)
expect(regex_matches_at(ident_re, "id:REQ-42_OK!", 0)).to_equal(false)
expect(regex_matches_at(ident_re, "id:REQ-42_OK!", -1)).to_equal(false)
expect(regex_matches_at(ident_re, "id:REQ-42_OK!", 13)).to_equal(false)
expect(regex_matches_at(ident_re, "id:REQ-42_OK!", 50)).to_equal(false)
expect(regex_is_match_compiled(ident_re, "key=A_9-Z")).to_equal(true)
expect(regex_is_match_compiled(ident_re, "lowercase")).to_equal(false)
```

</details>

#### reuses compiled NFA patterns repeatedly across candidates

1. Repeated regex_matches_at and regex_is_match_compiled calls across compiled patterns


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val lower_re = regex_compile(r"[a-z]+")
val hex_re = regex_compile(r"[0-9a-f]+")
val samples = ["aa", "bb01", "zz99", "cafe", "beef"]
var idx = 0
while idx < samples.len():
    val s = samples[idx]
    expect(regex_matches_at(lower_re, s, 0)).to_equal(true)
    expect(regex_is_match_compiled(lower_re, s)).to_equal(true)
    idx = idx + 1
expect(regex_matches_at(hex_re, "0123456789abcdef", 0)).to_equal(true)
expect(regex_matches_at(hex_re, "0123456789abcdef", 10)).to_equal(true)
expect(regex_matches_at(hex_re, "0123456789abcdef", 16)).to_equal(false)
expect(regex_is_match_compiled(hex_re, "0123456789abcdef")).to_equal(true)
expect(regex_matches_at(lower_re, "ok", 0)).to_equal(true)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/tooling/regex_candidate_verify_range_prevention_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering:
- Regex Candidate Verify Range Prevention

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
