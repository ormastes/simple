# Signed z-index CSS Declaration Parse Prevention

> Prevention spec for `web_render_negative_z_index_parsed_positive_2026-11-28`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Signed z-index CSS Declaration Parse Prevention

Prevention spec for `web_render_negative_z_index_parsed_positive_2026-11-28`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Other |
| Status | Active |
| Source | `test/01_unit/browser_engine/signed_z_index_declaration_parse_prevention_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

Prevention spec for `web_render_negative_z_index_parsed_positive_2026-11-28`.
Verifies that `parse_signed_leading_int` and CSS declaration `z-index` parsing preserve
negative, zero, and positive integers instead of stripping `-` via unsigned `parse_int`.

## Scenarios

### signed z-index declaration parsing

#### preserves negative, zero, and positive integers in parse_signed_leading_int

<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
expect(parse_signed_leading_int("-1")).to_equal(-1)
expect(parse_signed_leading_int("-5")).to_equal(-5)
expect(parse_signed_leading_int("-42px")).to_equal(-42)
expect(parse_signed_leading_int("0")).to_equal(0)
expect(parse_signed_leading_int("12")).to_equal(12)
expect(parse_signed_leading_int("+7")).to_equal(7)
```

</details>

#### applies negative z-index declarations to Style without dropping the sign

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val neg = apply_decls(renderer_default_style(), "position: absolute; z-index: -5", 16)
expect(neg.z_index).to_equal(-5)
val pos = apply_decls(renderer_default_style(), "position: absolute; z-index: 5", 16)
expect(pos.z_index).to_equal(5)
expect(neg.z_index < pos.z_index).to_equal(true)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
