# json_value_typed_spec

> Purpose: Prove the any-free typed JSON parser (std.common.json.value).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# json_value_typed_spec

Purpose: Prove the any-free typed JSON parser (std.common.json.value).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/common/json/json_value_typed_spec.spl` |
| Updated | 2026-12-01 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: Prove the any-free typed JSON parser (std.common.json.value).
Audience: compiler and tooling engineers who maintain compiled JSON consumers.

## Scenarios

### typed JSON values (std.common.json.value)

#### reads object members by key, last duplicate wins

- Verify: object members by key with last-value-wins duplicates
   - Expected: json_value_type(root) equals `object`
   - Expected: json_value_as_text(json_value_get(root, "name").unwrap()).unwrap() equals `y`
   - Expected: json_value_get(root, "missing").is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: object members by key with last-value-wins duplicates")
# @req: REQ-LIB-COMMON-001
val root = json_parse_value("{\"name\": \"x\", \"n\": 1, \"name\": \"y\"}").unwrap()
expect(json_value_type(root)).to_equal("object")
expect(json_value_as_text(json_value_get(root, "name").unwrap()).unwrap()).to_equal("y")
expect(json_value_get(root, "missing").is_none()).to_equal(true)
```

</details>

#### parses arrays in order

- Verify: arrays keep element order
   - Expected: items.len() equals `3`
   - Expected: json_value_as_text(items[0]).unwrap() equals `a`
   - Expected: json_value_type(items[1]) equals `boolean`
   - Expected: json_value_type(items[2]) equals `null`


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: arrays keep element order")
# @req: REQ-LIB-COMMON-001
val items = json_value_as_array(json_parse_value("[\"a\", true, null]").unwrap()).unwrap()
expect(items.len()).to_equal(3)
expect(json_value_as_text(items[0]).unwrap()).to_equal("a")
expect(json_value_type(items[1])).to_equal("boolean")
expect(json_value_type(items[2])).to_equal("null")
```

</details>

#### distinguishes int and float numbers but widens both

- Verify: Int for integral tokens, Float otherwise
   - Expected: first_is_int is true
   - Expected: third_is_float is true
   - Expected: json_value_as_number(items[1]).unwrap() equals `-7.0`
   - Expected: json_value_as_number(items[3]).unwrap() equals `2000.0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: Int for integral tokens, Float otherwise")
# @req: REQ-LIB-COMMON-001
val items = json_value_as_array(json_parse_value("[42, -7, 1.5, 2e3]").unwrap()).unwrap()
val first_is_int = match items[0]:
    case Int(v): v == 42
    case _: false
expect(first_is_int).to_equal(true)
val third_is_float = match items[2]:
    case Float(_): true
    case _: false
expect(third_is_float).to_equal(true)
expect(json_value_as_number(items[1]).unwrap()).to_equal(-7.0)
expect(json_value_as_number(items[3]).unwrap()).to_equal(2000.0)
```

</details>

#### unescapes strings

- Verify: string escapes decode
   - Expected: json_value_as_text(value).unwrap() equals `a\nbA`


<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: string escapes decode")
# @req: REQ-LIB-COMMON-001
val value = json_parse_value("\"a\\nb\\u0041\"").unwrap()
expect(json_value_as_text(value).unwrap()).to_equal("a\nbA")
```

</details>

#### reports the dynamic parser's error messages

- Verify: malformed input yields Err with the same message
   - Expected: json_parse_value("").is_err() is true
   - Expected: json_parse_value("[1, 2").err().unwrap() equals `Unclosed array`
   - Expected: json_parse_value("{\"a\": 1,}").err().unwrap() equals `Trailing comma in object`
   - Expected: json_parse_value("1 2").err().unwrap() equals `Unexpected trailing tokens`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify: malformed input yields Err with the same message")
# @req: REQ-LIB-COMMON-001
expect(json_parse_value("").is_err()).to_equal(true)
expect(json_parse_value("[1, 2").err().unwrap()).to_equal("Unclosed array")
expect(json_parse_value("{\"a\": 1,}").err().unwrap()).to_equal("Trailing comma in object")
expect(json_parse_value("1 2").err().unwrap()).to_equal("Unexpected trailing tokens")
```

</details>

#### preserves strict JSON types and rejects over-budget or ambiguous receipts

- Parse a document obeying the byte, token and depth budgets
   - Expected: json_value_as_bool(json_value_get(root, "passes").unwrap()).unwrap() is true
   - Expected: json_value_as_bool(json_value_get(root, "other").unwrap()).is_none() is true
- Reject each exceeded budget and a duplicate decoded member


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Parse a document obeying the byte, token and depth budgets")
val source = "{\"passes\": true, \"other\": \"true\"}"
val valid = JsonParseLimits(max_source_bytes: source.byte_len(), max_tokens: 9, max_depth: 1)
val root = json_parse_value_strict_bounded(source, valid).unwrap()
expect(json_value_as_bool(json_value_get(root, "passes").unwrap()).unwrap()).to_equal(true)
expect(json_value_as_bool(json_value_get(root, "other").unwrap()).is_none()).to_equal(true)

step("Reject each exceeded budget and a duplicate decoded member")
val bytes_limit = JsonParseLimits(max_source_bytes: source.byte_len() - 1, max_tokens: 9, max_depth: 1)
val tokens_limit = JsonParseLimits(max_source_bytes: source.byte_len(), max_tokens: 8, max_depth: 1)
expect(json_parse_value_strict_bounded(source, bytes_limit).err().unwrap()).to_contain("max_source_bytes")
expect(json_parse_value_strict_bounded(source, tokens_limit).err().unwrap()).to_contain("max_tokens")
expect(json_parse_value_strict_bounded("{\"a\": []}", valid).err().unwrap()).to_contain("max_depth")
expect(json_parse_value_strict_bounded("{\"a\": true, \"\\u0061\": false}", valid).err().unwrap()).to_contain("Duplicate object key")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 6 |
| Active scenarios | 6 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
