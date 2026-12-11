# Jit Object Scope Token Specification

> Tests covering object release tokens.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Jit Object Scope Token Specification

## Scenarios

### object release tokens

#### permits a live creating scope and rejects its token after retirement

- Open a scope and capture its identity
- Open another scope and check the original token
   - Expected: began is true
   - Expected: live equals `1`
   - Expected: ended is true
   - Expected: retired equals `0`
   - Expected: reopened is true
   - Expected: other equals `0`
   - Expected: finished is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Open a scope and capture its identity")
val began = rt_transient_array_scope_begin()
val identity = rt_transient_array_scope_identity_v1()
val token = 0 - identity
val live = rt_object_release_ok(token)
val ended = rt_transient_array_scope_end()
val retired = rt_object_release_ok(token)
step("Open another scope and check the original token")
val reopened = rt_transient_array_scope_begin()
val other = rt_object_release_ok(token)
val finished = rt_transient_array_scope_end()
expect(began).to_equal(true)
expect(identity).to_be_greater_than(0)
expect(live).to_equal(1)
expect(ended).to_equal(true)
expect(retired).to_equal(0)
expect(reopened).to_equal(true)
expect(other).to_equal(0)
expect(finished).to_equal(true)
```

</details>

#### distinguishes an unowned object from one whose release belongs elsewhere

- Check the two scope-independent ownership tokens
   - Expected: rt_object_release_ok(1) equals `1`
   - Expected: rt_object_release_ok(0) equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 3 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check the two scope-independent ownership tokens")
expect(rt_object_release_ok(1)).to_equal(1)
expect(rt_object_release_ok(0)).to_equal(0)
```

</details>

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler_core/interpreter/jit_object_scope_token_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests covering object release tokens.
- object release tokens

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
