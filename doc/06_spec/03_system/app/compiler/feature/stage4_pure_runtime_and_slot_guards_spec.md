# Stage 4 pure runtime ownership and narrow slot guards

> Verifies pure-Simple Stage 4 provider routing, transitive archive ownership closure, contextual integer slot range enforcement, typed floating-point filter/reduce pipelines, fresh text loop ownership, and early struct wrapper scope cleanup.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Stage 4 pure runtime ownership and narrow slot guards

Verifies pure-Simple Stage 4 provider routing, transitive archive ownership closure, contextual integer slot range enforcement, typed floating-point filter/reduce pipelines, fresh text loop ownership, and early struct wrapper scope cleanup.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Tooling |
| Status | Active |
| Requirements | N/A |
| Plan | doc/03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_plan_2026-12-10.md |
| Design | doc/05_design/runtime/stage4_pure_family_admission.md |
| Research | N/A |
| Source | `test/03_system/app/compiler/feature/stage4_pure_runtime_and_slot_guards_spec.spl` |
| Updated | 2026-12-15 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Verifies pure-Simple Stage 4 provider routing, transitive archive ownership closure, contextual integer slot range enforcement, typed floating-point filter/reduce pipelines, fresh text loop ownership, and early struct wrapper scope cleanup.

## Examples

```simple
val pin = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
var options = NativeLinkOptions.default()
options.target_triple = "aarch64-unknown-linux-gnu"
options.stage4_compiler_hash = "stage3-admitted-fixture"
expect(llvm_stage4_pure_route_v1("simple", pin, "linux", "aarch64", options,
    "simple-core", "", false, "").unwrap()).to_be(true)
```

## Scenarios

### Stage 4 pure runtime and slot guards

#### enforces pure Stage 4 policy route and unique archive ownership

- Accept an exact pinned pure-Simple LLVM route and reject unpinned or fallback owners
- Resolve unique transitive archive owners and reject ambiguous providers
   - Expected: selected equals `[0, 1]`
   - Expected: rows equals `["rt_array_new=array", "rt_malloc=memory"]`


<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Accept an exact pinned pure-Simple LLVM route and reject unpinned or fallback owners")
val pin = "0123456789abcdef0123456789abcdef0123456789abcdef0123456789abcdef"
var options = NativeLinkOptions.default()
options.target_triple = "aarch64-unknown-linux-gnu"
options.stage4_compiler_hash = "stage3-admitted-fixture"
expect(llvm_stage4_pure_route_v1("simple", pin, "linux", "aarch64", options,
    "simple-core", "", false, "").unwrap()).to_be(true)
expect(llvm_stage4_pure_route_v1("c", pin, "linux", "aarch64", options,
    "simple-core", "", false, "").is_err()).to_be(true)
expect(llvm_stage4_pure_route_v1("simple", "", "linux", "aarch64", options,
    "simple-core", "", false, "").is_err()).to_be(true)
expect(llvm_stage4_pure_route_v1("simple", pin, "linux", "aarch64", options,
    "core-c-bootstrap", "", false, "").is_err()).to_be(true)

step("Resolve unique transitive archive owners and reject ambiguous providers")
val roots = ["rt_array_new"]
val arrays = "0001 T rt_array_new\n                 U rt_malloc\n"
val memory = "0002 T rt_malloc\n"
val (selected, rows) = stage4_resolve_requested_archive_owners(
    roots,
    ["array", "memory", "text"],
    [arrays, memory, "0003 T rt_text_len\n"],
    false
).unwrap()
expect(selected).to_equal([0, 1])
expect(rows).to_equal(["rt_array_new=array", "rt_malloc=memory"])
expect(stage4_resolve_requested_archive_owners(
    roots,
    ["array", "memory", "dup_memory"],
    [arrays, memory, memory],
    false
).is_err()).to_be(true)
```

</details>

#### accepts valid boundary narrow slots and rejects overflowing literals in HIR lowering

- Lower boundary-valid u8 and i8 module, local, and call slots without errors
   - Expected: lower_narrow_slot_errors(valid_src) equals `[]`
- Reject overflowing u8 local and call arguments with E1003 diagnostics


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Lower boundary-valid u8 and i8 module, local, and call slots without errors")
val valid_src = "fn take_byte(value: u8) -> i64:\n    value as i64\nfn main() -> i64:\n    val ok: u8 = 255\n    var bounds: [i8] = [-128, 127]\n    bounds[0] = -128\n    take_byte(ok)\n"
expect(lower_narrow_slot_errors(valid_src)).to_equal([])

step("Reject overflowing u8 local and call arguments with E1003 diagnostics")
val invalid_src = "fn take_byte(value: u8) -> i64:\n    value as i64\nfn main() -> i64:\n    val bad: u8 = 256\n    take_byte(300)\n"
val errors = lower_narrow_slot_errors(invalid_src)
expect(errors).to_contain("E1003: literal 256 is out of range for u8")
expect(errors).to_contain("E1003: literal 300 is out of range for u8")
```

</details>

<details>
<summary>Advanced: preserves typed float filter/reduce, mixed float lookup, fresh loop text, and scoped structs</summary>

#### preserves typed float filter/reduce, mixed float lookup, fresh loop text, and scoped structs

- Filter and reduce a mixed float array with contextual f64 slots
   - Expected: filtered.len() equals `3`
   - Expected: filtered[1] equals `3.0`
   - Expected: total equals `10.0`
- Accumulate fresh substrings across loop iterations without aliasing corruption
   - Expected: chunks.join(",") equals `release-0,release-1,release-2`
- Return an early-constructed struct wrapper cleanly
   - Expected: frame.count equals `15`
   - Expected: frame.tag equals `early`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Filter and reduce a mixed float array with contextual f64 slots")
val values: [f64] = [1, 2.5, 3, 4.5]
val filtered = values.filter(\x: x > 2.0)
expect(filtered.len()).to_equal(3)
expect(filtered[1]).to_equal(3.0)
val total = filtered.reduce(0.0, \acc, x: acc + x)
expect(total).to_equal(10.0)

step("Accumulate fresh substrings across loop iterations without aliasing corruption")
val source = "release-1.0.0-candidate"
var chunks: [text] = []
var idx = 0
while idx < 3:
    val piece = source.slice(0, 7) + "-{idx}"
    chunks.push(piece)
    idx = idx + 1
expect(chunks.join(",")).to_equal("release-0,release-1,release-2")

step("Return an early-constructed struct wrapper cleanly")
val frame = make_frame(5)
expect(frame.count).to_equal(15)
expect(frame.tag).to_equal("early")
```

</details>


</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Plan:** `doc/03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_plan_2026-12-10.md`
- **Design:** `doc/05_design/runtime/stage4_pure_family_admission.md`


</details>
