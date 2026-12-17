# Module-level `me fn` writes back to its receiver in native code

> Builds the reproducer fixture once via `SIMPLE_BIN native-build` (falling back to

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Module-level `me fn` writes back to its receiver in native code

Builds the reproducer fixture once via `SIMPLE_BIN native-build` (falling back to

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/50.mir/free_me_fn_native_receiver_writeback_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

## Engine

Builds the reproducer fixture once via `SIMPLE_BIN native-build` (falling back to
`<checkout>/bin/simple` when `SIMPLE_BIN` is unset) and runs the compiled native binary.
See `doc/08_tracking/bug/db/native_free_me_fn_receiver_write_lost_2026-12-16.sdn`.

## Scenarios

### native free me fn receiver writeback

#### persists receiver writes for me, pub me, and static me free fns

- Build and run the free me fn fixture natively with SIMPLE_BIN
- Verify build succeeded and reached DONE
   - Expected: raw does not contain `BUILD-FAILED`
- Verify free me fn receiver named w writes back 6
- Verify free me fn receiver named self writes back 6
- Verify pub me and static me free fns write back 6
- Verify mut param and me method controls write back 6


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build and run the free me fn fixture natively with SIMPLE_BIN")
val raw = native_build_and_run_free_me("build/test-artifacts/free_me_fn_native", FREE_ME_NATIVE_SOURCE)
val out = raw.replace("\n", "")

step("Verify build succeeded and reached DONE")
expect(raw.contains("BUILD-FAILED")).to_equal(false)
expect(out).to_contain("DONE")

step("Verify free me fn receiver named w writes back 6")
expect(out).to_contain("NAMED6SELF")

step("Verify free me fn receiver named self writes back 6")
expect(out).to_contain("SELF6PUB")

step("Verify pub me and static me free fns write back 6")
expect(out).to_contain("PUB6STATIC")
expect(out).to_contain("STATIC6MUT")

step("Verify mut param and me method controls write back 6")
expect(out).to_contain("MUT6METHOD")
expect(out).to_contain("METHOD6DONE")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 1 |
| Active scenarios | 1 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
