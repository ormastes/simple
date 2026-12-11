# Native archive ownership for a semantic library unit

> An owned-source declaration lists the workspace-relative paths a compiler child may publish. A partial match could silently omit an object from a library. Each scenario creates a private Git workspace with one tracked Simple module, `src/lib/probe/root.spl`, whose function returns 42. Each run starts with a new cache and output path.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Native archive ownership for a semantic library unit

An owned-source declaration lists the workspace-relative paths a compiler child may publish. A partial match could silently omit an object from a library. Each scenario creates a private Git workspace with one tracked Simple module, `src/lib/probe/root.spl`, whose function returns 42. Each run starts with a new cache and output path.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Requirements | doc/02_requirements/feature/sspec_documentization_maintenance.md |
| Plan | N/A |
| Design | doc/05_design/lib/stdlib/semantic_library_units.md |
| Research | N/A |
| Source | `test/03_system/app/compiler/feature/library_unit_native_ownership_spec.spl` |
| Updated | 2026-12-11 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

An owned-source declaration lists the workspace-relative paths a compiler child
may publish. A partial match could silently omit an object from a library. Each
scenario creates a private Git workspace with one tracked Simple module,
`src/lib/probe/root.spl`, whose function returns 42. Each run starts with a
new cache and output path.

## Examples

Run on Linux with an absolute `SIMPLE_STAGE3_TEST_COMPILER` path to the
self-hosted compiler under test. The host also needs Git, GNU env, mktemp and
ar. The examples inspect the child exit status, diagnostic or archive members.
The positive example reads the archive table with `ar t` and expects exactly one
`.o` member. The missing-only example expects exit 1 and the diagnostic
`matched no scheduled module (1 own paths)`. The partial-match example expects
exit 1 and `matched 1 of 2 own paths`. Both failures must leave the archive
absent. The executable spec's `observe_unit_archive` helper creates the Git
fixture and runs the compiler for each example. Execution evidence is recorded
by the test run.

## Scenarios

### Native library-unit archive ownership

#### publishes the tracked source as one object when ownership is complete

- Compile the tracked source with its own path declared
- Check exit zero and exactly one .o member in the readable archive
   - Expected: observed.child_status equals `0`
   - Expected: observed.archive_exists is true
   - Expected: observed.members.len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compile the tracked source with its own path declared")
val run = observe_unit_archive("src/lib/probe/root.spl")
if run.is_err():
    fail(run.unwrap_err())
    return
val observed = run.unwrap()
step("Check exit zero and exactly one .o member in the readable archive")
expect(observed.child_status).to_equal(0)
expect(observed.archive_exists).to_equal(true)
expect(observed.members.len()).to_equal(1)
if observed.members.len() == 1:
    expect(observed.members[0]).to_end_with(".o")
```

</details>

#### refuses an archive when the sole declared source is missing

- Compile with only the missing source declared
- Check for 'matched no scheduled module (1 own paths)' and an absent archive
   - Expected: observed.child_status equals `1`
   - Expected: observed.archive_exists is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compile with only the missing source declared")
val run = observe_unit_archive("src/lib/probe/missing.spl")
if run.is_err():
    fail(run.unwrap_err())
    return
val observed = run.unwrap()
step("Check for 'matched no scheduled module (1 own paths)' and an absent archive")
expect(observed.child_status).to_equal(1)
expect(observed.diagnostics).to_contain("matched no scheduled module (1 own paths)")
expect(observed.archive_exists).to_equal(false)
```

</details>

#### refuses a partial archive when one of two declared sources is missing

- Compile with the tracked and missing sources declared together
- Check for 'matched 1 of 2 own paths' and an absent archive
   - Expected: observed.child_status equals `1`
   - Expected: observed.archive_exists is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Compile with the tracked and missing sources declared together")
val run = observe_unit_archive("src/lib/probe/root.spl\nsrc/lib/probe/missing.spl")
if run.is_err():
    fail(run.unwrap_err())
    return
val observed = run.unwrap()
step("Check for 'matched 1 of 2 own paths' and an absent archive")
expect(observed.child_status).to_equal(1)
expect(observed.diagnostics).to_contain("matched 1 of 2 own paths")
expect(observed.archive_exists).to_equal(false)
```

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

- **Requirements:** `doc/02_requirements/feature/sspec_documentization_maintenance.md`
- **Design:** `doc/05_design/lib/stdlib/semantic_library_units.md`


</details>
