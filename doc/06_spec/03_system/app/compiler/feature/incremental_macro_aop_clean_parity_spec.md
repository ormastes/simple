# Incremental Macro/AOP Rebuild & Interrupted Worker Clean-Build Parity

> Verifies Gate 2 incremental build correctness and clean-build output parity when exported macros or AOP aspects change across a multi-package workspace: 1. Changing an exported macro invalidates dependent consumer directories while leaving unaffected library directories reusable, and produces byte-for-byte identical output to a fresh clean build. 2. Changing an exported AOP aspect updates `DirWeavePlanDeltaV1` for matched join-point directories, reuses unaffected directories, and matches clean build output byte-for-byte. 3. Interrupting a worker mid-compile isolates any partial staging object from admitted cache visibility so a scheduled retry cleans up the partial file, recompiles only the failed directory job, reuses unaffected jobs, and matches a clean build byte-for-byte.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Incremental Macro/AOP Rebuild & Interrupted Worker Clean-Build Parity

Verifies Gate 2 incremental build correctness and clean-build output parity when exported macros or AOP aspects change across a multi-package workspace: 1. Changing an exported macro invalidates dependent consumer directories while leaving unaffected library directories reusable, and produces byte-for-byte identical output to a fresh clean build. 2. Changing an exported AOP aspect updates `DirWeavePlanDeltaV1` for matched join-point directories, reuses unaffected directories, and matches clean build output byte-for-byte. 3. Interrupting a worker mid-compile isolates any partial staging object from admitted cache visibility so a scheduled retry cleans up the partial file, recompiles only the failed directory job, reuses unaffected jobs, and matches a clean build byte-for-byte.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-004 |
| Category | Compiler & Incremental Build |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/compiler/feature/incremental_macro_aop_clean_parity_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies Gate 2 incremental build correctness and clean-build output parity
when exported macros or AOP aspects change across a multi-package workspace:
1. Changing an exported macro invalidates dependent consumer directories while
   leaving unaffected library directories reusable, and produces byte-for-byte
   identical output to a fresh clean build.
2. Changing an exported AOP aspect updates `DirWeavePlanDeltaV1` for matched
   join-point directories, reuses unaffected directories, and matches clean
   build output byte-for-byte.
3. Interrupting a worker mid-compile isolates any partial staging object from
   admitted cache visibility so a scheduled retry cleans up the partial file,
   recompiles only the failed directory job, reuses unaffected jobs, and
   matches a clean build byte-for-byte.

## Syntax
```simple
val jobs = dir_job_plan_v1(inputs, budget)
val delta = plugin.visit(dir_tldr_view_from_v2(view), pointcut_selector_parse_v1("attr(logged)"))
```

## Operator workflow
```bash
bin/simple test test/03_system/app/compiler/feature/incremental_macro_aop_clean_parity_spec.spl
```

## Compatibility and limitations
Exercises the pure-Simple per-directory job scheduler (`dir_job_plan_v1`),
directory TLDR cache contract (`package_init_directory_produce_v3` /
`package_init_directory_compare_v3`), AOP traversal plugin
(`StandardTraversalPluginV1`), and atomic workspace artifact publication on
real temporary workspace files.

## Scenarios

### Incremental macro and AOP rebuild parity with clean builds

#### exported macro invalidation and clean-build parity

#### rebuilds both affected consumers, reuses unaffected libraries, and matches clean output after an exported macro edit

- Create a multi-package temporary workspace and run the initial warm build
   - Expected: initial_build.planned_job_count equals `3`
   - Expected: initial_build.recompiled_scopes.len() equals `3`
   - Expected: initial_build.reused_scopes.len() equals `0`
- Modify the exported macro file and verify directory TLDR invalidation scope
   - Expected: package_init_directory_compare_v3(snaps_v1[0].pkg, snaps_v2[0].pkg, snaps_v2[0].facts).is_none() is true
   - Expected: package_init_directory_compare_v3(snaps_v1[1].pkg, snaps_v2[1].pkg, snaps_v2[1].facts).is_none() is true
   - Expected: package_init_directory_compare_v3(snaps_v1[2].pkg, snaps_v2[2].pkg, snaps_v2[2].facts).is_some() is true
- Run an incremental rebuild and compare byte-for-byte against a fresh clean build
   - Expected: inc_v2.recompiled_scopes.len() equals `2`
   - Expected: _contains_text(inc_v2.recompiled_scopes, "pkg/consumer_a") is true
   - Expected: _contains_text(inc_v2.recompiled_scopes, "pkg/consumer_b") is true
   - Expected: inc_v2.reused_scopes.len() equals `1`
   - Expected: inc_v2.reused_scopes[0] equals `pkg/unaffected`
   - Expected: inc_v2.linked_output equals `clean_v2.linked_output`
   - Expected: inc_v2.linked_output == initial_build.linked_output is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a multi-package temporary workspace and run the initial warm build")
val root = _make_workspace("macro_parity")
val snaps_v1 = _workspace_snapshots(root, "emit_log_v1", Placement.Before)
val initial_build = _execute_scheduled_build("{root}/obj_inc", snaps_v1, false, "")
expect(initial_build.planned_job_count).to_equal(3)
expect(initial_build.recompiled_scopes.len()).to_equal(3)
expect(initial_build.reused_scopes.len()).to_equal(0)

step("Modify the exported macro file and verify directory TLDR invalidation scope")
val _edit = file_write("{root}/src/pkg/macros/lib.spl", "pub macro expand_tag() -> text: \"macro-v2-changed\"\n")
val snaps_v2 = _workspace_snapshots(root, "emit_log_v1", Placement.Before)
expect(package_init_directory_compare_v3(snaps_v1[0].pkg, snaps_v2[0].pkg, snaps_v2[0].facts).is_none()).to_equal(true)
expect(package_init_directory_compare_v3(snaps_v1[1].pkg, snaps_v2[1].pkg, snaps_v2[1].facts).is_none()).to_equal(true)
expect(package_init_directory_compare_v3(snaps_v1[2].pkg, snaps_v2[2].pkg, snaps_v2[2].facts).is_some()).to_equal(true)

step("Run an incremental rebuild and compare byte-for-byte against a fresh clean build")
val inc_v2 = _execute_scheduled_build("{root}/obj_inc", snaps_v2, false, "")
val clean_v2 = _execute_scheduled_build("{root}/obj_clean", snaps_v2, true, "")
expect(inc_v2.recompiled_scopes.len()).to_equal(2)
expect(_contains_text(inc_v2.recompiled_scopes, "pkg/consumer_a")).to_equal(true)
expect(_contains_text(inc_v2.recompiled_scopes, "pkg/consumer_b")).to_equal(true)
expect(inc_v2.reused_scopes.len()).to_equal(1)
expect(inc_v2.reused_scopes[0]).to_equal("pkg/unaffected")
expect(inc_v2.linked_output).to_equal(clean_v2.linked_output)
expect(inc_v2.linked_output == initial_build.linked_output).to_equal(false)
val _cleanup = dir_remove_all(root)
```

</details>

#### exported AOP aspect invalidation and clean-build parity

#### updates weave plan deltas on aspect changes while reusing unaffected directories and matching clean output

- Build the workspace with the baseline Before audit aspect
   - Expected: initial_build.recompiled_scopes.len() equals `3`
- Change the exported aspect target and placement to AfterSuccess and compare weave deltas
   - Expected: snaps_v1[0].weave_delta.delta_digest == snaps_v2[0].weave_delta.delta_digest is false
   - Expected: snaps_v1[1].weave_delta.delta_digest == snaps_v2[1].weave_delta.delta_digest is false
   - Expected: snaps_v2[0].weave_delta.actions.len() equals `1`
   - Expected: snaps_v2[0].weave_delta.actions[0].inject_kind equals `inject_after_success`
   - Expected: snaps_v2[2].weave_delta.actions.len() equals `0`
- Verify incremental rebuild matches clean build output and reuses pkg/unaffected
   - Expected: inc_v2.recompiled_scopes.len() equals `2`
   - Expected: inc_v2.reused_scopes.len() equals `1`
   - Expected: inc_v2.reused_scopes[0] equals `pkg/unaffected`
   - Expected: inc_v2.linked_output equals `clean_v2.linked_output`


<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Build the workspace with the baseline Before audit aspect")
val root = _make_workspace("aspect_parity")
val snaps_v1 = _workspace_snapshots(root, "emit_log_v1", Placement.Before)
val initial_build = _execute_scheduled_build("{root}/obj_inc", snaps_v1, false, "")
expect(initial_build.recompiled_scopes.len()).to_equal(3)

step("Change the exported aspect target and placement to AfterSuccess and compare weave deltas")
val snaps_v2 = _workspace_snapshots(root, "emit_log_v2", Placement.AfterSuccess)
expect(snaps_v1[0].weave_delta.delta_digest == snaps_v2[0].weave_delta.delta_digest).to_equal(false)
expect(snaps_v1[1].weave_delta.delta_digest == snaps_v2[1].weave_delta.delta_digest).to_equal(false)
expect(snaps_v2[0].weave_delta.actions.len()).to_equal(1)
expect(snaps_v2[0].weave_delta.actions[0].inject_kind).to_equal("inject_after_success")
expect(snaps_v2[2].weave_delta.actions.len()).to_equal(0)

step("Verify incremental rebuild matches clean build output and reuses pkg/unaffected")
val inc_v2 = _execute_scheduled_build("{root}/obj_inc", snaps_v2, false, "")
val clean_v2 = _execute_scheduled_build("{root}/obj_clean", snaps_v2, true, "")
expect(inc_v2.recompiled_scopes.len()).to_equal(2)
expect(inc_v2.reused_scopes.len()).to_equal(1)
expect(inc_v2.reused_scopes[0]).to_equal("pkg/unaffected")
expect(inc_v2.linked_output).to_equal(clean_v2.linked_output)
expect(inc_v2.linked_output).to_contain("inject_after_success:emit_log_v2")
val _cleanup = dir_remove_all(root)
```

</details>

#### interrupted worker and partial object isolation

#### isolates truncated staging objects on worker interruption and converges to clean-build parity on retry

- Seed a warm workspace cache and trigger a macro edit that invalidates both consumers
- Interrupt the worker compiling pkg/consumer_b so only a truncated staging file is written
   - Expected: interrupted_run.interrupted_scope equals `pkg/consumer_b`
   - Expected: file_exists(partial_file) is true
   - Expected: file_read(admitted_b) does not contain `PARTIAL_TRUNCATED_OBJECT`
   - Expected: _contains_text(interrupted_run.recompiled_scopes, "pkg/consumer_a") is true
   - Expected: _contains_text(interrupted_run.reused_scopes, "pkg/unaffected") is true
- Retry the scheduled build and confirm partial cleanup, reuse of unaffected jobs, and clean parity
   - Expected: file_exists(partial_file) is false
   - Expected: retry_run.recompiled_scopes.len() equals `1`
   - Expected: retry_run.recompiled_scopes[0] equals `pkg/consumer_b`
   - Expected: retry_run.reused_scopes.len() equals `2`
   - Expected: _contains_text(retry_run.reused_scopes, "pkg/unaffected") is true
   - Expected: _contains_text(retry_run.reused_scopes, "pkg/consumer_a") is true
   - Expected: retry_run.linked_output equals `clean_run.linked_output`


<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Seed a warm workspace cache and trigger a macro edit that invalidates both consumers")
val root = _make_workspace("worker_interrupt")
val snaps_v1 = _workspace_snapshots(root, "emit_log_v1", Placement.Before)
val _warm = _execute_scheduled_build("{root}/obj_inc", snaps_v1, false, "")
val _edit = file_write("{root}/src/pkg/macros/lib.spl", "pub macro expand_tag() -> text: \"macro-v3-retry\"\n")
val snaps_v2 = _workspace_snapshots(root, "emit_log_v1", Placement.Before)

step("Interrupt the worker compiling pkg/consumer_b so only a truncated staging file is written")
val interrupted_run = _execute_scheduled_build("{root}/obj_inc", snaps_v2, false, "pkg/consumer_b")
val partial_file = "{root}/obj_inc/pkg_consumer_b.obj.tmp.partial"
val admitted_b = "{root}/obj_inc/pkg_consumer_b.obj"
expect(interrupted_run.interrupted_scope).to_equal("pkg/consumer_b")
expect(file_exists(partial_file)).to_equal(true)
expect(file_read(admitted_b).contains("PARTIAL_TRUNCATED_OBJECT")).to_equal(false)
expect(_contains_text(interrupted_run.recompiled_scopes, "pkg/consumer_a")).to_equal(true)
expect(_contains_text(interrupted_run.reused_scopes, "pkg/unaffected")).to_equal(true)

step("Retry the scheduled build and confirm partial cleanup, reuse of unaffected jobs, and clean parity")
val retry_run = _execute_scheduled_build("{root}/obj_inc", snaps_v2, false, "")
val clean_run = _execute_scheduled_build("{root}/obj_clean", snaps_v2, true, "")
expect(file_exists(partial_file)).to_equal(false)
expect(retry_run.recompiled_scopes.len()).to_equal(1)
expect(retry_run.recompiled_scopes[0]).to_equal("pkg/consumer_b")
expect(retry_run.reused_scopes.len()).to_equal(2)
expect(_contains_text(retry_run.reused_scopes, "pkg/unaffected")).to_equal(true)
expect(_contains_text(retry_run.reused_scopes, "pkg/consumer_a")).to_equal(true)
expect(retry_run.linked_output).to_equal(clean_run.linked_output)
val _cleanup = dir_remove_all(root)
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

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
