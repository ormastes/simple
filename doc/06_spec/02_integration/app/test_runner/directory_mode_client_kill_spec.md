# directory_mode_client_kill_spec

> Tests that externally killing a `simple test <dir>` directory-target client on the direct lane tears down the active runner and spec process group cleanly without leaving orphan processes.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# directory_mode_client_kill_spec

Tests that externally killing a `simple test <dir>` directory-target client on the direct lane tears down the active runner and spec process group cleanly without leaving orphan processes.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/02_integration/app/test_runner/directory_mode_client_kill_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Tests that externally killing a `simple test <dir>` directory-target client on the direct lane tears down the active runner and spec process group cleanly without leaving orphan processes.

## Operator workflow
Spawns `simple test --timeout 900 --no-db --no-cache test/fixtures/client_death_watch` with `SIMPLE_ORPHAN_PROBE_MARKER`, kills the client after the sleeper registers its PID, and asserts exit of the sleeper process within 20 s.

## Scenarios

### externally killed directory-mode test client

#### reaps the running spec group in directory target mode

<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val exe = env_get_or("SIMPLE_TEST_BINARY", "bin/simple")
val (stdout, _, exit_code) = process_run("sh", ["-c", "unset SIMPLE_TEST_DEPTH; \"$0\" test --no-session-daemon --list \"$1\"", exe, FIXTURE_DIR])
expect(exit_code).to_equal(0)
expect(stdout.len() > 0).to_equal(true)
val tmp = env_get_or("TMPDIR", "/tmp")
val marker = tmp + "/client_death_watch_dir_" + "{getpid()}" + ".pid"
val _ = shell("rm -f '" + marker + "'")
val _ = env_set("SIMPLE_ORPHAN_PROBE_MARKER", marker)
val client = process_spawn_async("sh", ["-c", "unset SIMPLE_TEST_DEPTH; exec \"$0\" test --timeout 900 --no-db --no-cache \"$1\" >/dev/null 2>&1", exe, FIXTURE_DIR])
val _ = env_remove_process("SIMPLE_ORPHAN_PROBE_MARKER")
expect(client > 0).to_equal(true)
val sleeper = wait_for_marker(marker, 240)
expect(sleeper > 1).to_equal(true)
val _ = process_kill(client)
val gone = wait_gone(sleeper, 20)
if not gone:
    val _ = shell("kill -KILL " + "{sleeper}" + " 2>/dev/null")
val _ = shell("rm -f '" + marker + "'")
expect(gone).to_equal(true)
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
