# client_death_watch_descendant_tree_regression_spec

> Regression guard verifying `client_death_watch` iteratively walks the full descendant tree (`pgrep -P`) in reverse-BFS order and kills every descendant process group (`-pid`) before terminating the runner.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# client_death_watch_descendant_tree_regression_spec

Regression guard verifying `client_death_watch` iteratively walks the full descendant tree (`pgrep -P`) in reverse-BFS order and kills every descendant process group (`-pid`) before terminating the runner.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/02_integration/app/test_runner/client_death_watch_descendant_tree_regression_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Regression guard verifying `client_death_watch` iteratively walks the full descendant tree (`pgrep -P`) in reverse-BFS order and kills every descendant process group (`-pid`) before terminating the runner.

## Operator workflow
Spawns a runner with a nested session-leader child and grandchild process group, attaches `_watch_script()`, kills the simulated client, and confirms both nested descendants terminate within 15 s.

## Scenarios

### client death watch descendant tree

#### reaps nested process-group runners and their grandchild spec groups

<details>
<summary>Executable SSpec</summary>

Runnable source: 28 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val script = client_death_watch_script()
expect(script).to_contain("pgrep -P")
val (stdout, _, exit_code) = process_run("sh", ["-n", "-c", script])
expect(exit_code).to_equal(0)
expect(stdout == "" and script.len() > 0).to_equal(true)
val tmp = env_get_or("TMPDIR", "/tmp")
val pid_file = tmp + "/cdw_tree_" + "{getpid()}" + ".pids"
val _ = shell("rm -f '" + pid_file + "'")
val client = process_spawn_async("sh", ["-c", "exec sleep 60"])
expect(client > 1).to_equal(true)
# Spawn a runner whose child leads a new session/pgid and spawns a grandchild in its own new session/pgid.
val grandchild_cmd = "setsid sleep 60 >/dev/null 2>&1 & gp=$!; echo $$ > \"$1.tmp\"; echo $gp >> \"$1.tmp\"; mv \"$1.tmp\" \"$1\"; wait"
val runner = process_spawn_async("sh", ["-c", "setsid sh -c \"$2\" sh \"$1\" >/dev/null 2>&1 & wait", "sh", pid_file, grandchild_cmd])
expect(runner > 1).to_equal(true)
val pids = wait_pid_file(pid_file, 15)
expect(pids.len()).to_equal(2)
val nested = pids[0]
val grandchild = pids[1]
val watch = process_spawn_async("sh", ["-c", script, "sh", "{client}", "{runner}"])
expect(watch > 1).to_equal(true)
val _ = process_kill(client)
val gone = wait_both_gone(nested, grandchild, 15)
if not gone:
    val _ = shell("kill -KILL " + "{nested} {grandchild} {runner} {watch}" + " 2>/dev/null")
else:
    val _ = shell("kill -KILL " + "{runner} {watch}" + " 2>/dev/null")
val _ = shell("rm -f '" + pid_file + "'")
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
