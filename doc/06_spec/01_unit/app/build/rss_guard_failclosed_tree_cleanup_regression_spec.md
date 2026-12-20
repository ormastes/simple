# rss_guard_failclosed_tree_cleanup_regression_spec

> Regression guard for fail-closed cleanup when consecutive observation budget strikes are exhausted, verifying that both `status=rss-measurement-failed` (`exit 89`) and `quiescent=1` are reached with zero orphaned child process groups even when teardown sampling itself would otherwise exceed the observation budget.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# rss_guard_failclosed_tree_cleanup_regression_spec

Regression guard for fail-closed cleanup when consecutive observation budget strikes are exhausted, verifying that both `status=rss-measurement-failed` (`exit 89`) and `quiescent=1` are reached with zero orphaned child process groups even when teardown sampling itself would otherwise exceed the observation budget.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/build/rss_guard_failclosed_tree_cleanup_regression_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Regression guard for fail-closed cleanup when consecutive observation budget strikes are exhausted, verifying that both `status=rss-measurement-failed` (`exit 89`) and `quiescent=1` are reached with zero orphaned child process groups even when teardown sampling itself would otherwise exceed the observation budget.

## Operator workflow
Spawns a guarded shell workload that forks a child into its own process group (`setpgid(0,0)`), triggers persistent post-startup over-budget samples (`strikes=2`), and verifies exit code `89`, `quiescent=1`, and termination of the child-group process.

## Scenarios

### process-tree-rss-watchdog fail-closed tree cleanup

#### terminates nested process groups on exit 89 even if teardown sampling is slow

<details>
<summary>Executable SSpec</summary>

Runnable source: 32 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val tmp = secure_temp_dir("/tmp", "rss-failclosed-").unwrap()
val _mk1 = dir_create_all(tmp + "/resource")
val _mk2 = dir_create_all(tmp + "/bootstrap")
val _cp1 = shell("cp scripts/resource/*.c '" + tmp + "/resource/' && cp scripts/bootstrap/bootstrap-session-exec.c '" + tmp + "/bootstrap/'")
val orig = file_read("scripts/resource/process-tree-rss-watchdog.pl")
val needle = "    my $duration_ms = (monotonic_time() - $sample_started_at) * 1000;"
val marker = tmp + "/slow.now"
val inject = "    $sample_started_at -= 2 if -e '" + marker + "';\n"
expect(orig).to_contain(needle)
val patched = orig.replace(needle, inject + needle)
val guard_path = tmp + "/resource/guard.pl"
val _wr = file_write(guard_path, patched)
val child_pid_file = tmp + "/child.pid"
val child_script = tmp + "/child_pgrp.pl"
val _cwr = file_write(child_script, "use POSIX qw(setpgid); setpgid(0, 0); exec 'sleep', '30';\n")
val receipt = tmp + "/receipt.env"
val workload = "perl '" + child_script + "' >/dev/null 2>&1 & echo $! > '" + child_pid_file + "'; sleep 0.15; touch '" + marker + "'; exec sleep 30"
val cmd = "SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_STRIKES=2 perl '" + guard_path + "' --rss-cap-mode=enforce --max-rss-kib=5859375 --receipt='" + receipt + "' --timeout-seconds=15 -- /bin/sh -c \"" + workload + "\" >/dev/null 2>&1; echo $?"
val code_txt = shell_output_trimmed(cmd, "-1")
val child_pid = shell_output_trimmed("cat '" + child_pid_file + "' 2>/dev/null", "")
var child_alive = false
if child_pid != "":
    child_alive = shell_bool("kill -0 '" + child_pid + "' 2>/dev/null")
    if child_alive:
        val _kill = shell("kill -KILL '" + child_pid + "' 2>/dev/null")
val body = shell_output_trimmed("cat '" + receipt + "' 2>/dev/null", "")
val _rm = dir_remove_all(tmp)
expect(code_txt).to_equal("89")
expect(child_alive).to_equal(false)
expect(body).to_contain("status=rss-measurement-failed")
expect(body).to_contain("quiescent=1")
expect(body).to_contain("sample_budget_consecutive_max=2")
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
