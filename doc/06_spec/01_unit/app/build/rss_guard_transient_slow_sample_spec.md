# rss_guard_transient_slow_sample_spec

> Tests that `scripts/resource/process-tree-rss-watchdog.pl` tolerates isolated post-startup over-budget observation samples when `SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_STRIKES=3`, warning once and resetting consecutive failure tracking on subsequent within-budget samples.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 1 | 1 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# rss_guard_transient_slow_sample_spec

Tests that `scripts/resource/process-tree-rss-watchdog.pl` tolerates isolated post-startup over-budget observation samples when `SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_STRIKES=3`, warning once and resetting consecutive failure tracking on subsequent within-budget samples.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/build/rss_guard_transient_slow_sample_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Tests that `scripts/resource/process-tree-rss-watchdog.pl` tolerates isolated post-startup over-budget observation samples when `SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_STRIKES=3`, warning once and resetting consecutive failure tracking on subsequent within-budget samples.

## Operator workflow
Copies the real watchdog and its C helper sources into an isolated temp directory, injects a single post-startup over-budget sample timestamp adjustment after the workload gate opens, and asserts completion with `status=complete` and `sample_budget_consecutive_max=1`.

## Scenarios

### process-tree-rss-watchdog transient slow sample tolerance

#### completes cleanly when a single post-startup sample exceeds budget under strikes=3

<details>
<summary>Executable SSpec</summary>

Runnable source: 25 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val tmp = secure_temp_dir("/tmp", "rss-transient-").unwrap()
val _mk1 = dir_create_all(tmp + "/resource")
val _mk2 = dir_create_all(tmp + "/bootstrap")
val _cp1 = shell("cp scripts/resource/*.c '" + tmp + "/resource/' && cp scripts/bootstrap/bootstrap-session-exec.c '" + tmp + "/bootstrap/'")
val orig = file_read("scripts/resource/process-tree-rss-watchdog.pl")
val needle = "    my $duration_ms = (monotonic_time() - $sample_started_at) * 1000;"
val marker = tmp + "/started"
val done_once = tmp + "/slow.done"
val inject = "    $sample_started_at -= 2 if -e '" + marker + "' && mkdir('" + done_once + "');\n"
expect(orig).to_contain(needle)
val patched = orig.replace(needle, inject + needle)
val guard_path = tmp + "/resource/guard.pl"
val _wr = file_write(guard_path, patched)
val receipt = tmp + "/receipt.env"
val log_path = tmp + "/guard.log"
val workload = ": > '" + marker + "'; exec sleep 0.6"
val cmd = "SIMPLE_PROCESS_TREE_OBSERVATION_BUDGET_STRIKES=3 perl '" + guard_path + "' --rss-cap-mode=enforce --max-rss-kib=5859375 --receipt='" + receipt + "' --timeout-seconds=8 -- /bin/sh -c \"" + workload + "\" >'" + log_path + "' 2>&1"
val ok = shell_bool(cmd)
val body = shell_output_trimmed("cat '" + receipt + "' 2>/dev/null", "")
val _rm = dir_remove_all(tmp)
expect(ok).to_equal(true)
expect(body).to_contain("status=complete")
expect(body).to_contain("observation_budget_strikes=3")
expect(body).to_contain("sample_budget_exceeded=1")
expect(body).to_contain("sample_budget_consecutive_max=1")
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
