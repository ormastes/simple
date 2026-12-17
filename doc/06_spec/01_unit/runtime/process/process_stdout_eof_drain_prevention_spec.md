# process_stdout_eof_drain_prevention_spec

> Purpose: Prevention spec for `process_stdout_result_eof_drain_race_2026_10_12`

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# process_stdout_eof_drain_prevention_spec

Purpose: Prevention spec for `process_stdout_result_eof_drain_race_2026_10_12`

## At a Glance

| Field | Value |
|-------|-------|
| Category | Runtime |
| Status | Active |
| Source | `test/01_unit/runtime/process/process_stdout_eof_drain_prevention_spec.spl` |
| Updated | 2026-12-17 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Purpose: Prevention spec for `process_stdout_result_eof_drain_race_2026_10_12`
verifying that `process_read_stdout_result`, `process_read_stdout_timeout_result`,
and `rt_process_stdout_state` keep stdout EOF/drain state independent of
process liveness so buffered data and UTF-8 tails are never dropped on child exit.
Audience: Runtime process and SFFI I/O maintainers.

## Scenarios

### process stdout EOF drain state prevention

#### reads chunk before consulting stdout state and never uses liveness in facade

- Inspect process_read_stdout_result and process_read_stdout_timeout_result
   - Expected: body does not contain `process_is_piped_alive`
   - Expected: body does not contain `rt_process_is_alive`
- Verify runtime_process.c keeps stdout_state independent of death and flushes UTF-8 tail before EOF


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect process_read_stdout_result and process_read_stdout_timeout_result")
val src = file_read("src/lib/nogc_sync_mut/io/process_ops.spl")
val body = src.split("pub fn process_read_stdout_result(pid: i64) -> Result<text?, text>:")[1].split("pub fn ")[0]
expect(body).to_contain("val chunk = process_read_stdout(pid)")
expect(body).to_contain("if chunk.len() > 0:")
expect(body).to_contain("val state = _process_stdout_state_raw(pid)")
expect(body).to_contain("if state == 1:")
expect(body).to_contain("process_stdout_eof")
expect(body).to_contain("process_stdout_read_failed")
expect(body.contains("process_is_piped_alive")).to_equal(false)
expect(body.contains("rt_process_is_alive")).to_equal(false)

step("Verify runtime_process.c keeps stdout_state independent of death and flushes UTF-8 tail before EOF")
val rt = file_read("src/runtime/runtime_process.c")
expect(rt).to_contain("if(eof&&slot->stdout_tail.len==0)slot->stdout_state=1;")
expect(rt).to_contain("int64_t rt_process_stdout_state(int64_t pid)")
```

</details>

#### reports read error for invalid handles and rejects bad handles in timeout reader

- Check invalid pid=0 and pid=-1 against process_read_stdout_result and raw state
   - Expected: _process_stdout_state_raw(0) equals `-1`
   - Expected: _process_stdout_state_raw(-1) equals `-1`
   - Expected: msg equals `process_stdout_read_failed`
- Check timeout reader validation on invalid handle
   - Expected: msg equals `invalid_process_handle`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check invalid pid=0 and pid=-1 against process_read_stdout_result and raw state")
expect(_process_stdout_state_raw(0)).to_equal(-1)
expect(_process_stdout_state_raw(-1)).to_equal(-1)
match process_read_stdout_result(0):
    case Err(msg):
        expect(msg).to_equal("process_stdout_read_failed")
    case _:
        fail("pid=0 must fail with process_stdout_read_failed")

step("Check timeout reader validation on invalid handle")
match process_read_stdout_timeout_result(0, 1):
    case Err(msg):
        expect(msg).to_equal("invalid_process_handle")
    case _:
        fail("pid=0 must fail with invalid_process_handle")
```

</details>

#### keeps stdout state open after child exit until drained, then transitions to EOF and invalidates on close

- Spawn short-lived child writing multi-chunk stdout and wait for child exit before reading
- Verify stdout_state stays 0 (not EOF/error) before draining exited child
   - Expected: _process_stdout_state_raw(pid) equals `0`
- Drain stdout completely and verify EOF state transitions to 1 after all bytes arrive
   - Expected: collected equals `chunk1chunk2`
   - Expected: _process_stdout_state_raw(pid) equals `1`
- Close piped handle and verify post-close stdout_state resets to -1
   - Expected: process_close_piped(pid) is true
   - Expected: _process_stdout_state_raw(pid) equals `-1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Spawn short-lived child writing multi-chunk stdout and wait for child exit before reading")
val pid = process_spawn_piped("/bin/sh", ["-c", "printf chunk1; printf chunk2"])
expect(pid).to_be_greater_than(0)
_wait_child_dead(pid)

step("Verify stdout_state stays 0 (not EOF/error) before draining exited child")
expect(_process_stdout_state_raw(pid)).to_equal(0)

step("Drain stdout completely and verify EOF state transitions to 1 after all bytes arrive")
val collected = _drain_until_eof(pid)
expect(collected).to_equal("chunk1chunk2")
expect(_process_stdout_state_raw(pid)).to_equal(1)

step("Close piped handle and verify post-close stdout_state resets to -1")
expect(process_close_piped(pid)).to_equal(true)
expect(_process_stdout_state_raw(pid)).to_equal(-1)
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


</details>
