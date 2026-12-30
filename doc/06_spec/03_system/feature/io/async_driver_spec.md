# Async I/O Driver

> Tests the async I/O driver infrastructure including event loop setup, poll-based readiness notification, and task scheduling. Verifies that async operations are correctly multiplexed and that callbacks fire with the right results.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Async I/O Driver

Tests the async I/O driver infrastructure including event loop setup, poll-based readiness notification, and task scheduling. Verifies that async operations are correctly multiplexed and that callbacks fire with the right results.

## At a Glance

| Field | Value |
|-------|-------|
| Category | I/O |
| Status | In Progress |
| Source | `test/03_system/feature/io/async_driver_spec.spl` |
| Updated | 2026-12-23 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview

Tests the async I/O driver infrastructure including event loop setup, poll-based
readiness notification, and task scheduling. Verifies that async operations are
correctly multiplexed and that callbacks fire with the right results.

## Scenarios

### IoDriver Lifecycle

#### creates a driver with default queue depth

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- Create a driver and submit two operations
   - Expected: driver.submit_timeout(1000) equals `1`
   - Expected: driver.submit_timeout(1000) equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("Create a driver and submit two operations")
var driver = IoDriver.new()
expect(driver.submit_timeout(1000)).to_equal(1)
expect(driver.submit_timeout(1000)).to_equal(2)
driver.close()
```

</details>

#### creates a driver with custom queue depth

- Create a driver with a depth and submit an operation
   - Expected: driver.submit_timeout(1000) equals `1`
   - Expected: driver.flush() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("Create a driver with a depth and submit an operation")
var driver = IoDriver.with_depth(1024)
expect(driver.submit_timeout(1000)).to_equal(1)
expect(driver.flush()).to_equal(1)
driver.close()
```

</details>

#### close drops the pending operations

- Close a driver that has a pending operation
   - Expected: driver.flush() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("Close a driver that has a pending operation")
var driver = IoDriver.new()
driver.submit_timeout(1000)
driver.close()
expect(driver.flush()).to_equal(0)
```

</details>

### IoDriver Backend

#### reports a valid backend name

- Ask the driver for its backend
   - Expected: driver.backend_name() equals `pure-simple`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("Ask the driver for its backend")
var driver = IoDriver.new()
expect(driver.backend_name()).to_equal("pure-simple")
driver.close()
```

</details>

### IoDriver Timeout

#### submits a timeout and gets completion

- Submit a short timeout and poll for it
   - Expected: done.len() equals `1`
   - Expected: done[0].id equals `timer`
   - Expected: driver.flush() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("Submit a short timeout and poll for it")
var driver = IoDriver.new()
val timer = driver.submit_timeout(5)
val done = driver.poll(8, 2000)
expect(done.len()).to_equal(1)
expect(done[0].id).to_equal(timer)
expect(driver.flush()).to_equal(0)
driver.close()
```

</details>

### IoDriver Cancel

#### cancels a pending timeout

- Cancel one of two timeouts
   - Expected: driver.cancel(first) is true
   - Expected: driver.cancel(first) is false
   - Expected: done.len() equals `1`
   - Expected: done[0].id equals `second`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("Cancel one of two timeouts")
var driver = IoDriver.new()
val first = driver.submit_timeout(5)
val second = driver.submit_timeout(5)
expect(driver.cancel(first)).to_equal(true)
expect(driver.cancel(first)).to_equal(false)
val done = driver.poll(8, 2000)
expect(done.len()).to_equal(1)
expect(done[0].id).to_equal(second)
driver.close()
```

</details>

### IoDriver Flush

#### flush with no pending ops returns 0

- Flush a new driver
   - Expected: driver.flush() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("Flush a new driver")
var driver = IoDriver.new()
expect(driver.flush()).to_equal(0)
driver.close()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
