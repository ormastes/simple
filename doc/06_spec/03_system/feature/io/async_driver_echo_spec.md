# Async I/O Driver Echo

> Purpose: the behavior asserted in this spec  Audience: engineers reading this spec to confirm the behavior still holds.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Async I/O Driver Echo

Purpose: the behavior asserted in this spec  Audience: engineers reading this spec to confirm the behavior still holds.

## At a Glance

| Field | Value |
|-------|-------|
| Category | I/O |
| Status | In Progress |
| Source | `test/03_system/feature/io/async_driver_echo_spec.spl` |
| Updated | 2026-12-23 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience

Purpose: the behavior asserted in this spec  Audience: engineers reading this spec to confirm the behavior still holds.

## Operator workflow

1. Run `bin/simple test test/03_system/feature/io/async_driver_echo_spec.spl`.
2. Every scenario must pass; a failure is a regression in the behavior under test.

## Compatibility and limitations

Covers the behavior asserted here; platform-specific behavior is out of scope.

## Scenarios

### IoDriver Echo Integration

#### driver can be created for network use

- Create a driver for sockets
   - Expected: driver.flush() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a driver for sockets")
# @req: REQ-SSPEC-LOCAL-001
var driver = IoDriver.with_depth(512)
expect(driver.flush()).to_equal(0)
driver.close()
```

</details>

#### submits an accept and a connect and completes both

- Connect to a loopback listener through the driver
   - Expected: accept_op equals `1`
   - Expected: connect_op equals `2`
- Send a request, echo it, and read the reply
   - Expected: request equals `ping`
   - Expected: echo_receive(driver, fds[1]) equals `ping`


<details>
<summary>Executable SSpec</summary>

Runnable source: 24 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Connect to a loopback listener through the driver")
# @req: REQ-SSPEC-LOCAL-001
var listener = TcpListener.bind("127.0.0.1:0").unwrap()
val address = listener.local_addr().unwrap()
var driver = IoDriver.with_depth(512)
val accept_op = driver.submit_accept(listener.fd)
val connect_op = driver.submit_connect(0, address, 0)
expect(accept_op).to_equal(1)
expect(connect_op).to_equal(2)
val fds = echo_wait(driver, [accept_op, connect_op])
expect(fds[0]).to_be_greater_than(0)
expect(fds[1]).to_be_greater_than(0)

step("Send a request, echo it, and read the reply")
driver.submit_send(fds[1], "ping")
val request = echo_receive(driver, fds[0])
expect(request).to_equal("ping")
driver.submit_send(fds[0], request)
expect(echo_receive(driver, fds[1])).to_equal("ping")
driver.submit_close(fds[0])
driver.submit_close(fds[1])
driver.poll_count(8, 200)
driver.close()
listener.close().unwrap()
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
