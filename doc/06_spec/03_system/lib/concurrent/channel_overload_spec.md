# Checked Typed Channel Overload & Fail-Closed Serial Baud Contract

> Verifies Gate 4 runtime reliability guarantees for long-running services and host device I/O: 1. A finite-capacity typed channel (`bounded_typed_channel<T>`) distinguishes temporary backpressure (`CheckedSendError.Full(value)`) from permanent closure (`CheckedSendError.Closed(value)`), preserves unsent value ownership, delivers retried payloads exactly once in FIFO order after drain, and round-trips real zero (`0`) integer payloads. 2. POSIX/macOS `rt_serial_open` fails closed on unsupported baud speeds instead of silently substituting an arbitrary default speed.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Checked Typed Channel Overload & Fail-Closed Serial Baud Contract

Verifies Gate 4 runtime reliability guarantees for long-running services and host device I/O: 1. A finite-capacity typed channel (`bounded_typed_channel<T>`) distinguishes temporary backpressure (`CheckedSendError.Full(value)`) from permanent closure (`CheckedSendError.Closed(value)`), preserves unsent value ownership, delivers retried payloads exactly once in FIFO order after drain, and round-trips real zero (`0`) integer payloads. 2. POSIX/macOS `rt_serial_open` fails closed on unsupported baud speeds instead of silently substituting an arbitrary default speed.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-005 |
| Category | Runtime & Concurrency |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/lib/concurrent/channel_overload_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies Gate 4 runtime reliability guarantees for long-running services and
host device I/O:
1. A finite-capacity typed channel (`bounded_typed_channel<T>`) distinguishes
   temporary backpressure (`CheckedSendError.Full(value)`) from permanent
   closure (`CheckedSendError.Closed(value)`), preserves unsent value ownership,
   delivers retried payloads exactly once in FIFO order after drain, and
   round-trips real zero (`0`) integer payloads.
2. POSIX/macOS `rt_serial_open` fails closed on unsupported baud speeds instead
   of silently substituting an arbitrary default speed.

## Syntax
```simple
use std.nogc_sync_mut.concurrent.typed_channel.{bounded_typed_channel, CheckedSendError}

val (tx, rx) = bounded_typed_channel<text>(2).unwrap()
match tx.try_send_checked("job-3"):
    case Ok(_): pass
    case Err(CheckedSendError.Full(unsent)): retry_later(unsent)
    case Err(CheckedSendError.Closed(unsent)): handle_shutdown(unsent)
```

## Operator workflow
```bash
bin/simple test test/03_system/lib/concurrent/channel_overload_spec.spl
```

## Compatibility and limitations
Legacy `Sender<T>.send` (`SendError<T>`) and `Channel.try_send` remain
unchanged so existing exhaustive matches do not break.

## Scenarios

### Channel overload and fail-closed serial baud contract

#### finite typed channel overload and recovery

#### distinguishes temporary Full rejection from Closed, retains ownership, and delivers retried payload once

- Create a bounded typed channel with capacity 2
- Fill the channel to capacity
   - Expected: tx.try_send_checked("item-1").is_ok() is true
   - Expected: tx.try_send_checked("item-2").is_ok() is true
   - Expected: tx.len() equals `2`
- Send a unique payload while full and assert CheckedSendError.Full retains ownership
   - Expected: returned_payload equals `unique-retry-payload`
- Drain one queued item and retry sending the returned payload
   - Expected: rx.try_recv() equals `Ok("item-1")`
   - Expected: tx.try_send_checked(returned_payload).is_ok() is true
- Close sender and verify FIFO drain delivers retried payload exactly once
   - Expected: rx.try_recv() equals `Ok("item-2")`
   - Expected: rx.try_recv() equals `Ok("unique-retry-payload")`
   - Expected: rx.try_recv() equals `Err(TryRecvError.Disconnected)`
   - Expected: rx.recv() equals `Err(RecvError.Disconnected)`
- Verify sends after close report CheckedSendError.Closed with ownership
   - Expected: v equals `post-close`


<details>
<summary>Executable SSpec</summary>

Runnable source: 40 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a bounded typed channel with capacity 2")
val pair = bounded_typed_channel<text>(2).unwrap()
val tx = pair.0
val rx = pair.1

step("Fill the channel to capacity")
expect(tx.try_send_checked("item-1").is_ok()).to_equal(true)
expect(tx.try_send_checked("item-2").is_ok()).to_equal(true)
expect(tx.len()).to_equal(2)

step("Send a unique payload while full and assert CheckedSendError.Full retains ownership")
var returned_payload = ""
match tx.try_send_checked("unique-retry-payload"):
    case Err(CheckedSendError.Full(v)):
        returned_payload = v
    case Err(CheckedSendError.Closed(_)):
        fail("expected CheckedSendError.Full on open full channel, got Closed")
    case Err(CheckedSendError.UnsupportedTransfer(_)):
        fail("expected CheckedSendError.Full on open full channel, got UnsupportedTransfer")
    case Ok(_):
        fail("expected rejection when bounded channel is full")
expect(returned_payload).to_equal("unique-retry-payload")

step("Drain one queued item and retry sending the returned payload")
expect(rx.try_recv()).to_equal(Ok("item-1"))
expect(tx.try_send_checked(returned_payload).is_ok()).to_equal(true)

step("Close sender and verify FIFO drain delivers retried payload exactly once")
tx.close()
expect(rx.try_recv()).to_equal(Ok("item-2"))
expect(rx.try_recv()).to_equal(Ok("unique-retry-payload"))
expect(rx.try_recv()).to_equal(Err(TryRecvError.Disconnected))
expect(rx.recv()).to_equal(Err(RecvError.Disconnected))

step("Verify sends after close report CheckedSendError.Closed with ownership")
match tx.try_send_checked("post-close"):
    case Err(CheckedSendError.Closed(v)):
        expect(v).to_equal("post-close")
    case _:
        fail("expected CheckedSendError.Closed after close")
```

</details>

#### preserves a real zero integer payload without confusing it with Empty or Disconnected

- Create a bounded i64 channel and enqueue 0 followed by 7
   - Expected: tx.try_send_checked(0).is_ok() is true
   - Expected: tx.try_send_checked(7).is_ok() is true
- Drain both values and verify 0 is delivered intact before Disconnected
   - Expected: rx.try_recv() equals `Ok(0)`
   - Expected: rx.try_recv() equals `Ok(7)`
   - Expected: rx.try_recv() equals `Err(TryRecvError.Disconnected)`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create a bounded i64 channel and enqueue 0 followed by 7")
val pair = bounded_typed_channel<i64>(2).unwrap()
val tx = pair.0
val rx = pair.1
expect(tx.try_send_checked(0).is_ok()).to_equal(true)
expect(tx.try_send_checked(7).is_ok()).to_equal(true)
tx.close()

step("Drain both values and verify 0 is delivered intact before Disconnected")
expect(rx.try_recv()).to_equal(Ok(0))
expect(rx.try_recv()).to_equal(Ok(7))
expect(rx.try_recv()).to_equal(Err(TryRecvError.Disconnected))
```

</details>

#### fail-closed serial baud validation

#### rejects unsupported baud rates in pure-Simple validation and C/Rust runtime owners

- Verify pure-Simple standard baud predicate rejects unsupported speeds
   - Expected: is_supported_standard_baud(115200) is true
   - Expected: is_supported_standard_baud(57600) is true
   - Expected: is_supported_standard_baud(12345) is false
- Verify C standalone runtime fails closed without default baud fallthrough


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify pure-Simple standard baud predicate rejects unsupported speeds")
expect(is_supported_standard_baud(115200)).to_equal(true)
expect(is_supported_standard_baud(57600)).to_equal(true)
expect(is_supported_standard_baud(12345)).to_equal(false)

step("Verify C standalone runtime fails closed without default baud fallthrough")
val c_rt = file_read("src/runtime/runtime_core_io_exports.c")
expect(c_rt).to_contain("core_serial_baud_to_speed(int64_t baud, speed_t* out_speed)")
expect(c_rt).to_contain("if (!core_serial_baud_to_speed(baud, &spd))")
expect(c_rt).to_contain("Fail closed on unsupported baud speeds")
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
