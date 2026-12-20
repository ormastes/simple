# Bounded Service Soak & Checked Channel Provider Parity

> Verifies sustained bounded-service backpressure stability and runtime provider parity for Gate 4 production readiness: 1. A capacity-8 request/response service loop sustains 500 items under deliberate overload bursts, asserting `CheckedSendError.Full(value)` ownership-preserving retries after drain, exact FIFO ordering with zero lost or duplicated items, real zero (`0`) payload integrity, and graceful FIFO shutdown (`CheckedSendError.Closed` + `TryRecvError.Disconnected`). 2. Both the C standalone runtime (`src/runtime/runtime_native.c`) and the Rust runtime (`src/compiler_rust/runtime/src/value/channels.rs` + `mod.rs` + `runtime_sffi.rs`) expose matching `rt_channel_new_bounded` and `rt_channel_send_checked` contracts.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Bounded Service Soak & Checked Channel Provider Parity

Verifies sustained bounded-service backpressure stability and runtime provider parity for Gate 4 production readiness: 1. A capacity-8 request/response service loop sustains 500 items under deliberate overload bursts, asserting `CheckedSendError.Full(value)` ownership-preserving retries after drain, exact FIFO ordering with zero lost or duplicated items, real zero (`0`) payload integrity, and graceful FIFO shutdown (`CheckedSendError.Closed` + `TryRecvError.Disconnected`). 2. Both the C standalone runtime (`src/runtime/runtime_native.c`) and the Rust runtime (`src/compiler_rust/runtime/src/value/channels.rs` + `mod.rs` + `runtime_sffi.rs`) expose matching `rt_channel_new_bounded` and `rt_channel_send_checked` contracts.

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
| Source | `test/03_system/lib/concurrent/service_bounded_soak_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies sustained bounded-service backpressure stability and runtime provider
parity for Gate 4 production readiness:
1. A capacity-8 request/response service loop sustains 500 items under
   deliberate overload bursts, asserting `CheckedSendError.Full(value)`
   ownership-preserving retries after drain, exact FIFO ordering with zero
   lost or duplicated items, real zero (`0`) payload integrity, and graceful
   FIFO shutdown (`CheckedSendError.Closed` + `TryRecvError.Disconnected`).
2. Both the C standalone runtime (`src/runtime/runtime_native.c`) and the Rust
   runtime (`src/compiler_rust/runtime/src/value/channels.rs` + `mod.rs` +
   `runtime_sffi.rs`) expose matching `rt_channel_new_bounded` and
   `rt_channel_send_checked` contracts.

## Syntax
```simple
use std.nogc_sync_mut.concurrent.typed_channel.{
    bounded_typed_channel, CheckedSendError, TryRecvError
}

val req_pair = bounded_typed_channel<i64>(8).unwrap()
val req_tx = req_pair.0
val req_rx = req_pair.1
match req_tx.try_send_checked(0):
    case Ok(_): pass
    case Err(CheckedSendError.Full(unsent)):
        val drained = req_rx.try_recv()
        val _ = req_tx.try_send_checked(unsent)
    case Err(CheckedSendError.Closed(_)): pass
```

## Operator workflow
```bash
bin/simple test test/03_system/lib/concurrent/service_bounded_soak_spec.spl
```

## Compatibility and limitations
Legacy `rt_channel_new`, `rt_channel_send`, and `Sender<T>.send` retain their
backward-compatible signatures and status semantics (`1` on accepted, `0`
otherwise).

## Scenarios

### Bounded service soak and checked channel provider parity

#### sustained request/response burst soak

#### sustains 500 items across a capacity-8 bounded channel with overload retries, zero-payload integrity, and graceful FIFO shutdown

- Create capacity-8 bounded request and response typed channels
   - Expected: req_tx.capacity() equals `cap`
   - Expected: resp_tx.capacity() equals `cap`
- Drive 500 request/response items in overload bursts with ownership-preserving retry after drain
   - Expected: unsent equals `candidate`
   - Expected: req_tx.len() equals `cap`
   - Expected: req_tx.is_closed() is false
   - Expected: req_val equals `expected_req`
   - Expected: r equals `expected_resp * 2`
   - Expected: resp_tx.try_send_checked(unsent_resp).is_ok() is true
   - Expected: r equals `expected_resp * 2`
   - Expected: req_tx.try_send_checked(pending_id).is_ok() is true
- Close request channel, drain remaining buffered items, and verify graceful FIFO shutdown
   - Expected: req_val equals `expected_req`
   - Expected: resp_tx.try_send_checked(req_val * 2).is_ok() is true
   - Expected: r equals `expected_resp * 2`
- Assert zero loss, zero duplication, overload coverage, zero-payload integrity, and post-close status
   - Expected: expected_req equals `total_items`
   - Expected: expected_resp equals `total_items`
   - Expected: zero_req_seen is true
   - Expected: zero_resp_seen is true
   - Expected: req_tx.len() equals `0`
   - Expected: resp_tx.len() equals `0`
   - Expected: req_rx.try_recv() equals `Err(TryRecvError.Disconnected)`
   - Expected: resp_rx.try_recv() equals `Err(TryRecvError.Disconnected)`
   - Expected: resp_rx.recv() equals `Err(RecvError.Disconnected)`
   - Expected: v equals `500`


<details>
<summary>Executable SSpec</summary>

Runnable source: 143 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Create capacity-8 bounded request and response typed channels")
val total_items: i64 = 500
val cap: i64 = 8
val req_pair = bounded_typed_channel<i64>(cap).unwrap()
val req_tx = req_pair.0
val req_rx = req_pair.1
val resp_pair = bounded_typed_channel<i64>(cap).unwrap()
val resp_tx = resp_pair.0
val resp_rx = resp_pair.1
expect(req_tx.capacity()).to_equal(cap)
expect(resp_tx.capacity()).to_equal(cap)

step("Drive 500 request/response items in overload bursts with ownership-preserving retry after drain")
var next_req: i64 = 0
var expected_req: i64 = 0
var expected_resp: i64 = 0
var overload_retries: i64 = 0
var zero_req_seen = false
var zero_resp_seen = false

while next_req < total_items:
    # Deliberately attempt up to 12 enqueues per wave against capacity 8
    # so every wave exercises CheckedSendError.Full and retries after drain.
    var wave: i64 = 0
    var has_pending = false
    var pending_id: i64 = -1

    while wave < 12 and next_req < total_items and not has_pending:
        val candidate = next_req
        match req_tx.try_send_checked(candidate):
            case Ok(_):
                next_req = next_req + 1
                wave = wave + 1
            case Err(CheckedSendError.Full(unsent)):
                expect(unsent).to_equal(candidate)
                expect(req_tx.len()).to_equal(cap)
                expect(req_tx.is_closed()).to_equal(false)
                overload_retries = overload_retries + 1
                has_pending = true
                pending_id = unsent
            case Err(CheckedSendError.Closed(_)):
                fail("open bounded request channel reported Closed during soak")
            case Err(CheckedSendError.UnsupportedTransfer(_)):
                fail("i64 payload unexpectedly rejected as UnsupportedTransfer")

    # Drain half the capacity from req_rx, transform to resp_tx, and drain resp_rx
    var drained_in_wave: i64 = 0
    while drained_in_wave < 4:
        match req_rx.try_recv():
            case Ok(req_val):
                expect(req_val).to_equal(expected_req)
                if req_val == 0:
                    zero_req_seen = true
                val resp_val = req_val * 2
                match resp_tx.try_send_checked(resp_val):
                    case Ok(_):
                        pass
                    case Err(CheckedSendError.Full(unsent_resp)):
                        # Drain one response before retrying the returned value
                        match resp_rx.try_recv():
                            case Ok(r):
                                expect(r).to_equal(expected_resp * 2)
                                if r == 0:
                                    zero_resp_seen = true
                                expected_resp = expected_resp + 1
                            case _:
                                fail("expected queued response when resp_tx reported Full")
                        expect(resp_tx.try_send_checked(unsent_resp).is_ok()).to_equal(true)
                    case _:
                        fail("open bounded response channel failed unexpectedly")
                expected_req = expected_req + 1
                drained_in_wave = drained_in_wave + 1
            case Err(TryRecvError.Empty):
                drained_in_wave = 4
            case Err(TryRecvError.Disconnected):
                fail("open request channel reported Disconnected prematurely")

    # Drain available responses in strict FIFO order
    var draining_resp = true
    while draining_resp:
        match resp_rx.try_recv():
            case Ok(r):
                expect(r).to_equal(expected_resp * 2)
                if r == 0:
                    zero_resp_seen = true
                expected_resp = expected_resp + 1
            case Err(TryRecvError.Empty):
                draining_resp = false
            case Err(TryRecvError.Disconnected):
                fail("open response channel reported Disconnected prematurely")

    # Retry the rejected payload with preserved ownership after drain
    if has_pending:
        expect(req_tx.try_send_checked(pending_id).is_ok()).to_equal(true)
        next_req = next_req + 1

step("Close request channel, drain remaining buffered items, and verify graceful FIFO shutdown")
req_tx.close()
var flushing_req = true
while flushing_req:
    match req_rx.try_recv():
        case Ok(req_val):
            expect(req_val).to_equal(expected_req)
            if req_val == 0:
                zero_req_seen = true
            expect(resp_tx.try_send_checked(req_val * 2).is_ok()).to_equal(true)
            expected_req = expected_req + 1
        case Err(TryRecvError.Disconnected):
            flushing_req = false
        case Err(TryRecvError.Empty):
            fail("closed request channel reported Empty instead of Disconnected")

resp_tx.close()
var flushing_resp = true
while flushing_resp:
    match resp_rx.try_recv():
        case Ok(r):
            expect(r).to_equal(expected_resp * 2)
            if r == 0:
                zero_resp_seen = true
            expected_resp = expected_resp + 1
        case Err(TryRecvError.Disconnected):
            flushing_resp = false
        case Err(TryRecvError.Empty):
            fail("closed response channel reported Empty instead of Disconnected")

step("Assert zero loss, zero duplication, overload coverage, zero-payload integrity, and post-close status")
expect(overload_retries).to_be_greater_than(50)
expect(expected_req).to_equal(total_items)
expect(expected_resp).to_equal(total_items)
expect(zero_req_seen).to_equal(true)
expect(zero_resp_seen).to_equal(true)
expect(req_tx.len()).to_equal(0)
expect(resp_tx.len()).to_equal(0)
expect(req_rx.try_recv()).to_equal(Err(TryRecvError.Disconnected))
expect(resp_rx.try_recv()).to_equal(Err(TryRecvError.Disconnected))
expect(resp_rx.recv()).to_equal(Err(RecvError.Disconnected))

match req_tx.try_send_checked(500):
    case Err(CheckedSendError.Closed(v)):
        expect(v).to_equal(500)
    case _:
        fail("closed request channel must return CheckedSendError.Closed with payload")
```

</details>

#### C and Rust runtime checked channel provider parity

#### wires rt_channel_new_bounded and rt_channel_send_checked across C runtime, Rust runtime, and codegen SFFI

- Verify C standalone runtime exports bounded constructor and checked send status codes
- Verify Rust runtime exports bounded constructor and checked send with Full/Closed/UnsupportedTransfer codes
- Verify Rust value module re-exports and codegen SFFI registration


<details>
<summary>Executable SSpec</summary>

Runnable source: 21 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify C standalone runtime exports bounded constructor and checked send status codes")
val c_rt = file_read("src/runtime/runtime_native.c")
expect(c_rt).to_contain("int64_t rt_channel_new_bounded(int64_t max_capacity)")
expect(c_rt).to_contain("int64_t rt_channel_send_checked(int64_t id, int64_t value)")
expect(c_rt).to_contain("return rt_channel_send_checked(id, value) == 1 ? 1 : 0;")

step("Verify Rust runtime exports bounded constructor and checked send with Full/Closed/UnsupportedTransfer codes")
val rs_ch = file_read("src/compiler_rust/runtime/src/value/channels.rs")
expect(rs_ch).to_contain("pub extern \"C\" fn rt_channel_new_bounded(capacity: i64) -> RuntimeValue")
expect(rs_ch).to_contain("pub extern \"C\" fn rt_channel_send_checked(channel: RuntimeValue, value: RuntimeValue) -> i64")
expect(rs_ch).to_contain("Err(TrySendError::Full(_)) => CHANNEL_SEND_FULL")
expect(rs_ch).to_contain("Err(TrySendError::Disconnected(_)) => CHANNEL_SEND_CLOSED")
expect(rs_ch).to_contain("return CHANNEL_SEND_UNSUPPORTED_TRANSFER;")

step("Verify Rust value module re-exports and codegen SFFI registration")
val rs_mod = file_read("src/compiler_rust/runtime/src/value/mod.rs")
expect(rs_mod).to_contain("rt_channel_new_bounded")
expect(rs_mod).to_contain("rt_channel_send_checked")
val rs_sffi = file_read("src/compiler_rust/compiler/src/codegen/runtime_sffi.rs")
expect(rs_sffi).to_contain("RuntimeFuncSpec::new(\"rt_channel_new_bounded\", &[I64], &[I64])")
expect(rs_sffi).to_contain("RuntimeFuncSpec::new(\"rt_channel_send_checked\", &[I64, I64], &[I64])")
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


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
