# Call-Scoped Runtime Resource Pinning Specification

> Unit checks for `std.nogc_sync_mut.ptr.pin`: acquire -> pin -> unpin -> release

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Call-Scoped Runtime Resource Pinning Specification

Unit checks for `std.nogc_sync_mut.ptr.pin`: acquire -> pin -> unpin -> release

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/resource/call_scoped_runtime_pin_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Unit checks for `std.nogc_sync_mut.ptr.pin`: acquire -> pin -> unpin -> release
on Ok and Err paths, mid-call release refusal (including reentrant callbacks),
and token epoch expiration after call return (`BOR-18`, `BOR-19`, `BOR-22`).

@cover src/lib/nogc_sync_mut/ptr/pin.spl

## Scenarios

### Call-scoped runtime resource pinning
_Verifies cooperative call-scoped pin counts, Err cleanup, and reentry._

#### balances acquire, pin enter/exit, and release on the Ok path

- Run normal synchronous pinned borrow and check exact event trace
   - Expected: pin_resource_is_alive(handle) is true
   - Expected: pin_resource_depth(handle) equals `0`
   - Expected: pin_resource_depth(handle) equals `1`
   - Expected: result.unwrap() equals `60`
   - Expected: pin_resource_depth(handle) equals `0`
   - Expected: pin_resource_release(handle) is true
   - Expected: pin_resource_is_alive(handle) is false
   - Expected: pin_acquire_count() equals `1`
   - Expected: pin_enter_count() equals `1`
   - Expected: pin_exit_count() equals `1`
   - Expected: pin_release_count() equals `1`
   - Expected: pin_blocked_release_count() equals `0`
   - Expected: pin_event_trace() equals `acquire:0;pin-enter:0:depth=1;pin-exit:0:depth=0;release:0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run normal synchronous pinned borrow and check exact event trace")
pin_table_reset()
val handle = pin_resource_acquire(55)
expect(pin_resource_is_alive(handle)).to_equal(true)
expect(pin_resource_depth(handle)).to_equal(0)

val result = pin_with_foreign_borrow_result(handle, \tok:
    expect(pin_resource_depth(handle)).to_equal(1)
    match pin_token_read(tok):
        case Some(v): Ok(v + 5)
        case None: Err("missing")
)
expect(result.unwrap()).to_equal(60)
expect(pin_resource_depth(handle)).to_equal(0)
expect(pin_resource_release(handle)).to_equal(true)
expect(pin_resource_is_alive(handle)).to_equal(false)
expect(pin_acquire_count()).to_equal(1)
expect(pin_enter_count()).to_equal(1)
expect(pin_exit_count()).to_equal(1)
expect(pin_release_count()).to_equal(1)
expect(pin_blocked_release_count()).to_equal(0)
expect(pin_event_trace()).to_equal("acquire:0;pin-enter:0:depth=1;pin-exit:0:depth=0;release:0")
```

</details>

#### always unpins on Err return so post-call cleanup still succeeds

- Return Err inside pinned call and confirm pin depth drops cleanly to 0
   - Expected: pin_token_read(tok).unwrap() equals `99`
   - Expected: outcome.is_err() is true
   - Expected: pin_resource_depth(handle) equals `0`
   - Expected: pin_token_read(g_captured_pin_token.unwrap()).is_none() is true
   - Expected: pin_resource_release(handle) is true
   - Expected: pin_exit_count() equals `1`
   - Expected: pin_release_count() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Return Err inside pinned call and confirm pin depth drops cleanly to 0")
pin_table_reset()
val handle = pin_resource_acquire(99)
g_captured_pin_token = None

val outcome = pin_with_foreign_borrow_result(handle, \tok:
    g_captured_pin_token = Some(tok)
    expect(pin_token_read(tok).unwrap()).to_equal(99)
    Err("provider-io-failure")
)
expect(outcome.is_err()).to_equal(true)
expect(pin_resource_depth(handle)).to_equal(0)
expect(pin_token_read(g_captured_pin_token.unwrap()).is_none()).to_equal(true)
expect(pin_resource_release(handle)).to_equal(true)
expect(pin_exit_count()).to_equal(1)
expect(pin_release_count()).to_equal(1)
```

</details>

#### keeps resource live across reentrant callback and blocks mid-call release

- Nest reentrant pin call and attempt premature release inside callback
   - Expected: pin_resource_depth(handle) equals `1`
   - Expected: pin_resource_depth(handle) equals `2`
   - Expected: pin_resource_release(handle) is false
   - Expected: pin_resource_is_alive(handle) is true
   - Expected: pin_resource_depth(handle) equals `1`
   - Expected: pin_token_read(g_inner_pin_token.unwrap()).is_none() is true
   - Expected: pin_token_read(outer_tok).unwrap() equals `700`
   - Expected: outer.unwrap() equals `707`
   - Expected: pin_blocked_release_count() equals `1`
   - Expected: pin_enter_count() equals `2`
   - Expected: pin_exit_count() equals `2`
   - Expected: pin_resource_release(handle) is true
   - Expected: pin_resource_release(handle) is false
   - Expected: pin_with_foreign_borrow_result(handle, \tok: Ok(0)).is_err() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Nest reentrant pin call and attempt premature release inside callback")
pin_table_reset()
val handle = pin_resource_acquire(700)
g_inner_pin_token = None

val outer = pin_with_foreign_borrow_result(handle, \outer_tok:
    expect(pin_resource_depth(handle)).to_equal(1)
    val inner = pin_with_foreign_borrow_result(handle, \tok2:
        g_inner_pin_token = Some(tok2)
        expect(pin_resource_depth(handle)).to_equal(2)
        expect(pin_resource_release(handle)).to_equal(false)
        expect(pin_resource_is_alive(handle)).to_equal(true)
        match pin_token_read(tok2):
            case Some(v): Ok(v + 7)
            case None: Err("inner-missing")
    )
    expect(pin_resource_depth(handle)).to_equal(1)
    # Inner token cannot be read once inner callback has returned.
    expect(pin_token_read(g_inner_pin_token.unwrap()).is_none()).to_equal(true)
    # Outer token remains valid until outer exits.
    expect(pin_token_read(outer_tok).unwrap()).to_equal(700)
    inner
)
expect(outer.unwrap()).to_equal(707)
expect(pin_blocked_release_count()).to_equal(1)
expect(pin_enter_count()).to_equal(2)
expect(pin_exit_count()).to_equal(2)
expect(pin_resource_release(handle)).to_equal(true)
# Double release and post-release borrow fail closed.
expect(pin_resource_release(handle)).to_equal(false)
expect(pin_with_foreign_borrow_result(handle, \tok: Ok(0)).is_err()).to_equal(true)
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
