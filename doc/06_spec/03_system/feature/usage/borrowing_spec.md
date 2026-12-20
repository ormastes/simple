# Borrowing and Reference Capabilities Specification

> System-level verification of Simple's short, synchronous, non-retaining borrow

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Borrowing and Reference Capabilities Specification

System-level verification of Simple's short, synchronous, non-retaining borrow

## At a Glance

| Field | Value |
|-------|-------|
| Category | Language Features |
| Status | Active |
| Source | `test/03_system/feature/usage/borrowing_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

System-level verification of Simple's short, synchronous, non-retaining borrow
semantics across shared reads, exclusive helper mutations, strict ownership moves,
fresh-epoch owned leases, and call-scoped runtime pinning (`BOR-01`..`BOR-22`).

@cover src/compiler/55.borrow/borrow_check/hir_ownership.spl
@cover src/compiler/55.borrow/borrow_check/borrow_graph.spl
@cover src/lib/nogc_sync_mut/ptr/lease.spl
@cover src/lib/nogc_sync_mut/ptr/pin.spl

## Scenarios

### Borrowing and Reference Capabilities
_End-to-end borrowing, lease isolation, and ownership transfer behaviors._

#### Immutable references

#### allows multiple immutable borrows

- Verify multiple shared reads on the same owner without consuming it
   - Expected: first_sum equals `30`
   - Expected: second_sum equals `30`
   - Expected: data[2] equals `30`
   - Expected: graph.has_errors() is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify multiple shared reads on the same owner without consuming it")
val data = [10, 20, 30]
val first_sum = _borrow_sum_short(data)
val second_sum = _borrow_sum_short(data)
expect(first_sum).to_equal(30)
expect(second_sum).to_equal(30)
expect(data[2]).to_equal(30)

var graph = BorrowGraph.create()
val place = place_local(1)
graph.record_borrow(1, place, BorrowKind.Shared)
graph.record_borrow(2, place, BorrowKind.Shared)
expect(graph.has_errors()).to_equal(false)
```

</details>

#### Mutable references

#### prevents simultaneous immutable and mutable borrows

- Reject conflicting shared + exclusive borrows while permitting sequential writes
   - Expected: check_call_loans(10, 0, [read_loan, write_loan], []).len() equals `1`
   - Expected: graph.has_errors() is true
   - Expected: _borrow_sum_short(items) equals `101`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject conflicting shared + exclusive borrows while permitting sequential writes")
val place = place_local(2)
val read_loan = CallLoan(place: place, kind: BorrowKind.Shared, contract_known: true)
val write_loan = CallLoan(place: place, kind: BorrowKind.Mutable, contract_known: true)
expect(check_call_loans(10, 0, [read_loan, write_loan], []).len()).to_equal(1)

var graph = BorrowGraph.create()
graph.record_borrow(10, place, BorrowKind.Shared)
graph.record_borrow(10, place, BorrowKind.Mutable)
expect(graph.has_errors()).to_equal(true)

var items = [1, 2]
_borrow_mutate_first(items, 99)
expect(_borrow_sum_short(items)).to_equal(101)
```

</details>

#### Isolated references

#### ensures exclusive access to isolated values

- Reject use after move in strict HIR and isolate lease view epochs
   - Expected: res.unwrap() equals `78`
   - Expected: lease_view_read(g_borrowing_leaked_view.unwrap()).is_none() is true
   - Expected: lease_release(lease) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Reject use after move in strict HIR and isolate lease view epochs")
val move_errors = _borrow_hir_check_errors("fn main() -> i64:\n    val iso_buf = [4, 5]\n    val taken = iso_buf\n    iso_buf[0]\n")
expect(move_errors.join("\n")).to_contain("Use of moved value")

weak_reset()
val target = weak_register(77)
val wref = weak_create(target)
val lease = weak_upgrade_owned(wref).unwrap()
var g_reset_ok = true
g_borrowing_leaked_view = None
val res = lease_with_view_result(lease, \view:
    g_borrowing_leaked_view = Some(view)
    match lease_view_read(view):
        case Some(v): Ok(v + 1)
        case None: Err("missing")
)
expect(res.unwrap()).to_equal(78)
expect(lease_view_read(g_borrowing_leaked_view.unwrap()).is_none()).to_equal(true)
expect(lease_release(lease)).to_equal(true)
weak_invalidate(target)
```

</details>

#### Ownership transfer

#### transfers ownership correctly through function calls

- Preserve owners across short calls while pinning resources cleanly
   - Expected: legal_errors.len() equals `0`
   - Expected: pin_resource_release(handle) is false
   - Expected: pin_out.unwrap() equals `246`
   - Expected: pin_token_read(g_borrowing_saved_token.unwrap()).is_none() is true
   - Expected: pin_resource_release(handle) is true
   - Expected: pin_acquire_count() equals `1`
   - Expected: pin_enter_count() equals `1`
   - Expected: pin_exit_count() equals `1`
   - Expected: pin_release_count() equals `1`
   - Expected: pin_blocked_release_count() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Preserve owners across short calls while pinning resources cleanly")
val legal_errors = _borrow_hir_check_errors("fn read_head(xs: [i64]) -> i64:\n    xs[0]\n\nfn main() -> i64:\n    val buf = [42, 8]\n    val head = read_head(buf)\n    buf[1]\n")
expect(legal_errors.len()).to_equal(0)

pin_table_reset()
val handle = pin_resource_acquire(123)
g_borrowing_saved_token = None
val pin_out = pin_with_foreign_borrow_result(handle, \tok:
    g_borrowing_saved_token = Some(tok)
    expect(pin_resource_release(handle)).to_equal(false)
    match pin_token_read(tok):
        case Some(v): Ok(v * 2)
        case None: Err("unpinned")
)
expect(pin_out.unwrap()).to_equal(246)
expect(pin_token_read(g_borrowing_saved_token.unwrap()).is_none()).to_equal(true)
expect(pin_resource_release(handle)).to_equal(true)
expect(pin_acquire_count()).to_equal(1)
expect(pin_enter_count()).to_equal(1)
expect(pin_exit_count()).to_equal(1)
expect(pin_release_count()).to_equal(1)
expect(pin_blocked_release_count()).to_equal(1)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
