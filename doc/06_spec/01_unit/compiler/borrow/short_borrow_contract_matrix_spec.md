# Short-Borrow, Ownership, and Lease Contract Matrix (`BOR-01`..`BOR-30`)

> Systematic positive and negative controls spanning place overlap, NLL lifetime

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 5 | 5 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Short-Borrow, Ownership, and Lease Contract Matrix (`BOR-01`..`BOR-30`)

Systematic positive and negative controls spanning place overlap, NLL lifetime

## At a Glance

| Field | Value |
|-------|-------|
| Category | Compiler |
| Status | Active |
| Source | `test/01_unit/compiler/borrow/short_borrow_contract_matrix_spec.spl` |
| Updated | 2026-12-14 |
| Generator | `simple spipe-docgen` (Simple) |

Systematic positive and negative controls spanning place overlap, NLL lifetime
boundaries, CFG move/refill/break paths, short non-retaining call contracts,
local and imported callback regions, leased epoch isolation, shared/weak
refcounts, and borrowed byte slices (`TODO 1142` / `rc.76`).

@cover src/compiler/55.borrow/borrow_check/hir_ownership.spl
@cover src/compiler/55.borrow/borrow_check/borrow_graph.spl
@cover src/compiler/35.semantics/param_effects/imported_callback_receipts.spl
@cover src/lib/nogc_sync_mut/ptr/lease.spl
@cover src/lib/nogc_sync_mut/ptr/weak.spl

## Scenarios

### Short-Borrow Contract Matrix (BOR-01..BOR-30)
_Comprehensive positive and negative controls across HIR, MIR, callbacks, and leases._

#### enforces place overlap, disjoint fields/indices, and call-loan conflicts (BOR-01..05, BOR-16)

- Check place disjointness vs ancestor/descendant overlap and CallLoan conflict rules
   - Expected: place_conflicts_with(field_a, field_b) is false
   - Expected: place_conflicts_with(root, field_a) is true
   - Expected: place_conflicts_with(field_a, idx_var) is false
   - Expected: place_conflicts_with(idx_var, idx_var) is true
   - Expected: check_call_loans(5, 1, [shared, disjoint], []).len() equals `0`
   - Expected: check_call_loans(5, 1, [shared, conflict_mut], []).len() equals `1`


<details>
<summary>Executable SSpec</summary>

Runnable source: 16 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Check place disjointness vs ancestor/descendant overlap and CallLoan conflict rules")
val root = place_local(1)
val field_a = place_field(root, 0)
val field_b = place_field(root, 1)
val idx_var = place_index(root, 99)
expect(place_conflicts_with(field_a, field_b)).to_equal(false)
expect(place_conflicts_with(root, field_a)).to_equal(true)
expect(place_conflicts_with(field_a, idx_var)).to_equal(false)
expect(place_conflicts_with(idx_var, idx_var)).to_equal(true)

val shared = CallLoan(place: field_a, kind: BorrowKind.Shared, origin_boundary: 1, contract_known: true, argument_index: 0)
val disjoint = CallLoan(place: field_b, kind: BorrowKind.Mutable, origin_boundary: 1, contract_known: true, argument_index: 1)
expect(check_call_loans(5, 1, [shared, disjoint], []).len()).to_equal(0)

val conflict_mut = CallLoan(place: field_a, kind: BorrowKind.Mutable, origin_boundary: 1, contract_known: true, argument_index: 1)
expect(check_call_loans(5, 1, [shared, conflict_mut], []).len()).to_equal(1)
```

</details>

<details>
<summary>Advanced: rejects escaping views, suspension leaks, and bad loop/partial moves (BOR-06..15)</summary>

#### rejects escaping views, suspension leaks, and bad loop/partial moves (BOR-06..15)

- Validate strict HIR negative controls for alias return, loop double-move, and derived views
   - Expected: return_alias.len() > 0 is true
   - Expected: valid_refill.len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 13 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Validate strict HIR negative controls for alias return, loop double-move, and derived views")
val return_alias = _matrix_admit_errors("fn bad_alias(xs: [i64]) -> [i64]:\n    xs\n\nfn main() -> i64:\n    0\n")
expect(return_alias.len() > 0).to_equal(true)
expect(return_alias.join("\n")).to_contain("NOGC-")

val loop_double_move = _matrix_check_single("fn main() -> i64:\n    val owner = [10]\n    var i = 0\n    while i < 2:\n        val taken = owner\n        i += 1\n    i\n")
expect(loop_double_move.join("\n")).to_contain("Use of moved value")

val valid_refill = _matrix_check_single("fn main() -> i64:\n    var owner = [10]\n    var i = 0\n    while i < 2:\n        owner = [i]\n        val taken = owner\n        i += 1\n    i\n")
expect(valid_refill.len()).to_equal(0)

val derived_branch = _matrix_check_single("fn peek(xs: [i64]) -> i64:\n    xs[0]\n\nfn main() -> i64:\n    val a = [1]\n    val b = [2]\n    peek(if true: a else: b)\n")
expect(derived_branch.join("\n")).to_contain("derived view is not admitted")
```

</details>


</details>

#### verifies imported callback region provenance and rejects unverified callbacks (BOR-09, BOR-17)

- Confirm verified imported synchronous callbacks admit safe usage and reject escapes
   - Expected: _matrix_admit_pair_diags(prov_ok, cons_ok).len() equals `0`
   - Expected: verified_imported_callback_slots(hc2, [hp2], reg2.surfaces).len() equals `0`
   - Expected: verified_imported_callback_regions(hc2, [hp2], reg2.surfaces).len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Confirm verified imported synchronous callbacks admit safe usage and reject escapes")
val prov_ok = "pub fn apply_cb(xs: *i64, cb: fn(i64) -> i64) -> i64:\n    cb(1)\n"
val cons_ok = r"use prov.{apply_cb}" + "\n\nfn main(xs: *i64) -> i64:\n    apply_cb(xs, \\v: v + 1)\n"
expect(_matrix_admit_pair_diags(prov_ok, cons_ok).len()).to_equal(0)

val cons_ok2 = r"use prov2.{apply_cb}" + "\n\nfn main(xs: *i64) -> i64:\n    apply_cb(xs, \\v: v + 1)\n"
val prov_parsed = parse_full_frontend("@no_gc(strict)\n" + prov_ok, "testdata/prov2.spl", "prov2", Logger(level: 0))
val cons_parsed = parse_full_frontend("@no_gc(strict)\n" + cons_ok2, "testdata/cons2.spl", "cons2", Logger(level: 0))
val srcs2 = [
    SourceFile(path: "testdata/prov2.spl", content: "@no_gc(strict)\n" + prov_ok, module_name: "prov2"),
    SourceFile(path: "testdata/cons2.spl", content: "@no_gc(strict)\n" + cons_ok2, module_name: "cons2")
]
val reg2 = module_surfaces_from_test_modules({"prov2": prov_parsed, "cons2": cons_parsed}, srcs2).unwrap()
var lp2 = HirLowering.with_filename("testdata/prov2.spl")
lp2.module_surfaces = reg2
var lc2 = HirLowering.with_filename("testdata/cons2.spl")
lc2.module_surfaces = reg2
val hp2 = lp2.lower_module(prov_parsed)
val hc2 = lc2.lower_module(cons_parsed)
# Unchecked provider yields 0 verified callback slots/regions.
expect(verified_imported_callback_slots(hc2, [hp2], reg2.surfaces).len()).to_equal(0)
expect(verified_imported_callback_regions(hc2, [hp2], reg2.surfaces).len()).to_equal(0)
```

</details>

#### isolates sequential LeaseView epochs and blocks WeakRef resurrection (BOR-20..23)

- Test WeakLease acquisition, sequential fresh epochs, revocation, and final drop
   - Expected: weak_strong_count(tid) equals `1`
   - Expected: weak_is_alive(wref) is true
   - Expected: weak_upgrade(wref) equals `313`
   - Expected: r1.unwrap() equals `314`
   - Expected: lease_view_read(g_matrix_leaked_view.unwrap()).is_none() is true
   - Expected: lease_view_read(g_matrix_leaked_view.unwrap()).is_none() is true
   - Expected: r2.unwrap() equals `315`
   - Expected: lease_release(lease) is true
   - Expected: weak_strong_count(tid) equals `0`
   - Expected: weak_is_alive(wref) is false
   - Expected: weak_upgrade_owned(wref).is_none() is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Test WeakLease acquisition, sequential fresh epochs, revocation, and final drop")
weak_reset()
val tid = weak_register(313)
expect(weak_strong_count(tid)).to_equal(1)
val wref = weak_create(tid)
expect(weak_is_alive(wref)).to_equal(true)
expect(weak_upgrade(wref)).to_equal(313)

val lease = weak_upgrade_owned(wref).unwrap()
g_matrix_leaked_view = None
val r1 = lease_with_view_result(lease, \view1:
    g_matrix_leaked_view = Some(view1)
    Ok(lease_view_read(view1).unwrap() + 1)
)
expect(r1.unwrap()).to_equal(314)
# Saved view from epoch 1 is unreadable after callback returns.
expect(lease_view_read(g_matrix_leaked_view.unwrap()).is_none()).to_equal(true)

# Sequential access gets fresh epoch and still succeeds while lease is live.
val r2 = lease_with_view_result(lease, \view2:
    # Even inside epoch 2, stale epoch 1 view remains invalid.
    expect(lease_view_read(g_matrix_leaked_view.unwrap()).is_none()).to_equal(true)
    Ok(lease_view_read(view2).unwrap() + 2)
)
expect(r2.unwrap()).to_equal(315)
expect(lease_release(lease)).to_equal(true)

weak_remove_strong(tid)
expect(weak_strong_count(tid)).to_equal(0)
expect(weak_is_alive(wref)).to_equal(false)
expect(weak_upgrade_owned(wref).is_none()).to_equal(true)
```

</details>

#### accepts copied byte-slice MIR contract and preserves strict policy gates (BOR-25..30)

- Verify MIR borrowed slice contract and legacy/strict non-downgrade gate
   - Expected: ok is true
   - Expected: _matrix_check_single("fn main() -> i64:\n    val owner = [1]\n    val moved = owner\n    owner[0]\n", false).len() equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 22 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify MIR borrowed slice contract and legacy/strict non-downgrade gate")
val slice_ty = MirType(kind: MirTypeKind.Slice(MirType(kind: MirTypeKind.U8)))
val handle_local = LocalId(id: 0)
val out_local = LocalId(id: 1)
val callee = MirOperand(kind: MirOperandKind.Const(MirConstValue.Str("cas._read"), MirType.i64()), call_origin: MirCallOrigin.Source)
val inst = MirInst(kind: MirInstKind.Call(Some(out_local), callee, [mir_operand_copy(handle_local), mir_operand_const_int(0)]), span: nil)
val block = MirBlock(id: BlockId(id: 0), label: nil, instructions: [inst], terminator: MirTerminator.Ret(Some(mir_operand_copy(out_local))))
val locals = [
    MirLocal(id: handle_local, name: Some("h"), type_: MirType.i64(), kind: LocalKind.Arg(0), is_ghost: false),
    MirLocal(id: out_local, name: Some("out"), type_: slice_ty, kind: LocalKind.Temp, is_ghost: false)
]
var contracts: Dict<text, [text]> = {}
contracts["cas._read"] = ["consume", "consume"]
val body = MirBody(name: "cas.open", blocks: [block], locals: locals, arg_count: 1, return_ty: slice_ty, nogc_strict: true, short_call_contracts: contracts)
var checker = create_borrow_checker()
val ok = match checker.check_function(body, 0):
    case BorrowCheckResult.Ok: true
    case BorrowCheckResult.Errors(_): false
expect(ok).to_equal(true)

# Legacy source still succeeds under legacy policy (BOR-29).
expect(_matrix_check_single("fn main() -> i64:\n    val owner = [1]\n    val moved = owner\n    owner[0]\n", false).len()).to_equal(0)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 5 |
| Active scenarios | 5 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
