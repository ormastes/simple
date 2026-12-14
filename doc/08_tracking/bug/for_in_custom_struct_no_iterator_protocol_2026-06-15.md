# Bug: `for x in <custom struct>` silently iterates zero times (no iterator protocol)

**Status:** CLOSED — projected from `bug_db.sdn` status `closed` on 2026-12-11; this record had no Status line.
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- **ID:** for_in_custom_struct_no_iterator_protocol_2026-06-15
- **Filed:** 2026-06-15
- **Severity:** P2 (language capability gap; silent wrong result)
- **Area:** interpreter / for-in loop / custom-type iterator protocol
- **Found by:** bytes-foundation feature (Phase-0 custom-type barrier)

## Summary

A `for x in span:` loop over a user-defined `struct` (here `ByteSpan`, a
behavior-carrying byte view) compiles and runs but iterates **zero times** —
the loop body never executes and the accumulator keeps its initial value. There
is no error, no diagnostic, and no fallback: it just silently does nothing.

This forces every custom collection type to expose `.to_bytes()` (materialize a
real `[u8]`) or an index loop with `.get(i)` for callers to iterate — defeating
the point of a zero-copy view and contradicting the Phase-0 plan's required
"iteration" behavior for `ByteSpan` (AC-2).

## Reproduction

```simple
use std.spec
use lib.common.bytes.span.{ByteSpan}
describe "iter probe":
    it "for-in over span sums to 60":
        val s = ByteSpan.new([10u8, 20u8, 30u8])
        var total = 0
        for byte_v in s:          # <-- never enters the loop body
            total = total + byte_v.to_i64()
        expect(total).to_equal(60)   # FAILS: total stays 0
```

Result: `Passed: 0 / Failed: 1` (the assertion sees `total == 0`).

## Works (current workaround)

```simple
for byte_v in s.to_bytes():        # iterating a real [u8] works -> 60
    total = total + byte_v.to_i64()
```

An internal index loop (`while i < len: ... get(i)`) also works. The
foundation ships a `ByteSpan.sum()` method that demonstrates internal iteration,
and tests use `for b in span.to_bytes()` for external iteration.

## Expected

Either:
1. `for x in obj` should resolve an iterator protocol method on the struct
   (e.g. a `next()`/`iter()` trait or an `__iter__`-style hook), OR
2. it should be a **compile error** ("type `ByteSpan` is not iterable") rather
   than silently iterating zero times.

Silent zero-iteration is the worst outcome: it produces wrong results that pass
type-checking and only surface via a value assertion.

## Notes

- `==` value-equality on a custom struct DOES work (structural compare) — only
  the for-in iterator protocol is missing.
- Distinct from `dict_struct_key_iteration_single_entry_2026-06-13` (dict keys)
  and `native_array_iteration_indexing_async_driver_smoke_2026-05-13` (array
  iteration under native driver); this is about user structs having no iterator
  hook at all.

## Re-measured 2026-09-06 — the SILENT half is gone, the feature gap remains

Host: `bin/release/aarch64-unknown-linux-gnu/simple`, 50093192 bytes,
mtime 2026-09-06 09:59 (aarch64 Linux), `SIMPLE_EXECUTION_MODE=interpret`.

Fixture (`build/wi/r_forin.spl`):

```simple
struct Bag:
    items: [i64]

fn main() -> void:
    val b = Bag(items: [1, 2, 3])
    var n = 0
    for x in b:
        n = n + 1
    print("for-in custom struct iterations={n}")
```

Observed:

```
error: semantic: cannot iterate over this type: Object { class: "Bag", fields: {"items": Array([Int(1), Int(2), Int(3)])} }
```

The record's headline symptom — "iterates zero times **with no error or
diagnostic**" — no longer holds: the loop now fails loudly and names the type.
The dangerous, silent-wrong-answer half of this row is therefore closed.

What is NOT closed, and this row should stay open for it: there is still **no
iterator protocol**. A user type cannot opt in to `for x in <my type>` at all.
That is a language capability gap, not a defect in the interpreter's loop
evaluator, and closing it means designing the protocol (a trait with a
`next()`/`iter()` contract, plus lowering in every engine), which is squarely
out of scope for an interpreter bug-fix pass and must not be faked by making
`for` guess at a struct's first array field.

Recommended re-triage: downgrade from "silent wrong result" to a feature
request for the iterator protocol, and re-file under language/type_system
rather than interpreter.

Scope: the **Rust seed's** interpreter lane. The pure-Simple interpreter
(`eval_stmts.spl`, the file the work package attributed this row to) was not
separately measured.

## Triage 2026-09-13 — LEFT OPEN (still reproduces, exactly as filed)

- **measured** (Rust seed `bin/simple` v1.0.0-rc.1, Windows): a `ByteSpan` built via `ByteBuffer.new()` + four `push_byte` + `freeze()` reads back correctly by index (`len=4`, values `222 173 190 239`), but `for b in span: n = n + 1` leaves `n` at `0` — printed `iter=0`. Zero iterations, no error, no diagnostic, exactly as reported.
- **inferred**: this is a real language capability gap, not a stale report — there is no iterator protocol for user-defined structs, so the fix is compiler work (desugaring `for-in` to an `iter()`/`next()` protocol or equivalent). That lands in `src/compiler/**` or the Rust seed, both of which this session must not touch while a bootstrap runs concurrently.
- Verdict: OPEN. The silent-zero-iterations behaviour is the dangerous part — a diagnostic on `for-in` over a type with no iterator would be a cheap partial mitigation.


## Triage 2026-11-25 (p2w2-ab lane, Windows x86_64, pinned seed `bin/simple.exe` v1.0.0-rc.1, release/1.0.0 @ ead200cb544)

- Re-measured the `Bag` fixture on the pinned Windows seed: still the silent
  form — prints `for-in custom struct iterations=0`, no diagnostic. So the
  2026-09-06 loud-error measurement was a newer aarch64 seed build; the pinned
  rc.1 seed predates that diagnostic. Seed-side change is out of scope
  (bootstrap-only).
- The pure-Simple interpreter (unmeasured by the 2026-09-06 note) was checked
  by code inspection and **already fails loudly**:
  `eval_stmt_for` (`src/compiler/10.frontend/core/interpreter/eval_stmts.spl:475`)
  dispatches range / array-or-`List` (`val_iterable_array`,
  `value.spl:473-480`, which unwraps only real arrays and the `List` struct)
  / text, and its fall-through is
  `eval_set_error("cannot iterate over " + val_kind_name(...))`
  (`eval_stmts.spl:604`; same shape at `eval.spl:977`). A user struct like
  `Bag` or `ByteSpan` cannot silently zero-iterate on the self-hosted path —
  the cheap diagnostic mitigation suggested above already exists there.
- **Classification: SKIP (remains OPEN as a feature request).** The only
  unclosed item is the iterator protocol itself (a `next()`/`iter()` trait
  contract plus lowering in every engine) — a language-design program, not a
  bounded bug fix, exactly as the 2026-09-06 note recommended. Re-triage
  suggestion stands: re-file under language/type_system as a feature request.
