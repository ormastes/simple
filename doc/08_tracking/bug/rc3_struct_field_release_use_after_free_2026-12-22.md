# RC=3: freeing a struct drops the only count of an optional / enum field still in use

- **Severity:** P1 (use after free).
- Status: closed (2026-12-23)
- **Affected:** native AOT with `SIMPLE_NATIVE_TEXT_RC=3` only, which is opt-in. The default and levels 0-1 never release.
- **Introduced on release/1.0.0 by:** `2b8911c1b6d` (PR #19464) for `val m = make(..)`. It registers a fresh struct result for `emit_guarded_literal_struct_free_rc3_v1`, which releases every RC-counted field.
- **Found by:** review of `work/rel100-caret-rc3-leaks2-20261222`.

## Defect A: the struct free

```simple
fn note_of(k: text) -> text?:
    val m = Opt_make(k)     # struct with `note: text?`
    m.note
```

The stage-3 pass counts locals typed text or array. A field read typed `text?`, `Result` or an enum is an erased word and takes no count. At exit the struct free released the field's only count, then the pass retained and returned a dead text. An early `return m.note`, `val r = m.note; r`, enum, `Result` and optional-struct fields fail the same way, within a module and across modules.

An accumulator text in such a field only leaked, because it was not a counted root. Counting accumulators makes it reachable there too, so this fix has to land first.

## Defect B: stores into a global from a function with only erased words

`fn stash(v: text?): G = v` has no text-typed local, so it takes the retain-only fallback `rc_retain_v1`. That one did not know `StoreGlobal`, nor other unknown storing runtime calls. The global held the value without a count. This needs no struct: `var xs: [text?] = []; xs.push(..); stash(xs[0])` leaves `G` dangling once `xs` is released. It predates `2b8911c1b6d`.

## Fix

- `rsf_rc3_counted_field_indices_v1` lists `text` and array fields only. Optional, `Result` and enum fields are listed only for a parameter's entry copy: its stores retained them, and the caller's original keeps its own count for the whole call.
- `rc_retain_v1` retains at levels 2 and 3 at every store the release pass treats as a holder (`rcs_escaping_values`).

**Cost:** a freed struct now leaks the text or box in an optional / `Result` / enum field, also where nobody reads it. Reclaiming it needs the pass to count those words, with every consumer balanced.

## Evidence

- `test/01_unit/compiler/50.mir/rc_stage3_struct_field_release_spec.spl` runs the lowered MIR of 58 shapes on a reference-count model: let-bound, early return, payload binding, argument temporary, lent, receiver, array element, nested, global. All pass. Without the fix 14 use a dead object (7 for defect A, 7 for the global stores).
- Native, linked with AddressSanitizer (IR from this tree's compiler sources run on the seed; optional, enum, `Result`, accumulator and global-store shapes, 3,000 rounds): before, a returned `Result` is garbage and the program panics; after, no report and the same total as RC=0.
- Stage 2 with this fix: `native_rc_level3_struct_field_spec.spl` passes; without it 2985 of 3000 global stores are wrong. See `doc/08_tracking/evidence/bugclose_c1_2026-12-23.md`.
