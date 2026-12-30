# Native: a stored struct was shared where the language copies it

- **Id:** native_struct_assignment_shares_value_2026-12-30
- **Severity:** P1: a wrong value without any message
- **Status:** open (`[q]`, JIT and baremetal; native proof of the other forms pending)

rc.89 (Linux, `compile --format=native`) shared the struct in every form below: a later change through one name showed in the
other. ADR-009 and `doc/07_guide/quick_reference/syntax_quick_reference.md` say that a struct is copied on bind, store and
read-back.

## State on release/1.0.0 at 1de237020e6

| Form | State |
|---|---|
| `f = e`, `m.sub = inner`, `var n = list[0]`, `n = list[0]`, `list.push(o)` | copied, with the struct inside it |
| fresh value (`f = make()`, `push(make())`), class | no copy, as intended |
| array literal `[q]`, `q` named once in it | **still shared: open** |

The copies came with f31da591256 (2026-12-27), which rc.89 does not contain. This was read from the MIR; nothing was run natively.
Pinned by `test/01_unit/compiler/mir/struct_store_copies_lowering_spec.spl`: 6 of 6, and 2 of 6 with value ownership switched off.

## Open 1: the array literal

By the documents above `[q]` must copy. The lowering shares it on purpose (`copy_array_literal_place_element_v1`,
`returned_struct_free_arrays_v1.spl`): copying it broke Stage 2 on 2026-12-05
(`stage2_segv_array_literal_snapshot_transient_promote_2026-12-05.md`).

Text census of 2026-12-30 over `src/compiler`, `src/lib` and `src/app`: 4,062 literal elements are a name or a field whose
declared type may be a struct. Types were matched by name only, so many of them are really text or numbers.

- **Needs the sharing:** `src/app/doc_coverage/analysis/sdoctest_coverage.spl:179` stores `[item]` (`DocItem`, a struct) and
  sets `item.has_sdoctest` two lines later. With a copy the stored item keeps `false`. Move the store below the change first.
- **Identity, check before a switch:** `transient_owner_sffi.spl:96` (`[owner]`), `provider_metadata.spl:280`,
  `switch_operators_calls.spl:225`, `hir_lowering/types.spl:2148`.
- **Not seen by the census:** a change through a loop variable, through a method of the element, or in another function that
  receives the list. 64 literals go to a list whose name is also written in place somewhere; these were not read one by one.

So the census is not conclusive. To close: repair the first item, make the literal copy, and run a full bootstrap with it.

## Open 2: JIT and baremetal

The copies depend on `m6_value_ownership_enabled_v1`, which `driver_mir_value_ownership_enabled`
(`src/compiler/80.driver/driver_mir_target.spl`) allows only for hosted AOT builds with LLVM or Cranelift. In the self-hosted
JIT, on baremetal and in wasm these forms do not get this copy. The runtime free functions that the paired drops need are
missing there.
