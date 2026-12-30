# Compiled code: a function that returns an array field returns the field's own storage

- Id: returned_array_field_shares_storage_when_compiled_2026-12-30
- Status: closed
- Lanes: seed JIT, seed native, self-hosted native. All lanes now match the interpreter (`before=1 now=9`).
- Reproducer: `test/fixtures/repro/value_semantics/returned_array_field.spl`
- Specs:
  - Reproducer: `test/01_unit/compiler/mir/returned_array_field_copy_repro_spec.spl`
  - Prevention: `test/01_unit/compiler/mir/returned_array_field_copy_prevention_spec.spl`
  - Rust integration/MIR test: `src/compiler_rust/compiler/tests/seed_returned_array_field_copy.rs`
- Evidence: `doc/08_tracking/evidence/wave5f25_p1_returned_array_field_2026-12-30.md`

```simple
class View:
    image: [u32]
fn image_of(view: View) -> [u32]:
    view.image
```

`val before = image_of(view)`, then `view.image[0] = 9u32`:

| Lane | Before fix (`before[0]`) | After fix (`before[0]`) | Source |
|---|---|---|---|
| Seed interpreter | 1 | 1 | 2026-12-30, linux-x86_64 |
| Seed JIT | 9 | 1 | 2026-12-30, linux-x86_64 (`4dc775cf609c...`) |
| Seed native (Cranelift) | 9 | 1 | 2026-12-30, linux-x86_64 (`seed_returned_array_field_copy`) |
| Pure-Simple LLVM AOT (`native_program_output`) | n/a | 1 | 2026-12-30, linux-x86_64 (`M_PERTURB=165`) |
| Stage-2 self-hosted LLVM native (`S2`, `22f83b6c19`) | 9 (rc.87) | 1 | 2026-12-30, linux-x86_64 (`a302cade03a4...`, `MALLOC_PERTURB_=170`) |

## Rule

`doc/07_guide/language/value_semantics_by_engine.md`: "Arrays and text copy on
assignment in every engine". `before` must keep 1.

## Resolution (2026-12-30, Wave 5F-25)

- **Rust seed (`src/compiler_rust/compiler/src/mir/lower/`):** Added `copy_returned_value_if_needed` in `lowering_core.rs` and wired return leaves (`lowering_expr.rs`) plus `Some`/`Ok`/`Err` payloads (`lowering_expr_call.rs`) to deep-copy returned `Array` (including `[[u32]]`, `[Pt]`, `[Dict]`), `Dict`, value-struct array/dict fields, and container/struct-bearing `Option`/`Result`/`Tuple` values when `expr_is_still_held_at_return` holds (including `for` loop bindings via `uncopied_for_array_locals`, `Cast`, monotonic `Assign` tainting, and uncopied `Array`/`Dict` lambda captures), while keeping `is_array_copy_reg` idempotent and preserving zero-copy linear loops (`mir_escape_alias_hoist` 8/8 PASS).
- **Pure-Simple MIR (`src/compiler/50.mir/`):** Confirmed Stage-2 `S2` (`a302cade...`, `source_sha=22f83b6c19`) already passes `returned_array_field.spl` (`before=1 now=9`), tracked fresh/copied `Dict` ownership in `m6_owned_local_array_syms` (verified 0 `rt_dict_keys` clones for fresh local `Dict` returns in LLVM IR), and tightened `m6_return_expr_needs_array_copy_v1` + `m6_materialize_returned_array_v1` (body-only edits, `version_bump_required: 0`) for built-in container/optional extractor calls and returned shared `Dict` fields.
