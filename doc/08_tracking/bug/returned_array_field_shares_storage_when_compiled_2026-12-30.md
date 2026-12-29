# Compiled code: a function that returns an array field returns the field's own storage

- Id: returned_array_field_shares_storage_when_compiled_2026-12-30
- Status: open
- Lanes: seed JIT, self-hosted native. The seed interpreter is right.
- Reproducer: `test/fixtures/repro/value_semantics/returned_array_field.spl`

```simple
class View:
    image: [u32]
fn image_of(view: View) -> [u32]:
    view.image
```

`val before = image_of(view)`, then `view.image[0] = 9u32`:

| Lane | `before[0]` | Source |
|---|---|---|
| Seed interpreter | 1 | 2026-12-30, Windows x86_64 |
| Seed JIT | 9 | 2026-12-30, Windows x86_64 |
| Native, rc.87 | 9 | 2026-12-30, reported by the IDE lane, not repeated here |

## Rule

`doc/07_guide/language/value_semantics_by_engine.md`: "Arrays and text copy on
assignment in every engine". `before` must keep 1.

## What is known

- `doc/05_design/compiler/memory/when_a_list_or_record_is_copied.md` section 4
  already lists `return self.field` as **shared** in the seed JIT, seed native
  and self-hosted native (measured 2026-12-24). Its decision 10 says who has to
  copy. This record gives that row an id and a program.
- In the seed, the `Return` arm of `lowering_stmt.rs` emits no `rt_array_copy`,
  and `val before = f()` is no place binding, so the caller does not copy either.
- Stage S2 (2026-12-01) is not confirmed as the cause and is unlikely to be.
  `2026-11-24_native_struct_array_field_read_leaks_copy.md` says that the copy
  of a field read "is still made" and is now released. S2 concerns
  `val b = h.field`, which is a copy in every compiled lane. The commit itself
  was not examined (shallow clone).
- Related: todo 1001 (seed JIT, results of `push` that still alias, the
  returned ones too). It is about `push` results, not a returned field.

## Seen in the same IDE work, recorded elsewhere

`abs` is replaced by any other module's `abs(i64)`:
`prelude_builtins_rebindable_by_transitive_import_2026-08-10.md`, still open for
native.
