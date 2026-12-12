# Seed for-in struct copy is shallow and released per iteration: Stage 2 SEGV (2026-12-12)

**Status:** mitigated (copy narrowed to assigned bindings); root cause open.

## Symptom

At the release tip, Stage 2 compiles, but its sanity smoke (`p2_add` native-build) exits 139. gdb shows:

```
#0 compiler.mir.mir_instruction_graph.mir_unproven_call_origin_sites_v1
#1 compiler__driver__driver_aot_native_output___compile_selected_module
```

The fault is `ldr x0, [x25, #32]` with `x25 = x19 & ~7` and `x19 = 3` (nil). It is the read of `function.blocks` after `val function: MirFunction = module.functions[key]` inside `for key in module.functions.keys()`.

## Bisect

Stage 2 smoke runs used the `_sffi_mir_inst_kind_discriminant` rename (#16259) applied to each revision:

| release rev | result |
|---|---|
| `ec760a98cc3` (#16167) | pass |
| `cf691586fc9` (#16199) | pass |
| `f31910f8abd` (#16207, brings `87396e4489d`) | SEGV 139 |
| `24c435b3092` (#16208) | SEGV 139 |

Diagnostics at the tip:
- The site-G Let copy elision disabled and the for-in copy forced on still gives SEGV.
- The for-in copy never made (the pre-`87396e4` behaviour) passes.

## Cause

`87396e4` added a per-iteration `AggregateCopy` of a value-struct for-in element whenever the binding is not read only through scalar field chains. The copy is shallow: its array and struct fields alias the source element. The copy's fields are then released at iteration end (block-local scope release), so the source element's fields dangle. Iteration over `function.blocks` / `block.instructions` hits exactly this.

## Mitigation

The for-in copy is now made only when the body assigns or field-writes the loop variable (`stmts_assign_local`). That is the aliasing bug the copy was added for (`for_loop_struct_copy_per_iteration_alloc_2026-11-05`).

Escape-only bindings (returned, passed, captured, or read while the collection is mutated) go back to the pre-`87396e4` no-copy behaviour. `for_loop_struct_copy_elision.rs` pins both sets.

## Remaining

- A field-written binding still gets the shallow copy, so the release hazard remains there. The copy must retain the fields it shares, or deep-copy them, before the per-iteration release is safe.
- Escape-only bindings still alias array storage, as they did before `87396e4`.

## Review follow-up (2026-12-12)

The copy is also kept when the loop variable or one of its field chains is the receiver of a method call (`v.bump()`, `v.inner.bump()`). At MIR time the seed has no `me`/read-only marker on methods, so every such call counts as a possible write (`stmts_call_method_on_local`). The fixtures `neg_plain_for_me_method` and `neg_plain_for_nested_me_method` pin this.

Still open:
- Passing `v` to a function that mutates its parameter's fields is not detected. That aliasing existed before `87396e4` too.
- `neg_plain_for_collection_mutated` now reads the mutated element, which is the pre-`87396e4` aliasing.

## Second SEGV: MIR file workers (2026-12-12)

The release-tip matrix at `9fe8153` passed the Stage 2 sanity smoke, but every MIR file-worker crashed (rc -139) in the CLI and test-runner builds. The crash site was `hir_function_keeps_body_in_module_v1` under `hir_module_interface_only_v1`, inside `for key in module.functions.keys()`. There `key: SymbolId` (a value struct) is used as `functions[key] = ...`.

`stmts_assign_local` counted any mention of `key` in an assignment target as a write, so `key` got the shallow, released copy while the dict stored it.

The write test is now `stmts_write_through_local`: only a target rooted at the loop variable counts (`v = `, `v.x = `, `v.a[i] = `).

Method receivers count only when the receiver is the variable itself or a value-struct field chain (`v.inner.bump()`). An array/text/dict field (`v.items.len()`) does not count, because the shallow copy would share it anyway.

New fixtures: `pos_plain_for_index_key_write` and `pos_plain_for_array_field_method`.

## Review P2 follow-up (2026-12-12)

- **Index targets no longer count as a write.** `v.arr[i] = x` and `v.pts[i].x = 1` used to keep the copy. The copy is shallow, so it shares the indexed array with the source element and protected nothing. `write_root_local` now walks through an `Index` only when the indexed receiver may be a value struct (an index-set operator writes into the receiver's own storage). A `FieldAccess` chain still counts.
- **Unknown receivers keep the copy.** `copies_as_value_struct` answers false for `ANY` (which is also what an erased generic parameter lowers to), unknown or unregistered ids, and structs whose declaration kind was never recorded. The new `may_copy_as_value_struct` answers true for all of those, and the for-in gate uses it for both the method-receiver and the Index-receiver checks.
- **One root walker.** `field_chain_root` (array_move.rs and lowering_core.rs) was identical to `place_root_local` and is removed. `write_root_local` now delegates to it.

New fixtures: `pos_plain_for_array_field_index_write`, `pos_plain_for_array_field_index_field_write` (no copy) and `neg_plain_for_any_field_method` (a method on an `Any` field keeps the copy).
