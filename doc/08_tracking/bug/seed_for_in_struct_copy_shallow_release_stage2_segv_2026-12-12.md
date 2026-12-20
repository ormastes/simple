# Seed for-in struct copy of a dict key misses the address-hashed C dict: Stage 2 SEGV (2026-12-12)

**Status:** FIXED (2026-12-18, `lane6_seed_w2`, `windows-x86_64`) — root-caused (PR #16428) and verified on Windows x86_64 (`for_in_struct_copy_release_jit` 2/2, `for_loop_struct_copy_elision` 4/4, `for_in_struct_key_dict_rewrite_keeps_entries_spec` 2/2, `for_in_nested_struct_key_dict_prevention_spec` 2/2). See "Root fix".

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

## Root fix (PR #16428, 2026-12-12)

**Measured first, before choosing.** A MIR probe lowered a for-in binding
that is field-written (`v.x = 99`, so it is copied), a `val w = arr[i]` Let
copy and a `val w = a` Let copy of a struct with `[i64]`, `text` and nested
value-struct fields. It used both `lower_to_mir` (native, Stage 2's lane)
and `lower_to_mir_jit` (block-end releases on). Every function had its
`AggregateCopy`, and **none** had a release of the copy: no `rt_free`,
`rt_array_free`, string drop or object release. The block-end release from
`c79c76031db` frees only `Let` locals that `array_move` proved fresh
(`block_release_ready`). A for-in pattern local is not a `Let`, and an
`AggregateCopy` of a place is never a fresh-buffer source. The release that
"Cause" above describes does not exist at this tip (per a MIR probe, not a Stage 2 run).

**What the two SEGVs most likely were (SEGV 1 evidenced, SEGV 2 inferred).** Both faults read `nil` (`x19 = 3` in SEGV 1) from a
dict lookup. `rt_core_dict_hash` hashes a struct key by its block address.
- SEGV 1: `for key in module.functions.keys(): val function = module.functions[key]`.
  The copied `key` misses, so `function` is nil
  (`stage2_for_keys_struct_key_copy_misses_dict_2026-12-12.md` shows the same
  lldb evidence).
- SEGV 2: `functions[key] = ...` stores the copy as a new key, so the original key misses afterwards.

This is why the "never copy" diagnostic passed and the "Let elision off,
for-in copy forced on" diagnostic still crashed. It also explains why
narrowing the copy to bindings that are written through fixed both.

**Choice: (b), borrowed-fields copy, as the seed already does for `val w = v`.**
Site-G Lets make the same shallow `AggregateCopy` (deep only for nested
value-struct fields, `struct_deep_fields`). They avoid the hazard because the
only release a Let copy ever gets is `returned_struct_free`'s
`bind_locals` release. That release frees the copy's OUTER block, plus the
deep-copied inner value blocks only when every mention is a scalar field
chain. It never frees an array or text word ("Only the outer block is
released. A field read may have handed out an inner word"). The for-in copy
now follows that rule explicitly: it owns its outer and deep-copied blocks,
borrows every array/text word, and is never released through its fields.
- (a) refcount++ per shared field was rejected. Arrays and text in the seed
  ABI are not refcounted words that a struct copy can retain. The S1
  release is an unconditional `rt_array_free` of a *proven-unique* buffer
  (see the TODO on `emit_block_array_releases`), so a retain would balance nothing.
- (c) deep copy was rejected. It costs an O(size) copy of every array per
  iteration, and it changes the identity of array fields that code compares or keys by address.

Pinned by `src/compiler_rust/compiler/tests/for_in_struct_copy_release_jit.rs`:
- MIR, both lanes: a copied binding (field writes, `me` methods) has no release call.
- JIT vs interpreter, 50 rounds of field-writing, `me`-method and
  field-reassigning loops: every source element's arrays, text and
  nested fields stay intact and unchanged.

**Escape-only bindings stay uncopied, on purpose.** Restoring the copy for
returned, captured or passed bindings would bring SEGV 1 back. A copied key
returned to a caller that does `d[k]` misses just the same. Passing `v` to a
function that writes its parameter already keeps value semantics without a
caller copy: the callee keeps its site-J entry copy whenever it writes a
non-`mut` struct parameter (`site_j_keeps_entry_copy`). That is pinned by
`passing_loop_binding_to_writer_relies_on_callee_entry_copy` in
`for_loop_struct_copy_elision.rs`. `mut` parameters alias by design.

**Remaining.**
- The per-iteration copy's outer block leaks, which is safe but not reclaimed.
  An outer-only free (like `bind_locals`) is sound only when every mention is
  a field chain and the block's scope token permits release.
- Returned or captured loop elements alias the source until struct keys stop
  hashing by address. That is the same as before `87396e4`.

## 2026-12-18 Verification Check (`lane6_seed_w2`, `windows-x86_64`)

- **Verdict:** `fixed` (verified on Windows x86_64 against `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`, rebuilt `debug/simple.exe` `sha256:1960f3a9662dc32d05ef6ea730834582cb2d1d671f555c90d6f7259f2705d572`).
- `cargo test -p simple-compiler --test for_in_struct_copy_release_jit`: `2 passed; 0 failed`.
- `cargo test -p simple-compiler --test for_loop_struct_copy_elision`: `4 passed; 0 failed`.
- `test/01_unit/compiler/50.mir/for_in_struct_key_dict_rewrite_keeps_entries_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
- `test/01_unit/compiler/50.mir/for_in_nested_struct_key_dict_prevention_spec.spl`: `2 total, 2 passed, 0 failed` (`RC=0`).
