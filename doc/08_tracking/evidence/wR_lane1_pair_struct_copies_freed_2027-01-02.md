# Wave R Lane 1 Evidence — Pair Struct Copies & Dict-Loop Pair Release (2027-01-02)

- **Bug:** `native_pair_struct_copies_memory_grows_2026-12-31` (`[P3]`, `open -> verification_pending`)
- **Lane / Platform:** `rel100-wR-lane1` (`linux_x86_64`)

## Root Causes Fixed
1. **Copied value-struct slots inside `enumerate()` / `zip()` / `dict` pairs were never freed on pair-list release:** `emit_fresh_array_release_v1` freed the 2-tuple blocks and array buffer with `inner = []`, leaking every value-struct copy (and nested value-struct copy) stored in slot 0/1. Also, destructured `val y = __elem[1]` made a redundant second copy even when `pairs` already held a private snapshot copy.
2. **Read-only text field queries (`y.t.len()`, `p.1.t.len()`, `byte_len()`, `is_empty()`) forced unnecessary struct copies** because `rsf_for_loop_struct_copy_elidable_ix_v1` and `rsf_pair_slots_only_read_v1` accepted only primitive scalar leaf chains.
3. **Named pair lists (`mode == 9` — inside loops/inner blocks or behind a field `b.items.enumerate()`)** freed their tuples/buffers without setting `array_release_inner_syms[sid]` for copied struct slots.
4. **Dict loops (`for (k, v) in d`)** built fresh `native_entries` pairs in `control_flow_loops_v1.spl` without freeing the pairs or buffer after the loop (or on early `return`/`?`).
5. **Local array literals iterated via `for p in ys.enumerate()` / `ys.zip(...)`** were not exempted in `rsf_ix_array_read_exempt_count_v1`, leaving the local source array `ys` unfreed even when all pair copies were released.

## Soundness Invariants
- Pair-slot inner trees (`rsf_pair_list_free_inner_v1`) are attached ONLY for slots actually copied by `tuple_slot_struct_copy_v1` AND proven non-escaping (`rsf_pair_slot_safe_to_free_v1`: rejects `return p.1`, `return p.1.n`, `return x.n`, `k = y`, `kept.push(p.1)`, `Unary(Ref/RefMut/Deref)`, `Lambda`, and any non-scalar/non-text nested struct hand-out).
- `emit_guarded_struct_free_with_inner_v1` frees only the struct block and recursive value-struct inner fields (`rsf_entry_copy_inner_tree_v1`), never immutable `text` handles.
- Early exits (`return` / `?`) inside array-pair and dict-pair loops free both the pair-slot inner trees and the pair array via `loop_list_copies` + `rsf_get_loop_pair_inner_v1`.

## Verification Evidence (`native_program_build` LLVM + `clang`, `mallopt(M_PERTURB, 165)`, `ulimit -v 200000`)
- `test/01_unit/compiler/50.mir/native_pair_struct_copies_freed_repro_spec.spl`: **1/1 PASS**
  - `native_pair_struct_copies_grow.spl` 1,000,000 rounds: **784 MB -> 1,936 kB** (`0:00.77`, exact sum `6000000`, `rc=0`)
- `test/01_unit/compiler/50.mir/native_pair_struct_copies_freed_prevention_spec.spl`: **1/1 PASS** (all 6 forms x 1,000,000 rounds under `ulimit -v 200000`):
  - Form 0 (`zip` + `y.t.len()`): **189 MB -> 1,948 kB** (`0:00.19`, `13000000`)
  - Form 1 (`enumerate` + `p.1.t.len()`): **189 MB -> 1,908 kB** (`0:00.68`, `6000000`)
  - Form 2 (block/loop-local `val ps = xs.enumerate()`): **1,544 MB -> 1,956 kB** (`0:01.40`, `12000000`)
  - Form 3 (field-backed `val ps = b.items.enumerate()`): **1,916 kB** (`0:00.71`, `5000000`)
  - Form 4 (`for (k, v) in d` dict loop): **240 MB -> 1,972 kB** (`0:00.39`, `35000000`)
  - Form 5 (nested value-struct `In` inside mutated `enumerate()`): **1,948 kB** (`0:01.09`, `37000000`)
- `test/01_unit/compiler/50.mir/native_pair_list_freed_spec.spl`: **1/1 PASS** (all 10 existing 1M-round forms under `ulimit -v 200000`)
- `test/01_unit/compiler/50.mir/native_pair_list_kept_spec.spl`: **1/1 PASS** (all 25+ escaping/returned/mutated/aliased cases x 20,000 rounds under `M_PERTURB=165`)
