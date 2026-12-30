# Seed: a for loop sees a write that goes through another holder

**Status:** FIXED (P1)
**Date:** 2026-12-26

```simple
fn loop_write(h: H, other: H) -> i64:     # called as loop_write(h, h)
    var n = 0
    for q in h.ps:
        other.ps[0].x = 7
        n = n * 10 + q.x
    n
```

| form | interpreter | JIT | native |
|---|---|---|---|
| write to the element through `other` | 1 | 7 -> 1 | 7 -> 1 |
| write inside a method of a third object that holds `h`, two turns | 11 | 51 -> 11 | 51 -> 11 |
| `for x in h.xs` over numbers, `other.xs[1] = 9` | 12 | 19 -> 12 | 19 -> 12 |

The loop leaves out the copy when no statement in its body names `h`. A second name of the same instance is not seen. The same gap for
`val q = h.p` is being repaired by a rule on types: a write counts when it goes through something that can be shared and reaches a struct
of the kind that was read. The loop needs the same question.

## 2026-12-26 Resolution (Lane P1-SEED-2, `4285b57497`, building on `7cf8ee972e`)

- Resolved `blk_aot_for_snapshot_release` in `src/compiler_rust/compiler/src/mir/lower/lowering_stmt.rs`: gated released `for`-loop entry array snapshots (`rt_array_copy` + `rt_array_free` at exit/`return`) on `(self.block_array_release || self.snapshot_captured_arrays) && self.struct_releases`, enabling Form 3 (`for x in h.xs: other.xs[1] = 9` -> `12`) on hosted native (`compile --native` and `native-build`) as well as JIT while preserving baremetal/WASM/sandbox exclusions and `for_entry_snapshot_tests::aot_lowering_walks_the_array_in_place`.
- Added `emit_snapshot_struct_elements` in `lowering_stmt.rs` so value-struct array loops with alias writes snapshot every struct element into the entry copy at loop entry (protecting both turn 0 and later turns such as `other.ps[1].x = 7` and two-hop `D -> C -> H` mutations), while keeping shallow container snapshots for non-element mutations and preserving dict-key identity.
- Extended `array_move.rs` and `lowering_core.rs` (`is_shareable_ref_type`, `global_may_reach_type`) to cover module-global holder aliases (`mutate_global()`), local array aliases (`val ps = h.ps; for q in ps: other.ps[0].x = 7`), and `val q = h.p` in `plan_struct_copy_elided_lets`.

### Verification Evidence
- Rust unit & parity tests:
  - `for_entry_snapshot_tests` + `array_move_tests` + `array_release_tests` + `stored_array_copy_tests`: 268 passed, 0 failed (2 ignored), including hosted-native MIR checks for Forms 1–3, local/global aliases, and `val q = h.p`.
  - `for_loop_alias_snapshot_parity`: 1/1 passed (12 Interpreter-vs-JIT parity cases).
  - `for_loop_struct_copy_elision`: 4/4 passed; `for_in_struct_copy_release_jit`: 2/2 passed.
- Simple specs against rebuilt seed (`f966668a568a2c53abdb00a0b9f389a5ef231dd16024804323ff5c9e4b7f6f0a`):
  - Reproducer: `test/01_unit/compiler/50.mir/for_loop_alias_second_holder_repro_spec.spl` (2/2 PASS: JIT + native `compile --native`, all 3 documented forms `1 11 12`).
  - Prevention: `test/01_unit/compiler/50.mir/for_loop_alias_second_holder_prevention_spec.spl` (2/2 PASS: JIT + native `compile --native`, 9 adjacent alias shapes).
  - Dict-key regressions: `for_in_struct_key_dict_rewrite_keeps_entries_spec.spl` (2/2 PASS), `for_in_nested_struct_key_dict_prevention_spec.spl` (2/2 PASS).
