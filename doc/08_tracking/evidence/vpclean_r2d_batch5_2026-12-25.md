# Verification-pending rows, lane D, batch 5 (2026-12-25, linux_aarch64)

Repair `488704f5302bd8b09282bc4713f3e91c3e72a436`: `fill` and `sort_by` of the self-hosted interpreter write the array back; `6a554a7986e8f9bb6684599ea583bdfd769a7bfd`: a comprehension counts as a new list. S2C, the seed and the commands
`run`, `llvm` and `cranelift` are those of `vpclean_r2d_batch2_2026-12-24.md`. No row is closed: no compiler contains the repair yet.

Before the repair, fixtures in `test/fixtures/repro/vpclean_r2d/`:

| Fixture | Seed interpreter | Seed JIT | S2C run | S2C native-build, LLVM and Cranelift |
|---|---|---|---|---|
| `array_fill.spl` | `[0, 0, 0]` | `Array.fill` not found | `[1, 2, 3]` | unresolved method call |
| `array_sort_by.spl` | `[1, 2, 3]` | `Array.sort_by` not found | `[3, 1, 2]` | unresolved method call |
| `sort_by_key_function.spl` | `[2, 1, 3]` | `Array.sort_by` not found | `[3, 1, 2]` | not run |
| `narrow_array_set.spl` | 1 / 300 / 44 | 44 / 44 / 44 | 300 / 300 / 44 | unresolved method call (`set`) |
| `seed_u8_array_set.spl`, line `set` | `[3, 1, 2]` | `[5, 1, 2]` | not run | not run |

Specs, interpreter source run by the seed with `test <spec> --mode=interpreter`:

| Spec | Before | After |
|---|---|---|
| `interpreter_array_fill_sort_by_spec` | 1 of the first 7 | 9 of 9 |
| `interpreter_array_reverse_spec` | not run | 16 of 16 |
| `selfhosted_vpclean_shapes_prevention_spec` | not run | 4 of 4 |
| `interpreter_accessor_place_spec`, `interpreter_array_index_store_alias_direct_spec` | not run | 7 of 7, 9 of 9 |
| `interpreter_mut_field_place_arg_prevention_spec`, `interpreter_narrow_cast_store_spec` | not run | 3 of 3, 14 of 14 |

The class was searched by running 23 array calls and 10 dict calls that may change their receiver through the interpreter source:
`reverse`, `push`, dict `clear` and dict `remove` change it, `fill` and `sort_by` did not, the others are refused with a message.
`sort`, `pop`, `insert`, `extend`, `clear`, `remove`, `set`, `write_span` and `fill_span` of an array call `write_back` (read).
A set is no value kind of this interpreter (the dispatch has no case for one).

Receivers without a name, 17 shapes with `fill`, `sort_by` and `sort` after `write_back`: the result of filter, map, copy, slice, take, keys and
values works. `if`, `??`, `g.get(0)!`, `g.get(0).unwrap()` and a comprehension are refused with a message by all three; the comprehension
works since the second commit. Specs that never reach the repaired code: `array_sort_by_spec` and `array_sort_by_prevention_spec` test the seed.

`check-no-direct-rt.shs --roots src` fails on this branch with 6547 calls against a baseline of 6290. The diff adds no `rt_` call.
