# Rows checked with the Stage 2 of 434c1cd960e, 2026-12-25

Host linux_aarch64. All programs were run for their printed values; an exit code alone was never taken as a result.

| Name | What | Source | sha256 |
|---|---|---|---|
| new Stage 2 | built with the seed of the same source, LLVM | 434c1cd960e8ccaff1d7e4a615d9a9974b5f3a49 | 704e3f62cc7474c00aa578b3206190b241382d59ca1c5b7f7591258aa42b9448 |
| old Stage 2 | red control | 52511d7e419559419088d4ec471f6642e2a3e2bc | e5941fe64de1041f7e8070d40f3bbbfde77055a9f533905aca379902f0840e6b |
| seed | runs the specs, `--mode=interpreter` | specs and compiler sources of b047448b57e | c0c02d58fbd3df40a80b1acbf3d928494b29d44748dc19c2e97b8ec279d3d1a6 |

The compiler test matrix of the new Stage 2 was not run. Its interpreter gives wrong values where a float meets an integer or an integer comes
from a call into another module (`seed_llvm_imported_return_type_lost_2026-12-25`); no program below does that.

Commands: `SIMPLE_EXECUTION_MODE=interpreter <Stage 2> run <program>`; `<Stage 2> native-build --backend llvm|cranelift --entry <program>
--entry-closure -o <file>`, then the file; `<seed> test <spec> --mode=interpreter`.

## Printed values

`|` separates lines. "stops" is a runtime error with a message.

| Program | New Stage 2, `run` | Old Stage 2, `run` |
|---|---|---|
| repro/vpclean_s2d_a/defer_shadow.spl | oo | io |
| repro/vpclean_s2d_a/accessor_open.spl | 11 7 12 \| 7 1 1 \| 2 AB \| 8 \| 18 \| 321 \| 7 1 \| 10 01 \| in 7 none | same to 7 1, then stops: unresolved method call |
| interp_call_root_once/main.spl | 1 1 1 1 | 2 2 3 2 |
| repro/vpclean_s2d_a/cast_to_bool.spl | false true true \| true \| true false \| false true \| true false | 0 7 3 \| 7 \| 7 0 \| 0.0 0.5 \| ab |
| interp_write_behind_a_call/main.spl | field 2 \| element 2 \| mut 102 102 \| list 3 | field 1 \| element 1 \| mut 1 1 \| stops |
| compiler/named_call_args/nested.spl | 21 21 21 231 231 10 521 12 \| true 601 606 601 106 | 12 21 21 123 123 4 512 12 \| stops |
| repro/vpclean_s2d_a/none_arm_first.spl | some 4 \| some 2 \| some 9 \| some 5 \| none none \| none \| none | none \| none \| none \| some 5 \| none none \| none \| none |
| interp_temporary_receiver/main.spl | 321 13 3129 213 | stops: mutating method on a non-variable receiver |
| repro/vpclean_s2d_a/alias/reexported.spl | 70 \| 71 71 400 | 400 \| 71 71 71 |
| repro/if_val_bool/forms.spl | 123123123123123123 | 112112999123112123 |
| repro/if_val_bool/bases.spl | 123123123123123123 | 112112123123123113 |

Paths are below `test/fixtures`. `named_call_args/nested.spl` and `calls.spl` have no `main`; it was added in a scratch copy that prints their
reports. `calls.spl` prints the values of its spec on the new Stage 2.

Native builds: `defer_shadow.spl` prints oo from both backends of the new Stage 2 and io from both of the old one. `named_call_args` prints the
values of `run` from both backends of the new one. `alias/reexported.spl` prints 70 | 71 71 400 from LLVM (old: 400 | 71 70 71); Cranelift
refuses it on both (`cranelift_sibling_module_static_visibility_expr_dispatch_2026_12_11`).

## Specs on the seed

defer_question_mark_exit 10 of 10, interpreter_accessor_place 7 of 7, interpreter_call_root_once 22 of 22, cast_to_bool 6 of 6,
optional_as_cast_matrix_prevention 3 of 3, interpreter_named_call_arguments 9 of 9, interpreter_none_arm_first 4 of 4,
interpreter_array_reverse 16 of 16, interpreter_same_named_module_vars 28 of 28, interpreter_if_val_bool_payload 5 of 5.

## Reopened or held

- `interp_option_reaches_plain_place_unopened_2026-12-24`: reopened. Of 112 small programs that put an empty `i64?` into a place of type
  `i64`, 68 stop or are refused and 44 go on. The row lists the silent places.
- `imported_bitfield_type_is_refused_by_hir_2026-12-23`: reopened. The type is found now; the construction with named fields is still
  refused in a native build.
- `resource_borrow_pinning_not_enforced_2026-08-07`: held. Four of its five specs are refused under `run` because one source file is known
  by two module names; that repair needs a newer Stage 2.

## Found on the way

- `cranelift_f32_value_demoted_again_verifier_error_2026-12-25`
- `resource_borrow_runtime_pinning_missing_2026-12-25`
- `seed_interp_u64_min_max_range_and_equality_signed_2026-12-25`: on the seed, `u64_seed_interpreter.spl` prints free -1 10, range 4 2,
  equal true false; right is free 10 18446744073709551615, range 0 2, equal false true.
- `enum_match_unknown_variant_diagnostic_spec_red_2026-12-25` (1 of 3 fails) and
  `file_worker_direct_unit_pool_regression_spec_red_2026-12-25` (2 of 3 fail), both on the seed.
