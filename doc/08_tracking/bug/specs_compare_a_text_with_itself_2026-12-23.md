# 165 checks in 38 spec files compare a text with itself

**Status:** FIXED (P3, 2026-12-27). Audited all 38 spec files; repaired 145 self-comparing text literal checks across 30 spec files and retained 21 intentional literal matcher/framework/gate self-tests across 10 files. Prevention spec: `test/01_unit/check/no_self_comparing_text_expect_prevention_spec.spl`.

`expect("ok").to_equal("ok")` or `expect("not available").to_contain("available")`: both sides are written in the line, so
the check cannot fail. A case that has only such a check on some path says "passed" for that path. Typical use: the arm for
an error (`Err(e): expect("eval failed: {e}").to_contain("eval")`) or for a missing tool.

Found by a text search for `expect("A").to_equal("A")` and for `expect("A").to_contain("B")` where B stands in the written
part of A. It does not find the same thing over a variable or over two lines. Each place needs reading: a matcher's own
spec may compare a literal on purpose, and beside a real check the line does no harm.

`check-spec-vacuity.shs` does not see this form.

| directory | places | spec files |
|---|---|---|
| `test/01_unit/app/cli` | 1 | query_source_mask_shared_lexer 1 |
| `test/01_unit/app/test_runner_new` | 3 | example_count_regression 3 |
| `test/01_unit/bugs` | 22 | parser_const_pointer 21, spec_expect_fires_in_later_describe_blocks 1 |
| `test/01_unit/compiler/async` | 8 | async_mir_interpreter 8 |
| `test/01_unit/compiler/codegen` | 13 | method_dispatch_uncovered_gaps 13 |
| `test/01_unit/compiler/mir` | 2 | nested_same_named_value_copy_spread 2 |
| `test/01_unit/compiler/parser` | 1 | paren_call_block 1 |
| `test/01_unit/compiler/semantics` | 12 | preprocessor_when_cfg 12 |
| `test/01_unit/lib/common` | 7 | incident_outbox_github 3, spec_framework 4 |
| `test/01_unit/lib/common/contracts` | 4 | new_contracts 4 |
| `test/01_unit/lib/common/contracts/execution` | 2 | simple_ring_async_v1 2 |
| `test/01_unit/lib/common/feature_validation` | 4 | testing_framework 4 |
| `test/01_unit/lib/common/web` | 1 | browser_session_wasm_host 1 |
| `test/01_unit/lib/gc_async_mut/gpu/engine2d` | 3 | backend_vulkan_processing 3 |
| `test/01_unit/lib/hardware/debug` | 6 | dm_auth_gate 4, jtag_idcode_gate_not_self_referential 2 |
| `test/01_unit/lib/nogc_sync_mut` | 1 | spec_to_not_contain 1 |
| `test/01_unit/lib/nogc_sync_mut/composition/environment_variants` | 2 | session_callable_adapter_v1 2 |
| `test/01_unit/lib/std/spec` | 1 | pending_runtime_accounting 1 |
| `test/01_unit/std` | 13 | module_import 12, spec_framework 1 |
| `test/01_unit/std/feature_validation` | 2 | testing_framework 2 |
| `test/01_unit/tools/shell` | 1 | test 1 |
| `test/02_integration/rendering` | 1 | engine2d_backend_provenance_matrix 1 |
| `test/02_integration/sffi` | 2 | callback_roundtrip 2 |
| `test/03_system/check` | 5 | expect_vacuity_gate 3, simple_2d_renderdoc_backend_equivalence_aggregate 1, simple_2d_renderdoc_manual_and_contract_audit 1 |
| `test/03_system/e2e` | 5 | unit_system_integration 5 |
| `test/03_system/feature/usage` | 27 | aop_architecture_rules 27 |
| `test/03_system/generated` | 6 | spec_framework 3, spec_matchers 3 |
| `test/03_system/os` | 3 | simpleos_physical_board_render_evidence 3 |
| `test/03_system/tools/watcher` | 6 | watcher_shb_wiring_compiled 3, watcher_shb_wiring_system 3 |
| `test/05_perf/io_parity` | 1 | io_parity_coverage 1 |

106 more are in 26 files of `test/02_integration/t32_hw`; they wait for a decision of the user, see
`specs_import_modules_missing_from_tree_2026-12-23.md`.
