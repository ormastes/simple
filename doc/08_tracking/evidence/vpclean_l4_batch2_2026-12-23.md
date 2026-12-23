# Needs-verification cleanup, lane l4, batch 2 (23 Dec 2026)

Host: thor, linux aarch64. Binaries as in `vpclean_l4_2026-12-23.md`: seed 7822808ad2d7, Stage 2 A 12300caf1aed (S2A),
Stage 2 B c977f89e6f12 (S2B), seed of eefba6a212f 71780ce10407. `run` on S2B is not used: its interpreter can reuse the
variables of a finished call and print wrong values with exit 0.

## Results of batch 1 that rest on S2B `run`

| Row | What rests on it | Rest of the evidence |
|---|---|---|
| selfhosted_duplicate_method_last_wins | 1 of the 4 examples of the routes spec | Cranelift compile, imported module, LLVM native-build |
| interp_uint_mixed_int_arith | one of three S2B columns | Cranelift compile, LLVM native-build |
| selfhosted_run_refuses_smf_it_compiled | "S2B gives the same" | receipt from S2A |
| cross_language_actual_execution_mode_receipt | "S2B gives the same" | receipts from S2A |

bool_typed_parameter and unresolved_type use S2B `compile` and `native-build` only. The other rows do not use S2B, or use
its `compile` (kernel_launch_grammar).

## native_spl_lane_runtime_c_legacy_value_representation_divergence: held

| Command (seed 7822808ad2d7, source 0711a7e715a) | Result |
|---|---|
| `run native.spl fixture.spl out` | `C generation failed`, `Cannot read "out"`: the arguments are read one place off |
| `run native.spl pad.spl fixture.spl out` | clang refuses the C file: not valid UTF-8 |
| direct call of `aot_c_file` on the fixture | `Success`; the output starts with `SMF\0` |

Both are product faults: row `native_spl_lane_gets_smf_instead_of_c_2026-12-23`.

## native_text_rc3_char_from_code_loop_6x_slower_2026-12-17: reopened

`test/fixtures/repro/vpclean_l4/rc3_char_from_code.spl`, built by S2A with LLVM; user CPU time of five alternating runs.

| Setting | Seconds |
|---|---|
| `SIMPLE_NATIVE_TEXT_RC=0` | 2.32 2.32 2.31 2.29 2.31 |
| `SIMPLE_NATIVE_TEXT_RC=3` | 7.69 7.68 7.75 7.70 7.69 |

## Held rows

| Row | What was tried | Missing |
|---|---|---|
| stage2_lexer_snapshot_restore | S2A builds `hir_codec.spl` under 24 GB: rc 0, peak 12842 MB | full CLI build of the Stage 2 tests |
| ssa_write_count_quadratic_scan | index spec 7/7 on the seed | object of the CLI source without the split helpers |
| native_doctest_route | S2A `run` of the test runner with `--sdoctest`: 147 of 1726 modules lowered after 1112 s, stopped | compiled test runner |
| test_coverage_wrapper | not started for the same reason | compiled test runner |
| test_invocation_fixed_setup | S2A stops on `rt_file_stat` | next shared Stage 2 |
| stage2_native_build_codegen_worker_sigabrt | S2A refuses `native-build --backend cranelift` | that backend qualified on aarch64 |
| mir_builder_take_window | not run | full CLI build of the Stage 2 tests |
