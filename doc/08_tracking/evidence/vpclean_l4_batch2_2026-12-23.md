# Needs-verification cleanup, lane l4, batch 2 (23 Dec 2026)

Host: thor, linux aarch64. Binaries as in `vpclean_l4_2026-12-23.md`: seed 7822808ad2d7, Stage 2 A 12300caf1aed (S2A),
Stage 2 B c977f89e6f12 (S2B), seed of eefba6a212f 71780ce10407. S2B was built by a stale seed (fc692e0cd66f, 11 December, without
b5432743bec), which compiles an untyped `clear()` on a Dict to nothing. No result of S2B is evidence by itself.

## Results of batch 1 that rest on S2B

| Row | What rests on it | Rest of the evidence |
|---|---|---|
| selfhosted_duplicate_method_last_wins | the routes spec (its fix is newer than S2A) | none; the row is `verification_pending` again and the receipt is `stale` |
| interp_uint_mixed_int_arith | the S2B results | seed; repeat on S2A |
| selfhosted_run_refuses_smf_it_compiled | "S2B gives the same" | receipt from S2A |
| cross_language_actual_execution_mode_receipt | "S2B gives the same" | receipts from S2A |

bool_typed_parameter, unresolved_type_declared_nowhere and kernel_launch_grammar use S2B `compile` or `native-build`.
Those programs are to be repeated on S2A in the next batch. The receipt of
kernel_launch_grammar is from S2A already; the S2B receipts of the other two are not evidence. The other rows do not use S2B.

selfhosted_duplicate_method_last_wins needs a Stage 2 from a fresh seed whose source contains `534aad67288` and `3caf1846790`.
It was closed on S2B results only, and S2A is older than the fix.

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

That is 3.3 times slower (it was 6 times). No fail receipt: the row has no allowed ratio, and the owner has to set one.
The RC=3 program has 91 calls of `rt_rc_retain_value`, 86 of `rt_rc_release_value` and 23 of `rt_rc_share_fresh_value`; the RC=0
program has none. 89 of them are in `validate_utf8_bytes_located_v1`. These are places in the code, not counts at run time.

## Held rows

| Row | What was tried | Missing |
|---|---|---|
| stage2_lexer_snapshot_restore | S2A builds `hir_codec.spl` under 24 GB: rc 0, peak 12842 MB | full CLI build of the Stage 2 tests |
| native_doctest_route | S2A `run` of the test runner with `--sdoctest`: 147 of 1726 modules lowered after 1112 s, stopped | compiled test runner |
| test_coverage_wrapper | not started for the same reason | compiled test runner |
| test_invocation_fixed_setup | S2A stops on `rt_file_stat` | next shared Stage 2 |
| stage2_native_build_codegen_worker_sigabrt | S2A refuses `native-build --backend cranelift` | that backend qualified on aarch64 |
| mir_builder_take_window | not run | full CLI build of the Stage 2 tests |

## cranelift_codegen_does_not_finish_8_modules_2026-12-23: probable duplicate, held

Probably the same fault as `stage2_cranelift_codegen_copies_function_per_call_2026-12-22`; its fix is `1c0564916ab`, newer than S2A.

| Program, `compile --backend=cranelift` | S2A (without the fix) | S2B (with the fix; comparison only) |
|---|---|---|
| `cranelift_codegen_memory.spl`, 6 GB limit | rc 143 | rc 0, peak 1424 MB, prints `lex ok` |
| a program with `driver_build/parallel.spl` | 1200 s limit reached | rc 0, peak 1444 MB |

The link stays probable until the fixture builds under 6 GB on the next shared Stage 2.

## ssa_write_count_quadratic_scan_2026_10_25: open

The index spec passes 7/7 on the seed, but the row asks for the object of the unsplit CLI source, and
`cli_native_build_parse_options_v1` is still split out in `compile_targets.spl` (line 877, called at line 1778). Its
`@workaround` mark is gone from the source, so `wa_src_lane8_retirement_spec.spl` gives 4/5 on the seed at 9795ed594e6.

## stage2_lexer_snapshot_restore: receipt

S2A `native-build --emit-object --backend llvm --entry src/compiler/20.hir/generated/hir_codec.spl` under `MemoryMax=24G`: rc 0,
peak 12842 MB for the whole build.
