# Bootstrap verification on Linux x86_64, 26 December 2026

Programs of rows in `verification_pending`, built and run with two compilers of one source. `environment_id`: `linux_x86_64`.
**Neither compiler is admitted.** No row that asks for an admitted compiler is closed with this file.

## Compilers

| Name | What it is | sha256 |
|---|---|---|
| S2 | Stage 2: the compiler source, built by the Rust seed | `6318310f2f4a2524521f292414507ec8655864a837e54fd9b11e71ecb0f50a14` |
| SELF | the same source, built by S2; a full CLI, not a Stage 4 of the bootstrap | `560f2b8f6e6d17bdb485953604384107ea40099b40c1bde002483b0e303c0768` |

- Source: `6fb9bcd08ad0dbb1e28726454f71fc78825cf581`. It is `release/1.0.0` at `afa7aa3e44fbf14908b6a49fa53fe70d61f33142` plus 26 commits
  (see the last section). The commit is local: it is on no remote branch. Its tree is `d20a414e1eb188aa5c85fa143af76403e2bb45e5`.
- By `git merge-base --is-ancestor` the source contains `c9787980e2a`, `61f44cc3e53`, `f5bcedfbfa8`, `fd65cd80c30`, `2163bfca152` and `75268f7c578`.

## Commands

- S2 or SELF, LLVM: `<compiler> native-build --source <folder> --entry <file> --entry-closure --backend llvm --threads 2 --cache-dir <private> -o <bin>`, then `<bin>`
- S2, Cranelift: `S2 compile <file> --format=native --backend=cranelift -o <bin>`, then `<bin>`
- SELF, interpreter: `SELF run <file>`; check: `SELF check <file>`

Each run had a 6 GB memory cap, and a build a limit of 20 minutes.

## Closed

A slash separates lines of the output. Every output is the expected one, stated in the header of the program or in the row.

| Row | Program | Compilers | Output |
|---|---|---|---|
| `native_coalesce_chain_reads_payload_three_as_nil_2026-12-23` | `bugclose_o1/coalesce_payload_three.spl` | S2 LLVM, S2 Cranelift, SELF LLVM | `chain=3 other=4 none=9` |
| `native_optional_class_local_method_gets_option_box_2026-12-23` | `bugclose_c2/optional_class_local_mutation.spl` | S2 LLVM, S2 Cranelift, SELF LLVM | `read: field=50 method=50` / `write: field=9` / `bump: field=51` / `write then bump: field=10` / `annotated: field=51 method=51` / `if val: field=10 method=10` |
| `native_generic_body_operator_on_tagged_words_2026-12-23` | `rel100_value_gaps/generic_body_operators.spl` | S2 LLVM, S2 Cranelift, SELF LLVM | `i64: 12 -2 35 3 2 true false true` / `i32: 12 -2 35 3 2 true` / `u8: 12 35 true` / `f64: 4.0 -1.0 3.75 0.6 true` / `text: ab true false` / `nested: 24 48` / `order: false false true` / `join: 5 5 b 1.5` / `unary: -5 -1.5 6 2.5` / `wide: 2305843009213693952 4611686018427387903 true` |

The programs are in `test/fixtures/repro/`. The receipts in the rows are for the S2 runs. The specs that the rows name were not run here.

## Not closed

The log of each row says what is still missing.

| Row | Compilers | Output |
|---|---|---|
| `native_generic_struct_getter_int_field_zero_2026-12-23` | S2 LLVM, S2 Cranelift, SELF LLVM | reproducer `rel100_value_gaps/generic_struct_getter.spl`: `get=5 sum=12` / `fget=1.5`, right |
| the same | S2 LLVM, S2 Cranelift | the forms of its logs 5 and 6: `i64 true false`, right; then SIGSEGV in the `char` loop. The `text` loop and `xs[1].v == a + 1` were not reached |
| `phase2_crc32_i64_width_spill_2026_10_27` | S2 Cranelift, S2 LLVM | `rel100_c21f_b/narrow_width_ops.spl`: `256 256 256 240 256 256 1`, right |
| the same | S2 Cranelift | `rel100_c21f_b/crc32_kat.spl`: `0 3904355907 3421780262`, right |
| the same | S2 Cranelift, S2 LLVM | the CRC checks at the start of `main` in `devhub/native_bug_workaround_registration/main.spl`, as a program of their own: `PASS actual unsigned CRC32 KAT, empty input and chunked high-bit register` |
| `starfive_check_deployed_simple_segv_2026-08-15` | SELF check | `ramfs.spl`: `OK`, then `error[E-REPO-HYGIENE]` of the checkout, exit 1; no signal |
| `selfhosted_run_for_in_text_yields_empty_elements_2026-12-23` | SELF run | `Results: 2 total, 2 passed, 0 failed` |
| `native_generic_integer_equality_false_2026-12-23` | S2 LLVM, S2 Cranelift, SELF LLVM | `generic_integer_equality.spl`: `same=true` / `plain=five` / `opt=five` / `same=true` / `opt=9`, right. `sorted_map_get.spl`: `1`, then an address (`104080930834753`, `106899680581953`, `110739017210177`) where `five` is expected |
| `selfhosted_parser_bare_expect_statement_rejected_2026-12-23` | SELF run | `Results: 2 total, 1 passed, 1 failed`, as the program intends |
| `selfhosted_u64_beside_narrow_unsigned_signed_2026-12-23` | S2 LLVM, S2 Cranelift, SELF LLVM, SELF run | `true true true 4611686018427388404 4611686018427388404` |
| `mir_null_coalesce_third_module_method_default_2026-12-24` | S2 LLVM, SELF LLVM | `10 20 -1` |
| `selfhosted_float_pow_answers_one_2026-12-23` | SELF run | `float_pow.spl`: `5.0625`. `power_remainder.spl`: exit 1, `negative exponent not supported for integers` |
| `selfhosted_method_overload_runs_last_definition_2026-12-23` | SELF run | exit 1, ``method `show` of `Q` is overloaded: defined at line 10 and again at line 13``; the arity program reports lines 9 and 12 |
| `typecheck_assign_to_narrowed_module_optional_rejected_2026-12-24` | S2 LLVM, SELF LLVM | `1 2 106` |
| `native_build_fabricates_weak_stub_for_unimplemented_extern_2026-08-18` | SELF LLVM | two runs: build refused, rc 1, the linker names the symbol, no output file. The logs do not record `SIMPLE_LINK_RECEIPT=1` for the second |
| `placeholder_lambda_as_fn_param_callback_unevaluated_2026-07-20` | SELF LLVM, S2 Cranelift | `R=5` / `R2=5`. Untyped callback, SELF with `--runtime-bundle core-c-bootstrap` only: `once=11` / `nested=5`; refused without it |
| `stage2_bootstrap_worker_k1_composition_unbound_2026-11-25` | S2 LLVM | 18 non-empty batches finished, no `PLUG-E-TABLE`; the build was stopped at 20 minutes. No retained log names `native_build_worker` |
| `check_command_rejects_every_file_cold_hir_mismatch_2026-12-23` | SELF check | good file `OK`, then exit 1 from the hygiene gate of the checkout; bad file `error[E1001]: unresolved name: missing_name` |
| `cli_unenforced_restriction_options_2026-12-24` | SELF run | ten options, each exit 2, `<option> is not enforced by this binary; refusing to run the program unrestricted` |
| `isolated_thread_raw_worker_argument_heuristic_flake_2026-08-12` | S2 LLVM, SELF LLVM | exit 0, no output |
| `llvm_constants_lost_ret_zero_2026_08_01` | SELF LLVM | `CONSTANTS answer=42 loop=45 neg=-7 text=kept` |
| `stage3_numeric_interpolation_slot_corruption_2026-08-13` | SELF LLVM, S2 Cranelift (first program) | ABI probe: exit 0. SELF only: `INTERP_CHURN bad=0 last=heap_registry=807339 n=1999` |
| `stage3_lookup_or_invalid_returns_unrelated_symbol_id_2026-08-18` | SELF LLVM | `NESTED_ENUM_FIELD_OWNER_PASS` |
| `stage3_selfhost_vtable_field_offset_relro_segv_2026-08-06` | SELF LLVM | `CROSSMODULE_VTABLE_FIELD_OWNER_PASS` |
| `mir_dict_read_bare_struct_provenance_2026-11-07` | SELF LLVM | `dict-read-struct-owner-provenance-ok` |
| `build11_stage3_compile_context_corruption_2026-08-14` | SELF LLVM | `direct_count=1` / `getter_count=1` / `status=pass`; `stage3_context_tuple_return_adjacent_status=pass` |
| `stage2_generic_tail_unwrap_reboxes_record_2026-11-19` | SELF LLVM | `1 left 2 right` |
| `stage2_if_val_text_option_transport_tls_end_2026-11-04` | SELF LLVM | `PASS text_optional_unwrap_byte_at` |
| `stage2_inline_env_get_boxed_extern_abi_2026-11-03` | SELF LLVM | `value-text  value-text` (the middle value is empty: the key is unset) |
| `mcp_native_array_extend_2026_10_12` | SELF LLVM, S2 Cranelift | `5 K=V bin run cli in` |
| `mcp_native_score_conversion_2026_10_12` | SELF LLVM, S2 Cranelift | `0.000 1.250 -1.250 1.234` |
| `stage3_hir_contract_model_partial_integration_2026_08_14` | S2 LLVM | `HIR_CONTRACT kinds=0,1,2,3,4 result=true plain=false uses=lemma_a clauses=0` |
| `run_refuses_repeated_tier_module_surface_name_2026-12-25` | SELF run | refused in phase 2: `module surface name disagrees with its path derivation: ... module_name=compiler.blocks.blocks.value derived=compiler.blocks.value`. Release has the repair `52ab4ccd132`; the source of SELF has not |

## Limits

- S2 was built by the seed, SELF by S2. Neither has an admission receipt.
- Every Cranelift result is from S2. SELF is linked with the core-c runtime, which has only traps for Cranelift: its one Cranelift
  build ended with rc 134.
- `sorted_map_get.spl` belongs to `native_generic_method_result_loses_type_arguments_2026-12-26`, a separate row that may not have landed yet.
- The source is older than the tip of `release/1.0.0`. Later release work changed the same MIR files (`expr_dispatch.spl`,
  `method_calls_literals.spl`, `switch_operators_calls.spl`, `mir_lowering_stmts.spl` and others). Nothing here tests that work.
- Not tested: other hosts, a physical board, the full MCP server build, the compiler test matrix of a Stage 2, a Phase 3 build by S2
  beyond SELF itself. The rows `caret_cs_host_provider_exports_2026_10_11`, `BUG-UI-PROVIDER-ROOT-ROUTING-20261012` and
  `stage2_tool_build_omits_default_argument_in_call_2026-12-23` gave no result: their builds hit the time limit or were stopped.

## The 26 commits on top of `afa7aa3e44f`

- 17 picks, in the table below, oldest first.
- 6 commits that release has under the same id: `ec7532c8783`, `c19cdc1bd93`, `02b23547ff9`, `f665e358b2f`, `e49862b744d`, `8eb07d45ee6`.
- 3 merges: `0dc54a35645` and `058924a6a9d`, also in release, and `d9effed73b5`, which only this source has.

"Same patch" means an equal `git patch-id --stable`.

| Pick | Release |
|---|---|
| `f512e7233b2` | `a34ca747018`, same patch |
| `a2042e517fe` | none. It only deletes a second, stale seal file of `carbon_lib_packs.sdn`; release resealed that file in other commits |
| `41e57b90b8e` | `2497e82be25`, same patch |
| `de92ad1ec71` | `9a71228df70`, same patch |
| `a74fe783536` | `91cab24dd0a`, same patch |
| `531b52ce026` | `3905d3faebc`, same patch |
| `776d70b9ef2` | `742513609bd`, same patch |
| `58302380f35` | `4e72bab76ef`, differs. The pick keeps a stored nil or `None` absent with a helper in `interpreter_control.spl`; release does it in `interp_read_accessor`, which this source lacks, and also changes `interpreter_calls.spl` |
| `e3ed1071288` | `98fe648ad86`, same patch |
| `be2f86064ba` | `c805e3b1813`, same patch |
| `9070b23373c` | `13c608465c7`, same patch |
| `6051e649967` | `1415f16a0f1`, same patch |
| `317290249a2` | `5788a7c4334`, same patch |
| `ed19bbbeb88` | `ef9d31ba93f`, differs. The loop repair in `mir_lowering_stmts.spl` is the same; in `method_calls_literals.spl` the pick adds the same-record test to an existing condition, release adds it as a branch of its own |
| `f57d3a2aab9` | `f096d7717c7`, same patch |
| `da1b1da881c` | `0b44fa64f47`, differs. Release also rewrites the loops of `common_dict_types_v1`, `trait_value_type_v1` and `lower_try_exits_v1`; this source does not have these functions |
| `6fb9bcd08ad` | `bec5df2b715`, same patch |
