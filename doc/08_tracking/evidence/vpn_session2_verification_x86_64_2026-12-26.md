# Session 2 verification on Linux x86_64 (`714932ff0ba`), 26 December 2026

Measurements of the five passing rows from `/home/yoon/dev/boot-closeout-tools/vpn-results.md` (rejudged verdicts in `vpn-verdicts-rejudged.txt`, triage in `vpn-triage.md`). `environment_id`: `linux_x86_64`.

## Compiler and caveats

| Name | Description | sha256 |
|---|---|---|
| S2N | Stage 2 built by the Rust seed from `714932ff0ba9adb640a7f95371bdffc5e85b8877` (**not admitted**) | `b65028140303ac9afc5cef017105fd5f7a108c59260121254cae6b5177f6a7e2` |

- Source commit `714932ff0ba9adb640a7f95371bdffc5e85b8877` is an ancestor of `origin/release/1.0.0` (`99130cca992`).
- Library, runtime C files, and fixtures came from the `boot-none-elem` checkout, which is newer than `714932ff0ba` (`src/runtime`: `runtime_native.c`, `core_array_ops.spl`; `src/lib`: 137 files, e.g. `tls`).
- S2N has no test runner; only fixture programs were executed.
- On this host `native-build` refuses `--backend cranelift` (`BUILD-MODE-E-CAPABILITY`); Cranelift runs used `compile --format=native --backend=cranelift`.
- Commands:
  - LLVM: `S2N native-build --source <dir> --entry <file> --entry-closure --backend llvm --threads 2 --cache-dir <c> -o <bin>`, then `<bin>`
  - Cranelift: `S2N compile <file> --format=native --backend=cranelift -o <bin>`, then `<bin>`
- Because S2N is not admitted and these runs await independent review, all five rows remain `verification_pending` with their new `pass` receipts recorded honestly.

## Passing rows

| Row | Programs / Fixture | Backends | Observed output / status | Seed interpreter | Closing-condition / review notes |
|---|---|---|---|---|---|
| `span_intern_path_freed_with_transient_scope_2026-12-24` | `test/fixtures/span_intern_scope/main.spl` | LLVM only (`native-build` refuses Cranelift) | `PASS: interned paths survive the scope, count=129`, exit 0, 3 of 3 shown runs with `MALLOC_PERTURB_=170` (run 4 times per notes; receipt records `executed_count=3`). `a1e56e74cb5` is an ancestor of `714932ff0ba`; `transient_array_scope_state_v1` call verified in S2N `span_intern_file_v1` via objdump. | n/a | Blocker satisfied on LLVM by S2N; existing `crit_repro` / `crit_prevention` spec receipts are from `220d73ee75`. Existing `confidence=reviewed` (self-ref `review_ref`). Ready for independent review to close, noting `boot-none-elem` checkout caveat. |
| `native_generic_call_in_branch_arm_stays_tagged_2026-12-23` | `generic_result_in_branch.spl`, `generic_result_joins.spl` | LLVM 2/2, Cranelift 2/2 | `-128` for `generic_result_in_branch`; `generic_result_joins` matches expected text on both backends, exit 0. | 0/2 (`128` and 7 differing groups, e.g. `narrow 128 256 1`; expected text is the row's and spec's) | Condition met by S2N fixtures; `confidence=candidate` and no distinct second `*_spec.spl` receipt yet for `close_evidence`. |
| `native_generic_optional_coalesce_returns_eightfold_2026-12-23` | `generic_optional_coalesce.spl`, `generic_result_joins.spl` | LLVM 2/2, Cranelift 2/2 | Both match expected text files on both backends, exit 0. | 1/2 (`generic_optional_coalesce` matches; `generic_result_joins` differs) | Condition met by S2N fixtures; `confidence=candidate` and no distinct second `*_spec.spl` receipt yet for `close_evidence`. |
| `native_loop_over_any_list_concat_decodes_integers_2026-12-25` | `concat_any_loop.spl` | LLVM 1/1, Cranelift 1/1 | `concat=7,x,2.5,7,x,2.5,` / `named=7,x,2.5,7,x,2.5,` / `index=x`, exit 0 on both backends. | 0/1 (`named` group printed four times) | Condition met by S2N fixture; `confidence=candidate` and only `array_concat_append_lowering_spec.spl` cited (no distinct second `*_spec.spl` receipt yet for `close_evidence`). |
| `native_optional_list_copy_breaks_search_and_equality_2026-12-23` | `optional_list_copy*`, `oe_compare_*`, `oe_needle_sources` | LLVM 9/9, Cranelift 9/9 | `true 0 true` / `true true` / `true` / `true` for `optional_list_copy.spl`, plus sibling forms, exit 0 on both backends. | 0/3 (E1003 refusal on `optional_list_copy`; differs on contains/equality) | Condition met by S2N fixtures; `confidence=candidate` and no committed `bug_acceptance_receipts` yet for `optional_elements_compare_native_repro_spec.spl` / `optional_elements_compare_native_prevention_spec.spl`. |

## Non-passing context

This evidence document records only the five passing rows above. Failing, partly passing, and untested class D rows from `vpn-results.md` are unchanged here.
