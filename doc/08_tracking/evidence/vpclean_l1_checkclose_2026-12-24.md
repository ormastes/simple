# Lane L1: check on a self-hosted compiler, and Cranelift for native-build, 2026-12-24

linux_aarch64. Stage 2 sha256 `e5941fe64de1041f7e8070d40f3bbbfde77055a9f533905aca379902f0840e6b`, status admitted, built from
`52511d7e419559419088d4ec471f6642e2a3e2bc`. That source has neither the check fix `725739fa879` nor the text loop fix
`96a9f450df2`. Known limits of this binary: some calls are bound by method name only, and some lookups in a Dict with struct
keys miss.

## check_exits_2_without_message_under_selfhosted_run_2026-12-24: no verdict

Both runs read a clean tree at `281a1695ecac938ea566b767ebe247077e0f9972`, which has both fixes. The faulty text loop is in the
binary, so the tree does not help. One attempt each, limit 3600 s.

| | spec | real check |
|---|---|---|
| command | `<stage2> run test/01_unit/app/check/check_without_scope_support_spec.spl` | `<stage2> run src/app/check/main.spl test/fixtures/app/check/check_transient_valid.spl` |
| exit | 1 after 2163 s | 1 after 1973 s |
| peak RSS | 5,374,216 kB | 5,305,644 kB |
| log sha256 | `b44e7fd8f61df911b8a17ea1039e0e5004708c890f9865400096cf44dd9ad193` | `f7cc16c2113a2529c373f40a5f82cd3d49ce76ee06d0e1cf6c0fd02521500773` |

Both stop at the same place: `array index out of bounds: index is 1 but length is 1` at `src/app/check/sspec_source.spl:34:12`.

Cause: `simple_string_continuation_lines` counts lines with `for ch in source` (`source_facts.spl:96`). A probe with that loop
over the text `a\nb\nc`:

| | lines by the loop | lines by `split` | steps | empty elements |
|---|---|---|---|---|
| this Stage 2, `run` | 1 | 3 | 5 | 5 |
| seed, interpreter mode | 3 | 3 | 5 | 0 |

(Stage 2 log sha256 `25c29909690dfe5cc798715d7d226f2b21ce660ce5ddeef63561d720731a8632`.) That is
`selfhosted_run_for_in_text_yields_empty_elements_2026-12-23`, not the check fix.

What the runs do show:

- The first example of the spec passed: a false answer to the first begin is accepted.
- The real check calls the real begin, which answers false on this Stage 2 (probe in `vpclean_l1_s2c_2026-12-24.md`). It
  went on to the guidance check, which comes after begin and after the file is read (`src/app/check/main.spl:328` to `343`).
  Before the fix the same program ended with exit 2 and no message. The second example of the spec does not show this,
  because the first one had already recorded that there are no scopes.

They do not show a finished check of a file.

## stage2_run_large_program_segv_in_hir_2026-12-23: another run without a crash

The real check above is the program of that row, without gdb: 441 of 441 modules lowered and no signal.

## Cranelift for native-build: accepted with the bootstrap bundle

    SIMPLE_LIB=src SIMPLE_BINARY=<stage2> <stage2> native-build test/fixtures/repro/rel100_c21f_b/hello.spl \
      --backend=cranelift --runtime-bundle core-c-bootstrap --entry-closure --cache-dir <fresh> --threads 2 -o <out>

Exit 0 after 12 s. The program prints `hello native` and exits 0. Log sha256
`7931806cfe7aa58987fc467940af45eefc3aaf4f99eb72dedc20271ee1332888`. The earlier refusal came from the missing
`--runtime-bundle core-c-bootstrap`: `build_mode_resolver.spl` admits Cranelift only with that bundle.

## stage2_native_build_codegen_worker_sigabrt_no_diagnostic_2026-11-12: which route reports what

Read from the source at `52511d7e419`; only the first two points and the last one were also seen in a log.

- The default route (`SIMPLE_FILE_WORKERS` unset) starts a unit child that is a MIR shard worker
  (`native_build_main.spl:5961`, `driver_aot_pipeline.spl:998`). Its output goes straight to the output of the build.
- That worker also reaches `native_staged_codegen_flush_v1` (`driver_aot_pipeline.spl:762`); an LLVM build on the default
  route printed its line `phase=native_staged ... current=batch-1`.
- With Cranelift both routes generate code in the worker itself (`driver_aot_codegen_pool_v1.spl:120-131`). So the stderr
  capture of the codegen pool (`native_codegen_pool_v1.spl:738`) is never reached with Cranelift.
- `native_mir_shard_attribute_abort_v1` is called from the fork route only (`native_mir_fork_v1.spl:760`).
- When a unit child dies on the default route, the message has the exit code, the number of claimed modules and up to three
  modules whose HIR did not pass (`native_file_unit_loop_v1.spl:66-75`, `144-147`). That message names no module in codegen.
- A build that ends well says nothing about the criterion, which is about the report after an abort.
- The summary of the pool names every claimed module that did not pass (`native_build_main.spl:2483`).

### An abort from outside on the default route: module named, stderr in the output

One attempt, `--threads 2`, no `SIMPLE_*` variable except `SIMPLE_LIB` and `SIMPLE_BINARY`, flags as for hello above. The
program has a `main`, four one-line modules and a module `bigmod` with 200 small functions. Without an abort the build ends
with exit 0 and the program runs (log sha256 `a9a6c8ef223bc4b6d01d756c4afb5b5af74c39bed64f74fd9c08d8ca5a1eff14`).
The unit child that was compiling `bigmod` got SIGABRT from a script. Exit 1 after 210 s, log sha256
`aaef62759e5a3b302e73d214e46a350172848a836820ee954362c283d3e0067c`:

    [build] phase=native_compile state=running ... current=bigmod
    [file-worker] owner=0/2@0 unit exit=-134 crash=true hir_claimed=1 mir_claimed=1 closure_incomplete=false orphan_picks=0
    [file-worker] failed module: CRASH bigmod
    error: file-worker pool worker unit crashed signal=SIGABRT(6) [owner=0/2@0 unit exit=-134 ...

- Module: named, and the signal too.
- Stderr: file descriptor 2 of the child was the log of the build, so what the child writes there is in the output. An
  abort from outside writes no message of its own, so the log shows none. No file was written to a `diagnostics` directory.

Not covered:

- the route of the original fault (`SIMPLE_FILE_WORKERS=0`), and `--threads 1`;
- a unit with several modules. The summary would list all claimed modules without a pass, not the one that was in codegen;
- `src/app/test_runner_new/main.spl`, which the criterion names.

Method, for a later lane:

1. The build needs more than two modules. Otherwise the file worker compiles them itself and there is no unit child.
2. The program must lie inside the repository, for example under the ignored `build/`, and the build must start from the
   repository root. A project outside it was refused with `SCV-E-ADMISSION: source-inventory-root-empty`.
3. One module must stay in codegen for a second or more. 200 functions gave about 2 s. With 1500 functions the module was
   still in HIR after more than two minutes at 3.9 GB, and the build was stopped.
4. Wait for `phase=native_compile ... current=<module>` in the log with no `[codegen]` line after it. Then take the
   descendants of the started pid, by parent pid, whose `/proc/<pid>/exe` is the Stage 2 file and whose
   `/proc/<pid>/environ` has `SIMPLE_FILE_WORKER_UNIT=1`. Send the signal only if there is exactly one.

