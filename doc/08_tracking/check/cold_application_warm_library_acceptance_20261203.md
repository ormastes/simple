# Verify shared dependencies during cold application builds

The cross-language Hello fixture calls built-in print without explicit imports. Its Simple command gives native-build one source directory in a fresh project. The harness retains the runtime object cache between projects. A Simple library parse-cache hit for this fixture requires an observed implicit library module. A pre-existing cache object alone cannot establish that a compiler consumed it.

## Companion test for imported library code

1. Use an admitted self-hosted compiler and the normal native-build entry-closure command. Record the compiler SHA-256, backend, target, runtime bundle and dependency-cache roots.
2. Compile a warmup application importing a module whose function contributes to its output. Bind the shared parse CAS to a source authority in the existing file-hex format. Its root, authority path/digest and parser identity must correspond to the actual library checkout and compiler. Enable SIMPLE_SHARED_PARSE_CAS_TRACE for the companion so its verified cache witness accompanies the timing. Supply the compiler’s canonical Stage 3 or 4 provenance receipt.
3. Create a second project with fresh source, private local caches and no executable. Import the same module. Verify the warmup STORE and second build HIT identify the same library logical path, key and payload SHA-256. Verify the second executable prints its own application-specific output and that the build did not restore an exact application artifact.
4. Change the library function's result, regenerate the source authority and compile another fresh project. Verify its output reflects the edit and its library key differs from the original. A missing library hit, missing application output or stale result fails the corresponding case.
5. Measure the original Hello fixture separately with runtime cache-hit tracing enabled. Record individual fresh-project command durations and executable validation. Retain the measured runtime-object hit and exact compiler identity alongside the durations.

## Verification status

**STATUS: BLOCKED (Reproducible Stage 2 -> Stage 3 Runtime ABI Blocker Recorded 2026-12-07)**

- **P2 Producer Tested:** `simple-stage2-native.exe` (`76,412,928 B`, SHA-256 `AFF0B5D1683BCC8F8DF33AFEF0FD16E65C6B4F099BB07E97843487FE5C1CD623`, `simple-bootstrap 1.0.0-rc.1`).
- **Stage 3 (`P3a`) Rebuild Attempt (`622a42a38666`, `--win-config=mingw --threads=6`):**
  - After fixing the pre-existing `rt_cache_host_pread_receipt_v1` `[u8]` signature borrow error (`PR #15291`, `8d16377cb015`), all **1,685 / 1,685** modules compiled cleanly (`completed_workers=6 failed_workers=0 failed_modules=0`, peak worker commit `11,781,114 KiB`, `2h47m56s`) and linked `phase3-a\simple.exe` (`107,082,752 B`, SHA-256 `98940F901442A478791F3EE2B1EAD5FF8BEE0B72BE17CBBD67B31CF9BC7F6DFD`, `Simple v1.0.0-rc.1`).
  - **Runtime Blocker:** `phase3-a\simple.exe` fails BOTH `native-build` (`run_stage3_hello`) and `run` on `test/04_smoke/bootstrap_hello_world.spl` at `surface_build` / `surface_freeze` (`src/compiler/80.driver/driver_source_parse_retained.spl:343-435`) with:
    `[simple-runtime][error] rejected invalid array handle before dereference; probable compiler/FFI ABI mismatch (value_bits=0x...1)` (`rt_core_as_array_checked` in `src/runtime/runtime_native.c:3833-3865`) followed by `PANIC: bounds_check intrinsic index=0 len=0`.
- **Gate Verdict:** Neither live `Hello` 500 ms execution nor the live imported-library companion `STORE`/`HIT` + changed-library fixture can be marked passing until a rebuilt Stage 2 / Stage 3 producer resolves the `rt_core_as_array_checked` immortal-pointer registry / transient-scope ABI mismatch and executes both fixtures end-to-end. See [build_performance_go_bun_results_2026-12-07.md](../../09_report/perf/build_performance_go_bun_results_2026-12-07.md) for the full W0–W6 evidence ledger and matched Go `1.27.4` / Bun `1.4.5` baselines.

The relevant owners are `src/compiler/10.frontend/frontend_shared_parse_cas_v1.spl`, `src/runtime/runtime_native.c`, `src/compiler/80.driver/driver_source_parse_retained.spl`, `scripts/bootstrap/lib/shared-parse-source-authority.shs` and `scripts/check/lib/cross_language_hello_build.py`.
## 2026-12-09 narrow native Hello follow-up (not companion acceptance)

The hash-verified corrected Windows GNU sibling P2 (`4aaa860e5d59895f1acd0427bb22c7f981d1e237aee6f35f085112788c3ffea9`, source `8c263e3bf45`) passed its native Hello rung gate. In a separate matched ordinary one-file Hello experiment, five absent-output unchanged invocations restored the exact final artifact, skipped direct compilation, executed correctly, and were byte-identical to the cold output; median **323.1 ms**. The edited application took **1,060.7 ms** in that comparison. These results retire only the earlier blanket statement that no live unchanged Hello could run in this lane. They do not establish an imported module `STORE`, a subsequent cold application's shared parse-CAS `HIT`, or a changed-library miss. The companion remains **NOT RUN / not accepted** on a qualifying source-matched producer, as do P3/P4 and full native SPipe qualification. See [the dated benchmark evidence](../../09_report/perf/build_performance_go_bun_results_2026-12-07.md#5-windows-gnu-local-bootstrap-and-native-hello-follow-up-2026-12-09) for the exact conditions and receipts.
