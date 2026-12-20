# Container attribute / profile / collection plan - status 2026-11-29 (refreshed 2026-11-30)

Design source of truth: `doc/03_plan/compiler/data/node_attributes_release_bootstrap_2026-11-29.md` and `doc/05_design/compiler/node_attributes_master_arch_design_plan_2026-11-29.md` (#12655, merged); this file records stage status only and defers to them on any conflict.

Stages: S0, P1-P8, S1-S3. Design: `doc/05_design/compiler/data/node_tree_storage.md`;
collection design: `doc/03_plan/compiler/performance_analysis_and_collection_refactoring_2026-11-18.md`.
No earlier plan doc held a status for these stages, so this file is the status record.

## Landed on release/1.0.0
- #12479 (merge 3c0da1e921) S0: baseline green, span-insensitive parse oracle, split apply spec, promoted hash probe.
- #12774 P1/P3/P4: MC/DC specs + unknown feedback site fix.
- #12883 P6: SSpec docs for 69 specs.
- #12925 P8: compact cold record `FunctionColdAttrsV1` (`cold: FunctionColdAttrsV1?`).
- #13122 P2/P7: selected collection algorithms wired into compiler sites. Off-path RSS: MIR +0.6 to +2.6 MB; driver 24 to 28 MB lower than base. MIR parity identical. The arena promote is proven only on the interpreter (no native lane yet), so selection stays experiments-only.
- #13540 L2 stage2 native-build smoke evidence + `config.rs` silent-fallback bug record.
- #13543 L5 `dir_sync` native smoke (`dir_sync_native_smoke.spl`, 3/3 rc=0 native + interpreter).
- #13566 Native arena proof harness (`check-native-collection-arena-proof.shs`, `collection_arena_probe.spl`, fail-closed).
- #13583 Seed `config.rs` fail-closed `simple-native-all` cargo fallback (+ 3 unit tests; rebuilt in `C:/dev/keep/seeds/simple-local-20261202-carbon.exe`).
- #13606 Native `expect_panic` / `expect_panic_with` via subprocess probe isolation (`expect_panic_smoke` 8/8 rc=0 incl. multi-byte UTF-8, `expect_panic_negative_smoke` 4 ex/3 fail rc=1, interpreter 32/32 across 5 specs).
- #13626 Native arena proof for P2/P7 fixed across all 4 policies (`off`, `linear`, `hash`, `ordered`): `Map.hash_key` compiled dispatch + `spl_ordered_key_cmp`/`spl_erased_key_hash` raw `int64_t` fix in `runtime_native.c`, 4589 MIR bytes identical, Dict parity + arena promote PASS (`PASS - 4 policies`). Selection stays experiments-only until native point-op throughput (`linear` 1405–15082, `hash` 742–1207, `ordered` 1072–2053 ns/op vs `Dict` 16–29 ns/op) is competitive.
- #13665 Windows native S1/S3 `PeakWorkingSet64` measurements (`K32GetProcessMemoryInfo` + `Win32_Process` tree peak) and frozen P5 fixture set (4 fixtures, 274,399 baseline HIR+MIR bytes, byte-identical `cmp -s` PASS across all 6 active layout switches).
- 2026-12-02 Carbon/Pro-reviewed closeout PRs:
  - #13735 (W1), #13737 (Z1), #13750 (Y1), #13758 (Y2): held seed & compiler fixes landed.
  - #13770 (`bodyless-block-parity`): parser parity verified across Rust and pure-Simple for shapes A–D; `check-bodyless-block-parity.shs` non-vacuity hardened.
  - #13773 (`seed-extern-registry`): 64 existing runtime externs (60 C-backed under `src/runtime/`, 3 Rust `spl_winit`, 1 `rt_thread_sleep_ms` alias) registered and 172 stale baseline rows pruned (`0` new, `0` stale).
  - #13777 (`wsffi` Windows `describe_v1`): Windows dynlib loading in `spl_backend_plugin_describe_v1`.
  - #13782 (M6 default flip): `SIMPLE_BACKEND_PLUGIN_DESCRIBE` flipped default ON and `dynamic_real_descriptor_spec` un-tagged.
- Fresh rebuilt Windows seed `C:/dev/keep/seeds/simple-local-20261202-carbon.exe` (`SEED_REV=79c37ff993725aff4de254acf59cf04a4c600957`, `71,053,824` bytes, SHA-256 `C51EC2EB5FF1C6575ADDEBDAF6E238EE3E77E54A850DEC7BBAB7023290EF7846`) containing `#13583` fail-closed `config.rs`, verified on smoke specs: `bare_module_const_assign_owner_spec` 3/3, `bare_module_const_assign_transitive_spec` 3/3, `tcp_peer_probe_spec` 4/4, `tls_upgrade_tcp_spec` 3/3, `async_ssr_peer_probe_contract_spec` 2/2, `dynamic_real_descriptor_spec` 2/2.
- Supporting: #12769 decision/condition coverage gate; #12822 `expect_panic` matchers; #12851 panic-branch MC/DC specs; seed fixes #12941 (args evaluated once), #12957 and #12984 (`use lazy`), #13074 (option-shape guard undo log), #13125 (imported generic fn accepts class argument), #13175 (`seed_call_arg_operator_index_may_run_twice`), #13185 (`interpreter_generic_overload_candidate_never_scores`), #13378 (`any-relay`).
- `AttributeStoreV1<i64>` (`extra`, `op`) on Cranelift native: fixed by #13812 (imported method parameter types recorded for erased generic ANY boxing); per that PR, `attribute_schema_v1.spl` + `expr_attr_switch.spl` Cranelift native-build passes modes 1-3 on all 4 placements (`ALL_ATTRIBUTE_STORE_CHECKS_PASS`). The `P5_I64_ATTR_PROBE` row below predates #13812 and has not been re-run here.

## Still open (NOT landed)
- S2 Linux `/proc/<pid>/status` `VmRSS` shard-worker totals: harness `scripts/check/check-process-tree-rss.shs` is written (2026-12-03) and is review-only from Windows. Only its `--selftest` (fixture `/proc` text, 12 checks) has run, under Git Bash; a live run here is ERROR by design (`host is MINGW64..., not Linux`). The Linux run is still pending and no S2 measurement exists. node_tree_storage.md defines no S2 threshold, so the run will record numbers only. Windows S1/S3 + P5 landed in #13665.
- Pointer layouts: language-blocked on stable element handle across growth/rehash.
- `use lazy` on the seed JIT lane: partly closed, landed in #13923 (seed `C:/dev/keep/seeds/simple-local-20261203-lazyjit.exe`); its guard follow-up (the names of a lazy tree, including foreign `impl` and trait default methods, aliased source and sibling names, join the guard; a root function or other effect no name shows forces the eager load) is on `work/use-lazy-jit-fable-fixes-20261203`, not yet landed. A `use lazy` its importer never names is no longer flattened or compiled: `jit_unused_lazy_probe` 233-243 MB / 2.1 s -> 18-21 MB / 0.1 s at #13923 and 22-27 MB / 0.14-0.30 s CPU with the follow-up scan (`SIMPLE_LAZY_SCAN=full`, the default; beta seed `simple-local-20261205-lazyjit-beta.exe` at `0cc5f77e390`, 2026-12-06; the scan itself takes 256-335 ms, mostly import resolution; cross-run cache: todo 915). `SIMPLE_LAZY_SCAN=fast` skips the scan (19-22 MB / 31-62 ms CPU, as #13923) and gives up its guarantees (foreign impls, root functions, global initializers, field defaults), `jit_nested_lazy_probe` 234-236 MB -> 70-84 MB (84-90 MB with the scan) (HIR still reads the target for signature types). Named imports load in place exactly as before (trace counts identical, no CPU change on a large closure); `p7_mir_off.spl` unchanged (`mir_hash=483848787`, CPU within noise). Still open: an import named only in a never-taken branch is loaded at startup on the JIT (no runtime first-use hook), so the policy chain (`driver_compiler_type.spl:16` `use lazy ...driver_collection_policy_latch`, called only under `SIMPLE_COLLECTION_POLICY_SDN`) stays zero-cost only on interpreted lanes. Evidence: `doc/08_tracking/bug/seed_use_lazy_loads_eagerly_2026-11-29.md`.

## Owner decisions (2026-11-29, updated 2026-12-02)
- Panic-only branches stay in the 95% decision-coverage denominator and are tested via `expect_panic`.
- P8 = compact optional record `cold: FunctionColdAttrsV1?`; no side table.
- Off-path RSS is fixed through seed lazy loading; AdaptiveMap is kept.
- Replaced post-Dec-4 Fable hold with Carbon/Pro exact-head review per 2026-12-02 owner directive.

## Blocked by environment
- Needs a native compile lane / deployed pure-Simple full-CLI binary: pointer layouts (also language-blocked on stable element handle), full-CLI multi-module S1/S2 builds; probe-shaped Windows native measurements for P2/P7, `expect_panic` (#13606), and S1/S3/P5 are unblocked on Windows.
- Linux (review-only from this host): container N1 Podman, S2 `/proc/<pid>/status` `VmRSS` shard-worker totals (`check-process-tree-rss.shs` written, Linux run pending).
- macOS (review-only): Seatbelt variant.
- QEMU + board (board-runnable rule): container N4 SimpleOS, Phase 3 SimpleOS pages.

## L2 evidence: stage2 `native-build` smoke (2026-12-02, Windows)
Producer: `C:/dev/lanes/nbsmoke/20261201-jitstatic.t3/stage2_smoke.exe` (53,649,920 bytes; SHA-256 `389F3C7C76D9529A0D145EFD5CEC728757CDDB3B0122B8A9ED8A4A26FF5F87AD`), built by seed `C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe` (41,358,336 bytes; SHA-256 `D2E6D9E93A853E7D3C1BB1A5B25C49B7814C6486F6459FDB59E5A2234CD4C15C`; seed source commit `a044623577f34f0bb3ec9a446b348de76462d5bd` from `C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe.seed-rev`, 1712 modules). Source: release `e3a26dadd3d`. All with `--runtime-bundle core-c-bootstrap --entry-closure --threads 3`.

| probe | backend | result |
|---|---|---|
| 5-line plain probe | cranelift | rc 1, no exe: worker hit NAMED TRAP `spl_cranelift_new_aot_module_config_v2` (core-c Cranelift bridge trap stubs) |
| 5-line plain probe | llvm | rc 0, 266 s; exe prints `native-scope probe sum=18 len=4`, rc 0 |
| spec probe (`get_exit_code()`), `--source src/lib` | llvm | rc 1: `PRECLOSED_ALIAS_IMPORT_MISSING ... compiler.common.assurance.policy.strictness_for_profile_name` |
| spec probe, `--source src/lib --source src/compiler` | llvm | rc 0, 2083 s (106 modules); exe prints `it adds ... ok`, rc 0 |

So stage2 CAN `native-build` on the llvm backend (spec needs `--source src/compiler`); cranelift fails. Negative (failing-spec rc 1) was not re-run on stage2.

Root cause of the cranelift trap and of the log line `error: could not compile simple-compiler (lib)` (before "0 failed"): a real hidden failure. The seed's last-resort `cargo build -p simple-native-all` for the bootstrap_main entry fails linking the simple-compiler cdylib, the failure is swallowed (`src/compiler_rust/compiler/src/pipeline/native_project/config.rs:375-379`), and stage2 silently falls back to core-c (`:718-724` -> `:747-756`) and links the trap stubs. The same cargo build in a short target dir succeeded (5m37s, `libsimple_native_all.a`), so a path-length / `\?\` verbatim-path issue in the long nested temp path is the leading hypothesis (unproven; failing objects were not inspected). Bug: `doc/08_tracking/bug/seed_hosted_native_all_fallback_build_fails_silently_cranelift_trap_stub_2026-12-02.md`.

Stage2 rebuilt from release tip `4753ac2a05c` with `SIMPLE_RUNTIME_PATH` pointing at the prebuilt archive: `C:/dev/lanes/s2t/stage2_tip.exe` (115,440,640 bytes; SHA-256 `6F2A3800AE3A7433221C4F773FD93A4D87319FB3C669BEF51604B7F08A1934B2`), 1718 compiled, 0 failed, 5506.5 s. Re-run 2026-12-03 of the 5-line plain probe on `--backend cranelift` (`SIMPLE_NO_STUB_FALLBACK=1`): build rc 0 in 705 s, exe prints `native-scope probe sum=18 len=4`, rc 0, no trap in the build log. The cranelift trap is gone for this binary; whether the prebuilt archive or the #13583 fail-closed path made the difference was not isolated.

## L5 dir_sync native smoke (2026-12-02)
- Status: PASS (`test/05_perf/compiler/native/dir_sync_native_smoke.spl`, testing `std.nogc_sync_mut.sosix.fs_v1.dir_sync` / `rt_dir_sync` on existing directory -> `true`, missing path -> `false`, regular file -> `false`).
- Seed: `C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe` (`sha256: D2E6D9E93A853E7D3C1BB1A5B25C49B7814C6486F6459FDB59E5A2234CD4C15C`).
- Build command (sourced `scripts/setup/windows-gitbash-bootstrap-env.shs` under Git Bash):
  `SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_BOOTSTRAP=1 SIMPLE_NO_STUB_FALLBACK=0 SIMPLE_NO_DEPRECATED_WARNINGS=1 SIMPLE_ABI_POLICY=v1 SIMPLE_BINARY="C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe" "C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe" native-build --backend cranelift --runtime-bundle core-c-bootstrap --source test/05_perf/compiler/native --source src/lib --entry-closure --threads 3 --cache-dir "C:/dev/lanes/nscope_out/cache_dirsync" --entry test/05_perf/compiler/native/dir_sync_native_smoke.spl -o "C:/dev/lanes/nscope_out/dir_sync_smoke.exe"`
  - Note on `SIMPLE_NO_STUB_FALLBACK=0`: with `SIMPLE_NO_STUB_FALLBACK=1` (cold compile of 98 modules, `build rc=1 secs=41`), linking failed on 3 unresolved hosted process externs (`rt_exec`, `rt_execute_native`, `rt_process_run_with_limits`) declared in `std.nogc_sync_mut.sffi.system_hosted_extras` (pulled transitively via `std.nogc_sync_mut.sosix.fs_v1 -> std.platform`); stubbing those 3 unused externs via `SIMPLE_NO_STUB_FALLBACK=0` links `core-c-bootstrap` cleanly.
- Build result: `build rc=0 secs=28` (`[native-build] compiled=1 reused=97 failed=0`, `0.7s compile + 16.9s link = 17.6s total`, `C:/dev/lanes/nscope_out/dir_sync_smoke.exe` 2466 KB).
- Run output (`C:/dev/lanes/nscope_out/dir_sync_smoke.exe`):
  `sosix dir_sync native smoke` / `returns true for an existing directory pass` / `returns false for a missing path pass` / `returns false for a regular file pass` / `3 examples, 0 failures`, `run rc=0`.
- Interpreter check (`SIMPLE_LIB=C:/dev/lanes/native-scope/src C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe run C:/dev/lanes/native-scope/test/05_perf/compiler/native/dir_sync_native_smoke.spl --mode=interpreter`): `3 examples, 0 failures`, `outcome=OK`.

## Native `expect_panic` subprocess implementation & evidence (2026-12-02)
- Decision: keep exit-on-panic on the native lane (`spl_panic` exits `1`; no `rt_exception_frame_*`) and implement `spec_catch_panic` (`src/lib/nogc_sync_mut/spec.spl`, re-exported by `gc_async_mut`, `gc_sync_mut`, `nogc_async_mut`) by re-invoking the compiled spec binary (`get_args()`) via `process_run_bounded_spec_child` with `SIMPLE_SPEC_PANIC_TARGET` and tab/newline + backslash-escape framed `SIMPLE_SPEC_PANIC_REPLAY` so prior probes replay without re-panicking and nested probes recurse cleanly. Native `fail_assertion` routes through `expect(false).to_equal(true)` (`rt_bdd_expect_eq_rv`) with a re-entrancy guard when `_case_depth` is empty under seed-lowered `it` blocks.
- Build command (sourced `scripts/setup/windows-gitbash-bootstrap-env.shs` under Git Bash):
  - Positive: `SIMPLE_NATIVE_BUILD_RUST=1 SIMPLE_BOOTSTRAP=1 SIMPLE_NO_STUB_FALLBACK=0 SIMPLE_NO_DEPRECATED_WARNINGS=1 SIMPLE_ABI_POLICY=v1 SIMPLE_BINARY="C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe" "C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe" native-build --backend cranelift --runtime-bundle core-c-bootstrap --source test/05_perf/compiler/native --source src/lib --entry-closure --threads 3 --cache-dir "C:/dev/lanes/nscope_out/cache_expect_panic" --entry test/05_perf/compiler/native/expect_panic_native_smoke.spl -o "C:/dev/lanes/nscope_out/expect_panic_smoke.exe"` (`2` compiled, `89` cached, `0` failed, `0` stubbed, `1.3s compile + 9.8s link = 11.1s total`, 2469 KB).
  - Negative: same recipe for `test/fixture/spec/expect_panic_native_negative_fixture.spl` -> `C:/dev/lanes/nscope_out/expect_panic_negative_smoke.exe` (`1` compiled, `90` cached, `0` failed, `0` stubbed, `0.6s compile + 7.8s link = 8.4s total`, 2463 KB).
- Native run results:
  - Positive (`expect_panic_smoke.exe`): `8 examples, 0 failures`, `rc 0` (direct panic, nested-call panic, multiple `expect_panic` calls per example, nested `expect_panic`, `expect_panic_with`, `spec_catch_panic` `None` and `Some`, and multi-byte UTF-8 panic message preservation across extraction and replay).
  - Negative (`expect_panic_negative_smoke.exe`): `4 examples, 3 failures`, `rc 1` (`NO PANIC MUST FAIL`, `NO PANIC WITH FRAGMENT MUST FAIL`, `WRONG FRAGMENT MUST FAIL`, and `POSITIVE CONTROL PASSES`).
- Interpreter verification (`SIMPLE_LIB=src C:/dev/keep/seeds/simple-local-20261201-jitstatic.exe test ... --mode=interpreter`):
  - `test/01_unit/lib/std/spec/expect_panic_spec.spl`: `18 total, 18 passed, 0 failed` (`outcome=OK`).
  - `test/01_unit/lib/std/spec/package_print_summary_surface_spec.spl`: `2 total, 2 passed, 0 failed` (`outcome=OK`).
  - `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_map_panic_mcdc_spec.spl`: `5 total, 5 passed, 0 failed` (`outcome=OK`).
  - `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/adaptive_text_containers_panic_mcdc_spec.spl`: `5 total, 5 passed, 0 failed` (`outcome=OK`).
  - `test/01_unit/lib/nogc_sync_mut/src/collections/coverage/ordered_map_panic_mcdc_spec.spl`: `2 total, 2 passed, 0 failed` (`outcome=OK`).

## L3 evidence: Windows S1, S2-note, S3 & P5 fixtures (2026-12-02)
- Harness: `scripts/check/check-native-container-s123-p5.shs --out C:/dev/lanes/s123_out` (PASS, exit 0; rebased onto `origin/release/1.0.0`).
- Probe & frozen P5 fixtures: `test/05_perf/compiler/native/container_s123_p5_probe.spl` and `test/05_perf/compiler/native/p5_fixtures/p5_01_exprs_ops.spl`, `p5_02_extern_calls.spl`, `p5_03_control_and_types.spl`, `p5_04_large_workload.spl`.
- **S1 (`stage2_smoke.exe native-build --backend llvm` on `p5_04_large_workload.spl`):**
  - `off` (`direct`, `nodestore-off`): `wall_ms=270150`, root `PeakWorkingSet64=302129152` B (288.1 MiB), tree peak `WorkingSetSize=895180800` B (853.7 MiB, `tree_max_procs=19`), worker peak commit `555152 kB`, built exe `233984` B -> `p5_04_large_workload checksum=12271`, rc 0.
  - `on` (`SIMPLE_NODE_ATTR=s_val=column`, `nodestore-on`): `wall_ms=267770`, root `PeakWorkingSet64=302870528` B (288.8 MiB), tree peak `WorkingSetSize=812072960` B (774.4 MiB, `tree_max_procs=17`), worker peak commit `519340 kB`, built exe `233984` B -> `p5_04_large_workload checksum=12271`, rc 0.
- **S2 (MIR shard-worker RSS):** Linux `/proc/<pid>/status` `VmRSS` shard-worker numbers remain **Linux-host-only (`review-only from Windows`)**; harness `check-process-tree-rss.shs` written 2026-12-03, Linux run pending, no measurement claimed; Windows records `PeakWorkingSet64` and `Win32_Process` tree peak `WorkingSetSize` above.
- **S3 & P5 (Cranelift native `container_s123_p5_probe.exe`, build `wall_ms=1160075`, `root_peak_ws_bytes=681889792`, `tree_peak_ws_bytes=681889792`):**
  - All 4 frozen fixtures (274,399 baseline HIR codec + MIR dump bytes; `hir_module_decode` round-trip verified) are **byte-identical (`cmp -s`)** across all 6 active switches: `off` (`root_peak_ws=140,025,856` B, 641 ms), `s_val_column` (`140,468,224` B, 822 ms), `s_val_sparse_hash` (`140,222,464` B, 616 ms), `col_linear` (`140,341,248` B, 641 ms), `s_val_col_linear` (`140,263,424` B, 675 ms), `s_val_hash_linear` (`140,328,960` B, 644 ms).
  - Diagnostic `P5_I64_ATTR_PROBE`: `extra=sparse_hash,op=sparse_hash` fails `expr_attr_i64_round_trips` on the Cranelift native build (`rc=8`, `fails=8`, `stderr_fallback=1`) and stays fail-closed on `direct` (`AttributeStoreV1<i64>` bug `native_erased_generic_optional_return_2026-11-15`), while `AttributeStoreV1<text>` (`s_val`) activates natively.
  - Full tables in `doc/05_design/compiler/data/node_tree_storage.md` §1.4.
