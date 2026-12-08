# An import that exists nowhere, called off the executed path, exits 0

- **Filed:** 2026-08-17 (measured 2026-08-18)
- **Lane:** USEWARN
- **Status:** OPEN — guard landed KNOWN-RED, policy change filed as a recommendation
- **Guard:** `scripts/check/check-undefined-import-run-exit-code.shs`
- **Component:** Rust SEED (`bin/simple` prints its own bootstrap-seed warning)

## The defect

`src/lib/gc_async_mut/gpu/engine2d/engine.spl:41` imported five functions that
existed nowhere in the tree and called all five (lines 1229/1234/1239/1244/1249).
The seed printed `[use-warning]` lines and **exited rc=0**. Any "it parses / it
runs" verification therefore passed over code that could not possibly work; the
real symptom appeared much later as `[jit-fallback] unresolved external symbol
... whole module dropped`. That instance is fixed. The exit-code hole is not.

## Minimal reproducer (verbatim, rc read directly — never through a pipe)

Binary: `bin/release/x86_64-unknown-linux-gnu/simple`, 59,620,392 bytes,
mtime 2026-08-18 01:08:42 UTC. (The symlink target was replaced mid-session by
another lane; an earlier build behaved differently — see "Two shapes" below.)

```
use std.common.use_warning_probe.{uw_probe_zzz_absent}

fn never_called() -> i64:
    return uw_probe_zzz_absent(1)

fn main():
    print("REACHED")
```

```
$ bin/simple run repro2.spl >o 2>e ; rc=$? ; echo "RC=$rc"
RC=0
stdout: REACHED
stderr: [jit-fallback] unresolved external symbol 'uw_probe_zzz_absent': whole
        module dropped to the interpreter (expect ~100-1000x slowdown). ...
        [INFO] JIT compilation failed, falling back to interpreter: Cranelift
        JIT compile: Module error: unresolved external symbol ... would
        NULL-jump in JIT; deferring to interpreter
        [use-warning] 'uw_probe_zzz_absent' is named in `use
        std.common.use_warning_probe.{...}` but module '.../use_warning_probe.spl'
        does not provide it (imported from repro2.spl)
```

### Two shapes, and only one of them is fail-closed

Moving the identical call ONTO the executed path (into `main`) makes the same
binary add `error[E1002]: function \`uw_probe_zzz_absent\` not found` and exit
**1**. So an import that resolves to nothing is fatal only when execution
happens to reach it. The engine.spl shape — calls inside functions the entry
point never runs — is exactly the shape that stays silent. This is why "the file
runs and exits 0" proves nothing about the rest of the module.

## Where the downgrade happens

`src/compiler_rust/compiler/src/interpreter_module/module_loader.rs:493`
— `fn warn_unprovided_use_names(...)`. Its only effect is the `eprintln!` at
**line 518**. It accumulates no error, returns nothing, and no caller can
observe that it found anything.

**Incidental, not deliberate.** The two early `return`s that carry comments
("opaque surface — not checkable" at :503, "not a `{...}` group import" at :507)
explain skipping the *check*. Nothing anywhere explains why a positive finding
should be non-fatal. There is no policy comment, no flag, no severity level.

## Why the existing guards do not cover it

| guard | why it misses this |
|---|---|
| `check-use-warning-oracle-deployed.shs` | proves the oracle still *speaks*; asserts nothing about exit codes |
| `check-error-line-with-zero-exit.shs` | matches `^[[:space:]]*error:`. The diagnostic here is `error[E1002]:` — a bracket at exactly the position that regex tests. Correct for its own shape; this is a second shape. And in the RED case above no `error` line is printed at all |
| `check-jit-unresolved-symbol-guard.shs` | unresolved *local variables* on the JIT lane, not `use`-imported names |

## Blast radius — UPPER BOUND, not a defect count

Not re-derived; `doc/08_tracking/bug/undeclared_imported_symbols_census.md`
already measures it rigorously: **1,226 deduped entries, 766 distinct undeclared
names, across 380 importing files** (§3), with a sampled false-positive rate of
**0/40 (0%)** for "declared nowhere" and a non-defect rate of **1/40 (2.5%)**
(one intentional tool-qualification negative fixture) (§5). Its predicate is
self-limiting against wildcard re-exports, `__init__.spl` aggregation, aliases
and package barrels, because a name provided by any of those is declared
*somewhere* and is filtered out.

Independent re-verification by this lane, 2026-08-18: 10 entries sampled from
Appendix A.1 (LIVE-AND-BROKEN, `src/`) re-checked with an anchored
declaration-shaped `/usr/bin/grep -rE` over all owned `.spl` **plus** a string
search over `src/compiler_rust/**` and `src/runtime/**` `.rs` for builtin
registration: **10/10 still have zero declarations and zero Rust registrations**
(`t32_cli_main`, `DASHBOARD_TABLE_DIR`, `count_nonempty`, `itos`,
`load_table_named`, `sum_int`, `today_date`, `write_table`,
`DASHBOARD_CACHE_PATH`, `load_table`). FP rate on this sample: 0/10. The census
stands.

**Labelled upper bound: <= 380 owned files can currently import a name that
exists nowhere and still exit 0** when the call sites are off the executed path.
That is a ceiling on exposure, not a count of confirmed silent-green runs.

## What was implemented vs filed

**Implemented** — `scripts/check/check-undefined-import-run-exit-code.shs`,
repo verdict convention (verdict LAST on stdout, `PASS — <n> ... checked` with
n > 0, FAIL 1, ERROR 2, zero-things-checked is ERROR). Three fixtures from one
run: a CONTROL that must run and exit 0 (a dead harness yields ERROR, never
PASS), the on-path undefined call (currently GREEN, rc=1), and the off-path
undefined call (currently **RED**, rc=0). Fatal `--selftest` with four stub
binaries in both directions — fail-open stub must FAIL, its exit-code MUTATION
must PASS, a SIGSEGV stub must FAIL, a broken-control stub must ERROR.
Current verdict on this host:
`FAIL — 3 fixture(s) checked ..., defect(s): unreached-undefined-import-exits-0`.

**Filed, not implemented** — making an unprovided `use` name a hard error at
`module_loader.rs:493`. With <= 380 owned files exposed, flipping the severity
would turn an unknown but large number of currently-green lanes red in one step,
inside the Rust seed, which cannot be validated without a rebuild this lane is
forbidden to do. The staged path is: keep the guard red, drive the census
backlog down, then flip severity. A cheaper intermediate that needs no census
work is to reuse the existing `SIMPLE_JIT_STRICT=1` escalation the jit-fallback
line already advertises, and make the off-path case honour it.


## 2026-11-13 triage (lane p3-io, work/p3-io-20261113)

Still OPEN, unchanged. The fail-open downgrade lives in the Rust seed
(`src/compiler_rust/compiler/src/interpreter_module/module_loader.rs`,
`warn_unprovided_use_names`), which this lane cannot edit/rebuild; flipping
severity would also red up to ~380 exposed files per the census. Remains a
documented-RED pin guarded by `scripts/check/check-undefined-import-run-exit-code.shs`.
No change in this closure.


---
## 2026-11-13 triage — lane live-p3-l6 (Windows host, seed bin/simple.exe, base f790f7f266e)

Concur with the most recent in-record triage; no fresh reproduction attempted
(record's own grant names another host/lane). No in-lane change; disposition
and owner unchanged.
The fail-open downgrade remains seed-Rust (`warn_unprovided_use_names`); the
guard stays deliberately RED. Routed to the seed-policy lane.


## Addendum 2026-11-28 (lane p3-wb, work/p3-sweep1b-20261128)

**Update.** Off-path repro still exits 0 by default with a `[use-warning]`. With `SIMPLE_STRICT_USE=1` it now fails `semantic: ... does not provide it`, rc=1 (seed `simple-local-20261127l.exe`). Flipping the default is a policy change exposing up to ~380 files and needs a seed rebuild; the guard stays RED by design. OPEN.

---

## Addendum 2026-11-29 (p3-wk, `work/p3-seed-rebuild-20261129`) — STAYS OPEN, default NOT flipped

Per owner decision 2026-11-29 (flip default only if <~30 files fail under `SIMPLE_STRICT_USE=1`):
- `test/01_unit` contains **16,275** `*_spec.spl` files, and `undeclared_imported_symbols_census.md` already documents **380 exposed files / 1,226 deduped entries** across `src/` and `test/` (`use_list_names_never_checked_2026-08-04.md` §5 also observed 409 warned spec files / 636 distinct names in a 2,766-file prefix), well above the ~30-file threshold.
- Spot-check on `C:/dev/lanes/p3-wk-target/release/simple.exe` (`SIMPLE_LIB=C:/dev/lanes/p3-wk/src`, `SIMPLE_STRICT_USE=1`):
  - `test/01_unit/lib/crypto/chacha20_spec.spl`: 12/12 passed with 0 strict-use errors (both default `run` and `SIMPLE_EXECUTION_MODE=interpret`).
  - `src/app/cli/main.spl` (`--help`, `interpret`): 0 `does not provide it` errors (`rc=1` from CLI arg path); `src/app/cli/bootstrap_main.spl` under `SIMPLE_EXECUTION_MODE=interpret` hung >40m loading the full compiler graph (killed).
- **Decision:** Keep default warn-only (`SIMPLE_STRICT_USE=1` opt-in); guard `scripts/check/check-undefined-import-run-exit-code.shs` stays deliberately RED until the >30-file backlog is cleared. Remains OPEN.

---

## Addendum 2026-11-30 (p3-y3, `work/p3-y3-20261130`) — census re-run; default NOT flipped

**Method.** The denominator is the file list from Appendix A and B of
`undeclared_imported_symbols_census.md`. It lists 379 paths. After mapping `test/unit` to
`test/01_unit` and `test/integration` to `test/02_integration`, 293 of them still exist; 86 are
gone. Each file was loaded one at a time with
`SIMPLE_LIB=<lane>/src SIMPLE_EXECUTION_MODE=interpret SIMPLE_TIMEOUT_SECONDS=0 timeout 60 C:/dev/keep/seeds/simple-local-20261127l.exe run <file>`
from the lane root, and the `[use-warning]` lines were collected. Warn mode reports only the FIRST unprovided name
per `use` statement (probe: `use m.{real, bogus_a, bogus_b}` gives 1 warning), so the pair count
below counts `use` statements with at least one bad name, a lower bound on names. A file breaks
under `SIMPLE_STRICT_USE=1` exactly when it has at least one warning. Each warning is counted against its `imported from` file, not against
the file that was run.

**Before.** 64 of the 293 runs warned. Those warnings name **68 importer files** (67 distinct
files, because `common/parser/parser.spl` also appears as `Parser.spl` on this case-insensitive
host) and 80 (name, module) pairs. The count is a lower bound for two reasons:
- 17 runs hit the 60 s timeout, and 14 of those had produced no warning yet.
- A hard module-resolution error stops the load at the first bad `use`.

**Fixed in this lane (12 importer files, 13 census entries).** Each fix is one of two kinds:
re-export a name the backing module already defines, or delete an import nothing references.
- Facades missing a re-export:
  - `nogc_async_mut/io_runtime.spl`: `dir_list_or_empty`. This fixes `nogc_async_mut/fs/flat.spl`.
  - `nogc_async_mut/tmux/mod.spl`: the 12 `tmux_*_checked` functions. This fixes `app/web_dashboard/tmux_api.spl`.
  - `nogc_async_mut/io/metal_sffi.spl` and `gc_async_mut/io/metal_sffi.spl`: `metal_sffi_load_library_bytes`. This fixes `gc_async_mut/crypto_accel/metal_session.spl`.
- Stale names pointed at the real ones:
  - `compiler/80.driver/__init__.spl`: re-exports `smf_u32_to_bytes` and `smf_u64_to_bytes`.
  - `lib/common/parser/parser.spl`: `Module` becomes `PureAstModule`.
  - `test/01_unit/compiler/mdsoc/pipeline_integration_spec.spl`: `BootLogger` now comes from `compiler.common`.
- Dead imports deleted:
  - `Pipeline__new` and `Pipeline__of` in four `immut/{combinators,integration}_spec.spl`.
  - `proton_non_wine_runtime_evidence_new` in `proton_real_exec_spec.spl`.
  - `AckProgram` in `os/shell/awk_spec.spl`.
- Verification:
  - All 12 files re-run with 0 `[use-warning]`.
  - Under `SIMPLE_STRICT_USE=1`, `test` gives:
    - `lib/common/immut/combinators_spec` 60/60 and `integration_spec` 20/20.
    - `lib/immut/combinators_spec` 60/60 and `integration_spec` 20/20.
    - `proton_real_exec_spec` 11/11.
    - `awk_spec` 35/35.
  - `pipeline_integration_spec` gives `13 total, 13 passed, 0 failed` but `outcome=ERROR` (declared>=34, executed=13): a later `use` hits `Cannot resolve module: compiler.mdsoc.feature.cache.cache_port`. That is a separate missing-module defect, not a use-list name.

**After: 55 importer files remain**, so the default is **not** flipped. Most of the rest are
names that are referenced but declared nowhere: API drift such as `capability_policy_spec` and
`proton_runtime_subsystems_spec`, missing `*_remote_main` entries in `hosted_apps`, missing
`current_executable_path`/`monotonic_clock_identity`, and diverged JS-engine copies. Fixing these
needs real implementation or spec rewrites, not a repoint. CSS and browser specs are postponed by
lane policy. Two tracked stale probes (`test/01_unit/os/__tmp_adapter_probe{,_spec}.spl`)
account for 2 of the 55; deleting them is an owner call. Caveat: the stdlib facade fixes landed
while the census was running, so importers that load after `flat.spl`, `tmux` or `metal` may be
slightly under-counted in the before figure.

Floor note: 4 of the 55 are deliberate misuse fixtures (`test/fixtures/concurrency_api_misuse/*`,
which import `thread_spawn2` and similar names on purpose). They need an explicit exemption, or the
census can never reach 0. The six `test/feature/usage/llvm_backend*_spec.spl` files all import
`LlvmIRBuilder__create` and `MirToLlvm` from `compiler.backend.llvm_ir_builder`, which has drifted
(`MirToLlvm` now lives in `70.backend/backend/_MirToLlvm/`). One spec-API repair would clear all six.

---

## Addendum 2026-12-01 (p3-v1, `work/p3-v1-20261201`): census 55 -> 31, default NOT flipped

**Method.** Same loader and seed as p3-y3 (`simple-local-20261127l.exe`, interpret `run`, 120 s
per file, warnings attributed to their `imported from` file). The denominator is the 55 importer
files left by p3-y3. Warn mode reports only the first bad name in each `use`, so every touched
group was checked name by name against its target module.

**Cleared: 24 importer files.**
- **llvm_backend\* drift (6 specs).** `LlvmIRBuilder__create` and `MirToLlvm__create` were never
  exported. The specs now call the static `LlvmIRBuilder.create` and `MirToLlvm.create`, and
  import `MirToLlvm` from `compiler.backend.mir_to_llvm` and `LlvmPass`/`passes_for_level` from
  `compiler.backend.llvm_passes`. `nil` became `None`.
  - Verified: all 6 give `outcome=OK` under `SIMPLE_STRICT_USE=1`.
  - Caveat: the example bodies are gated on `test_env_llvm_available()` and were skipped on
    this host, so the rewritten call sites did not execute.
- **Repointed to the module that defines the name:**
  - `CNvmeBlockAdapter` -> `os.services.vfs.c_nvme_block_adapter`
  - `g_c_adapter` -> `os.services.vfs.vfs_boot_state` (`boot_fs`)
  - `FsOp` -> `lib.common.win_fs.fs_encoder`
  - `ModulePath` -> `compiler.module_resolver.types`
  - `text_to_bytes` -> `common.text_bytes`
  - `ProjectDetector` -> `tooling.core.project_detector`
  - `run_llm_dashboard` -> `app.cli._CliMain.args_and_os_commands` (made `pub`; `app.cli.main` already re-exports it)
  - `test_db_validation` -> the `app.test_runner_new` owner modules
  - x86_64 console `serial_println` -> `serial_writeln` (same write-plus-newline)
  - `engine2d_font_owner_current` -> `engine2d_font_owner_has`, its replacement in 35197198ca9
- **Unused names deleted:**
  - `ProcessId` (`os/desktop/shell`)
  - `ProjectContext` (tooling `discovery`)
  - `before_all` (`backend_screenshot_compare_spec`)
  - 4 never-provided names in `qemu_runner_spec`
  - 8 unused `process_*` names (`nogc_sync_mut` JS `interpreter_native`)
- **Restored:** `ArmSimdGate`/`RiscvSimdGate` and their 6 functions in `x86_64_simd.spl`. They were
  dropped by fa47be65946 while `simd_parity_spec` still tests them.
- **Missing implementation:** `test_db_migrate` and `test_db_perf` called `test_database_load`,
  which never existed. They now use the `TestDatabase.load()` Result and `db.tests.len()`.
- **Already clean at tip, no edit:** `syscall_dispatch_spec` (`expect_eq` no longer imported).

**Remaining: 31 importer files.** None has a same-semantics name to repoint to.
- **Misuse fixtures (4), `test/fixtures/concurrency_api_misuse/*number_suffix_alias*`.** These are
  never loaded. Their consumer `concurrency_api_misuse_spec` runs `simple check`, a text lint
  (`app/check/concurrency_lint.spl`), and expects `E-PAR-002`. The loader has no per-file allow
  marker; the only baseline it has is the private-import one. A strict-mode load error is the
  correct result for these files, so they should be excluded from the census denominator, not
  exempted in the loader. No code change.
- **Owner call (3):**
  - `test/01_unit/os/__tmp_adapter_probe{,_spec}.spl` are stale probes.
  - `test/fixtures/native_mir_local_projection/main.spl` is an orphan fixture. Nothing runs it,
    and its `mir_function_local_type` was reverted in ed26f0f0159.
- **CSS/browser, postponed by lane policy (6):**
  - `css_spec` (`expand_flex_flow`)
  - `text_metrics_spec` (`browser_serif_font_candidates`)
  - `navigator_api_spec`
  - `animations_wpt_spec` and `wpt_scorecard_spec` (`interpolate_keyframes`)
  - `os/hosted/hosted_entry` (`apply_host_wm_css_theme_override`)
- **Removed or rewound implementation (7):**
  - `hosted_apps/{file_manager,hello_world}_client`: `*_remote_main` was deleted with the old app
    files in 4cf561567fe.
  - `os/services/audio/audio_service`: `hda_controller.spl` was rewound by the stale snapshot
    e274cd33719 (`hda_output_stream_id_at`, `hda_ack_irq_at`, `hda_stop_stream_at` and the MMIO
    controller), so the restore needs an x86 HDA review.
  - `property_tree_spec`: `PropertyTrees` was removed in 2cca0bc59c4 and the node shapes changed.
  - `proton_runtime_subsystems_spec` and `proton_session_spec`: the API was removed in
    2cca0bc59c4.
  - `test_result_wrapper_authored_count_spec`: `count_authored_examples` and the
    authored/executed guard were removed in e6fa51c872e. Restoring the guard would panic on
    env-gated specs, so this needs an owner decision: delete the spec or redesign the guard.
- **TLS hybrid (2), `x25519mlkem768_{web_browser_integration,acceleration}_spec`:**
  `GROUP_X25519_MLKEM768` and `build_client_hello_bytes_with_x25519_mlkem768` were removed from
  `os/tls13/handshake13.spl` by the release transplant 88aac2ffe28, so a crypto-owner restore is
  needed.
- **No definition in the provider's history (9):**
  - `app/dev/shb_emit` (`parse_extract_write_shb`)
  - `os/compositor/qemu_capture` (`qemu_render_ack_write_line`)
  - `platform_measurement_observer` (`current_executable_path`, `monotonic_clock_identity`)
  - `gc_async_mut` JS `interpreter_native` (`process_nextTick`, `_simple_fetch_*`: diverged copy
    of the `nogc_sync_mut` engine)
  - `capability_policy_spec`: the string-capability API (`default_deny_policy`,
    `grant_capability`, ...) does not match `common.ui.capability_policy`.
  - `t32_types_spec` (`T32_ERR_*`, `t32_error_message`, `T32_STATE_*`)
  - `helpers_text_cache_spec` (`TextBlitCache`)
  - `k26_soc_top_vexriscv_spec` (`generate_k26_soc_top_vexriscv`)
  - `shell_script_spec` (`ShellExpander`)

Lower bound: `backend_screenshot_compare_spec` timed out at 120 s in the census. Its strict `test`
run is listed in the verification log line of the shard.


## 2026-12-08 — ARM64 Linux P3 audit (a3-6)

- Ran `UIEC_BIN=/home/yoon/dev/simple/bin/local/simple sh scripts/check/check-undefined-import-run-exit-code.shs`: `uw_probe_zzz_absent` (executed and off-path) exits `1`, while `zzz_absent_facade` (`export use` re-export) still exits `0` (`FAIL — 5 fixture(s) checked, defect(s): facade-reexport-undefined-exits-0`).
- Source at HEAD (`src/compiler_rust/compiler/src/interpreter_module/module_loader.rs:1295-1314`) still gates `strict_use_enabled()` behind `SIMPLE_STRICT_USE=1`. Stays `open`.
