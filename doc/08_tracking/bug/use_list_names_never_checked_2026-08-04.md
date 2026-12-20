# The braced name list in a `use` declaration was never checked
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

**Status:** PARTIALLY FIXED — reporting landed, narrowing deliberately deferred
**Filed:** 2026-08-04
**Measured at:** `8ce9fe53a047d6c9fe95c6b1b7cc28095f6cfea0` (pristine detached worktree,
`/dev/shm/lane_uselist_20260804/wt`)
**Instrument:** the compiler itself — a check added to the interpreter module loader,
built from this worktree. Not a static scanner.

## 1. Where the name list was dropped

Two engines, two different drop sites. Only the first one runs today.

### 1a. Rust seed (the engine that actually executes specs)

`src/compiler_rust/compiler/src/interpreter_module/module_loader.rs:829-835`:

```rust
let requested_names = requested_group_import_names(use_stmt);
// Selective filtering in the interpreter loader is too aggressive for real
// modules: exported entrypoints often depend on private helper functions and
// internal imports whose names do not match the requested export list. Keep
// the full module so runtime evaluation remains correct.
// Move instead of clone — `module` is not used after this point.
let mut filtered_items: Vec<Node> = module.items;
```

The variable is named `filtered_items` and nothing is filtered. `requested_names` survives
only as an input to the `__init__.spl` sibling-preload heuristic further down; it never
reaches registration and is never compared against what the module provides.

**The filter that would have used it is dead code.** `should_keep_selective_export`
(`module_loader.rs:358`) has **no production call site**. Its only references are at
lines 1114 and 1670+, both inside `#[cfg(test)] mod tests` (which begins at line 1109).
Nine unit tests exercise a function that never runs — the tests are green and the
behaviour they describe has never shipped.

### 1b. Pure-Simple self-hosted compiler (canonical tool, not currently deployed)

`src/compiler/10.frontend/core/interpreter/module_loader_core.spl:409`, `load_module_selective`.
Here the list IS consulted, but only as a fast-path heuristic:

```
    var all_available = true
    for name in imported_names:
        if func_table_lookup(name) < 0:
            all_available = false
            break
    if all_available and imported_names.len() > 0:
        module_mark_loaded(module_name, "", imported_names)
        return 1

    # Full load
    val load_ok = load_module(module_name, current_file)
```

`load_module` calls `register_module_functions()`, which registers the module's **whole**
surface. So the braced list answers only "are these names already registered by somebody?"
— never "does THIS module provide them?". A name absent from the module produces no
diagnostic on either branch.

Note the fast path is itself a hazard: if every braced name happens to already be in the
global function table — registered by a *different* module — the named module is marked
loaded and **never read from disk**.

### Correction to the original framing

The lane report said "the `{...}` list is never consulted". More precisely: in the Rust
seed it is consulted for an unrelated purpose and never for admission; in the pure-Simple
loader it is consulted as a presence heuristic and never for admission. In neither engine
is it ever compared against the resolved module's actual surface. The observable
consequence is exactly as described.

## 2. Minimal reproduction (independent of the chacha20 lane)

`probe_mod.spl` defines `real_one` and `also_real`. `probe_bad.spl`:

```
use probe_mod.{real_one, totally_bogus_name}

fn main():
    print("bad-arm result=" + (real_one() + 1).to_text())
```

Before this change, verbatim: `bad-arm result=42`, exit 0, **no diagnostic of any kind**.

## 3. What was implemented — reporting, not restricting

`module_loader.rs`, +158 lines, purely additive. For an `ImportTarget::Group` import the
loader now collects the surface the resolved module actually provides and emits
`[use-warning]` for each braced name absent from it.

Surface = exports ∪ module functions ∪ classes ∪ enums (plus their variants and methods)
∪ `locally_defined_names` ∪ explicit `export use x.{A, B}` re-export lists.

Deliberate false-positive guards:

- A module whose surface is genuinely unknowable — it re-exports through `export use x.*`
  or a bare `export use {..}` that pulls from siblings — is **skipped**, not guessed at.
- The surface is recorded per resolved path, so the check also runs on module-cache hits
  where the AST is gone.
- Deduped per (module, name, importer).
- Warning only, never fatal. Silenced by `SIMPLE_NO_DEPRECATED_WARNINGS`, the same switch
  the sibling `[gc-warning]` check honours.

### Not fatal, on purpose

The repo already treats an unresolved `use` as a warning, so an exit-status oracle here is
fail-open either way. Making this fatal in the same change would convert a silent hazard
into a mass build break with no migration path.

### Deliberately NOT changed: what gets registered

Restricting the registered surface to the braced list is the correct eventual fix. It is
not done here, and this lane does **not** claim it is safe. It would change symbol
resolution repo-wide, and this repo has documented bare-name-collision and last-wins
registry behaviour. It needs its own lane with a full before/after resolution census.

Note that narrowing is *harder* than it looks for a second reason: the in-tree comment at
`module_loader.rs:830` records that a previous attempt at selective filtering was reverted
because "exported entrypoints often depend on private helper functions". Any narrowing
must therefore separate *what a module registers for its own evaluation* from *what an
importer may name* — those are currently the same set.

## 4. Sabotage verification (both arms required)

Run against the built binary, `SIMPLE_EXECUTION_MODE=interpret`.

**Arm A — braced name the module genuinely lacks. Must fire, naming the symbol:**

```
[use-warning] 'totally_bogus_name' is named in `use probe_mod.{...}` but module
'/.../probe_mod.spl' does not provide it (imported from /.../probe_bad.spl)
bad-arm result=42
```

Fires, names the symbol, and the program still runs — confirming non-fatal.

**Arm B — every braced name the module genuinely has. Must be silent:**

```
good-arm result=42
```

`grep -c '^\[use-warning\]'` = **0**. A check that fired here would be worthless.

**Arm C — the original subject, unmodified `chacha20_spec.spl`:**

```
[use-warning] 'chacha20_keystream' is named in `use std.crypto.chacha20.{...}` but module
'/.../src/std/common/crypto/chacha20.spl' does not provide it (imported from
test/01_unit/lib/crypto/chacha20_spec.spl)
```

Confirmed true positive: `chacha20.spl` defines `chacha20_block` and `chacha20_encrypt`;
`fn chacha20_keystream` is defined **nowhere in `src/`**. The spec reports
`Results: 12 total, 12 passed, 0 failed` regardless.

## 4a. The sharpest form of the defect: braces downgrade a hard error to nothing

The single-symbol import form is, and always was, **enforced**. Only the braced form was not.
Same module, same missing symbol, same binary:

```
$ simple run probe_single.spl     # use probe_mod.totally_bogus_name
error: runtime: Module "probe_mod" does not export 'totally_bogus_name'
                                                    # program does not run

$ simple run probe_braced.spl     # use probe_mod.{totally_bogus_name}
braced-arm ran                                      # before this change: silent
```

Adding one pair of braces turned a hard error into no diagnostic at all. The enforcement
lives in `load_and_merge_module`'s `import_item_name` branch, which is populated for
`ImportTarget::Single`/`Aliased` and left `None` for `ImportTarget::Group` — so the group
form skipped the only check that existed.

## 5. Compiler-measured count vs the static census

**Instrument.** Each spec is loaded with `SIMPLE_EXECUTION_MODE=interpret simple run <spec>`
and the `[use-warning]` lines are collected. Loading is enough — module resolution happens
at `use` evaluation, before any test body executes — which is ~200x cheaper than a test run
and, crucially, excludes the test runner's own imports (running via `simple test` adds 7
warnings from the runner's own `std.test_runner.*` modules to every single file).

**Coverage.** 2,766 of 18,905 spec paths (14.6%): a 2,352-file alphabetical prefix plus two
sets with clean denominators — the **264** census-implicated files that still exist, and a
**150**-file random control drawn from the files the census called clean.

| | measured |
|---|---|
| distinct names warned | **636** |
| distinct (name, module) pairs | 615 |
| distinct spec files warned | 409 |
| — of the 636: declared **nowhere** in owned `src/` | **542** |
| — of the 636: declared in `src/` but **not in the module named** | **94** |

### What the disagreement with 1,003 means

The two instruments are **not measuring the same predicate**, so neither number corrects the
other.

- The census asks: *is this name declared anywhere in owned `src/`+`test/`?* → 1,003 names.
- This check asks: *does the module the `use` line actually names provide it?* → 636 names.

These overlap but neither contains the other:

1. **542 of my 636 are the census's class**, found from 14.6% of the corpus. Scaled against
   coverage that is consistent with — not smaller than — the census's 1,003 over the whole
   corpus. The instruments agree in direction; there is no contradiction to resolve.
2. **94 names are a class the census structurally cannot see.** They *are* declared in
   `src/` — just not in the module the `use` line names. A repo-wide "is it declared
   anywhere" predicate scores these as healthy. They are real defects: the `use` line
   misidentifies where the symbol comes from, and only worked because registration is
   whole-module. Example from the spot check: `allow_all_policy` is declared in
   `src/app/llm_caret/tools.spl`, not in the module it is imported from.
3. **The 636 is a hard lower bound.** 239 of the 264 flagged files exit non-zero, most on a
   `semantic` error, and an unresolved *module* is a hard error that **aborts the load** —
   so every `use` line after the first bad one in those files was never evaluated and could
   not be checked. The count is truncated by an unknown amount.
4. **The census's clean set is not clean.** Of the 150 control files the census did not
   flag, **16 still warned, contributing 35 distinct names**. This is point 2 showing up as
   a measured false-negative rate in the census, not a defect in it — it is the direct
   consequence of the repo-wide predicate.

**Conclusion:** the census's 1,003 and this check's 636 are both real and both partial. The
compiler-side check is authoritative for *"does the named module provide this?"*, which is
the question a reader of a `use` line is actually asking; the census remains the better
instrument for *"does this symbol exist at all?"*. Neither should be quoted as the total.

### Reproducing

```sh
SIMPLE_EXECUTION_MODE=interpret SIMPLE_TIMEOUT_SECONDS=0 \
  simple run <spec> 2>&1 | grep '^\[use-warning\]'
```

`SIMPLE_TIMEOUT_SECONDS=0` is required: a bare directory-mode `simple test` run is killed by
`kill_simple_monitor` at 60s CPU and exits **143** having produced only the runner's own
startup warnings — which reads exactly like a clean corpus.

## 6. Follow-ups this lane deliberately did not do

1. **Narrow the registered surface to the braced list.** Section 3. Needs its own lane.
2. **Pure-Simple parity — `module_loader_core.spl:409`.** Not implemented here, and the
   reason is itself a finding: the obvious implementation (mirror
   `check_gc_family_boundary`, push to `eval_warnings`) would be **invisible**.
   `eval_get_warnings()` is exported from `eval.spl:208` and `__init__.spl:15` and has
   **no consumer anywhere in `src/`** — `eval_warnings` is a write-only sink, so the
   existing `[gc-warning]` messages pushed into it are already unreachable except under
   `SIMPLE_COMPILER_TRACE=1`. Shipping a second check into a dead sink would have been
   vacuous. Fix the sink first, then add the check.
3. **Delete or wire up `should_keep_selective_export`.** It is dead production code with
   nine live tests. Either is defensible; leaving both is not.
4. **The `load_module_selective` fast path** (`module_loader_core.spl:417-426`) can mark a
   module loaded without reading it, when the braced names collide with names another
   module already registered. Untested and unmeasured.



---

## Lane disposition 2026-11-13 (p3-misc-b)

reporting landed, narrowing deliberately deferred per in-file status. Owner: frontend diagnostics lane.

## Addendum 2026-11-28 (lane p3-wb, work/p3-sweep1b-20261128)

**Update.** Tip `module_loader.rs` now has `check_unprovided_use_names` with an opt-in hard error: `SIMPLE_STRICT_USE=1` makes an unprovided braced name fatal (verified rc=1 on seed `simple-local-20261127l.exe`). Default stays warn-only until the tree-wide census is empty. Registered-surface narrowing and pure-Simple loader parity remain OPEN.

---

## Addendum 2026-11-29 (p3-wk, `work/p3-seed-rebuild-20261129`) — STAYS OPEN, default NOT flipped

Per owner decision 2026-11-29 (flip default only if <~30 files fail under `SIMPLE_STRICT_USE=1`):
- `test/01_unit` has **16,275** `*_spec.spl` files (`find test/01_unit -name "*_spec.spl" | wc -l`).
- Existing tree-wide censuses already exceed the ~30-file threshold by an order of magnitude: `undeclared_imported_symbols_census.md` records **1,226 deduped entries / 766 distinct undeclared names across 380 files** (src/ + test/), and §5 of this document measured **636 distinct warned names across 409 spec files** over a 2,766-file prefix.
- Spot-check on `C:/dev/lanes/p3-wk-target/release/simple.exe` (`SIMPLE_LIB=C:/dev/lanes/p3-wk/src`, `SIMPLE_STRICT_USE=1`):
  - `test/01_unit/lib/crypto/chacha20_spec.spl`: 0 strict-use errors, 12/12 passed (default `run` and `SIMPLE_EXECUTION_MODE=interpret`).
  - `src/app/cli/main.spl` (`--help`, `interpret`): 0 `does not provide it` errors (`rc=1` from CLI arg path); `src/app/cli/bootstrap_main.spl` under `SIMPLE_EXECUTION_MODE=interpret` hung >40m loading the full compiler import graph (killed), making a full 16,275-file + compiler-entrypoint interpreter census intractable on Windows here.
- **Decision:** Keep default warn-only (`SIMPLE_STRICT_USE=1` remains opt-in); do not flip default until the >30-file backlog is burned down. Remains OPEN.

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

- Source-verified `src/compiler_rust/compiler/src/interpreter_module/module_loader.rs:1295-1314` (`strict_use_enabled()` defaults OFF unless `SIMPLE_STRICT_USE=1`).
- `UIEC_BIN=/home/yoon/dev/simple/bin/local/simple sh scripts/check/check-undefined-import-run-exit-code.shs`: `FAIL — 5 fixture(s) checked, defect(s): facade-reexport-undefined-exits-0`. Pure-Simple loader parity and 31-file census remain `open`.

## 2026-12-11 — pure-Simple strict-lane parity (`work/rel100-ss6-switch-bugs-20261211`)

The default was not flipped. The pure-Simple loader already had the warn lane,
but it ignored `SIMPLE_STRICT_USE=1`. `module_loader_core.spl` now has
`check_unprovided_use_names(.., strict)`. In strict mode, the first
unprovided braced name becomes the eval error, and `load_module_selective`
returns 0. This matches the seed's `unprovided_use_outcome`.
`use_warning_unprovided_names_spec` has two new examples. They failed before
the change (strict load returned 1) and pass after it (8/8). Registered-surface
narrowing was not attempted, because it needs the full resolution census first.
