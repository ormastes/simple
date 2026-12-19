# The native object cache misses an identical second build it has a valid entry for
## Fix implemented 2026-12-03 (Rust engine) — CLOSED (2026-12-19)

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Status: CLOSED (2026-12-19)
- Found: bootstrap lane BOOT-6, `work/bootstrap-full-4-2026-09-12`
- Severity: performance and, until BOOT-6's publish fix, the trigger for a hard
  build failure — a miss makes the driver recompile, and the recompile then
  collided with the object the first build had published.

## Measured

Two positional `native-build`s of
`scripts/check/cert/redeploy_gate/fixtures/hello_world.spl` sharing one `HOME`,
Stage-2 candidate `67786227817bf45f...`. After the first build the scope
directory holds everything a hit needs:

```
.../native-build/v1/build_cache.sdn                       (entry present, outputs named)
.../native-build/v1/se3b0c44298fc1c149afbf4c8996fb924/
    object.scripts.check.cert.redeploy_gate.fixtures.hello_world.o                  1080 bytes
    object.scripts.check.cert.redeploy_gate.fixtures.hello_world.o.capsule-receipt  1565 bytes
    native-module-witness-shadow-v1.receipt
```

The second build nonetheless reports `cached=0` in its `native_cache` progress
line and recompiles. `SIMPLE_COMPILER_TRACE=1` prints no `[NATIVE] cache hit`
line and no line naming which sub-condition declined, so the reason is
UNMEASURED. A third build behaves identically, so this is deterministic, not a
warm-up artifact.

## Where to look

`src/compiler/80.driver/driver_aot_native_output.spl:1812-1855`. The hit needs,
in order: `source_snapshot_matches and witness_reason == "match"` (else
`cached_outputs` is nil and the whole block is skipped), then `all_in_scope`,
`scoped_outputs.len() == 1`, `outputs_exist`, and
`driver_native_capsule_result_valid_v1(cached_capsule)`.

Note the asymmetry that made this dangerous: the invalidation branch
(`build_cache.remove_entry(cache_source)`) sits INSIDE `if cached_outputs.?:`.
When the miss happens before that — which is what happens here — nothing
invalidates and nothing removes the stale published object either. The driver
therefore never sees the object it is about to collide with; only the backend's
publish site does, which is where BOOT-6 put the fix.

## Not fixed

BOOT-6 fixed the collision (`llvm_backend_tools.spl` now clears a stale
destination before publishing), not the miss. After that fix the second build
succeeds by RECOMPILING; `cached=0` remains. Diagnosing the miss needs a trace
line naming the declining sub-condition, which does not exist today.

## Addendum 2026-11-11 (lane ne16) — BLOCKED, still OPEN

Verdict: BLOCKED (measurement cannot run on this host); stays OPEN.

**What changed since filing (code inspection, verified in tree):**
- The doc's diagnostic prerequisite LANDED: the driver now prints the
  declining sub-condition — `driver_aot_native_output.spl:2437` logs
  `reason={witness_reason}` per declined module, and `:2585` logs
  `cached={n} uncached={n} uncached_modules=[...]`. The hit machinery was
  also reworked around `source_snapshot_matches` + a per-module witness
  (`expected_witness_reason == "ok"` gate at `:2394-2439`).
- Unit coverage for the witness machinery passes on the fresh seed
  (build-commit `46fe8f6b6def`):
  `test/01_unit/compiler/cache_v2/native_module_witness_spec.spl` -> 6/6 PASS
  (interpreter mode).

**What is NOT proven:** whether an identical second positional build now
reports a hit. That requires two real `native-build`s sharing one HOME — and
native-build on this Windows host is a known live defect (hang; never retry a
hung build), so the measurement cannot be taken here. No in-tree check script
automates the identical-second-build scenario (grep of `scripts/check/`).

**Exact grant command (Linux host, pure-Simple release binary):**
```sh
# from repo root, with bin/release/x86_64-unknown-linux-gnu/simple deployed as bin/simple
SIMPLE_COMPILER_TRACE=1 bin/simple native-build \
  scripts/check/cert/redeploy_gate/fixtures/hello_world.spl -o /tmp/nc1/hello
SIMPLE_COMPILER_TRACE=1 bin/simple native-build \
  scripts/check/cert/redeploy_gate/fixtures/hello_world.spl -o /tmp/nc2/hello
# pass: second build prints "[NATIVE] cache hit: ..." and cached>=1;
# fail: cached=0 again — but now the decline reason IS logged, capture it.
```



## Addendum 2026-11-13 (lane work/live-p3-l3-20261113 (worktree lp3-wt, base f790f7f266e = origin/release/1.0.0 tip, seed binary build-commit 46fe8f6b6def))

Still unmeasurable on this Windows host for the pure-Simple driver path: a
positional `native-build` without `SIMPLE_NATIVE_BUILD_RUST=1` routes through
the interpreted worker (the known Windows hang — never retried), and the
identical-second-build scenario this row names is a property of
`driver_aot_native_output.spl`, which the Rust engine does not exercise. The
decline-reason trace lines this row asked for are in tree (verified). Adjacent
evidence from the 2026-11-13 repair of
`check-native-object-cache-invalidation.shs` (see
`native_object_cache_ignores_dependency_interface_change_2026-08-17.md`):
the Rust engine's per-module `InterfaceSliceIndex` key was verified correct in
both directions at this base; the pure-Simple driver's identical-second-build
behaviour remains UNMEASURED. Grant unchanged: Linux host, two positional
native-builds sharing one HOME.

## Triage 2026-11-13 (P3 tools lane)
No code change this lane; the 2026-11-11 (lane ne16) addendum stands — BLOCKED
on this host: the diagnostic prerequisite landed (per-module decline reason is
logged), but the two-real-native-builds measurement cannot run on Windows
(native-build hang class; never retry a hung build). The Linux grant in the
record is the unblock path.


## Measured 2026-12-03 (lane work/native-cache-second-build-20261203, Rust engine)

Base `db894161b67` (origin/release/1.0.0). Seed
`C:/dev/keep/seeds/simple-local-20261203-lazyjit.exe`, Windows host, flags
`SIMPLE_NATIVE_BUILD_RUST=1 native-build --backend cranelift --runtime-bundle
core-c-bootstrap --entry-closure --threads 3`, the same `--cache-dir` for both
builds. This is the **Rust native-build engine** (`native_project/mod.rs`),
not the pure-Simple driver in `driver_aot_native_output.spl`.

Single-module probe (`main.spl` only; the closure is the entry alone, the same
shape as the original `hello_world.spl` fixture):

```
build 1: [native-build] compiled=1 reused=0 failed=0 scope=scope-aded45c7ad2e13a0
build 2: [native-build] compiled=1 reused=0 failed=0 scope=scope-aded45c7ad2e13a0
objects/ after both builds: empty
```

Two-module probe (`main.spl` imports `helper.spl`), fresh cache dir,
`SIMPLE_NATIVE_BUILD_RUST_TRACE=1`:

```
build 1: step 4 dirty set: cached=0 to_compile=2
         [native-build] compiled=2 reused=0 failed=0 scope=scope-aded45c7ad2e13a0
build 2: step 4 global fingerprint: global inputs unchanged (dirty 1/2)
         compile[1]=...\probe2\main.spl
         [native-build] compiled=1 reused=1 failed=0 scope=scope-aded45c7ad2e13a0
```

So the key is stable. The scope, the global fingerprint and the per-module
key are identical across runs, and the non-entry module hits. The miss is the
**entry module**, which is never stored or looked up.
`object_cache_eligible(is_entry, source)` returned `false` for every entry, on
the stale premise "its main->spl_main renaming depends on is_entry". That
premise is already covered, because `is_entry` is hashed into
`object_cache_key`. For a program whose closure is only the entry, every
rebuild recompiles 100% of its modules.

### Fix (Rust engine)

`native_project/mod.rs`: `object_cache_eligible(source)` now admits the entry
module. Only inline-asm modules stay excluded, because their sidecar is not
cached with the object. The entry's object stays separate from a non-entry
build of the same file because `is_entry` is an input of `object_cache_key`.
Its dependency coverage is the same as every other module's: the interface
slice digest and the global fingerprint.
`inject_freestanding_module_global_init` is per-module, so the entry object
does not depend on closure membership.

Regression test:
`object_cache_slice_tests.rs::identical_rebuild_reuses_the_entry_module_and_keys_it_by_role_and_interface`.
It checks three things:
- an identical rebuild is `(compiled, cached) = (0, 2)`;
- the same file built as a non-entry is `(1, 1)` and gets a new object;
- an interface change to a function the entry names gives `(2, 0)`.

Before the fix it failed with `left: (1, 1) right: (0, 2)`. After the fix,
`cargo test -p simple-compiler --lib` with filters
`native_project::object_cache_slice_tests` and
`test_cache_admits_entry` gives 18 passed.

The full `pipeline::native_project` filter gives 386 passed and 3 failed on
this Windows host. The three failures are in code paths this change does not
touch:
- `in_process_coff_globals_match_nm_including_weak_external` (COFF parse);
- `native_import_alias_keeps_owner_across_method_and_free_function_collisions`
  (HIR import resolution);
- `test_stage4_c_runtime_archive_includes_hosted_font_and_sqlite` (C runtime
  archive build).

The deployed seed `simple-local-20261203-lazyjit.exe` still carries the
exclusion. Verification needs a seed rebuild followed by the entry-only probe
twice with one `--cache-dir`. The expected result is `compiled=0 reused=1` on
the second build.

### Pure-Simple driver (`driver_aot_native_output.spl`)

By inspection it has no entry exclusion. The hit decision (`witness_reason ==
"match"`, scope-filtered outputs, capsule receipt) treats the entry like any
module, and the record path (`build_cache.update_entry`) does too. The earlier
"second identical build 0 hits" defect on this path was the
`build_cache.update_entry` checkpoint bug fixed 2026-08-21 (comment beside
that `update_entry`). `native_build_cache_scope_key` folds only stable inputs
(lane, backend, cpu, features, opt, compiler identity, provider, optimizer,
cfg guards). It has per-process fallbacks (`uncacheable-{pid}-{time}`) only
when the compiler identity cannot be established, and the driver prints that
case.

It is still UNMEASURED on this host. Three runs without
`SIMPLE_NATIVE_BUILD_RUST` (seed `simple-local-20261203-lazyjit.exe`) were
rejected by SCV admission before any module reached the cache:
- `hello_world.spl` was rejected because the entry is not under
  `test/`/`src/`/`examples/10_tooling/`;
- a probe outside the checkout was rejected with
  `source-inventory-scope-unsupported`;
- the tracked `examples/10_tooling/arr_repro_tmp.spl` was rejected with
  `git-event-refresh-failed:git-ls-files-failed`, after 466 s
  (`src/app/compiler_entrypoint/inventory_events.spl:509`, cold-init
  `ls-files` over the worktree).

## 2026-12-08 ARM64 Linux verification (A3-V2)

- **Status:** `wait-verify` — `object_cache_eligible` verified in `src/compiler_rust/compiler/src/pipeline/native_project/mod.rs:1830` and `native_module_witness_spec.spl` 10/10 PASS; awaits seed rebuild and two-build `native-build` cache-hit measurement.

## 2026-12-18 Windows MSVC Unit Verification (lane-b-p5)

On `9b08dd1099ab` (`windows_x86_64`, `CC=clang-cl CXX=clang-cl`, `--jobs 2`):
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib --jobs 2 test_cache_admits_entry_and_excludes_inline_asm_objects`: `1 passed; 0 failed` (`0.00s`, `RC=0`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib --jobs 2 native_project::object_cache_slice_tests`: `23 passed; 0 failed` (`2.99s`, `RC=0`).

Status remains `wait-verify` (`verification_pending`) pending live two-build second-run cache-hit measurement and `*_spec.spl` `close_evidence` pair.

## 2026-12-18 Live Rust Seed Two-Build Cache-Hit Probe & Witness Spec (lane-b-p5)

On Phase 1 MinGW Rust seed `simple.exe` (`cb5ad2288056`, sha256 `c843a8b703e797c4af63b286a184b8029b98dd27db87f0fa11c0f51286cdcd9a`, `c8e3a87c2f7d` worktree):
- `scripts/check/cert/redeploy_gate/fixtures/hello_world.spl` (`SIMPLE_NATIVE_BUILD_RUST=1 --backend=cranelift --runtime-bundle=core-c-bootstrap`, shared `--cache-dir`, `22s` total):
  - Build 1: `[native-build] compiled=1 reused=0 failed=0 scope=scope-bc498c137d0cf5b8` (`Build complete: 1 compiled, 0 cached, 0 failed`, `RC=0`)
  - Build 2: `[native-build] compiled=0 reused=1 failed=0 scope=scope-bc498c137d0cf5b8` (`Build complete: 0 compiled, 1 cached, 0 failed`, `RC=0`)
- `test/01_unit/compiler/cache_v2/native_module_witness_spec.spl`: `10/10 PASS` (`8.14s`, `RC=0`)

Status remains `wait-verify` (`verification_pending`) pending pure-Simple Stage 4 two-build measurement and `*_spec.spl` `close_evidence` pair.

## 2026-12-18 qsw-w3 Windows x86_64 Verification

- Source `73f0988046b5c4aefeb3a17ef86b062f875af4df` (rebased onto `4dfa6b982382`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib --jobs 2 test_cache_admits_entry_and_excludes_inline_asm_objects`: `1 passed; 0 failed` (`exit 0`).
- `cargo test --manifest-path src/compiler_rust/Cargo.toml -p simple-compiler --lib --jobs 2 native_project::object_cache_slice_tests`: `23 passed; 0 failed` (`exit 0`).
- `test/01_unit/compiler/cache_v2/native_module_witness_spec.spl`: `10 total, 10 passed, 0 failed` (`exit 0`) on tip Rust seed (`f42cbb8e6bfcac00`).
- Live two-build Rust-engine probe (`SIMPLE_NATIVE_BUILD_RUST=1 --backend=cranelift --runtime-bundle=core-c-bootstrap` on `scripts/check/cert/redeploy_gate/fixtures/hello_world.spl`): Build 1 `1 compiled, 0 cached, 0 failed` (`exit 0`), Build 2 `0 compiled, 1 cached, 0 failed` (`exit 0`).
- Kept `verification_pending` per `blk_w3_stage4_two_build_cache`.

## 2026-12-18 Stage 2 Pure-Simple Native Probe (`eb23c84220bd`, `89ca5073...`)

- Executed two identical `native-build` runs with `stage2-admitted\simple.exe` (`89ca5073a1412f25160a0f601556dece19af9759d07a6759168deb3491410525`) on `test/04_smoke/text_chars_upper_native.spl` with identical `--cache-dir` and `--output`: both builds exited `0` (`ABC`, `CTRL_FOUND`, `TEXT_ITER_OK`, `RUN2=0`) and reported `[file-worker] direct-fast-path route=direct-in-process dirty=1/1; inline cutoff active`.
- Kept `verification_pending` pending multi-module Stage 4 cache-hit probe and `*_spec.spl` `close_evidence` pair.

## 2026-12-19 Windows x86_64 Wave 8 Stage 2 Multi-Module Closure (p5-laneb)

- **Stage 2 pure-Simple multi-module two-build cache-hit probe** (`67cd56f399d4` `stage2/x86_64-pc-windows-gnu/simple.exe`, sha256 `0554732f02203c02601815805d47f6ebef211b1265d13bbf009c4f7c2391de88`, `--source test/fixtures/native_object_cache_granularity --entry test/fixtures/native_object_cache_granularity/main.spl --backend=llvm`, shared `--cache-dir`):
  - Build 1: `Cache: reused 0 modules; rebuilt 3.` (`rc=0`).
  - Build 2: `3x [NATIVE] cache hit`, `Cache: reused 3 modules; rebuilt 0.` (`rc=0`), `gran.exe` prints `3` (`rc=0`).
- **SSpec `close_evidence` pair** (`22b8113dd4dd`, MinGW Phase 1 seed `c843a8b703e7`):
  - Reproducer/witness: `test/01_unit/compiler/cache_v2/native_module_witness_spec.spl` (`10 total, 10 passed, 0 failed`, `rc=0`).
  - Prevention/granularity: `test/01_unit/compiler/driver/native_cache_granularity_contract_spec.spl` (`3 total, 3 passed, 0 failed`, `rc=0`).
- **Status:** `CLOSED (2026-12-19)`.
