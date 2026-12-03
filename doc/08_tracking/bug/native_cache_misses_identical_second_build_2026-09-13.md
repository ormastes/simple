# The native object cache misses an identical second build it has a valid entry for
## Open 2026-09-16 — needs owner triage

Reviewed in the 2026-09-16 bug-ledger normalization pass; no resolution
evidence found in the body. This is bookkeeping, not verification.

- Status: OPEN (2026-09-13)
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
