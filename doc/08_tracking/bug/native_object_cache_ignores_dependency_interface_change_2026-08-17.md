# Native object cache reuses dependents after a dependency's interface changes (2026-08-17)

Status: OPEN. Gate `scripts/check/check-native-object-cache-invalidation.shs` is
**advisory and honestly RED** on `main` today.

## Symptom (measured, not asserted)

Fixture: `leaf.spl` exporting `leaf_val()`, four `depN.spl` that each call it,
one entry `main.spl`. Rust engine (`SIMPLE_NATIVE_BUILD_RUST=1`,
`SIMPLE_NATIVE_INCREMENTAL=1`), receipt read back from stdout:

| scenario | reused / rebuilt | expected |
|---|---|---|
| cold | 0 / 6 | 0 / 6 |
| no change | 6 / 0 | 6 / 0 |
| `leaf` BODY edit | 5 / 1 | 5 / 1 |
| `leaf` INTERFACE edit (`leaf_val()` -> `leaf_val(bias: i64)`) | **5 / 1** | **1 / 5** |

The four dependents were compiled against a zero-argument `leaf_val` that no
longer exists, and were served from cache anyway. Object count in
`cache/objects` rose by exactly one across the interface edit, confirming the
four dependent cache KEYS did not change.

## Why the existing design was expected to catch it, and did not

`native_project/mod.rs:952` folds a `GlobalBuildFingerprint` into every
per-module key, whose `layout` component is
`cross_module_layout_fingerprint` (`mod.rs:1572`). That function folds
`result.fn_arities` and `result.fn_return_types` over the whole closure, so an
arity change was expected to change `global_fp_combined` and invalidate every
module. Measurement says it does not. Root cause not yet isolated; two
candidates, neither confirmed:

- `layout_fp` is computed only under `if !self.config.no_mangle`
  (`mod.rs:~930`), so a `no_mangle` build has `layout = 0`.
- `fn_arities` may not be populated for the functions in this fixture.

This is deliberately recorded as *unconfirmed* rather than guessed.

## Direction of the defect

Two opposite failures exist and must not be traded for each other:

- **Under-invalidation** (this bug): an entry whose inputs DID change is served.
  Cost is a silently wrong binary. Same fail-open class as `access.rs:288`'s
  `.unwrap_or(0)` field-index guess and `success()` returning true with zero
  tests run.
- **Over-invalidation**: an entry whose inputs did NOT change is discarded.
  Cost is time only. See the separate finding below.

## Separate, confirmed over-invalidation (bootstrap lane)

`scripts/bootstrap/bootstrap-from-scratch.sh:832-841`,
`bootstrap_wide_inputs_hash`, hashes the CONTENT of every
`src/compiler/**/*.spl` (`hash_path_list`, :692-696) into one stamp. On any
mismatch `prepare_native_cache` (:931-937) runs `rm -rf "${native_cache_dir}/"`.
So a one-line edit to ONE compiler source **destroys the entire per-lane object
cache**, forcing a full cold build. This is destructive, not merely a miss.

It is also largely redundant with the per-module key, which already folds
producer identity (`compiler_fingerprint()` = hash of `current_exe` bytes),
backend, opt level, CPU and SIMD tier — a changed compiler mints different keys,
so stale entries could never be *hit*. The inputs the wipe covers that the key
demonstrably does not are the `SIMPLE_*` `AOP|MDSOC|WEAV|LOAD|INTERPRET|
EXECUTION|LIB|NATIVE_BUILD` environment variables (:840). Folding those into the
key is the prerequisite for removing the wipe; removing the wipe first would be
fail-open.

## Pure-Simple engine: whole-closure object directory

`driver_native_sources_fingerprint`
(`src/compiler/80.driver/driver_aot_native_output.spl:262-283`) hashes every
loaded source's interface text into ONE manifest hash, which becomes a
DIRECTORY level: `rt_path_join(base_cache_scope_root, "sources-{fp}")` (:456).
Any interface edit anywhere mints a brand-new object directory, so reuse drops
to zero. Safe, but total over-invalidation. Note this engine is NOT on the
bootstrap path: stage 2 and stage 3 both run the Rust seed with
`SIMPLE_NATIVE_BUILD_RUST=1` (`bootstrap-from-scratch.sh:1892,:1953`,
`resume-stage3-from-admitted.sh:180`).

## Fix direction

Replace the single global `layout` blob with a per-module key of
`own source hash + interface digests of the modules it imports`.
`interface_digest_of` (`src/compiler/80.driver/cache/action_key.spl:199`)
already implements the canonical `simple/interface/v1` digest and has **zero
production callers** (only `test/01_unit/compiler/cache/action_key_spec.spl`).
`ActionDep.iface_digest` exists (`action_key.spl:33`) and is populated only by
`cache/integration/shadow_mode.spl:100`. `SmfManifestEntry`
(`80.driver/watcher/smf_manifest.spl:23-34`) carries `source_hash` and has no
interface-digest field.

Acceptance is the gate above going green in all four scenarios, plus a
cross-worktree warm-hit measurement, which has NOT been attempted.

## 2026-08-17 re-check (independent lane) — STILL OPEN, no code change made

Binary identity: `bin/simple` -> `bin/release/x86_64-unknown-linux-gnu/simple`,
size 59537240, mtime 2026-08-17 12:58:51 UTC (Rust bootstrap seed).

Mechanism re-confirmed unchanged in source:

```
$ grep -n "driver_native_sources_fingerprint\|sources-" \
    src/compiler/80.driver/driver_aot_native_output.spl
322:pub fn driver_native_sources_fingerprint(sources: [SourceFile]) -> text:
516:        val cache_scope_root = rt_path_join(base_cache_scope_root, "sources-{sources_fingerprint}")
$ grep -rln "interface_digest_of" src/compiler/80.driver/cache
src/compiler/80.driver/cache/block/block_key.spl
src/compiler/80.driver/cache/action_key.spl
src/compiler/80.driver/cache/schema/cache_protocol.sdn
```

The whole-closure fingerprint still names the object DIRECTORY. The
`interface_digest_of` name now appears in three files rather than one, but the
two extra hits are not the missing production caller this row asks for:
`schema/cache_protocol.sdn` is a schema declaration, and `block/block_key.spl:10`
is a COMMENT mentioning the name. `action_key.spl:199` is still the sole
`fn interface_digest_of` and its only definition. Nothing on the native-build driver
path calls it.

**The fix was deliberately NOT attempted in this lane.** Replacing the coarse
directory partition with per-module dependency edges converts a safe
over-invalidation into a potential UNDER-invalidation — the fail-open class this
row itself warns about — and it can only be validated by the four-scenario
measurement at the top (cold / no-change / body edit / interface edit). That
measurement cannot be taken right now: every native-build of even a ONE-module
fixture aborts before codegen with
`memory allocation of 2147483648 bytes failed` under the interpreted worker
(evidence and the driver-side misreport fix:
`doc/08_tracking/bug/native_build_source_closure_zero_sources_2026-08-17.md`).
Landing an unverifiable invalidation change would risk silently wrong binaries,
so the row stays OPEN with its fix direction intact.

Prerequisite for anyone picking this up: get a native-build of a small fixture
to COMPLETE first, then re-run the four scenarios.

## Addendum 2026-11-11 (lane ne17) — LIVE re-confirmed; gate RED on fresh seed

Gate `scripts/check/check-native-object-cache-invalidation.shs` run on fresh
seed 46fe8f6b6def (Windows host, worktree simple-p3-ne17-20261111, tip
f7640d20a458; `SIMPLE_BIN=<worktree>/bin/simple.exe`; ~18s total):

```
cold build:                          0 reused / 6 rebuilt  (expected 0/6) OK
no change (all valid):               5 reused / 1 rebuilt  (expected 6/0) MISMATCH
leaf BODY edit:                      4 reused / 2 rebuilt  (expected 5/1) MISMATCH
leaf INTERFACE edit (arity):         4 reused / 2 rebuilt  (expected 1/5) MISMATCH
```

The SAFETY direction is violated exactly as recorded 2026-08-17: after the
leaf's arity changed, 4 dependent objects compiled against the old signature
were served from cache. Absolute counts shifted by one module that now always
rebuilds (5/1 baseline instead of 6/0); the under-invalidation shape is
unchanged.

The row's stated prerequisite now clears on this host: a one-module fixture
native-build (Rust engine, cranelift) completes in ~7-11s. Linking needs a
clang whose `-print-libgcc-file-name` resolves to an existing file — prepend
`~/.simple/toolchains/llvm-mingw-20260922-ucrt-x86_64/bin` to PATH (the ROCm
clang 21 on default PATH prints a nonexistent builtins path).

Fix still not attempted: it lives in the Rust engine's per-module cache key
(`src/compiler_rust/.../pipeline/native_project/mod.rs`), and this lane may
not rebuild the seed (no cargo). **Grant:** a seed lane with cargo access, to
implement the per-module `own source hash + imported-interface digests` key
and re-run the four-scenario gate before/after (the gate now runs in seconds
on Windows, so before/after evidence is cheap).

## 2026-11-13 triage (P3 misc-a lane, work/p3-misc-a-20261113)

**LIVE (confirmed)** — ne17 re-ran the four-scenario gate on the fresh seed: safety direction still violated (after leaf arity change, 4 dependents served stale from cache); the gate now completes in seconds on Windows with llvm-mingw on PATH. Fix lives in the Rust engine per-module cache key — seed-lane grant (cargo).

## Addendum 2026-11-13 (lane work/live-p3-l3-20261113) — GATE REPAIRED, engine verified correct, PASS

The live defect at this base was NOT the engine — it was the gate's fixture.
\`check-native-object-cache-invalidation.shs\` declared its fixture functions
with the \`fun\` keyword, which is not a function keyword in the current language:
the fixture compiled to unresolved bare symbols (\`Unresolved symbol preview:
dep1, fun, leaf_val\`), so NO real cross-module dependency edges existed and
there was nothing for an interface edit to invalidate — the measured
"under-invalidation" was an artifact. The engine's per-module
\`InterfaceSliceIndex\` key (own source + interface slice of named rows, incl.
\`fn_arities\` and \`interface_param_defaults\`) is present and CORRECT at this
base: with a corrected \`fn\` fixture, a leaf arity edit rebuilds the leaf, all
dependents and the entry while the unrelated module is reused (1 reused /
6 rebuilt over a 7-module closure), and a body edit rebuilds only the leaf and
the always-recompiled entry (5/2).

Fix landed in this lane, all four scenarios PASS on the current seed (Windows,
Rust engine, cranelift, ~176s for the full gate):

| scenario | before (broken fixture) | after (correct fixture) |
|---|---|---|
| cold build | 0/6 "OK" (fake) | 0/7 OK |
| no change | 5/1 MISMATCH | 6/1 OK (entry recompiles by design) |
| leaf BODY edit | 4/2 MISMATCH | 5/2 OK |
| leaf INTERFACE edit (arity) | 4/2 MISMATCH (fake safety pass) | 1/6 OK (only unrelated reused) |

Gate changes: \`fun\` -> \`fn\`; added an \`unrelated.spl\` module so the SAFETY
scenario proves dependents rebuild AND the unrelated module is reused;
expectations corrected for the entry file, which the engine deliberately always
recompiles (its main->spl_main renaming depends on \`is_entry\`; the key already
folds \`is_entry\`, but the conservative exclusion is intentional upstream).
Cross-worktree warm-hit measurement: still owed (needs a Linux host or a
non-hung pure-Simple native lane); this record's acceptance gate is now green
in all four scenarios on the Rust engine.

## 2026-11-29 p3-wd — gate repaired for the stricter seed; green again

The INTERFACE scenario regressed to a no-receipt MISMATCH because the fixture's dependents still
called `leaf_val()` after the leaf became `leaf_val(bias: i64)`: the seed now rejects that
(missing required argument) at compile time, so no `[native-incremental]` line was printed. The
cache was not at fault. The gate now adds a trailing defaulted parameter (`bias: i64 = 0`), a
real interface change that compiles. Run (Windows, Rust engine, seed
`C:/dev/lanes/p3-wb-target/release/simple.exe`, llvm-mingw on PATH):

```
cold build: 0 reused / 7 rebuilt OK;  no change: 6/1 OK;  leaf BODY edit: 5/2 OK;
leaf INTERFACE edit: 1 reused / 6 rebuilt OK
PASS — 4 scenario(s) checked, cache invalidates on interface change and reuses otherwise
```
Cross-worktree warm-hit measurement remains owed (Linux host).
