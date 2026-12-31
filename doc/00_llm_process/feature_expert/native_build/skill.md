# Feature Expert: Native Build

## Bootstrap failure collection

Collect failures across independent entries and test shards using bounded lanes. Bind caches to phase, producer, and entry; retain compatible outputs and invalidate narrowly. Record grouped bug IDs, exact reproductions, and similar regressions. Follow the
[shared collection policy](../../../07_guide/tooling/bootstrap_failure_collection.md) for terminal statuses, budgets,
cache preservation, and bug evidence. This is agent workflow guidance; it does
not change runner behavior.

**Cranelift/LLVM AOT: module input fails the module, not the worker
(2026-11-15).** A MIR construct these two AOT translators cannot lower is that
module's compile error: Cranelift records through `cl_module_codegen_error`,
LLVM through `MirToLlvm.codegen_error` (Unknown call origin:
`llvm_callable_uses_local_symbols`). A panic kills the Stage 3 worker and
seals its whole ~186-module claim CRASH. Not covered: the native isel, C,
wasm, lua, opencl and llvm_lib backends still panic on an Unknown origin
through the shared MIR helper. Pins: `cranelift_aot_module_codegen_error_spec`,
`llvm_aot_module_codegen_error_spec`.

## What this is
Compilation of Simple source code to native binaries: the `bin/simple native-build` pipeline, encompassing closure discovery, native codegen, C FFI linkage, symbol resolution, and runtime library integration for host platforms.

## Source of truth
- **Observability:** Environment knobs for progress + diagnostics:
  - `SIMPLE_COMPILER_TRACE=1` — detailed phase transitions
  - `SIMPLE_COMPILER_PHASE_PROFILE=1` — per-phase timings
  - `SIMPLE_HIR_ABI_INTERFACE_TRACE=1` — per-module `[abi-interface]` typed-ABI digest lines (off by default; encoding every module's ABI costs ~190 s per ~600 modules, so it is no longer implied by `SIMPLE_COMPILER_PHASE_PROFILE`)
  - `--log off` controls **guest-kernel logging, NOT build verbosity**
  - Per-line flush now landed (see `doc/08_tracking/bug/simpleos_harness_silent_native_build_2026-07-26.md`)

## Code map
| File | Role |
|---|---|
| `src/compiler/80.driver/driver_native_build.spl` | Entry point, closure discovery, codegen dispatch |
| `src/compiler/80.driver/native_build_closure.spl` | Recursive import tracer (plain `use` only, NOT `export use` shims) |
| `src/compiler/70.backend/backend_llvm.spl` | LLVM codegen backend selection |
| `src/compiler/70.backend/backend/cranelift_codegen_adapter.spl` | Cranelift JIT backend (host-arch detection: `host_arch()`) |

Specs: `test/01_unit/compiler/80.driver/driver_native_build_spec.spl`.

## Cache: incremental persistence (2026-07-26)
- **Index now writes to disk every 5 modules** — timeout no longer loses work
  (`doc/08_tracking/bug/native_build_cache_never_written_on_timeout_2026-07-26.md`)
- **Seed-lane cache identity quirk:** pre-stage4 seed binaries have an uncacheable
  identity (cache validation fails on seed-compiled artifacts; rebuild after
  stage4 redeploy)
- **Unadmitted compiler identity is stable (2026-11-24):** with `SIMPLE_ABI_POLICY` /
  `SIMPLE_ABI_ADMISSION_RECEIPT` unset, `native_build_compiler_identity()` used to
  return `uncacheable-abi-admission-…-<pid>-<micros>` — one object scope (`s<hex>`)
  and witness config per PROCESS, so no per-file batch or re-run ever hit. It is now
  `native_build_unadmitted_producer_identity` (exe hash + sources + runtime + ABI
  epoch, admission `unadmitted-v1`), granted only when BOTH variables are unset and
  the hashed binary's sha256 equals that of `/proc/self/exe`
  (`native_build_unadmitted_identity_decision_v1`). A half-made claim, a stale
  `SIMPLE_BINARY`, a host without `/proc/self/exe`, or a named but unreadable/rejected
  receipt is still per-process.
- **Rust-seed object cache: every declaration HEADER is a slice row (2026-12-09):**
  the seed keys each module's object on `InterfaceSliceIndex`
  (`src/compiler_rust/compiler/src/pipeline/native_project/mod.rs`). A caller's
  codegen depends on imported headers it never spells in a table row: an `i64`
  argument bound to an `f64` parameter is converted at the call site, so a
  parameter-type-only edit used to reuse a caller that a cold build compiles
  differently (warm 0, cold 6). `imports.rs` now emits an `InterfaceDeclRow` per
  item and method (spans, docs and bodies removed; exhaustive destructuring, so a
  new AST field fails to compile until classified), and an alias row
  (`use prov.{f as pv}` + `export pv`) names its `__`-qualified target as a payload
  token. Oracle: `assert_warm_rebuild_matches_cold` in `object_cache_slice_tests.rs`.
  Decl rows seed the closure only from QUOTED Debug strings
  (`quoted_payload_tokens`); bare AST words like `name`/`args` pulled every
  same-named user row in. Cost on `src/compiler` (2995 files, test profile,
  sequential): index build 1.75 -> 2.75 s, all-module slice digests 13-15 -> 19.5 s,
  import map unchanged (~5-6 s).
  Wrong values on COLD builds that these probes found are filed in
  `doc/08_tracking/bug/seed_native_cross_module_wrong_values_found_by_cache_probes_2026-12-09.md`.
- **Object cache not keyed on the cwd source trees in linked workers (2026-11-24):**
  the scope directory and the module witness config use
  `native_build_object_producer_identity(debug_info)`. The tree fingerprints stay by
  default. They are replaced by `embedded+worktree:<sha256(cwd)>` only in a process
  that took the CLI dispatch into the linked worker entry
  (`native_build_declare_linked_worker_entry_v1`), with the hashed executable equal
  to the running image and no debug info; then editing a file under `src/lib` or
  `src/compiler` keeps the `s<hex>` scope and the per-module witness decides each
  hit. In-process builds (managed bootstrap stages), debug-info builds, the MIR
  resume ledger run key, the pre-lowering cache and no-op admission stay tree-bound:
  an edit rejects the ledger and every module is lowered again; only codegen is
  reused. Analysis and open gaps:
  `doc/08_tracking/bug/native_cache_whole_source_tree_in_producer_identity_2026-11-24.md`.
- **Repeated imports and `-o` (2026-11-24, unexecuted):** a module that names one
  import on several `use` lines got witness `…-witness-v1-invalid`
  (`ambiguous-resolution-fact`; 112 modules in one evidence cache) and never hit.
  `native_module_cache_witness_v1` now folds a repeat once when its resolution
  digest equals the first one; a differing repeat is still invalid. The `-o` path
  reached the object scope through `SIMPLE_NATIVE_NOOP_FINAL_OUTPUT` in the module
  environment digest; the module projection now drops it (the no-op request keeps
  it). Record: `doc/08_tracking/bug/native_cache_duplicate_import_witness_and_output_scope_2026-11-24.md`.
- **Zero-hash never accepted:** compile-options mismatch triggers plain cache miss →
  rebuild (not a silent fallback)

## Standalone target-product boundary (2026-08-11)

Office and similar products are independent native targets, not requests to
rebuild the compiler. Use an explicitly supplied, provenance-admitted Phase 3
compiler through `scripts/check/build-office-standalone-target.shs`; its cache
and output live under `build/standalone/`. The wrapper rejects missing, stale,
symlinked, seed, and unreceipted inputs, preserves strict no-stub guards, and
does not initiate any bootstrap stage. The product receipt is target evidence
only, never a Stage 4 deploy, SPipe runner, or release substitute.

For general feature-build selection, provider/SCI projections, compatibility
receipts, and typed bootstrap reasons, use
`doc/07_guide/compiler/minimal_bootstrap_configuration_composition.md`. A path
under `src/compiler/**` does not independently require bootstrap.
That guide also permits explicitly admitted Stage 2/3 binaries for focused
compiler/interpreter/loader work. Admission records path/hash/stage/provenance
and supported commands, uses isolated output/cache, and fails closed. Keep the
result stage-scoped; it is not a Stage 4, general SPipe/docgen/test, release,
convergence, DDC, or cross-host claim.

## Known open defects (2026-07-26)
| Bug | Scope | Link |
|---|---|---|
| LLVM-lane nil-self miscompile | Native-compiled code crashes on nil-receiver | `native_build_nil_receiver_crash_2026-07-25.md` |
| Parser ~100cps collapse | Native-build lane only, full project parse halts | `native_build_parser_100cps_regression_2026-07-26.md` |
| Nested-call `.replace` resolution | Bare string method in nested calls rebinds to wrong receiver | `native_build_nested_replace_method_resolution_2026-07-26.md` |

## Closure discovery limitation
The recursive tracer (`.spl` → closure) follows plain `use` imports only — does NOT
traverse `export use` shims. If re-exporting driver or lowering modules, closure must
be assembled manually or tracer extended.

## Runtime linkage (hosted paths)
**Critical:** `SIMPLE_RUNTIME_PATH` env var **MUST** be set to seed target directory
for hosted native-build linking. The `--runtime-path` CLI flag alone does NOT set the
env var. Host-side wrappers must explicitly pass both:
```
SIMPLE_RUNTIME_PATH="path/to/seed/target" bin/simple native-build ...
```
Hosted link backfills `rt_*` externs from `libsimple_native_all.a` only if the env var
points to correct seed target.

**Clang-only C driver (2026-11-13).** The hosted link used to fall back to bare `cc`
(`native_linking.spl`) and `find_c_compiler()` to `/usr/bin/gcc` / `/usr/bin/cc`; on a
Debian-family host that is gcc-13 and the link output shows `collect2` — the tell that
GCC drove the link. Both are gone: `runtime_compiler.spl` selects `clang`, `clang-23`..
`clang-16` only, probes `SIMPLE_CC` (`command -v`, `readlink -f`, `--version` via the
invoked name) and REFUSES a GCC driver with `[cc-detect] REFUSED ...` naming the rule
and the fix (`. scripts/setup/llvm-toolchain-env.shs` or `SIMPLE_CC=clang-23`). The
pure-Simple finder honours `SIMPLE_CC` + PATH, the seed honours `CC`; the bootstrap
exports `SIMPLE_CC=$CC` so both agree there. The Linux hosted cross lane
(`aarch64-linux-gnu-gcc`, `riscv64-linux-gnu-gcc`) is the one remaining GCC use —
`doc/08_tracking/bug/hosted_native_link_gcc_fallback_clang_only_policy_2026-11-13.md`.

## Trait receivers and unresolved method calls (2026-10-20)
- `class X with Trait:` is a trait implementation (HirImpl + vtable +
  `trait_impls`), recorded only when the class defines every abstract method;
  `imports.rs` is the more permissive side so a mismatch fails the link.
  Methods in a separate `impl X:` block are not counted (both sides agree).
- An `Option<Trait>` payload binding (`Some(x)`, `if val x = opt`) keeps the
  declared trait (`FunctionContext.optional_trait_payloads`) and lowers to
  `MethodCallVirtual`.
- A bare trait-method link symbol with no definition is refused by
  `generate_stub_object` (escape `SIMPLE_ALLOW_INTERNAL_STUBS=1`).
  Fixture: `test/native/cross_unit_trait_dispatch`.
- Open (see the bug doc): Cranelift AOT still emits `rt_function_not_found`
  (nil, exit 0) for an unresolved bare call on an `Any` receiver; trait-typed
  FIELD receivers reach it too, so it cannot be refused yet. An `Any`
  receiver whose bare method several classes define binds the first
  `import_map` entry.
- (2026-12-09) An inherited trait DEFAULT is emitted by the owner's module as
  `Type.method`; `imports.rs` `inherit_trait_defaults` maps it for importers
  (impl block, `struct T(Trait):`, `class T with Trait`). Before that, a
  concrete-receiver call from another module bound nothing and returned 3.
  Decided by identity: the impl target resolves to its declaring module, the
  type's own methods (any module) win, and the HIR loader registers a
  default's signature only for a binding to an inherited symbol
  (`ModuleImports.inherited_default_symbols`). Unresolvable target or a
  trait name declared twice: nothing inherited (fail closed).
  Cold-build value checks across modules live in
  `pipeline/native_project/cross_module_value_tests.rs`; open rows in
  `doc/08_tracking/bug/seed_native_cross_module_wrong_values_found_by_cache_probes_2026-12-09.md`
  and `seed_native_enum_as_int_cast_wrong_value_2026-12-09.md`.

## Freestanding linkage: the fabricated-stub gate (2026-08-04)
On `--target x86_64-unknown-none` the link refuses to invent symbols it cannot find:
```
Build failed: freestanding link would FABRICATE 3 symbol(s) not in the baseline
for entry '<entry>': rt_find, rt_native_cmp, rt_string_partition.
These get weak bodies that return 0, which silently corrupts every caller.
```
Baseline: `config/freestanding_fabricated_stub_baseline.sdn`. The gate runs
**pre-`--gc-sections`**, over the object set — so a symbol can trip it and still be
absent from the final ELF once its callers are collected.

**Do not re-baseline to get past it.** `SIMPLE_FABRICATED_STUB_BASELINE_WRITE=1` exists
but a weak 0-returning body is a silent wrong answer at every call site (a `find` that
reports "match at index 0", a comparator that says "equal"). Implement the symbol in
`examples/09_embedded/simple_os/arch/<arch>/boot/baremetal_stubs.c`.

Diagnosing *where* a fabricated name comes from: the names are emitted by the
pure-Simple codegen's erased-receiver redirect (`rt_<recv>_<method>` / bare
`rt_<method>`), so they exist in **no** source file — grep will find nothing. Instead
`nm -u` the kept objects (the failed link leaves them at `native-objects-*/`) to map
symbol → module, e.g. `rt_string_partition` → `lib__log` → `line.partition(" ")` in
`src/lib/log.spl`. A symbol referenced by nearly every object (as `rt_native_cmp` was)
is a codegen-level emission, not one caller's mistake. Binary-grepping the compiler
itself distinguishes stage3 emission from seed emission.

Host-runtime parity is a real, currently-latent gap: `src/runtime/runtime_native.c` and
the Rust runtime still lack these three, so the same erased-receiver path would fail to
link hosted. Precedent for doing it in both: `rt_text_cmp_any`.

## HIR shard adoption and streaming parse receipts (2026-10-19)

- Read `[hir-cache] hits= misses=` (and now `[hir-cache] adopted= lowered=`,
  printed by the main build before the summary) to judge whether the shard
  pre-pass was adopted. The `[build] phase=hir ... cached=` field was a literal
  0 on the streaming route until 2026-10-19 and misread as "re-lowered".
- `phase2:surface:file:parse-start` is emitted BEFORE the front-end cache is
  consulted: it is not a cold-parse count. Use `[frontend-cache] hits= misses=
  parses=` (now printed by every process on the streaming route too) and
  `[parse-shard] done ... parses= claimed=`; `claimed=0` on every shard means
  the shards did not partition.
- Hit cost matters at scale: 2702 HIR hits cost ~196 ms each (decode + a
  redundant full re-encode) = 9 min serial. A hit now decodes once; the
  store-side stability gate plus the checksum carry the admission.
- Record: `doc/08_tracking/bug/phase4_hir_adoption_reported_cached0_and_parse_shards_unpartitioned_2026-10-19.md`.

## Frontend shard admission estimates (2026-10-25)

- Exec admission defaults are the measured 2937-module peaks
  (`SHARD_PARSE_WORKER_KB_V1` 3,800,000 KiB, `SHARD_HIR_WORKER_KB_V1`
  6,700,000 KiB, `src/app/cli/shard_mem_clamp.spl`); the old 1650000/3000000
  were about half the measured worker peaks.
- Bootstrap lanes are unaffected: they still export
  `SIMPLE_PARSE_SHARD_WORKER_KB=1650000 SIMPLE_HIR_SHARD_WORKER_KB=3000000`
  (`scripts/check/lib/bootstrap-stage3/command-snapshot.shs:301`), and the env
  var wins over the default. Moving them needs the per-job MiB pricing in
  `tree-rss-policy.shs` and the inherited-override check in
  `product-frontend-policy.shs` to move together (open follow-up).
- Record: `doc/08_tracking/bug/stage2_compiler_tests_frontend_shard_rss_2026-10-25.md`.
- (2026-11-15) Host key `worker_mem_mib` is a MIR SHARD figure: it prices only
  the MIR shard mode. Per-file pool HIR/MIR prices take the per-file default
  (scaled to host); `SIMPLE_{HIR,MIR}_SHARD_WORKER_KB` still win everywhere
  (`file_worker_pool_phase_price_kb_v1`). Record:
  `doc/08_tracking/bug/phase3_per_file_pool_refused_26gib_worker_price_windows_2026-11-15.md`.

## Stage 4 live projection is in-process on Linux (2026-10-20)

`stage4_live_runtime_requests` (`native_project/linker.rs`) no longer runs
`cc -Wl,-r -Wl,--gc-sections`. Only LLD collects sections under `-r`.
mold 2.42 and ld.bfd accept the flags and keep everything (775 -> 1564
`rt_`/`spl_` on the Phase 4 CLI), which caused false "no archive owner"
errors. `native_project/live_projection.rs` walks the section/relocation
graph instead. On the kept 2793-input set it equals lld's undefined set
exactly (782). Trap: a mold-linked binary still lists dead-code UND entries
in `.symtab`, so check `nm -D -u`, not `nm -u`. Bug:
`doc/08_tracking/bug/stage4_live_projection_mold_ignores_gc_sections_2026-10-20.md`.

## Phase 3 manual continuation traps (2026-10-25)

Recipe: [Phase 3 manual continuation](../../../07_guide/tooling/bootstrap_failure_collection.md#phase-3-manual-continuation-recipe-measured-2026-10-25).
Miscompile catalog: [Stage 2 native miscompile classes](../../../07_guide/compiler/robustness/stage2_native_miscompile_classes.md).

- Never edit a worktree during its build: bootstrap snapshots source, and a
  mid-run cherry-pick aborts admission.
- `--source src/os` is required on the Phase 3 native-build argv since
  `3dc4d69a57c`.
- Memory: runs 27b-d used 20 MIR workers under the 110G cap and ended rc=143 (27d
  with free memory near 7G); run 27e used 16 and finished. Observed
  worker `rss_max` 6.5-7.8 GiB in the mon27 logs; see
  `stage2_compiler_tests_frontend_shard_rss_2026-10-25.md` for shard RSS.
- Phase-1 failure reasons print AFTER the `[ERROR] phase 1 FAILED` line; read
  below it, not above.
- Stage 3 built from `bootstrap_main.spl` is the bootstrap CLI only
  (`compile`/`native-build`). A release needs a full-CLI Phase 3 link.
- Release producer selection follows the
  [phase ladder policy](../../../07_guide/infra/toolchain/phase_ladder_ci.md#release-producer-selection):
  use the highest known-success actual phase binary, skip already-proven lower
  phases, and use the exact Phase 3 compiler to rebuild Phase 3 (P3 -> P3) when
  it qualifies. Then build the Phase 4 full CLI and run its required tests.
  Bind evidence to producer/source/tool/runtime digests and Hello compile plus
  output execution receipts; phase labels and banners are insufficient. Keep
  producers immutable, use private outputs/cache with default cache behavior,
  LLVM/LLD and 24 build jobs for P3 -> P3 and Phase 4 native builds; preserve
  worker limits in receipt-bound stage resumes. See the release qualification
  guide for bounded explicit fallback and partial prerelease/beta platform
  qualification.
- With < 30 go-to-end failures, compile the missing modules by hand and link
  with trap stubs; the in-process bypass (positional `native-build`, no
  `--entry`/`--source`) skips the worker child.
- `bootstrap_main` crashed while printing any error on run-27e (int-boxed
  text; read it with gdb `x/s ($x0>>3)`). Not reproduced on run-21 S2 (parse,
  HIR, MIR, link, import errors all print). Glued lines (`...false[mir-shard]`)
  are a Stage 2 eprint build defect, not current source. Per-class status:
  `doc/08_tracking/bug/p3_compile_error_reporting_catalog_2026-11-13.md`.
- A crashed ledger-pool worker now prints ` signal=SIGABRT(6)` and the module
  it died in (per-pid ICE breadcrumbs; the pool claims the ICE run on the
  bootstrap route). Producers older than `ea3369d688d` print only `exit=-134`.

## MIR shard + go-to-end: objectless is not PASS (2026-10-25)

In a MIR shard child, "no codegen outcome and no object" is both the
objectless-facade route and a go-to-end MIR failure (excluded from
`ctx.mir_modules`). Run-27e published 8 failed modules as PASS and counted
`failed_modules=3`. `native_mir_shard_module_passed_v1` now refuses any
module the child's go-to-end ledger excluded. Every MIR go-to-end failure
writes an ICE receipt row (phase `mir_lower`). The coordinator prints
`[mir-shard] failed module: <STATE> <name>`. Trap: a child whose ONLY claim
fails returns false from `lower_to_mir` and was always counted, so a repro
needs the bad module plus at least one good module in the same child. Bug:
`doc/08_tracking/bug/mir_shard_go_to_end_failure_published_as_pass_2026-10-25.md`.

## HIR pool entries must be readable by MIR workers (2026-11-14)

- A HIR shard worker builds surfaces from `module_surface_skeleton_v1`; MIR
  shard workers and the final worker build them from the full source. Both fold
  every frozen surface into `hir_cache_closure_digest`, so ONE module whose
  skeleton surface differs from its full-parse surface moves all keys: the pool
  stores N entries, every consumer reports `phase=hir ... cached=0` and lowers
  the closure again (run 31: 1664 modules, 20.2 min in the MIR worker).
- Signature: `<cache>/hir/` holds two `.parser-v4.hir` files per module, and
  the consumer's `[hir-cache-store] rate attempts=` climbs during `phase=hir`.
  The pool's closure digest is line 1 of `hir/queue-<pid>-0/inventory`.
- Four surface facts come from a function BODY: implicit-static promotion of
  `fn new|create|default|from_*` (body text never mentions `self`), contract
  clauses, a body-level `extern fn` (a MODULE declaration) and the await points
  of an `async fn` (generated state enum / poll function). The skeleton keeps
  such a body VERBATIM; it never re-implements a parser rule and never changes
  the stub text (`tldr_frozen_span_projection_v1` matches `pass_do_nothing`
  exactly). Any new body-derived fact gets the same treatment; pin it in
  `test/01_unit/compiler/80.driver/hir_worker_closure_digest_parity_spec.spl`
  (surface equality) and `module_surface_skeleton_scanner_spec.spl` (text).
- Stored skeletons (`.tldr` `surface` section, `.surface` sidecar) are read only
  on the streaming-surface route (`worker_surface_text_v1`). Their headers were
  NOT bumped with the 2026-11-14 skeleton change (coverage rule on the two
  owning modules), so that route still serves old-format skeletons.
- A new implicitly-static method name in `method_name_is_implicitly_static`
  must be added to `_skel_implicit_static_name_v1`; the parity spec's name
  walk goes red otherwise.
- To find the module: each `.tldr` companion stores the skeleton (`surface`)
  and the full-parse digest (`surface-digest`); parse the skeleton and compare
  `module_surface_canonical_digest_v1`.
- Record: `doc/08_tracking/bug/hir_pool_entries_unreadable_skeleton_drops_body_derived_facts_2026-11-14.md`.

## Update Rule
After native-build defects, closure-discovery changes, or cache logic shifts, refresh
this skill with new open-bug links and concrete gotchas.

Template: `.spipe/spipe/doc/00_llm_process/template/feature_skill.md`

## Cached render entry closure blocker (2026-08-14)

The sparse DrawIR 8K carrier uses the admission-gated
`CachedRenderEntryClosureV1` workflow in
`doc/07_guide/ui/rendering/cached_render_entry_closure.md`. Keep Stage 4
candidate construction, candidate admission, deployment, deployed hash lineage,
carrier build, and carrier execution separate. An exit-0 native-build with no
fresh artifact is failure, even when current source contains a missing-output
guard. The unadmitted `release/.../simple` artifact currently exhibits that
failure; do not call it deployed pure-Simple without provenance, essential-smoke,
and deploy receipts. Open bug:
`doc/08_tracking/bug/self_hosted_cli_native_build_silent_no_artifact_2026-08-14.md`.

### Worker runtime selection recovery (2026-08-16)

The lightweight owner `src/app/cli/native_build_main.spl` must never revive an
implicit Rust-seed or unchecked `bin/simple` worker fallback. Runtime candidates
come only from existing `SIMPLE_BINARY`, `SIMPLE_BIN`, and the invoking
executable, in that priority order. Canonical paths under
`src/compiler_rust/target/` are rejected. An empty selection returns nonzero
before environment export or process spawn.

Pure policy lives with staged compiler identity in
`src/app/cli/bootstrap_identity.spl`. Behavioral coverage is
`test/03_system/check/cached_render_entry_closure_runtime_selection_spec.spl`;
its manually synchronized mirror is under `doc/06_spec/03_system/check/` until
an admitted full CLI can run test/maintenance/docgen. Do not use the known-bad
`release/` artifact or any Rust seed to turn `TEST_BLOCKED` into PASS. This
criterion does not authenticate arbitrarily renamed binaries and does not
admit Stage 4, build the render carrier, or prove 8K execution.

## Default build mode (2026-11-04)

- Default build mode (user policy 2026-11-04): unset `SIMPLE_FILE_WORKERS` resolves to `NATIVE_PER_FILE_PIPELINE_DEFAULT_V1 = "1"` (`native_file_worker_v1.spl`): file-based src → obj, one process per file (parse → HIR → MIR → obj), then link. Supersedes the 2026-10-26 opt-in. Phased HIR/MIR/OBJ (`--build-mode=phased`, `--compile-mode=shard`, `SIMPLE_HIR_SHARDING=1`, `SIMPLE_MIR_SHARDING=1`, `SIMPLE_MIR_SHARD_COUNT`, or unguarded `SIMPLE_FILE_WORKERS=0`) is **forbidden on both pure-Simple and Rust seed unless explicitly approved by the user** with `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`. Direct single-unit `cc1` emit (no shard pools) requires `SIMPLE_FILE_WORKERS=0 SIMPLE_HIR_SHARDING=0 SIMPLE_MIR_SHARDING=0`. `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` is an explicit single-process opt-out. Never flip a shared default (config, script-global env, constant) to suit one build; pass the option at the call site with a why-comment. Gap: per-package library archives are not yet the default link input. Runtime proof pending a stage3 binary: `sh scripts/check/check-per-file-overlap-receipt.shs <receipt dir>`. See `doc/07_guide/tooling/bootstrap_options.md` § Default build mode.

## Single-file `compile` is an AOT input (2026-11-14)

`cli_compile_pure_simple` sets `cli_mode_text` through
`cli_compile_pure_simple_mode_text(output_format)`: `"aot"` for native output
on every backend and host. Without it `driver_pipeline_lowering.spl`
(`native_entry_closure_mir`) stubs the positional source to an empty MIR
module and the library exports only `simple_empty_module_<name>` with rc=0.
Spec: `test/03_system/native/pure_simple_compile_library_functions_spec.spl`
(compiles, dlopens and calls). Record:
`doc/08_tracking/bug/xray_llvm_simple_compiled_module_emits_zero_functions_2026-11-13.md`.

## HIR residency is import replicas, not bodies (2026-11-14)

Run 32 full CLI (3145 modules, one process, cold): 1.46 MB per module before
HIR, +5.9 MB per module in HIR, 23.2 GiB at MIR start. By encoded field count
(31-entry sample of the HIR cache) a module's HIR is 33 % imported symbol
rows, 30 % `imported_layouts` field copies, 15.5 % its own functions, 8 %
symbol indexes, 7 % locals. Body stripping (`SIMPLE_MIR_SHARD_INTERFACE_HIR`)
therefore saves little. `imported_layouts` rows are identity-only since
`imported_layout_row_v1.spl` (the lint reads key membership); do not put field
payload back without a reader. A cache-hit decode un-shares spans and types,
so warm residency follows encoded size. Traps: `rt_heap_live_bytes` counts
object headers only; the seed refuses `hc_enc_*` on decoded modules, so
attribute by walking the cache with `hc_dec_*` and `FlatPoolReader.pos`.
Design: `doc/05_design/compiler/perf/hir_import_replica_residency_v1.md`.
MIR shard interface loads also drop foreign callable rows nothing retained
references (`hir_interface_symbol_prune_v1`, 2026-12-08; references come from
the generated encoder through a `HirCodecWriter.create_symbol_id_collector`;
`SIMPLE_MIR_SHARD_SYMBOL_PRUNE=0` off, `keep:K/N` partial). Full CLI shard 0:
6.3 -> 3.3 MiB per module; the worker now passes prescan and dies in the first
module lowering. Step 2b (design 4b): interface loads also drop nested scopes
off the `current_scope` chain, every kept scope's `binding_versions_v1`, and
`imported_layouts` (no MIR reader); `struct_prescan` cuts its transient scope
every 256 modules. 3.2 -> 2.0 MiB per module, prescan +1.6 -> +0.3 GiB, and
the first claimed module now lowers. Trap: the `[hir-cache]` counters
`scopes_pruned=` / `imported_layouts_dropped=` must be > 0 on a shard run,
else the projection did not apply. Trap: a scope-pruned `SymbolTable` has
gaps below `next_scope_id`; a reader that takes a scope id must check
`scopes.has(id)` after the range (a native missing-key `d[k]` reads 0, no
error). Use the method `.has()`, never the free `rt_dict_contains(self.scopes, ..)`
that broke Stage 3 in 2026-08. Spec: `symbol_table_scope_gap_spec.spl`.

## MIR shard interface-only HIR is default on (2026-12-07)

Every MIR shard child re-runs the frontend and holds the HIR of every
closure module. Interface-only residency is now on by default in a shard
worker. `SIMPLE_MIR_SHARD_INTERFACE_HIR=0` opts out. Non-shard processes still need the
explicit flag. The shard arm also refuses `hir-cache-off` and
`shard-queue-missing`: a claimed body reloads from the HIR cache with no
re-lower fallback, so a cold module drops its bodies only after its cache
store succeeded. The per-file `SIMPLE_FILE_WORKER_INTERFACE_HIR` arm is
opt-in, but TLDR-import units already default on.

Measured on the sharded route, 260 modules (`test_runner_new`):
- **Output:** the 229 objects and the linked binary are byte-identical, arm on
  or off.
- **HIR slope:** 2.1 MiB per module with the arm off, 1.0-1.2 with it on.
- **Full CLI, arm on:** 2.0 MiB per module.

The remainder is the symbol table, mostly import replicas; see above.

Measure with `SIMPLE_PHASE_RSS=1` and
`hir_rss_slope_budget.shs --phase-log`. Each child begins at a
`phase1:load_sources:seeded` line; shard children never write
`SIMPLE_MEM_SNAPSHOT_FILE`.

Traps:
- The row env's `SIMPLE_MIR_SHARD_WORKER_KB=11000000` cannot be admitted under
  a 12 GB tree budget (`memory budget cannot fit a MIR worker`). Use 9000000
  for local runs.
- On the full CLI, the shard child is already at 6.5 GB when parse returns,
  before HIR starts.

Record: `doc/08_tracking/bug/hir_mir_shard_retention_symbol_tables_2026-12-07.md`.

## Per-file unit child TLDR root (2026-11-15)

A unit child (`SIMPLE_FILE_WORKER_UNIT=1`) parses only its pick and resolves imports through TLDR summaries. Its root comes from `SIMPLE_FRONTEND_CACHE_DIR`; when that is unset (no `--cache-dir`), it falls back to `SIMPLE_UNIT_TLDR_ROOT`, which `run_unit` sets to `<hir_queue>/frontend`. If the root is empty, the child fails closed with `FILE-UNIT-E-NO-TLDR-ROOT`; it never falls back to the whole closure. Spec: `test/01_unit/compiler/driver/native_file_unit_frontend_root_spec.spl`. Bug: `windows_phase3_baseline_zero_objects_two_pass_forced_2026-11-15`.

## Preclosed alias index (2026-11-28, default ON)

Each per-file unit is a fresh process (`NativeFileUnitProcessInvokerV1.run_unit`), and every one re-ran `driver_preclosed_source_aliases_v1` over the whole frozen selection inside `load_sources`: about 75 s of a 92 s load and more than 10 GiB of growth on the Stage 2 full-CLI build, to append alias rows that are the same for every consumer. The first consumer with a HIR queue now publishes them to `<hir_queue>/preclosed_alias.idx` and later ones rebuild the rows with zero import resolutions (`driver_preclosed_alias_index_v1.spl`). `SIMPLE_PRECLOSED_ALIAS_INDEX=0` rolls back. Look for `[preclosed-alias] index hit|miss` in the build log.

- The stamp binds every row's path, authored path, module name and content hash, plus roots, snapshot root, library mode, cwd and the resolver's env keys. A new hidden resolver input must be added to `_pai_ambient_v1`.
- To time one unit child alone: capture a live child's `/proc/<pid>/environ` and `cmdline`, drop `SIMPLE_NATIVE_WORKER_CHILD_PARENT_PID`, and re-run it under a memory-capped scope with `SIMPLE_COMPILER_PHASE_PROFILE=1 SIMPLE_PHASE_RSS=1`.
- `pgrep -f '...--hir-shard'` matches the shell running it; write `[-]-hir-shard`.
- Still per unit: ~14 s request admission, the ~30 s surface release sweep, and the walk itself for the first consumer. See `doc/08_tracking/bug/unit_child_replays_preclosed_alias_walk_2026-11-28.md`.
- MIR shard children have no HIR queue. Since 2026-12-07 they share the index through `SIMPLE_MIR_SHARD_QUEUE` (`preclosed_alias_index_queue_v1`): shard 0 walks and publishes, shards 1-7 replay.

## Pre-HIR floor: scratch that never dies (2026-12-07)

The no-GC runtime frees nothing outside a transient scope, so a whole-inventory pass keeps all of its scratch. On a full-CLI MIR shard child the phase-1 floor at `parse:start` was 3.9 GB for ~96 MiB of source text.
- `sha256_text` widened the text to a `[u8]`: ~9.6 retained KiB per source KiB. Since 2026-12-08 it digests in its own scratch scope (seed JIT: 5 -> 2 objects, 33 -> 0.1 KiB per 4 KiB digest; native pending), so every caller is covered; `driver_scratch_sha256_text_v1` still works. Its three scope probes are declared in `sha256.spl` itself because freestanding kernel closures link it: a new extern in a `common/` module needs an arm64 shim (`src/os/kernel/arch/arm64/text_runtime_shims.spl`) and an x86_64 stub (`baremetal_stubs.c`). The interpreter keeps byte arrays out of the heap registry, so a retention spec must shell out to `SIMPLE_EXECUTION_MODE=jit` (`sha256_text_scratch_spec.spl`).
- `sosix_env_get_nullable` admits key and value through byte arrays: ~31 KiB per call with a long value. Never call it per row; `_driver_sync_scv_snapshot_cache_v1` now reads in scratch.
- The source interface index slices each body in its own scratch scope (`native_source_interface_fact_scratch_v1`) and promotes only the fact.
- Pattern: `transient_scope_begin` only when `transient_array_scope_state_v1() == 0`, compute, pause, `rt_transient_heap_promote` on the concrete answer, end; no writes to process containers inside the scope.
- Measure with `SIMPLE_PHASE_RSS=1`; gate: `test/05_perf/compiler/driver/prehir_floor_rss_budget.shs` (96 MiB + 150 KiB per source row). Result: `parse:start` 3943 -> 1294 MiB, `parse:returned` 6446 -> 4012 MiB.
- Record: `doc/08_tracking/bug/hir_mir_shard_retention_symbol_tables_2026-12-07.md` ("Pre-HIR floor").
- Parse phase (same day): `native_module_input_fact_snapshots_v1` built every module's fact set unscoped, 669 MiB of slice-digest scratch on the full CLI; now one scratch scope per module (`_native_module_input_fact_set_scratch_v1`). `parse:returned` 4023 -> 3385 MiB. The SHA-256 table and the registry lookup memo are warmed before the first scope. Marks `phase2:surface:loop:done`, `registry:freeze:done`, `registry:done`, `fact_snapshots:done` split the tail of phase 2; gate: `test/05_perf/compiler/driver/parse_phase_rss_budget.shs` (end: 96 MiB + 300 KiB per source row; highest in-phase RSS: 96 MiB + 440 KiB per row; a cut process over budget FAILs; interleaved or overlapping children and a phase-2 mark below `parse:start` are ERRORs; budgets may only go down, target 220). At release `92d3b9aa6b5` parse adds 2140 MiB (end 3481 MiB). RSS undercounts when the host swaps: one run read 1346 MiB with 13 of 15 GiB swap in use. Phase lines now end with the process's own VmSwap (`swap_kib=<n>`, read from `/proc/self/status` afresh on every line; scratch-scoped except while a scope is paused, where at most 256 unscoped reads per process are made; a failed read prints `swap_kib=unknown`); `parse_phase_rss_budget.shs` and `prehir_floor_rss_budget.shs` return ERROR on any non-zero value, on `unknown`, and on a process where only some lines carry the field; a log with no field at all gets a NOTE.
- RSS that grows without `rt_heap_live_bytes` + `rt_heap_aux_live_bytes` growing is not proof of fragmentation: those counters miss boxed struct values, runtime tables and untracked strings. Measured 2026-12-08 on the per-file parse loop (glibc `mallinfo2` and a live-bytes-per-call-site `LD_PRELOAD` shim): 1.4 GB of the 1.5 GB was in use. The registry freeze is the opposite case (+108 MiB live, +600 MiB RSS).
- Per-file owner rebuilds leak: a module-global container rebuilt inside the file scope is promoted with the frontend owners, and the container it replaces is permanent and never freed. `_aspect_declaration_begin_v2` copied 1,024 path states per file past its path cap (281 MiB and 4.09 M blocks on the full CLI); it now returns without copying when the rebuild would change nothing. `parse:returned` growth 2133 -> 1704 MiB. Same shape, still open: `representation_frames_v1`, the token interner dict, `reset_all_pools`. Probe: `test/02_integration/compiler/aspect_registry_path_cap_alloc_probe.spl` (native build only; the seed interpreter counters do not move). Gate budgets are now 240 (end) and 390 (highest) KiB per row.
- Three shapes of that leak, and their fixes (2026-12-08): (1) a rebuild that would produce equal containers is skipped, guarded by an `*_owners_borrowed_v1` flag that the owner snapshot and restore set, so a borrowed container is still replaced before any write (`aspect_registry`, `effect_registry`, `layer_eq_registry`, `rt_criticality_registry`); (2) a process-lived container that is filled inside the file scope keeps its grown table when the next reset drops it, so the owner must be born inside the scope (`core_token_text_intern_begin_source`, called by `lex_init_with_path`); (3) last-parse state that the caller no longer needs is released inside the running scope, before the promotion makes it permanent (`representation_parser_release_frames_v1` and `decl_pools_release_parse_scratch_v1` in the streaming surface loop). `rt_transient_heap_promote` walks persistent containers too, so a scope-born value stored into a persistent container is kept by the next owner promotion.
- Still open there: every post-scope reset (`ast_reset`, `lexer_release_parse_source_globals`, the interner reset) allocates fresh process-lived containers that the next parser init replaces inside the next scope (about 5 KiB and 26 blocks per file), and a retained (non-streaming) parse still promotes the decl pools' contents before the next `ast_reset` clears them in place (about 4 blocks per declaration). Native probe: `test/02_integration/compiler/parse_scope_scratch_alloc_probe.spl`.
- Record: `doc/08_tracking/bug/parse_phase_rss_growth_2026-12-07.md`.

## MIR shard worker: what a non-owned module keeps (2026-12-08)

The worker re-runs the whole frontend, but after HIR it keeps only two things per non-owned module: the promoted `ModuleSurface` (its builders' blocks are ~26 KiB per row; runtime bookkeeping tables add more, sized by block counts) and the interface-only HIR (~1.1-2.0 MiB per module). The AST is dropped before HIR and the source text is freed after it. Skeleton parse is a no-op here: with `SIMPLE_FRONTEND_CACHE=1` the streaming route reuses the warm full-source cache entry. Dropping `imported_layouts` from the interface projection is unproven: the typecheck lint reads its keys, and whether that pass sees interface modules in a shard child is not confirmed. The lever is interface-only symbol tables (`hir_import_replica_residency_v1.md` step 2, option 3), which needs the 73 provider-symbol readers in `50.mir` closed. Per row, a `build10`-sized worker (2,455 files, ~2,455-4,170 rows, 1,872 modules) is estimated at ~3.4-5.8 GB, 50-70 % of it interface HIR. Record: `doc/08_tracking/bug/native_build_worker_rss_growth_tip_builder_2026-12-07.md` §6.4-§6.5.

## HIR pool worker: one scope per module, store in a second one (2026-12-09)

A HIR pool worker's peak is a per-module spike, not a slope: it sits at a floor (1.1-1.3 GB in a replay, 1.6-2.0 GB between modules in a pool run) and spikes for 10-25 s on each 0.4-0.8 MB source. `lower_streaming_hir_shard_receipt_transaction_v1` ran parse, lowering, encode and the cache store in ONE transient scope, so the store's decode, sampled self-check and entry text (1.25 GB on `generated/hir_codec.spl`) sat on top of the dead AST and lowering scratch (1.6 GB). The default shard route now stages the encoded body to `{queue}/{sha256(path)}.hirstage` (`driver_hir_shard_stage_v1.spl`), ends the lowering scope, and runs the unchanged store in a second scope. Replay: process peak 4,609 -> 3,480 MiB, entries identical up to producer identity.
- Never move a blob between scopes by promotion: it is kept for the worker's life (~1.3 MB mean per entry). Cross by file, and pass only a bool.
- Phase split per large module (`SIMPLE_PHASE_RSS=1` probe marks, removed): parse 0.25-1.1 GB, lowering 0.7-1.1 GB, encode 0.18-0.37 GB, store decode 0.16-0.44 GB, self-check 0.67 GB when drawn (every 8th store; the first store of a worker draws it), scope-end tail up to 0.25 GB.
- Single-worker replay recipe: stop a full-CLI capture run after a few HIR terminals, reuse its `hirchild.*.{cmdline,environ}`, ledger snapshot and HOME (the package index snapshot lives in `$HOME/.cache/simple`), pre-publish foreign claim+terminal rows for every inventory path but the targets, empty HIR cache. The closure request identity binds the binary: capture once per binary.
- A pool worker's relayed stdout is capped at 1 MiB, so per-module phase marks never reach the coordinator log; read them from a replay.
- HIR cache entries differ between two runs by lane and frontend exe (line 1 header, line 2 checksum, line 4 parser binding = sha256 over the header). Compare with those three lines removed.
- Historical note (`cc69c198833`): the default `--entry-closure` route once failed before HIR with `file not found: --target`; do **not** pass `SIMPLE_FILE_WORKERS=0` for phased HIR/MIR without explicit user approval (`SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`).
- Record: `doc/08_tracking/bug/hir_pool_worker_store_stacked_on_lowering_scope_2026-12-09.md`.

## HIR loop scratch leaves (2026-12-07)

The retained HIR loop computes a cache key and a parser binding per module and calls `hir_cache_enabled` before every load. Their digests and env reads ran unscoped: ~730 heap objects of pure scratch per cache-hit module in a MIR shard child.
- In `driver_hir_cache.spl` use `hir_cache_sha256_scratch_v1(parts)` and `hir_cache_env_scratch_v1` / `hir_cache_env_is_scratch_v1` for anything called once per module. They fall back to the plain call inside an active scope.
- Scope leaves only. `hir_cache_key` as a whole writes `hir_source_text_hash_cache`; a memoised reader (`required_init_check_mode_v1`, `frontend_parse_cache_scope`) must be resolved before the scope opens.
- `MALLOC_MMAP_THRESHOLD_=65536` left HIR-end RSS unchanged but moved the later-half slope 1636 -> 1492 KiB/module, so the slope depends on allocator layout at equal growth. Count with `rt_heap_registry_count` / `rt_heap_aux_live_bytes` at loop points (probe build, not committed); each probe line costs 2 objects.
- The gate's later-half slope moves more than total growth (1642 -> 745 KiB/module against 382 -> 273 MiB on `test_runner_new`). Report HIR-end RSS and growth with it.
- What is left is the interface projection itself: ~2,360 objects per module (symbol rows, scopes), and 92 per module from `HirLowering.begin_module`.
- A stage2 of release `145b636bf83` never reaches a shard child on this row (`doc/08_tracking/bug/scv_incremental_admission_coordinator_rss_12gb_2026-12-07.md`); measure with PR #15228 reversed until that is fixed.
- Record: `doc/08_tracking/bug/hir_mir_shard_retention_symbol_tables_2026-12-07.md` ("HIR loop scratch").

## MIR shard child: what a staged batch leaves resident (2026-12-07)

A MIR shard child grows with every staged batch it flushes; `evict_mir_modules` frees nothing (no-GC runtime). On `test_runner_new` (260 modules, 8 shards) the largest child added 4,550 MiB over 32 modules. By segment:
- collect (`pool_prefetch:done` -> `collect:done`): 59 %. `build_cache.update_entry` re-emits the module's `.tldr` companion through an unscoped `parse_full_frontend` (`incremental_macro_input_root_record_v1`). OPEN: do not wrap it in a plain scope; the parse and `resolve_module_path` leave values in process caches.
- lowering: 23 %, mostly not tracked heap (the promoted MIR itself is small).
- SMF half (`batch:native:done` -> `batch:smf_parts:done`): 16 %. FIXED: `smf_record_module_parts_v1` compiled each module through the in-memory lane, whose scope policy is opt-in outside Cranelift. `codegen_smf_part_scope_enabled_v1` makes it default-on for built-in llvm (off with `SIMPLE_CODEGEN_MODULE_SCOPE=0`), with or without `SIMPLE_BOOTSTRAP=1`.
- The native half adds ~0: IR emission is scoped and the object tool is a child process.
- Phase marks for this split (with `SIMPLE_PHASE_RSS=1`): `aot:native_compile:pool_prefetch:done`, `aot:native_compile:collect:done`, `aot:staged_codegen:batch:native:done`, `aot:staged_codegen:batch:smf_parts:done`.
- Gate: `test/05_perf/compiler/driver/mir_staged_batch_rss_budget.shs` (256 MiB + 20,000 KiB per released module since 2026-12-08; a ratchet). It takes the highest phase line of each process and refuses (ERROR) interleaved children, a batch without `ok=true`, an RSS dip under the schedule value and a missing batch index; a child that dies over budget is a FAIL. At `622a42a3866`: growth 263-860 MiB per shard, largest process 2,836 MiB. The collect term is gone since #15285 (no `.tldr` companion root in a native-build BuildCache).
- Record: `doc/08_tracking/bug/mir_shard_staged_batch_rss_growth_2026-12-07.md`.
- Measuring it (2026-12-08): run the row from `env -i`. With the caller's environment, `LD_PRELOAD`, or a knob the HIR pool does not list (`SIMPLE_CODEGEN_MODULE_SCOPE` is one), the HIR warm-up pool is refused (`unsupported HIR worker environment key`) and every MIR child lowers HIR itself: a different lane.
- A stage2 built with `--runtime-path <seed runtime>` links the frozen hosted runtime archive of the seed. An edit under `src/runtime` does not reach it, so runtime-side changes cannot be tested through that vehicle.
- Compare outputs of two runs as content-hash multisets: object and capsule-receipt file names carry the per-run cache scope.
- What grows is not spread over the modules: a fifth of them keep 99 % of it. In the two that were profiled the live blocks come from one MIR lowering allocator each: `copy_assignment_short_provenance` (replaced by `MirBuilder.copy_local_short_provenance`) and `text_accum_release_v1.tar_inst_shape` (open). A call-stack heap profile through `LD_PRELOAD` names them.
- Full CLI: the coordinator peaks at 6.6 GB and a MIR worker passes 16 GB in its frontend re-run before `aot:staged_codegen:schedule`. The MIR stage is not the first blocker there.

## Per-file unit order index (2026-11-15, default OFF)

Each unit child used to run `worker_admitted_edges_v1` over the whole inventory, one import resolution per source, just to get the deps-first pick order. That order is the same for every unit of a build. With `SIMPLE_UNIT_ORDER_INDEX=1`, the first unit publishes the graph to `<hir_queue>/unit_order.idx` (pid temp file, then atomic rename). Its header records the inventory count and the sha256 of the path list. Later units decode the index, so they do zero resolutions. A missing, stale or garbled index falls back to the full walk. When the switch is off, behaviour is the same as before. Code: `src/compiler/80.driver/driver_unit_order_index_v1.spl`. Cost probe: `worker_admitted_sources_scanned_v1`. Spec: `test/01_unit/compiler/driver/unit_order_index_spec.spl`. Still O(closure), and not addressed yet:

Phase 1 skip-fresh (follow-up to #9479): with `SIMPLE_UNIT_ORDER_SKIP_FRESH=1` (off by default; it is ignored unless `SIMPLE_UNIT_ORDER_INDEX=1` is also set), a unit child reads the previous `unit_order.idx` before the index is republished. Index rows now carry an optional third column, the sha256 of the source content. A source is dropped from the pick order only when the header magic, count and path digest all match, its row hash equals the current content hash, and its HIR ledger terminal `<queue>/<sha256(path)>.terminal` is a `PASS` for that path marked `CACHE_STORED`. Any mismatch, a missing artifact or a garbled file rebuilds the source (fail closed). A changed stamp alone does not invalidate the per-file rows. Spec: `test/01_unit/compiler/driver/unit_order_skip_fresh_spec.spl`.
- phase 1 reads every source;
- line 271's advice scan runs over all contents;
- `worker_unit_pick_v1` stats a `.pick`/`.claim` file for each entry that is already taken.

## Cross-job unit resume (2026-12-23, default ON; `SIMPLE_UNIT_RESUME=0` is the kill switch)

Bug `unit_rerun_refronts_cached_units_2026-12-23` (verification pending: no CI rerun yet). A rerun over a restored cache ran the whole frontend for every unit whose objects were already cached, because the object-cache check sits after the frontend and skip-fresh above reads the per-pid `queue-*` ledger that the workflow cache step deletes. `driver_build/unit_resume_record_v1.spl`:

- **Record:** `<ledger root>/unit-resume-v1/<producer>/<key>.done`, one per module, filed by the worker (`native_file_unit_loop_v1.spl`, round finish) only after the unit exited 0 and the module's HIR and MIR rows are PASS. Temp file + rename, no lock. The ledger root is the parent of the `queue-*` directories, so the existing cache save keeps it and no workflow changes.
- **Key** (`unit_action_key_v1` encoding): producer (`file_worker_inc_producer_v1`: cache scope key + native-build arguments), module path, source digest, the unit-order full-content stamp of every loaded source, and `native_sources_fingerprint` (closure interfaces, also the MIR ledger identity). Any edit in the closure is a miss by design; the pick has no per-module dependency facts to narrow it.
- **Adoption:** the first unit child sweeps once per HIR ledger before its pick (`driver_source_parse_streaming.spl`). A row is adopted when its record parses, repeats the key, and its object passes `native_mir_shard_sidecar_reason_v1` (capsule receipt) or, without a capsule, hashes to the recorded digest. MIR row first (owner `resume`), then the HIR row. Everything else is picked normally.
- **All rows complete:** the last row in pick order is left to a normal unit, because only a unit's MIR phase publishes the MIR inventory the link reads.
- **SMF parts (OutputFormat.Both):** the record holds the part's sha256. The part is stored beside the record only when it is more than the cached object behind its 8-byte header (a manifest, or no object); otherwise adoption re-encodes it from the object and checks the digest. A record is adopted only when it has a part exactly when the build needs one.
- **Producer directory:** `unit_resume_producer_v1` = frontend/compiler scope + argv without `--threads`/`--jobs`/`-j` + `native_build_object_producer_identity` + the module environment fingerprint (minus `SIMPLE_SCV_INVENTORY_GENERATION`, `SIMPLE_SCV_SOURCE_INVENTORY_DIGEST`, `SIMPLE_NATIVE_BUILD_THREADS`, `SIMPLE_FILE_WORKER_SINGLE_LOW_MEMORY`). So `SIMPLE_NATIVE_CPU`, `SIMPLE_BOOTSTRAP_SKIP_MIR_OPT` and the other codegen variables miss. If any part is unavailable, resume is off for that build. Host CPU is not a part, so resume is off for the two builds that depend on it: `SIMPLE_NATIVE_CPU=native`, and a CPU set without `SIMPLE_NATIVE_BUILD_TARGET` (host AVX2 path). The coordinator prints `[file-worker] unit resume on producer=… scope=… object=… environment=…` or `unit resume off (<reason>)` once per pool; compare the digests between two jobs to find which part moved.
- **Race rule:** the sweep takes a row's `.pick` lease (under the sweeping unit's owner, `worker_unit_pick_take_v1`) before any claim, and releases it if the row stays unadopted. A row another unit holds is never adopted.
- **Not carried:** TLDR summaries and the parser-bound `.hirkey` row (a later unit treats an adopted import like any import without them).
- Spec: `test/01_unit/compiler/driver/unit_resume_record_spec.spl`. It runs on the interpreter; the compiled path needs a compiler built from the change (not yet done, see the bug record).

## Tuple-returning runtime externs (2026-11-15)

A stdlib `extern fn` call is FOREIGN origin; MIR reads a tuple result with raw `GetField` loads, but the process-run/cpuid owners return a registered SplArray. Both AOT backends route those calls to the raw-block `*_tuple` facades through ONE table, `runtime_tuple_result_facade(name, word_count)` in `src/compiler/50.mir/text_extern_abi.spl` (runtime and foreign origin; source origin keeps its callee). A new tuple-returning extern must be added there or to the named unrouted list in `test/01_unit/compiler/backend/runtime_tuple_result_facade_census_spec.spl`. Oracle fixture: `test/fixtures/native_process_run_tuple_abi/main.spl`. Record: `doc/08_tracking/bug/native_tuple_returning_externs_without_facade_2026-11-15.md`.

## SMF half of `--mode dynload`: never fold byte arrays per module (2026-11-18)

`out = bytes_concat_copy_v1(out, part)` inside a per-module loop re-copies the whole prefix into a fresh array each time, and the native runtime never reclaims the superseded array, so N modules retain about N/2 copies of the image. That killed a fully linked Phase 3 at 52 G in `phase=smf_package`; a 397-module closure reproduces it under a 12 G cap in 11 s. Assemble with one `out` and `out.push(byte)` (`smf_object_spool_assemble_v1`, `smf_parts_assemble_manifests_v1`, `serialize_smf_dependencies`). The staged binary is renamed only after the driver returns Success, so an OOM in the SMF half loses the linked output. Sum the running totals of the `.smfpart` sizes to predict the old cost. Record: `doc/08_tracking/bug/smf_package_quadratic_assembly_oom_2026-11-18.md`.

## Cache scope retention never runs in a build's children (2026-11-24)

`_compile_to_native_with_backend_session` removes `cache/s<32hex>` scope directories idle for 6 hours (`disk_bound_keep_newest_dirs`, idle = newest mtime of the scope dir and its direct children). It ran in every shard worker batch and in the link child, so a build longer than 6 hours deleted its own early objects and failed at link with `MIR shard module object missing`. Retention is now gated by `native_cache_scope_eviction_role_allowed_v1` (false under any shard/worker/unit/link role env), and every ledger row naming an object refreshes that scope's `.last-use` marker (`disk_bound_mark_dir_used`). When adding a new child role env, add it to that predicate. Bug: `doc/08_tracking/bug/native_cache_scope_evicted_during_long_build_2026-11-24.md`.

## Cache scope retention at coordinator start (2026-11-24 follow-up)

With the gate above, no process of a sharded or coordinator-lane build pruned scopes. The top-level coordinator now runs the pass once, after build-start memory admission and before any prepass, resume adoption or worker spawn: `native_build_cache_scope_retention_at_start_v1` (`src/app/cli/native_build_main.spl`; called from `run_native_build_worker_inner` and bootstrap's `_bootstrap_admit_native_build_memory_v1`). Gate: `native_cache_scope_start_retention_due_v1` (role env, grouped/export child, role flag in argv, inherited `SIMPLE_NATIVE_CACHE_SCOPE_RETENTION_DONE`). It first refreshes `.last-use` for scopes named by the `mir-run-latest` ledger. It runs only for an explicit `--cache-dir`; default and `planner-`/`collection-` cache directories are not pruned by sharded builds. No live-build marker exists, so concurrent long builds should use separate `--cache-dir` directories. Limits: `doc/08_tracking/bug/native_cache_scope_evicted_during_long_build_2026-11-24.md`.

## 2026-11-29 Owner Target Architecture: Unified `.shs`, P3 & P4a -> P4b Dynlibs (Landed macOS + Tiers 1–2)

**Landed baseline (`work/macos-spy-dynlib-unified-shs-ci-20261129`) & continuity rule:** `scripts/bootstrap/build-phase3-phase4.shs` (`#!/bin/sh`, `set -eu`, top-12 `PROTECTED BOOTSTRAP SCRIPT` banner), thin `.sh`/`.bat` wrappers sealed in `config/check/bootstrap_protected_scripts.sdn`, CI guard `scripts/check/check-protected-bootstrap-user-permission.shs` (`.github/workflows/{required-gates,bootstrap-scripts-contract}.yml` requiring `allow-protected-bootstrap-change` PR label or `ALLOW_PROTECTED_BOOTSTRAP_SCRIPT_EDIT=1`), and full macOS spy + `.dylib` (`DarwinLlvmFlagGuardCandidate`, `driver_xray_policy.spl`, `driver_xray_llvm_link.spl` + `driver_aot_native_output.spl`, `xray_llvm_runtime_darwin.c` append-only segmented slot table + `_dyld_register_func_for_add_image` + `__simple_darwin_xray_host_edge_v1`, `XrayDarwinFlagLeafV1`, `XrayBackendV1.darwin*`). **Continuity:** any already-running bootstrap (e.g., active `mac_rc` Stage-4 build) finishes undisturbed first; Tier 1 changes apply when each platform begins its **next new bootstrap**.

1. **Unified `.shs` Cross-Platform Entrypoint (`scripts/bootstrap/build-phase3-phase4.shs`):**
   - Portable POSIX `#!/bin/sh` (`set -eu`) script across Windows (`mingw` default / `msvc` optional, `x86_64` & `aarch64`), macOS (`arm64` & `x86_64`), Linux (`x86_64`, `aarch64`, `riscv64`, `gnu`/`musl`), BSD (`FreeBSD`, `OpenBSD`, `NetBSD`), and SimpleOS (`x86_64`, `aarch64`, `riscv64`); `--path-check --phase=all` emits `actions=17` (non-Darwin) / `actions=19` (Darwin).
2. **Phase 3 (`P3a -> P3b`) — `one-binary` Default + Spy-vs-Plain Debug (`G-P3-HOST-SPY`):**
   - `LINK_MODE` defaults to `one-binary` (`libsimple-primitive-<os>-<cpu>.a`, `--source src/compositions/backends_host_only`, zero optional `src/plugins`, `@when(arch = ...)` ISA gating in `native/mod.spl`). Builds in **spy debug** (`--profile=dev --debug --no-strip --xray`, `xray=1`) on spy-capable hosts (`darwin-{aarch64,x86_64}`, `linux-{x86_64,aarch64}-gnu`, `windows-x86_64`), and **plain debug** (`--profile=dev --debug --no-strip`, no `--xray`, `xray=0`) on platforms without spy yet.
3. **Phase 4a (`P4a`, FIRST in Phase 4, blocks `P4b`, `G-P4A-DYN-SPY-SANITY`):**
   - Runs `cli-debug-xray` -> `dynlib-backends-debug` -> `dynlib-backends-sanity` with `--xray` when spy-capable else plain debug (`--profile=dev --debug --no-strip`); any mandatory failure blocks `P4b`.
4. **Phase 4b (`P4b`, SECOND in Phase 4, Gated on `P4a` PASS, `G-P4B-RELEASE-DYN`):**
   - Runs `cli-release` -> `dynlib-backends-release` -> Stage-5 essentials (`--profile=prod --release --strip`, zero `--xray`).
5. **Priority Tiers 1–2 & SimpleOS SMF `dynload`:**
   - **Tier 1 (next new bootstrap):** (1) Linux `x86_64`/`aarch64` `gnu` `dynlib` plugins + `dl_iterate_phdr` DSO spy; (2) Windows `aarch64` `gnu` + `x86_64` `gnu` (plain debug on `windows-aarch64` until ARM64 spy); (3) SimpleOS complete `P3 -> P4` using **SMF role-2 `dynload`** (`simpleos_smf_dynload.spl`, `loader_api.spl` `loader_dynopen_smf_library_bytes_for_arch`, `dynsmf_session.spl`, `dynsmf_component_bridge.spl`, `smf_enums.spl`) in plain debug until `bm_spy_emitter` lowering lands.
   - **Tier 2 (deferred after Tier 1):** Linux `musl`, Windows `aarch64` `msvc`, BSD (`FreeBSD`/`OpenBSD`/`NetBSD`), `linux-riscv64` in plain debug.
6. **Cross-References & SSpec Gates:**
   - Detail design: `doc/05_design/compiler/backend_dynamic_plugin_build_groups.md` (§§9–10)
   - Master plan: `doc/03_plan/compiler/phase3_first_dynlib_architecture_bootstrap_2026-11-18.md` (§§20–21)
   - System test plan: `doc/03_plan/sys_test/backend_host_static_and_dynlib_per_platform.md`
   - System specs: `test/03_system/app/compiler/feature/backend_host_static_dynlib_{common,linux,windows,macos,bsd,simpleos}_spec.spl`

## MIR shard PASS is published per staged batch (2026-11-30)

A MIR shard worker used to publish every PASS terminal after its last staged
batch, so a worker killed mid-run left all its claims bare and the coordinator
sealed finished modules CRASH (Phase 4 run7: 352 CRASH rows, 320 finished).
`hir_shard_recovery_seal` was never the defect: it skips rows with a terminal.
The staged batch flush now calls `native_mir_shard_publish_batch_v1` for a
cleanly emitted batch; a failed or withheld batch and both-output builds keep
the end-of-run publication. `SIMPLE_MIR_FORK_WORKERS` now collapses the pool to
one root worker on the Stage 4 capsule route too
(`native_build_mir_fork_root_plan_v1`); if the root declines to fork, the
capsule route falls back to in-process MIR, as the classic route does. Bug:
`doc/08_tracking/bug/mir_shard_worker_death_seals_finished_claims_crash_2026-11-30.md`.

## Coordinator polling must run scoped, HIR pool included (2026-12-08)

The coordinator is single-threaded and no-GC: per-poll garbage outside a transient scope grows it linearly with wall time, not with work. On the full CLI it grew 0.88-0.91 MiB/s for the whole HIR warm-up pool (0.6 GB at pool start, 6.6 GB at its end), which alone kept every MIR worker out under a 12 GB tree budget (coordinator peak + 9.0 GB floor).

- `run_ledger_shards` scopes the once-per-second live host probe and the peak-record write for every label, `hir-shard` included. HIR owners are child processes observed synchronously; nothing runs between begin and end.
- Per round, a running HIR owner is checked with `WorkerHirOwnerV1.tick_is_steady_v1` inside a scope (only the bool crosses); `tick()` runs only when something changed. Never wrap `tick()` itself: it reassigns `reservations` and reason strings.
- Profile a coordinator with an `LD_PRELOAD` heap shim that `unsetenv`s `LD_PRELOAD` (and its own knobs) in its constructor; otherwise the HIR pool refuses the environment and the coordinator under test never runs the pool.
- `/usr/bin/time -v` max RSS on a native-build is the largest reaped descendant (a HIR worker), not the coordinator; read the coordinator from a per-pid sampler or its own `coordinator peak ... kB` line.
- Record: `doc/08_tracking/bug/hir_pool_coordinator_unscoped_poll_growth_2026-12-08.md`.

## Code layout phases reach the LLVM link order (2026-12-12)

`@layout(phase=...)` used to stop in the parser (not in
`parser_pending_asm_placement`), so `MirFunction.layout_phase` was always
`None`. Now: parser -> bridge -> `FunctionAttr.layout_phase` ->
`MirFunction.layout_phase`; the LLVM emitter defines functions in
`layout_link_order` (solver phase groups) and `compile --layout-optimize`
(`CompileOptions.layout_optimize`, routed through the pure-Simple driver; the
driver stamps phases + `align 4096` on each group's first non-`@naked`/`@section`
function into MIR via `layout_optimize_module`, so no env flag and the MIR
identity keys it) pads the groups. lld and mold keep `.text.<fn>` input order
under `--function-sections`/`--gc-sections`/`--icf=all`; no ordering file. Identity when neither is present; without the flag only annotated
functions move, and groups keep the sorted order, never Dict insertion order. Traps: a fixture named
`init_*` / `error_*` goes green from the solver's name heuristics without the
attribute; a tiny startup fn is inlined away in the seed ELF. The deployed seed
never runs this lane, so the ELF check is pending a self-hosted binary:
`doc/08_tracking/bug/native_cli_ignores_layout_phase_2026-12-11.md`.

## Worker pools default to a 6 GiB whole-tree budget (2026-12-16)

Owner rule: coordinator plus every worker fits 6 GiB. `shard_pool_live_tree_worker_budget_kib_v1`
(`src/app/cli/shard_mem_clamp.spl`) now defaults the tree budget to 6 GiB (less on a smaller host or
cgroup `memory.max`) when neither `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB` nor
`SIMPLE_PROCESS_TREE_RSS_CAP_KIB` is set; before, "undeclared" meant no tree bound at all. Every
`run_ledger_shards` pool (hir-shard, mir-shard, file-worker; `--entry-closure` and positional entry)
admits against it per spawn, re-reads it each 1 s probe against the coordinator's current peak, and
always keeps one worker (serial floor, never a refusal). The parse fan-out, which spawns outside the
pool, is bounded the same way. A larger tree is an explicit `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB`.

Traps:
- A worker's price is its SUBTREE. A file worker is a ~300 MB `run native_build_worker.spl` wrapper
  whose batch child holds the 2-3 GB; the wrapper's own `VmHWM` priced a worker at a tenth of its cost
  (probe: 1588 kB before, 318092 kB after, for a wrapper around a 300 MB child).
  `native_build_live_children_peak_kib_v1` walks `/proc/<pid>/task/<pid>/children`.
- HIR owners carry no pid in the pool (occupancy markers); they are measured as the coordinator's own
  children.
- Start-time counts (`shard_threads_mem_cap`, the file pool's price scaling) are NOT fed the default:
  their static 2-9 GB prices would refuse or serialise every build. `[file-worker] workers=4` still
  prints; read `peak_live_workers=<n>/<window>` and the `[<label>] tree budget:` line instead.
- Fresh cache (2026-12-17): under the default budget a pool with no recorded and no completed worker
  peak runs ONE worker (`shard_pool_unmeasured_window_v1` clamps the dispatch window, so the MIR
  peer export agrees) until a worker is reaped clean (with its full-lifecycle peak where measurable;
  a clean reap alone releases it where no probe works), then widens. A live sample
  is not a measurement (it is the ~300 MB wrapper). A recorded peak (warm cache), an explicit
  `SIMPLE_*_SHARD_WORKER_KB`, an explicit budget or an enforced cap keep the old window.
- Nested pools (2026-12-17): at spawn the pool hands each child its admission price, bounded by the
  room beside the live children (`shard_child_tree_grant_kib_v1`), in `SIMPLE_SHARD_TREE_GRANT_KIB`;
  never 0 (0 reads as unset and restores 6 GiB), never more in sum than the worker budget. Exported
  only under the default budget or by a pool that was itself granted. Only the live tree budget reads
  it, never the start-time counts or per-file prices, which a small value could refuse. The coordinator sets it
  around `process_spawn_async` and restores it at once, or its own next probe reads the child's share
  as its budget. HIR owners do not inherit process env: the grant rides in the per-owner profile
  environment (`worker_hir_owner_environment_v1`) and the key is in the tool-build allowlist.
  Log: `grant-v1 incoming=` on the `tree budget:` line and `grant-v1 child`.
- The pool inside a file worker is the llc codegen pool (`driver_aot_codegen_pool_v1`), which never
  read the tree budget: it admits on host headroom and cgroup spare, and its children are priced into
  the worker's measured subtree peak. Clamping it to the grant was tried and dropped: the forked
  child's resident RSS (CoW-shared) ate the grant, llc fell from 4 to 1-2 workers, (b) went 269 s ->
  364 s, anon peak 3.04 -> 3.06 GB (no gain).
- `native-build` AND its `run src/app/cli/native_build_worker.spl` worker are compiled into Stage 2
  (`main_and_help.spl` imports `run_native_build_worker`): a driver change needs a Stage 2 rebuild.
  Check the log tokens above before calling a run an "after".
- Bug: `doc/08_tracking/bug/db/native_build_tree_rss_no_default_budget_2026-12-16.sdn`. Specs:
  `test/01_unit/app/cli/shard_tree_default_budget_spec.spl`, `shard_tree_nested_grant_spec.spl`.
- Measured on the Rust seed running the driver from source (sha256 8fa24ec3f70f7103, MemoryMax=16G,
  `--threads=4`): `--entry-closure` 16.26 GB and OOM-killed before, 9.11 GB with one worker subtree
  after; positional entry 16.02 GB and OOM-killed before, 9.03 GB after. The seed lane cannot reach
  6 GiB: an interpreted coordinator is 3.1 GB and a worker 2.9 GB before its batch child. Stage 2 not
  measured (needs a rebuild).
- `memory.peak` of a scope counts page cache: one binary on one build read 5.63 GB and 4.37 GB in two
  runs. Sample `anon` from `memory.stat` beside it.
- Stage 2 measured 2026-12-17 (MemoryMax=6G, anon peak): 41b6e787 vs e30f0cfa (this fix, rebuilt):
  `--entry-closure` fresh 3.79 vs 4.16 GB (301 vs 305 s), warm 3.65 vs 3.70 GB (201 vs 205 s),
  positional fresh 3.04 vs 3.06 GB (269 vs 262 s). The full CLI (`src/app/cli/main.spl
  --entry-closure --source src`) is OOM-killed at 6 GiB on both after ~3 min: ONE worker process
  reaches 5.1-5.2 GB anon beside a 0.9 GB coordinator; admission already runs one worker.

## Per-file unit HIR: typecheck reads one project type index (2026-12-17)

- Trap: a unit's per-target HIR tail grew 0.4 s -> 11.6 s with `cached` (modules loaded so far), because
  every typecheck receipt re-ran `register_project_type_methods(phase_hir_modules)` on a fresh context
  (targets x closure). Non-target rows skip the receipt and stay at ms.
- Now `HmProjectTypeIndexV1` (`src/compiler/30.types/type_infer/project_type_index_v1.spl`) registers each
  module once; receipts read it through `HmInferContext.project_layer`. Sync happens outside the receipt
  scope at transient state 0. `SIMPLE_HIR_PROJECT_TYPE_INDEX=0` restores the old path. The streaming phase
  logs `[hir-project-index] registrations= rebuilds= layered= fallback=`.
- Memory trap: registration keeps about 0.45 MB of `values()` scratch per module unless it runs in a
  transient scope. The index registers each module in its own scope and promotes only the table delta. Its
  probe peak is at or below the old path in every shape, including 1 target over 1,850 modules (3.09 vs 3.86 GB).
- The largest remaining late-unit term is interface HIR loads (about 1,850 per unit, about 0.28 s each; each
  decodes all bodies, then drops them).
- Bug: `doc/08_tracking/bug/compiler_cli_native_build_unit_reparse_2026-12-17.md`. Spec:
  `test/01_unit/compiler/types/project_type_index_incremental_spec.spl`. Probe:
  `test/01_unit/compiler/types/project_type_index_probe.spl`.

## Per-file unit HIR: interface-load attribution (2026-12-17)

- A late unit (h12) loads ~1,860 modules per worker: 1,382 TLDR import rows (`hir_unit_import_interface_load_v1`),
  413 streaming interface-only rows, 64 full targets. Seed probe, per ~940 KB entry: envelope 49-60 ms (sha256
  only 5), decode 45-61, promote 17-21, scope end 28-39.
- Trap: bodies are NOT the bulk. The interface projection re-encodes to 825 of 942 KB, so a body-free sidecar or
  a skip-body decode saves at most ~15% and costs ~1.6 GB of disk. Fewer loads or a smaller interface is the lever.
- Fixed: the settle wait read the 1.8 MB inventory before checking the sidecar (6 ms + 11.4 MB per row; only rows
  in the first 60 s of the loop wait); the envelope split twice and joined three times (now 1/1, 27 -> 11 ms).
- `[tldr-fallback] ... fact=summary-rejected:<rule>` names why a clean summary fell back to source; 323 of
  348 in boot-s6 were `untyped-fn` (return type inferred from the body; not closable with a `pass` stub).
- Bug: `doc/08_tracking/bug/compiler_cli_native_build_interface_load_2026-12-17.md`. Probe:
  `test/01_unit/compiler/driver/hir_interface_load_probe.spl` (modes full/split/measure/diff/import).

## Type inference registers facts: scope it with a module batch (2026-12-24)

- The trait solver writes reverse-reference facts into process-wide lists. A transient scope around type
  inference needs `reverse_reference_module_begin_v1`, seal before scope end, publish after, abort on rerun.
  Without it the cache save read freed texts: simple-p3 crashed in 10 of 20 one-module builds.
- `[reverse-reference] WARNING registration inside a transient scope` prints family, source and the last named
  scope (`reverse_reference_note_scope_v1`; an unnamed scope shows the one before it). That scope lacks the batch.
  The build stays correct, but every family counts as incomplete and more is rebuilt.
- Never fill a module-level list or dictionary while a transient scope may be open. A new array, `push` and an
  index store all allocate in that scope. `remove` is safe: it only moves slots. Otherwise pause and promote. Record: `doc/08_tracking/bug/db/typecheck_scope_leaves_freed_unit_queues_2026-12-24.sdn`.
- Record: `doc/08_tracking/bug/db/native_build_reverse_reference_facts_freed_with_typecheck_scope_2026-12-24.sdn`.

## Neither `push` nor an index store promotes (2026-12-24)

- Native code makes a new text object for the slot of a list or dictionary, also when a stored text is written
  back. In an open transient scope that object belongs to the scope, even if the container lives as long as the
  process. `remove` only moves slots.
- A process-wide table therefore takes entries only outside a scope (`span_intern_v1.spl`), or its owner
  promotes it after pause. A paused scope cannot be resumed.
- A freed key is not just a miss: a new copy of the same text can get its address, and the lookup then succeeds.
- Record: `doc/08_tracking/bug/db/span_intern_path_freed_with_transient_scope_2026-12-24.sdn`.

## Admission checks run once per process (2026-12-31)
A per-file worker verifies the compiler image, the inventory generation and the snapshot manifest in full once; later checks in that process compare the kernel identity (`scv/compile_blob_witness_v1.spl`, `driver_build/running_image_digest_v1.spl`). Inventory and manifest are verified through one descriptor (two opens of a path can reach two files) and remembered only on ext2/3/4 and only without a writer (`held_file_changes_show_v1`): a writable mapping can change bytes without a new ctime. No trust crosses processes and shared chunks are never covered. Never use `pri` on a struct field in compiler code with a positional constructor: the Rust seed counts it as a field (`doc/08_tracking/bug/seed_pri_field_is_an_extra_struct_slot_2026-12-31.md`). Check admission changes with a seed build of `test/01_unit/lib/scv/native/admission_once_main.spl` (16 s) before a compiler build.
