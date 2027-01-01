# Compiler Driver Layer Expert

MIR progress uses actual per-module fatal/context/ICE classification and the
common processed-minus-cached-minus-failed calculation. The logger's console,
events and snapshot share that calculation; a terminal failure reuses only
matching complete parent accounting. Unclassified or interrupted counts stay
unknown. The Windows logger diagnostic exceeded the cap before object output;
actual compiled reporting remains unqualified. See
`doc/08_tracking/bug/mir_progress_failed_modules_reported_success_2026_10_12.md`.

## Current bounded archive activation (2026-10-12)

The production controller owns a compilation generation before source loading,
then performs actual selected-source HIR transactions, journal publication and
genuine weave/current/mono/final issuance. MIR must consume the private final
repository in borrowed body scopes, retaining physical names and independent
logical specialization owners. Every new compilation resets the previous
generation after the native no-op fast path; cleanup revokes the final reader
only after MIR and code generation finish. Diagnostic publication must preserve
the original ordered counts, including failures already published by the real
validator or mono pass.

The initial orchestration admission targets managed native AOT, complete
streaming source inventories, enabled nonshard HIR cache and an explicit runtime
bundle. Actual ambient bootstrap routes retain their established semantics;
the full-native borrowed MIR consumer does not admit bootstrap-flat lowering.
Cold full-inventory and demand routes retain their existing owners. Routing is
derived after source loading and parsing publish the actual selection and
inventory; projected/nonstreaming routes require their own custody proof. Source review
and authored controls do not establish native activation or memory improvement.
Attempt13 compiled1,297 files and failed the extracted MIR field-type defect;
the incoming typed `field_type` correction awaits a fresh bootstrap. See
`doc/08_tracking/bug/phase2_matrix_strict_stage2_error_family_2026-10-09.md`.

Mission-critical V2 bootstrap/admission status is owned by
`doc/03_plan/sys_test/mission_critical_infra_hardening_v2.md`; its active owner
failure is `doc/08_tracking/bug/stage3_selfhost_exit_139_2026-08-14.md`.

## Role
- BSM P2: `CompilerDriver.compile()` opens a `BuildSession` (`ctx.session`, log `build-session: id=<S>`) before source loading; HIR lowering publishes flat HIR rows via `driver_publish_flat_hir_row_v1` (adopt-then-append with a session, legacy promote without).
- BSM P6: `compile()` = begin -> `compile_in_session_v1()` -> `session.end(session_kept_values_v1(result))`. Callers reading `driver.ctx` products after compile (generate_headers, collection-plan explain, cold full-index) set `ctx.config["build-session-retain-products"]="1"`; any other post-compile ctx read points into freed session memory.

Own source discovery, import closure, phase orchestration, execution-mode
selection, and compiler-driver performance under `src/compiler/80.driver/`.

## Source-loading invariant

- `Check` mode loads only the requested checking scope.
- `Interpret` mode keeps the explicit entry bounded and lets the interpreter
  module loader resolve imports lazily.
- Native entry-closure mode loads the transitive closure selected by
  `SIMPLE_NATIVE_BUILD_ENTRY` and suppresses whole-project bulk loading.
- The entry-closure collector excludes documentation fixtures beneath `/doc/`,
  but must retain explicitly imported executable modules under `src/app/doc/`.
  The regression is `driver_source_loading_spec.spl`'s application-doc closure
  case; do not broaden the exception to arbitrary documentation trees.
- Other project compilation modes may bulk-load the self-hosted compiler roots
  where their global compilation model requires it.

## Formal Verification 2.0 invariant

`CompileContext` retains `AssuranceStrictnessV2.Verified` while frozen V1
consumers conservatively project it to `critical`. A `verified` compilation
must not lower string-only direct calls and then claim a closed MIR/VIR path.
Until the frontend captures resolver `SymbolId` decisions and finalizes
`ResolvedDirectCallManifestV1` after complete MIR construction,
`CompilerDriver.lower_to_mir` must fail with
`FV2-E-CALL-MANIFEST-PRODUCER`. Do not weaken this to a name lookup or bypass
it with a bootstrap/entry-closure path; runtime and generated calls require an
explicit external-boundary model.

Do not reuse the native-only entry-closure environment flag as a shortcut for
interpretation: downstream HIR/MIR branches attach native/bootstrap semantics
to it. Keep the interpret exclusion explicit in
`driver_source_pipeline_loading.spl`.

## Performance evidence

The compiler-loader negative-cache and packed-byte performance handoff lives at
`doc/03_plan/sys_test/compiler_loader_script_crosslang_perf.md` (plan content
accepted; operational reconciliation pending; feature verification blocked).
Preserve its
distinction between facade failed-existence probes and filesystem syscalls, its
caller-sensitive cache key and reset generation, and its admitted-self-hosted
evidence rule. Live feature verification remains blocked by two distinct
prerequisites: the older deployed candidate's wrapper/help admission segfault,
and historical lane-A Stage3 context corruption after a clean 603-file parse.
Fresh r3 remains unproved: its first process was intentionally stopped before
Stage 2 admission so review corrections could be source-frozen; partial output
is not authority and no verdict/cycle was consumed. The latter is tracked at
`doc/08_tracking/bug/build11_stage3_compile_context_corruption_2026-08-14.md`.

For a one-file interpreted entry, measure wall time and max RSS through the
normal `bin/simple` command. A run that never reaches user code is source-loader
cost, not workload cost. Preserve the normal CPU guard; raising it is diagnostic
only and cannot be passing evidence.

Focused contract:
`test/01_unit/compiler/driver/interpret_lazy_project_sources_spec.spl`.
MCP end-to-end witness:
`test/02_integration/app/mcp_stdio_integration_spec.spl`.

Typed-storage native codegen freezes deep-copied module-qualified evidence
before cache lookup. The parent then creates class-handle MIR+storage capsules;
the builder callback sees only the frozen batch and module name. Revalidate
complete MIR/storage identity before and after codegen, bind object bytes and
size in the result receipt, and publish cache checkpoints only through the
parent completion hook. Do not call this real concurrency: the current
builder branch batches sequentially, and process workers need a complete codec.

## Separate RV64 Stage 3 MIR receiver corruption handoff (2026-08-14)

This is not the Build11 compiler-loader frontier above. The RV64 prerequisite
bootstrap reaches HIR with zero errors, then its
Stage 3 log ends in MIR method-call lowering with an impossible receiver local
ID. Inspect `method_calls_literals.spl` receiver resolution/writeback and the
`value_struct_layout.spl` push-heavy caller shapes. Do not claim the direct
`CompileContext.error_count_value` reads fixed the root cause; require an exact
native reproducer, adjacent aggregate/method-call regression, and a fresh
Stage 4 essential-tools receipt. Tracking:
`doc/08_tracking/bug/stage3_selfhost_post_hir_segfault_2026-08-14.md`.
## Restart12 bootstrap/deployment status (2026-08-14)

The current Stage 2 compiler is bootstrap-only. The static-owner receiver
frontier is repaired; a later GDB run proved the next Stage 3 exit 139 at
aggregate `HirType` transport from `maybe_copy_array_value` into
`remember_local_hir_type`. Keep that metadata owner-local and cross the helper
boundary with scalar source/destination IDs. The focused native regression is
green, but Stage 3/4 remain unadmitted, so do not advertise SPipe, deployment,
or release admission. Current owner and resume condition:
`doc/08_tracking/bug/stage3_post_file_copy_exit139_2026-08-14.md` and the
canonical deployment plan.

Phase-1 source loading owns closure COMPLETENESS, and its line cursor mixes
units: `text.len()`/`text[a:b]` are byte-indexed, `char_code_at` is
char-indexed. `_driver_line_end` now returns a `(byte, char)` pair and both of
its callers advance both cursors together; do not reintroduce a single cursor.
A truncated closure does not fail here — it fails much later in HIR as
`unresolved type`, attributed to the wrong file. Verify closure size at
`[build] source_closure N/N` before believing any HIR error attribution.
See `doc/08_tracking/bug/simpleos_wm_vulkan_cross_arch_rows_blocked_2026-08-31.md`.

- 2026-09-05 gpu_frontend_offload: default-off frontend offload switch (`structural_contracts/frontend_offload_switch.spl`, driver gate in `80.driver/driver_source_pipeline_parsing.spl`) — see `doc/00_llm_process/feature_expert/gpu_frontend_offload/skill.md`.

## Phase 3 archive publication journal (2026-10-12)

The inactive `cache/driver_hir_archive_journal_v1.spl` owner records actual
registration calls and logical alias events. Publication failure retains the
pending event and closes registration without minting a successful schedule.
Owned verification scopes reclaim cumulative metadata scratch. The native
`journal` fixture requires 13 checks and the canonical managed runtime/tool
authority. These checks remain unrun; production admission still requires the
actual surface visit order, distinct layout order and post-HIR transformed-body
prerequisites.

`cache/hir_mono_verification_use_v1.spl` independently replays immutable actual
applied selections and produces a fresh real verifier report (`verification`,
18 native checks pending). `cache/driver_hir_post_validation_fact_lease_v1.spl`
reads full original bodies inside borrowed leases, yielding body-free DTOs
(`postfacts`, 26 native checks pending). Production owners must bind actual
ordered indexes, RT capabilities and transformed parents; these helpers alone
do not activate the pipeline or grant final admission.

`cache/driver_cold_hir_source_capture_plan_v1.spl` performs actual pinned SCV
generation, snapshot, canonical generation text, selected-source, full-inventory
CFG and count checks in one owned inventory scope. Only first-physical-source
capture input rows escape. The retained cold typed-receipt helper shares the
same source validators at its original check points, preserving first-physical
deduplication and independent ABI failure collection. The new source factory is
inactive and does not publish ctx receipts or admit transformed bodies; four
new boundary examples and full SCV/native integration remain unrun.

The retained full-inventory emission loop now calls
`cache/driver_cold_hir_emission_lease_v1.spl` after complete typed ABI receipt
collection. Its owned wrapper promotes the fresh emission/failure Result and
cache diagnostic owner; it preserves the prior cache warning alias and never
promotes the input HIR. The archive module helper
uses the same actual borrowed emitter/witness implementation. All-success ctx
publication and original error categories remain; two new compiled examples
are unrun. This is scoped retained-path emission, not full pipeline activation.

`cache/driver_hir_archive_schedule_v1.spl` and the actual CompilerDriver capture
wrapper replay the frozen streaming surface/source owner, independent authored
aliases, shared visit producer and separate physical layout schedule. A shard's
all-source recipe cannot admit full publication. The `schedule` and
`schedule_shard` native selectors each require 13 checks in a fresh runtime
process; both remain unrun. Aspect policy replay now accepts explicit actual
ordered claim DTOs without registry mutation. Genuine source/policy and
transformed-body ownership remains required before production activation.

Distinct `mono_archive_current_body_v1` frames and fresh current registration
preserve the unresolved original parent instead of reusing stale declarations.
The actual publisher rereads full current bodies and recollects their rows.
The `current-registration` selector requires 13 native checks, still unrun.
Explicit aspect/layer/effect/RT claim replay avoids installing another
compilation's registries; the real driver still must capture and bind all actual
source/policy inputs. Borrowed MIR lowering uses the existing complete lowering
implementation and leaves scope/output promotion to its caller. These are
inactive mechanical prerequisites, not a final repository or admission token.

`cache/driver_cold_hir_weave_body_v1.spl` reads a separate complete
`post-hir-weave-v1` artifact for cold ABI/SMF/witness capture before optional
quiet resolution. It shares the byte grammar with strict current mono bodies
without changing their resolved-stage bytes/key/API. The `weave-cold` selector
requires 14 actual-body native checks, unrun. The real driver prerequisite owner
must authenticate both stage boundaries and the original returned cold capture.

The post-HIR `*_selected_in_owned_scope_v1` readers accept actual captured-policy
walker selection. Ambient wrappers remain unchanged, and global/local HAL
overrides remain mandatory. The `postfacts` selector now hashes all three real
fixture source files and requires 26 native checks, still unrun. Selection flags
alone grant no accepted policy or stage ownership.

`cache/driver_hir_post_validation_policy_v1.spl` and its once-only real driver
bridge capture actual ordered claims and pre-consumption capabilities under the
verified full schedule/journal. Aliases retain their independent authored paths
while proving the genuine earlier canonical body and physical bytes. The
`postpolicy` selector requires 22 checks and the exact managed tool/runtime
handoff, still unrun. Actual complete gates, weave and cold/quiet stage use must
be independently replayed before production or final admission.

`cache/driver_hir_weave_source_policy_v1.spl` replays actual frozen physical
source through the selected frontend with fresh isolated claim registries,
then restores the original registry roots before scratch closes. It checks
complete source-produced rows and retains only actual frontend/CFG metadata;
it does not consume or reinstall the next RT capability manifest. The five
added source/custody controls are unrun and grant no final admission.

The complete current-body input now reaches the shared mono root/FIFO,
assembly and immutable full-verification recipe consumers. Current-mode inputs
refuse missing frames/cache or stale original-body publication identities;
original-mode recipes keep their existing bytes. `current-mono` requires 20
native checks, unrun. Registration schemas, identity and current seal are
extracted below the 800-line limit; the facade preserves its public API and
the unchecked installer stays private. This mechanical replay still requires
the genuine driver prerequisite and final repository owner before MIR use.

## 2026-09-26 — `native-build` restored: backend table in the interpreted worker, entry-file hashing, module-init reads

- **The interpreted native-build worker never installed the static backend
  table.** Since the K1 migration only the compiled CLI entries install it, and
  the worker cannot `use compiler.driver.bootstrap_k1_selected` — under the
  interpreter that module path resolves to the fail-closed stub
  (`src/compiler/80.driver/bootstrap_k1_selected.spl`), so every build died
  with SIGILL (`ud2`) at codegen entry. The worker now imports the committed
  composition by path,
  `use compositions.kernel_llvm_cranelift.compiler.driver.bootstrap_k1_selected.{...}`
  ([native_build_worker.spl](../../../../src/app/cli/native_build_worker.spl) :10-13, `a5158762598`).
  Record: [native_build_worker_sigill_ud2_at_codegen_entry_2026-09-26](../../../08_tracking/bug/native_build_worker_sigill_ud2_at_codegen_entry_2026-09-26.md).
- **`--output-format both` hashed the `--source` DIRECTORY, not the entry
  file.** `dynload` (the default mode) selects `Both`, so every default
  native-build hit it the moment `file_read_result` became fail-closed.
  `_driver_entry_source_input`
  ([driver_aot_pipeline.spl](../../../../src/compiler/80.driver/driver_aot_pipeline.spl) :65)
  now picks the first `is_file` input for the SMF manifest hash (:193-198).
- **Module-level values land in `.bss` and are filled by a generated
  `__module_init_*` that freestanding consumers never call**, so an unguarded
  `slot[0]` on a module-level array can index an EMPTY array in natively
  compiled code. Every `lex_env_save_enabled[0]` read in `lexer.spl` now goes
  through the length-checked `bool_slot0_or` / `lex_env_save_on`
  ([lexer.spl](../../../../src/compiler/10.frontend/core/lexer.spl) :93 / :105,
  `a6aea23798f`). Same defect class as
  [simple_module_const_scalars_need_runtime_init_on_baremetal_2026-09-19](../../../08_tracking/bug/simple_module_const_scalars_need_runtime_init_on_baremetal_2026-09-19.md);
  record [stage2_candidate_env_lexer_array_oob_sigill_2026-09-26](../../../08_tracking/bug/stage2_candidate_env_lexer_array_oob_sigill_2026-09-26.md).
  Until the driver guarantees `__module_init_*` runs for every consumer, treat
  every module-level container read in compiler code as possibly-empty.

Production archive activation begins a fresh generation after the no-op fast
path, selects eligibility after actual source selection, and revokes the owner
after every compilation result. An attempted or revoked archive owner cannot
fall back to retained HIR in the MIR consumer. Native qualification remains
pending; source checks alone do not establish compiler or runner admission.

Generic archive signatures retain declaration linkage metadata in digest v2.
Driver archive transport must preserve this field through specialization;
caller display qualifiers cannot establish the native callee owner. The
source-reviewed repair requires a fresh generation for native qualification.

## MIR shard PASS must consult the go-to-end ledger (2026-10-25)

`aot_compile_mir_shard_v1` publishes PASS per claimed module. "No outcome,
no object" means an objectless facade only when the child's go-to-end ledger
did not exclude the module (`native_mir_shard_module_passed_v1`). The ledger
is in-process and dies with the child, so cross-process failure detail goes
through the ledger terminals (FAILED) and the ICE receipt part rows
(`mir_lower`). Bug:
`doc/08_tracking/bug/mir_shard_go_to_end_failure_published_as_pass_2026-10-25.md`.

## TRACE32 physical owners (2026-10-25)

Windows may materialize app symlinks as ordinary target-text files. Exact import
fallback now covers `app.mcp_t32` and `app.cmm_lsp` alongside `app.t32_cli`, after
ordinary resolution with existing prefix boundaries. Preserve requested-name
closure aliases instead of rewriting HIR names. Source regressions are UNRUN;
actual T32 consumers need a rebuilt producer and real Hello compile/run sanity.
See [matrix](../../../08_tracking/bug/tooling_phase3_matrix_2026_10_25.md).

## FileFiber admission overflow (2026-10-28)

The scheduler latches reservation overflow without consuming the pending head.
FileFiber drains runnable and external IO/host work before reporting that error
and terminalizing unfinished fibers. Queued fills and ready async results count
as external work. Focused Phase 1 specs passed; native qualification is pending.
See `doc/08_tracking/bug/fiber_scheduler_reservation_overflow_2026_10_28.md`.

## Default build mode (2026-11-04)

- Default build mode (user policy 2026-11-04; enforced on pure-Simple AND Rust seed via `seed_phased_route_debug_gate`): unset `SIMPLE_FILE_WORKERS` resolves to `NATIVE_PER_FILE_PIPELINE_DEFAULT_V1 = "1"` (`native_file_worker_v1.spl`): file-based src → obj, one process per file (parse → HIR → MIR → obj), then link. Phased HIR/MIR/OBJ (`--build-mode=phased`, `--compile-mode=shard`, `SIMPLE_HIR_SHARDING=1`, `SIMPLE_MIR_SHARDING=1`, `SIMPLE_MIR_SHARD_COUNT`, or unguarded `SIMPLE_FILE_WORKERS=0`) is **forbidden unless explicitly approved by the user** with `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`. Direct single-unit `cc1` emit requires `SIMPLE_FILE_WORKERS=0 SIMPLE_HIR_SHARDING=0 SIMPLE_MIR_SHARDING=0`. `SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1` is an explicit single-process opt-out. Never flip a shared default (config, script-global env, constant) to suit one build; pass the option at the call site with a why-comment. Gap: per-package library archives are not yet the default link input. Runtime proof pending a stage3 binary: `sh scripts/check/check-per-file-overlap-receipt.shs <receipt dir>`. See `doc/07_guide/tooling/bootstrap_options.md` § Default build mode.

## SCV refresh is lockless (2026-11-04)

Parallel `compile`/`native-build` coordinators on ONE project root no longer
serialize on `build/scv/compile-events/refresh.lock` nor fail with
`SCV-E-ADMISSION: compile-event-refresh-lock-unavailable` /
`workaround writer lock unavailable`; parallel runs need no per-case root
copies. Every published SCV object is immutable + content-addressed, the
pointer swap is an atomic rename with a pre-swap compare, and reclamation is
age-based. Do not reintroduce `file_lock` in `src/app/compiler_entrypoint/`,
`src/compiler/80.driver/scv/compile_*.spl` or the workaround store: the guard
`scripts/check/check-no-refresh-file-lock.shs` fails closed on it. See
`doc/05_design/compiler/scv/lockless_refresh.md`.

## Library unit plan v1 (2026-11-13, slice 1 of library unit build + link)

- Design: `doc/05_design/compiler/incremental_build/library_unit_build_and_link.md`.
  Module: `src/compiler/80.driver/driver_build/library_unit_plan_v1.spl`
  (`library_unit_decl_parse_v1`, `library_unit_path_normalize_v1`,
  `library_unit_plan_v1`, `library_unit_cache_key_v1`); spec
  `test/01_unit/compiler/80.driver/library_unit_plan_v1_spec.spl`. Pure
  functions, NOT wired into native-build; imported directly, not via `__init__`.
- Planner is Kahn-by-levels with explicit cycle `Err`; `BuildGraph.topological_order`
  (parallel.spl) tolerates cycles silently, so it is not reused for planning.
- Measured manifest drift the planner fails closed on: `src/lib` → `../../compiler_rust`
  (manifest lives at `src/compiler_rust`), `src/app` and `src/compiler` → `../../rust`
  (nonexistent). Fix those lines before any flag turns the unit path on.
- Trap: `bin/simple lint` on the seed reports `error[W-ANY-NOTRUN]` ("no check
  worker? set SIMPLE_BINARY") unless `SIMPLE_BINARY=<binary>` is exported; two-arm
  `Option` matches draw `non_exhaustive_match` (same as `project.spl`), left as is.
- Trap (2026-12-10, broke Stage 2 after #15925): an untyped lambda over a struct
  field (`decls.any(\d: d.sources.len() > 0)`) fails seed native lowering with
  `cannot infer field type ... struct 'ANY' field 'sources'`, though the
  interpreter specs pass. Use an explicit `for` loop (or a typed lambda param) in
  compiler sources; reproduce with `SIMPLE_BOOTSTRAP=1 SIMPLE_NATIVE_BUILD_RUST=1
  bin/local/simple native-build --source src/compiler --source src/lib --entry <file> --entry-closure`.
- Slices 2-5 (2026-11-13, same lane, all unwired): `library_unit_iface_v1.spl`
  (unit source digest; per-module digest = `native_interface_decls_v1` +
  `native_interface_whole_digest_v1`, the body-free carrier — spec proves field
  reorder / variant insert / `val` value / method default change it, bodies do
  not; `iface.sdn` decode fails closed), `library_unit_archive_v1.spl`
  **(2026-12-11)** the module digest ALSO folds every body the iface skeleton
  keeps (trait defaults, no-`->` inferred returns, generic / generic-owner /
  `@inline` / `const fn`), ordered + length-framed, taken from the same walker
  (`_library_unit_iface_skeleton_and_kept_v1`) so digest and skeleton cannot
  disagree; stripped (typed, non-generic) bodies stay out. Modules with no kept
  body keep their old digest. Bug `library_unit_iface_digest_ignores_kept_bodies_2026-12-10`.
  (archive via `find_archive_portable` + `archive_command_build`; write-once
  `receipt.sdn` re-verifies unit_key and records scope_key),
  `library_unit_graph_v1.spl` (plan → `ParallelBuilder`; poison/buildable),
  `library_unit_link_v1.spl` (flag predicate, link set keyed from CURRENT iface
  digests, application-in-closure = Err). Manifest drift fixed in `5703f224213`.
- Traps: `ParallelBuilder.build` puts only DIRECT failures in `errors`
  (dependents are `Failed("Dependency failed")` in `stats.failed`); the seed JIT
  demotes a module touching `ArchiveCommand.response_path` ("Cannot infer field
  type") and runs it interpreted; the archive spec's real-archiver branch depends
  on `find_archive_portable()` and asserts the Err text when none exists.
- Blockers before wiring: `doc/08_tracking/bug/library_unit_build_slice5_prerequisites_2026-11-13.md`.
- Std unit manifests (2026-12-10, inert): `src/lib/unit_manifests/<unit>/simple.sdn`,
  53 units (std-scv left src/lib), GENERATED by `scripts/check/gen-lib-unit-manifests.shs` (never hand
  edit; `--check` is row `ci-lib-unit-manifests`, `--report DIR` gives census,
  deps, back-edge pairs and the admission forecast). Inert until
  `src/lib/simple.sdn` depends on them (activation step in
  `semantic_library_units.md` §6); spec `library_unit_std_manifests_spec`.
- Review M1 (2026-11-13): `native_interface_decls_v1` now keeps the in-string
  continuation lines of an open NON-fn declaration (`val HELP = """…"""`), since
  private string constants are inlined by value into importers; fn/me bodies and
  module docstrings stay out. Over-inclusive only for its other users
  (native_module_witness_facts, native_source_interface_index). Unit archives
  require llvm-ar (`library_unit_archiver_v1`; binutils `ar`/`lib.exe` refused)
  and are built at `<archive>.tmp.<pid>` then renamed — write-once, lockless.

## Library unit source lists + unit-aware resolution (2026-12-10)

Stage 1 of `doc/05_design/lib/stdlib/semantic_library_units.md`, §5 items 4-5.
- **Source list (owner decision §7.1):** `project.source_paths: ["../../common/crypto", "x.spl"]`
  (manifest-relative dirs and `.spl` files, `..` allowed, absolute/duplicate/empty
  refused). `LibraryUnitDeclV1.sources` (default `[]` = manifest dir, recursive).
  `project.sources` (globs) and `project.source_paths` are mutually exclusive.
- `library_unit_source_files_result_v1(root)` honours the list (results may start
  with `../`); any sub-directory holding a `simple.sdn` is a nested unit: its
  subtree AND the paths it lists are subtracted. Err: missing listed path, non-.spl
  file, listed dir that is another unit's manifest dir. There is NO fail-open
  list form (deleted 2026-12-10); `library_unit_iface_build_v1` /
  `_build_resolved_v1` return `Result` and every caller propagates it.
  Skeleton materialize refuses `../` modules.
  `../`); any sub-directory holding a `simple.sdn` is a nested unit: its subtree
  AND the paths it lists are subtracted. `_result_v1` gives the Err reason (missing
  listed path, non-.spl file, listed dir that is another unit's manifest dir);
  the plain form collapses Err to `[]`. Skeleton materialize refuses `../` modules.
- **One tier order:** `SOURCE_ROOT_STD_FAMILY_ORDER_V1` (00.common) is read by the
  Simple sites the wiring spec lists (closure core, 99.loader, both HIR files, interpreter loader via
  `..._ALL_V1` = canonical + 4 families); seed: one `STDLIB_FAMILY_SEARCH_ORDER`
  in `module_resolver/mod.rs`. Pinned by `tier_resolution_order_source_spec` and
  `library_unit_import_resolve_wiring_spec`.
- **Admission:** `library_unit_resolve_v1.spl` (pure: most-specific-entry owner,
  direct deps only, target owned by no unit = error) +
  `driver_library_unit_scope_v1.spl` (process scope from the entry's manifest
  closure; INACTIVE unless a unit in it lists sources — today's tree; checked only
  for an importer whose unit lists sources). Wired after resolution in the CLI
  closure walk, the driver pipeline closure walk and the worker admitted-edge walk
  (`LIBRARY_UNIT_IMPORT_UNDECLARED`). Walks call `..._scope_prepare_v1` before
  their transient scratch scopes so the process-lived scope is never scope-born.
- **Holes closed 2026-12-10** (`library_unit_admission_holes_spec`,
  `app/cli/library_unit_closure_walk_spec` = real frozen CLI walk):
  worker memo key carries the importer UNIT (`driver_library_unit_owner_v1`;
  "" when inactive, so today's memo counts are unchanged); SCV snapshot paths
  (`.../build/scv/snapshots/scv-revision-vN-<id>/<rel>`) map back to `<rel>` in
  `_lu_rel_v1` (units/manifests read from the CURRENT checkout, not the snapshot:
  another checkout's snapshot or a post-freeze manifest edit is judged against
  today's manifests; paths compared lexically, symlinks not resolved); a
  load keeps draining past a broken manifest and FAILS only if some manifest read
  (parsed or raw text) names `source_paths`; package-form, profile-only and
  config/log_opt manifests stay inactive; an unknown `scv-revision-vN` is
  refused); the dynlib/static partition reads source lists
  (`library_unit_partition_v1.spl`, 2026-12-10): listed unit = workspace-rooted
  (unit dir ".", files workspace-relative, so skeleton/module paths never start
  with `../`); listed map first, then dir-prefix over UNLISTED manifests;
  `LIBRARY_UNIT_SOURCE_DOUBLE_CLAIM` / `LIBRARY_UNIT_SOURCE_UNOWNED` (unowned only
  in a closure with a listed unit; in simple-app the listed route takes library
  owners other than the target only, and the simple-std/compiler hard routes
  apply only while those units are unlisted, so an unclaimed src/lib row is
  UNOWNED; once any unit lists a src/lib file, EVERY src/lib row must be listed
  (`std_listed`; no umbrella hard route, no target dir prefix -- Stage 3 target
  is src/app/simple.sdn; the simple-std umbrella must list the tier __init__
  facades); a restricted rebuild after a lost sidecar labels the receipt's
  objects by matching BYTES (sha256) so reuse converges; staging is write-once
  but content-checked: an existing `<i>_<mod>.o` with other bytes (another
  closure over the same unit dir, or a sanitize collision) leaves the row
  staged as `<i>_<mod>.<sha256[0:16]>.o`, so a staged name never changes
  content (fresh dirs keep plain names; bug
  library_unit_write_once_staging_stale_object_identity_2026-12-10); a listed
  rebuild whose staged set is not the receipt's writes `.set-<sha16>.a`
  archives (archives are write-once too); the unit key covers files, not closure
  rows, so the base key dir is CLAIMED by one row set: `object_hashes.txt`
  (sorted row-object sha256s) is created exclusively before anything is
  built there and only that set writes the base receipt and archive/dynlib
  (a listed restricted subset whose `object_families.txt` was lost rebuilds
  there as a non-claimant, into its own `.set-<sha16>.a`); another closure reuses it only
  when receipt + artifact verify and the claim holds every row by bytes
  (subset reuse), else builds in `<base>/sets/<sha16 of row hashes>`; a base
  dir with no claim is never trusted; receipt, archive and claim
  disagreeing (lost file, first-publish race) routes to `sets/`, never Err
  -- static and dynlib, listed or not; hashing 972 objects is ~0.2 s; disk
  stays bounded only while object bytes are stable per unit key (one
  `sets/` copy per distinct row set, pruned with its key dir) (bug
  library_unit_key_omits_closure_rows_reuse_drops_module_2026-12-10); a cross-family sanitize collision
  (`a.b` / `a_b` -> one `*_a_b.o`) is still `LIBRARY_UNIT_OBJECT_NAME_COLLISION`; row paths are
  `path_normalize`d before ownership (`src/app/../lib` = `src/lib`); a target
  manifest listing a src/lib file is `LIBRARY_UNIT_TARGET_LISTS_STD`;
  carve-out: in simple-app the primitive-static route (src/lib/{core,pure,math,
  nogc_async_mut_noalloc}, 14 top-level files, host platform dir) precedes the
  guard, so strays there never fail UNOWNED (0 gc_* files there, 2026-12-10);
  `build_project` still refuses listed units, no caller, no Linux test;
  family work only for listed closures, sidecar merged on rebuild and treated as
  absent when it misses an object; `.nofamily` whole-archived, entry/primitive
  objects bypass the filter; simple-app keeps its hard routes for
  unclaimed rows). Static units also publish `lib<unit>.<family>.a` when they
  hold 2+ families (family-less = `.nofamily`); `req.allowed_families` (from
  `ctx.options.allowed_families`; [] = unrestricted, whole archive as before)
  filters archives and internal-linker objects, in LISTED closures only (an
  unlisted closure links as before whatever the policy says). Trap: the unit cache key has no
  family/target axis and does not cover closure rows, so object families are
  recorded in `object_families.txt` at build time and read back on reuse (never
  re-derived from the current rows; no sidecar = whole archive, or a rebuild if
  restricted). Dynlib
  fails closed on a disallowed family (`LIBRARY_UNIT_FAMILY_DYNLIB_UNSUPPORTED`).
  All family-list literals (closure core x3, go_to_end, deps scanner, loader map
  build) read the canonical constants; the wiring spec pins ORDER by extracting
  quoted family runs (only `TIER_DIAGNOSTIC_ORDER_V1`, a warning order, stays).
- Not done: per-family dynlibs; listed `build_project`; simple-app `app_dep_ifaces` adds listed units but keeps its hard-coded routes;
  the preclosed-alias pass and the interpreter/seed loaders do not run the
  admission check. Owner questions: an unowned importer passes; an entry
  outside every unit leaves the whole closure unchecked.

## Compiler + app library units, graph gate (2026-12-10)

`doc/05_design/lib/stdlib/compiler_app_library_units.md`: 56
units (23 `c-*` along the numbered layers, `c-scv` reserved empty for the
src/compiler/80.driver/scv -> 80.driver/scv move; 70.backend, 80.driver, 90.tools and
llm_caret split by subdirectory; 33 `app-*` grouping the 305 sub-apps by domain, owner-accepted default).
Map `scripts/check/lib_unit_graph/compiler_app_unit_map.txt` (`path` lines,
longest match wins); gate `check-compiler-app-unit-graph.shs` (row
`ci-compiler-app-unit-graph`, extended job) ratchets 279 back edges, 58 compiler ->
app imports, 1,029 declared unit dependencies (std included) and 126
unresolved imports (row by row; a fixed one is stale and must be removed).
- Trap: THREE resolvers. The gate models the native-build closure resolver
  (`_driver_resolve_entry_import`, `80.driver/driver_entry_closure_core.spl`),
  not `99.loader` `resolution.spl` (only `var_resolution` is imported outside
  its package; it cannot resolve `compiler.core.*`) and not the seed
  `path_resolution.rs`. Concrete disagreements:
  `doc/08_tracking/bug/std_tier_resolver_orders_disagree_2026-12-01.md`
  (2026-12-10 section).
- Fixed 2026-12-10: the closure resolver's drop-one-segment loop no longer
  binds a single-segment namespace facade (`src/app/__init__.spl`,
  `src/compiler/__init__.spl`) unless that facade names the dropped item
  (`_driver_facade_defines_name_v1`); a stale spelling is now unresolved and
  the driver walk reports `unresolved import` (the CLI coordinator walk
  still skips Missing silently). Spec:
  `test/01_unit/compiler/80.driver/entry_import_stale_root_facade_spec.spl`.
  The check follows ONE level of glob re-export (`export m.*`, `export use
  std.m.*`). Still open one level down: a stale `pkg.sub.X` still strips
  onto a multi-segment facade (454 lines in src/ + test/ name nothing the
  facade defines, 2026-12-10). test/01_unit spellings the native resolver
  cannot find (`compiler.35.semantics.*`, `compiler.backend_plugin.*`) pass
  on the seed but are silently dropped from a self-hosted native closure.
  Exception (seed/native disagree, 2026-12-10):
  `compiler.mdsoc.feature.codegen.backends.interpreter.backend` resolves to
  `85.mdsoc/.../interpreter/backend.spl` natively, but the seed binds the
  `interpreter/__init__.spl` facade ("does not export 'backend'");
  `interpreter_backend_spec` keeps the old spelling, which only the seed
  finds. Filed in `std_tier_resolver_orders_disagree_2026-12-01.md` (class E).
- Trap: `compiler.core` works only through the
  `module_numbered_compiler_candidates_v1` table; spell other layers
  layer-qualified (`compiler.backend.linker`, `compiler.common.*`,
  `compiler.tools.*`), never `compiler.linker`.
- Std targets are named via `check-lib-unit-graph.shs --emit-assignment FILE`.
- Baselines are tip-exact on `release/1.0.0` after the Stage 1 moves
  (PR #15916); regenerate after any move lane (`--generate-baseline`, review
  the diff).

## Seed `run`: JIT admission decides the engine (2026-12-03)

- Default `simple run` on the seed is JIT with a WHOLE-MODULE drop to the AST
  tree-walker on any admission failure (`exec_core.rs` `run_file_jit_inner`).
  The "raw interpreter" benchmark numbers are a forced mode
  (`SIMPLE_EXECUTION_MODE=interpret SIMPLE_NO_JIT=1`), not what `run` does.
- A script with no `fn main` used to be demoted (`jit-bail:no-main-fn`) and run
  7-16x slower than its `fn main` twin. `SIMPLE_JIT_SCRIPT_ENTRY` (default ON
  since 2026-12-04; `=0`/`false`/`off` opts out) synthesizes `main`; it
  refuses when a global binding follows a statement.
- JIT error paths (out-of-bounds index, integer division by zero, `opt!` on
  nil/None/Err, `assert`, `panic`) report failure and exit 1 since the fix for
  `jit_error_paths_diverge_from_interpreter_2026-12-03` (parity tests:
  `driver/tests/jit_error_paths_parity.rs`,
  `driver/tests/jit_script_entry_default.rs`). Plan:
  `doc/03_plan/compiler/jit/script_entry_jit_admission_2026-12-03.md`.
- The index and zero-divisor checks are emitted for the ordinary JIT only
  (`jit_reports_runtime_errors` in `codegen/instr/helpers.rs`), not for AOT
  objects, sandboxed modules or the FAM array ABI. Measured cost: nbody,
  binary_trees, a division loop and a `!` loop within about 2%; a tight
  `[i64]` sum loop moved -7%..+14% across eight source variants although the
  check adds no instruction to the in-bounds path (the temporaries only sit
  two registers later). Found later: pinned to one core, layout alone moves this
  loop 12-14% on the pre-fix seed too, and the check costs about 1% on
  average (likely cause, unproven: 6-7 taken branches per read). The typed word readers now reach the word load
  and the join by fallthrough (`brif_word_slot`, `codegen/instr/calls.rs`),
  after a header test that sends any receiver that is not an array to a cold
  error path: -2%..-25% on those eight variants, record
  `doc/08_tracking/bug/jit_error_paths_followups_2026-12-03.md` item 1.
- Array/tuple patterns (`sequence_condition_typed`, hir/lower/expr/control.rs):
  a subject not declared an array is asked `rt_value_is_array` (Rust and C
  runtimes; the C twin excludes tuple-flagged arrays) before the inlined
  `rt_array_len`, which would read any heap object's offset-8 word as a
  length. A `text` subject never matches (decided at compile time); an
  optional array/tuple subject gets a nil test. Declared arrays and tuples
  lower unchanged. Same record, item 8.
- A tuple pattern matches only a tuple: a subject declared as an array never
  matches (compile time), an untyped one is `rt_tuple_len(v) == n and not
  rt_value_is_array(v)` (C `rt_tuple_len` answers for any array). Same
  record, item 11. Item 12: the interpreter does not match `[u8]` against an
  array pattern; the JIT is right.
- HIR keeps every lambda local in the function's local table (`lower_lambda`
  restores only the name map, it does not truncate), so each lambda local has
  a function-wide index and its type. Truncating made the `for` counter, later
  parent locals and sibling/nested lambda locals share indices.
  `doc/08_tracking/bug/jit_lambda_loop_return_element_2026-12-03.md`.
- A JIT loop back edge no longer calls `rt_pool_safepoint` off the pool: the
  function reads `rt_pool_worker_active()` once at the top of its entry block
  and each back edge tests that value (`compile_jit_safepoint`,
  `codegen/instr/calls.rs`). Sound because a thread's worker flag is set once
  and never cleared. Tight index loops -22%..-48% vs release `df8fade8082`. Ordinary JIT only; AOT
  still calls the safepoint every iteration.
- Measuring JIT loops on this host: pin to one X925 core (`taskset -c`, cores
  5-9 and 15-19; the others are A725), read user CPU, and judge a tight loop
  on a set of layout variants, never one program. Dump JIT code with
  `gdb -batch -ex run -ex 'x/300i 0xffffe0000000'` and `kill -INT` the child
  (gdb disables ASLR, so the first JIT page is at that address).
- The JIT lane is marked by a flag the backend sets
  (`CodegenBackend::jit_runtime_errors` -> `InstrContext::jit_runtime_errors`,
  set in `JitCompiler`), never by the module's type name. A module of 64 or
  more functions is translated on workers through `XlateModule`, which is not
  a `JITModule`: a type-name test left their code without the checks (an
  out-of-bounds read printed 0 and exited 0). A new JIT-only lowering needs a
  parity case with 64+ functions.
- `for x in xs` on the JIT yields the elements `xs` held at loop entry, like
  the interpreter. The loop walks a private `rt_array_copy` only when its body
  may change the iterated place through its name (`stmts_may_change_place`:
  a mutating method, an index or plain assignment, an argument of a callee
  that may write it, a capture);
  the copy is freed at the loop exit and on `return` (function, lambda, example). Reads (`xs[i]`,
  `xs.len()`, a nested `for y in xs`) keep the in-place walk at no cost.
  Measured: 0% on loops that do not change their array; a loop that does pays
  about 100 ns per loop entry plus one copy (+10% on a 4M-element walk). Not
  seen: a change through another name (a callee given the owning object). AOT
  lowering keeps the in-place walk (it has no release for the copy); the
  pure-Simple compiler reports the shape as E1048.
- On the JIT lane `t[i]` on a tuple with a runtime index lowers to `rt_index_get` (negative
  counts from the end; outside the tuple is the interpreter's error on a JIT
  run). Only a literal index inside the static arity keeps `rt_tuple_get`,
  which answers nil past the end and is still what `.get(i)` and tuple
  patterns use. A tuple pattern tests the subject's arity first (HIR, every
  lane) unless its declared type is a tuple of that arity, so a longer
  pattern falls to the next arm instead of reading past the end.
- A parity test for a JIT behaviour must set `SIMPLE_JIT_STRICT=1
  SIMPLE_JIT_STRICT_ALL=1`: otherwise a JIT compile error demotes the module
  to the interpreter and the comparison passes vacuously.
- Peak RSS of two byte-identical seed copies differed by 5 MB; treat RSS
  deltas under ~6 MB between binaries as noise.
- A sparse worktree needs `tools/counterpart/` for the seed build, and `cc` on
  this host is gcc: build with `CC=clang CXX=clang++`.

## 2026-12-12 — interpret SMF cache never admits default-writer rows

The build-config gate in `smf_cached_admit_path` matches watcher-default rows;
it is not why the interpret cache misses. Native-build `OutputFormat.Both`
writes its manifest beside the SMF under `native_build_cache_dir()` (the reader
opens only `build/smf/manifest.sdn`), and the watcher default `native_target ""`
produces an SMF with no unit identity, which admission treats as a miss
(measured: `MISS` with `""`, `ADMIT` with an explicit host triple). Three fixes
ruled out; see
`doc/08_tracking/bug/smf_interpret_cache_never_admits_default_writer_rows_2026-12-12.md`.
Admission half fixed the same day; see the next section.

## Interpret SMF cache: effective target triple (2026-12-12)

- `native_target == ""` is a REQUEST value meaning "host". The SMF is packaged
  with `Target.host()` anyway, so the unit identity record (`.simple_meta`
  kind 3) states the EFFECTIVE triple: `smf_effective_target_triple_v1`
  (`80.driver/watcher/smf_manifest.spl`; host = `toolchain_for_host(host_os(),
  host_arch()).triple`, the same text as an explicit host `--target`).
  `smf_unit_identity_bytes_v1` and `smf_cached_unit_identity_admit` both route
  through it. Rows, compile-options hashes, watcher config and rebuild requests
  keep `""`; never write the host triple into those (it leaks into compile
  options on the next rebuild).
- Consequence: every default-target SMF now carries an identity record (bytes
  changed; no schema change). A default SMF from another host left in
  `build/smf` makes `simple run` fail with `SMF-E-UNIT-TRIPLE-MISMATCH`
  instead of silently missing -- same policy as explicit triples. Legacy SMFs
  without a record still miss.
- One row writer for `build/smf/manifest.sdn`: `smf_record_validated_row_v1`
  (validate -> source hash -> row; Err if any step fails) and
  `smf_generate_and_record_v1` (compile + that), in
  `80.driver/watcher/watcher_client.spl`. Used by `WatcherDaemon.generate_smf`
  and the inline fallback of `get_or_generate_smf`.
- The AOT `OutputFormat.Both` half is NOT an interpret-cache writer: its row
  sits beside the SMF under `native_build_cache_dir()` and the reader only
  opens `build/smf/manifest.sdn`. Keep it that way.
- Open: no shipped entry point runs either writer (`watcher_daemon_start` and
  `moduleloader_load_validated` have no callers). Spec:
  `test/01_unit/compiler/80.driver/smf_interpret_cache_default_writer_admit_spec.spl`.
  Bug: `doc/08_tracking/bug/smf_interpret_cache_never_admits_default_writer_rows_2026-12-12.md`.

## Seed link of a binary with the SMF loader (2026-12-31)

- The host symbol table in `src/runtime/runtime_alloc_observer.c` holds weak
  references, and a weak reference does not extract an archive member. A lazy
  link therefore leaves listed names without an address, and the loaded module
  fails only when it looks one up.
- `linker.rs` decides by symbol table (`objects_reference_smf_host_table`): the
  core-C archive is then linked with `--whole-archive`, native-all with exact
  `-u` roots, because its LLVM registration constructors must stay out. A
  program without the loader links exactly as before (hello world:
  byte-identical).
- Count after a link: `nm <binary>`, listed names of kind `w`. `smf_run` on
  core-C: 495 before, 286 after. The rest is not in the seed's core-C archive:
  `doc/08_tracking/bug/db/seed_core_c_archive_lacks_listed_host_symbols_2026-12-31.sdn`.
