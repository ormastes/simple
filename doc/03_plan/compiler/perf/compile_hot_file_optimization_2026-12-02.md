# Compile-time hotspots: per-file ranking and optimization waves

**Target:** release/1.0.0. Inventory revision: 0e6157c2429f55c5a0fa2b5c4bc877c7e9ece2a6.
**Status:** historical seed-native per-file timings and source inventory proxies; current admitted pure-Simple per-file timing pending.

## Goal and evidence boundary

Reduce cold and incremental build time without removing language behavior, weakening Rust-like safe array indexing, changing target placement, or requiring an expensive profiling pass in ordinary builds. C/Go build comparisons are end-to-end, with identical fixture and cache conditions and exact executable-output checks. Full compiler rebuild and cross-target qualification are deferred; targeted component builds/tests are allowed.

The retained Linux diagnostic Hello build was 38.429 s cold and 1.111 s exact-cache warm (C 0.337/0.357 s, Go 9.269/0.380 s), based on a provisional P1 artifact, not the newest admitted self-hosted compiler. The release branch has advanced. Do not relabel these as current release qualification.

RC72 progress output contains elapsed_ms, dt_ms and current file, but the delta covers progress batches (such as 64 completions), not isolated file time. Worker receipts in the Phase 2 cache report module, hir_start_ms, hir_done_ms, deps_ready_ms, mir_done_ms, obj_done_ms, status and object. Multiple modules can share a worker/shard interval. Rank actual comparable shard intervals separately from individual-file receipts. Do not divide by shard member count or assign the entire interval to a single file.

## Historical Linux per-file diagnostic (added 2026-12-03)

The successful Linux x86-64 rung-1 **seed-native producer**, not an admitted
pure-Simple compiler, now provides an actual individual-file ranking.
[Run 47010349769](https://github.com/ormastes/simple/actions/runs/47010349769),
source `e043093fca2537eaa867471b2de0805d80c67a24`, diagnostic artifact
`bootstrap-ladder-diagnostics-linux-x86_64-r1` (ID 15674724715).
Its `evidence/attempt.sdn` records role seed-native, four seed threads,
native_file_timing enabled, exit 0, admission none, continuation validation
pending-owner. SHA-256 of `evidence/step.log`:
`cdb951e7217d25835ae7cd5793fff509b5d2175bb61984d441ae28d27eeab1d7`.

Reproduce by selecting complete `[native-file-timing] wall=<s>s cpu=<s>s <path>`
records, remove the checkout prefix, join each path to the seven
`[native-file-phase] <phase>=<s>s <path>` records, then sort descending wall
time with path as deterministic tie-break. There are 1,716 unique timed paths
and 1,716 complete seven-phase sets; no duplicate path timing records.
Wall/CPU samples are rounded to 0.1 s, phase samples to 0.01 s; sum of file
wall spans is 5,607.2 s and CPU spans 5,510.8 s. Parallel work spans overlap:
neither sum is elapsed build time. A zero-rounded phase is not proof of zero work.

| Rank | File | Wall s | CPU s | HIR s | Codegen s | Other phases s* |
|---:|---|---:|---:|---:|---:|---:|
| 1 | `src/app/cli/bootstrap_main.spl` | 35.5 | 34.5 | 34.12 | 0.61 | 0.74 |
| 2 | `src/app/io/_CliCompile/compile_targets.spl` | 35.0 | 34.4 | 32.35 | 1.79 | 0.88 |
| 3 | `src/app/cli/bootstrap_surface_inspection_v1.spl` | 34.5 | 33.9 | 34.07 | 0.08 | 0.34 |
| 4 | `src/app/cli/native_build_worker_entry.spl` | 33.8 | 32.9 | 33.41 | 0.05 | 0.32 |
| 5 | `src/app/cli/bootstrap_focused_native_build.spl` | 33.6 | 33.0 | 32.99 | 0.09 | 0.46 |
| 6 | `src/compiler/80.driver/driver_aot_native_output.spl` | 33.0 | 32.4 | 29.01 | 2.71 | 1.29 |
| 7 | `src/compiler/80.driver/driver_pipeline_lowering.spl` | 32.0 | 31.8 | 28.27 | 2.58 | 1.18 |
| 8 | `src/app/cli/native_build_main.spl` | 31.8 | 31.0 | 28.69 | 1.83 | 1.24 |
| 9 | `src/compiler/20.hir/generated/hir_codec.spl` | 31.2 | 30.5 | 5.30 | 24.49 | 1.39 |
| 10 | `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl` | 30.9 | 30.2 | 10.11 | 18.02 | 2.74 |
| 11 | `src/compiler/80.driver/driver_aot_pipeline.spl` | 30.5 | 29.9 | 28.67 | 0.98 | 0.84 |
| 12 | `src/compiler/80.driver/driver.spl` | 30.3 | 29.7 | 29.13 | 0.13 | 0.99 |
| 13 | `src/compiler/80.driver/driver_orchestration.spl` | 30.1 | 29.6 | 28.52 | 0.50 | 1.06 |
| 14 | `src/compiler/80.driver/driver_aot_output.spl` | 29.7 | 28.7 | 29.18 | 0.02 | 0.45 |
| 15 | `src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl` | 29.6 | 29.2 | 9.75 | 17.49 | 2.32 |
| 16 | `src/compiler/80.driver/driver_build/native_file_worker_incremental_io_v1.spl` | 29.4 | 29.2 | 28.85 | 0.13 | 0.42 |
| 17 | `src/app/io/_CliCompile/native_collection_profile.spl` | 29.3 | 28.4 | 28.88 | 0.04 | 0.35 |
| 18 | `src/app/cli/bootstrap_source_authority_route.spl` | 29.2 | 28.6 | 28.82 | 0.07 | 0.27 |
| 19 | `src/compiler/80.driver/bootstrap_api_fixed.spl` | 29.1 | 28.8 | 28.73 | 0.04 | 0.35 |
| 20 | `src/compiler/80.driver/driver_hir_pipeline_lowering.spl` | 28.9 | 28.3 | 24.26 | 3.14 | 1.48 |

*Other phases = reported parse + pre_hir + MIR + MIR qualification + MIR post;
not wall minus HIR and codegen. These rounded phase totals need not equal wall.

**Priority from this evidence:** first ten and next ten are shown together above.
Seventeen of the twenty are HIR-dominant, including all first eight; the
exceptions are generated HIR codec (#9), MIR operator/call dispatch (#10),
and expression dispatch (#15), where codegen dominates. For the top
bootstrap/driver files, first instrument actual HIR import resolution,
global declaration/provider context construction, and reuse counts under a
current admitted producer; the historical HIR timer alone cannot distinguish
these causes. For #9/#10/#15, use generated function/IR-size and codegen
subphase evidence before selecting a backend optimization, not a file split.
Keep the existing macro, aspect, file-size and import-count fallback inventory
below as independent candidate hypotheses; none is a measured macro/aspect
cost.

The later r2/r3 attempts of the same run failed with exit 124 in phase 2
after 175/168 complete four-module batches, respectively. Their repeated
whole-provider HIR progress is batch/aggregate evidence, not attributable
to individual files. The current branch includes SCV decode optimization
(#14039), pre-session source authority memo seeding (#14042), and exact
same-run predecessor cache restoration (#14086); these target observed
phase-2 repeated decoding/session/continuation work and must not be credited
with an unmeasured improvement in the historical seed HIR table. A new
admitted producer and phase-specific before/after control are required.
No current pure-Simple per-file wall ranking or new product speed claim is
made. Existing component optimization results and acceptance tests remain
in the companion wave-results document.

## Historical measured work-unit ranking

Windows Phase 2 ladder run 46301005723-r2, cache/phase2/default/hir/mir-queue-8312-0. The 659 successful receipts with nonnegative MIR and object stamps form 158 distinct (mir_done_ms, obj_done_ms) intervals within that run and queue. No singleton interval was found. These are historical shard MIR-to-object elapsed spans, not exclusive CPU time or full file compile time; no file inherits the whole span. Newer retained diagnostic run 46567618681 had no comparable MIR/object stamps.

| Wave | Rank | MIR→object ms | Members | Representative owned modules |
|---|---:|---:|---:|---|
| 1 | 1 | 58,040 | 4 | HIR generated codec, hir_codec, hir_codec_support, target_hir.hir_snapshot |
| 1 | 2 | 32,749 | 18 | SCV core/file_buffer and common CRC32/gzip CRC |
| 1 | 3 | 29,167 | 4 | frontend.generated.ast_semantic_value; module_surface_manifest_evidence_v1, semantic_projection, types |
| 1 | 4 | 25,287 | 4 | common encoding unicode_scalar, IO types, time_utils, types |
| 1 | 5 | 20,609 | 4 | HIR call_arity, cfg_when_marker, expression_components, expression_core |
| 1 | 6 | 18,320 | 4 | common assurance flight_rules; MIR data/JSON; SHA256 contract |
| 1 | 7 | 16,821 | 13 | common declaration/layout attrs, attributes; frontend declaration_intent_v1 |
| 1 | 8 | 15,118 | 4 | HIR module_surface declarations, export_index, selected_exports_v1, source_identity |
| 1 | 9 | 14,319 | 4 | HIR module_callable_types, module_reexport_materialization, hir_phase_profile, sffi_identity |
| 1 | 10 | 13,998 | 4 | HIR value_match_coverage, match_desugaring, union_narrow_arms; MIR verify_levels |
| 2 | 11 | 13,425 | 4 | common loop_resource_account_v1; HIR freeze; MIR loop_module_shape_types_v1, loop_resource_account_v1 |
| 2 | 12 | 13,110 | 4 | frontend module_assembly, flat_pool_packed_v1, flat_ast_bridge; HIR context_helpers |
| 2 | 13 | 12,604 | 4 | frontend primary_expr, manifest_metadata_v1, parser_expr, parser_stmts |
| 2 | 14 | 12,331 | 4 | IO, process_ops, io_runtime, sffi.cli_args |
| 2 | 15 | 11,042 | 4 | backend_types; MIR optimizer mod, pattern cost_model, pattern_dispatch |
| 2 | 16 | 10,823 | 4 | optimization engine, ssa_carrier_guard, var_reassign_analysis, var_reassign_ssa |
| 2 | 17 | 10,615 | 4 | exhaustiveness char_condition, char_int_context; HIR binding_types, statements |
| 2 | 18 | 10,579 | 4 | span_intern_v1; frontend convert_nodes, declaration_intent_v1, parser |
| 2 | 19 | 10,572 | 4 | action_key, io_passes, optimization_passes, crypto SHA256 |
| 2 | 20 | 10,443 | 4 | tiered_jit, general_patterns, optimizer_manifest, pattern_rule_pass |

Selected initial measured lanes: HIR codec/snapshot and AST semantic/module surface projection. SCV/CRC and other shared owners must be coordinated with the current compile/performance sessions before modifying. Re-rank actual individual unit measurements after the opt-in reader is available.
## Source inventory (fallback proxies, not compile times)

| Rank | Largest Simple source (bytes) | Direct import-heavy file (use statements) |
|---:|---|---|
| 1 | src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl (739,988; active other lane) | src/app/cli/p3_groups/group_1.spl (161) |
| 2 | src/compiler/50.mir/_MirLoweringExpr/expr_dispatch.spl (682,574) | src/compiler/80.driver/driver_aot_native_output.spl (110) |
| 3 | src/compiler/50.mir/_MirLoweringExpr/method_calls_literals.spl (575,722) | src/compiler/10.frontend/core/parser_stmts.spl (108) |
| 4 | src/lib/nogc_sync_mut/js/engine/interpreter_native.spl (560,281) | src/os/kernel/abi/syscall_shim.spl (108) |
| 5 | src/app/ui.web/html.spl (550,978) | src/compiler/80.driver/driver_hir_pipeline_lowering.spl (94) |

| Rank | Macro reference/update owner (bytes) | Aspect matching/weaving owner (bytes) |
|---:|---|---|
| 1 | src/compiler/10.frontend/cache_artifact/macro_reference_projector.spl (33,270) | src/compiler/10.frontend/core/aop.spl (29,715) |
| 2 | src/compiler/10.frontend/cache_artifact/macro_category_projection_v2.spl (24,987) | src/compiler/50.mir/hwir/aspects.spl (26,176) |
| 3 | src/compiler/00.common/cache_contract/macro_reference_manifest_v1.spl (24,693) | src/compiler/00.common/cache_contract/aspect_match_shard_v1.spl (25,019) |
| 4 | src/compiler/10.frontend/cache_artifact/macro_source_from_parse_v1.spl (19,705) | src/compiler/10.frontend/aspect_registry.spl (21,201) |
| 5 | src/compiler/30.types/macro_checker.spl (19,415) | src/compiler/50.mir/mir_aop_injection.spl (21,047) |

Size and direct imports are cost hypotheses only. An import declaration can contain multiple symbols; direct imports differ from transitive closure. Macro and aspect source sizes rank candidate owners, not expansion or weaving counts. Scope is owned production Simple source (exclude vendored or generated third-party content).

## Measurement and prioritization

1. Reuse native_file_worker_v1.spl worker receipts and existing opt-in compiler and closure timing switches. Normalize monotonic stage intervals, missing/invalid timestamps, exact worker/shard membership, source/compiler/target identity, cache state and failure results. Do not infer file time from a progress batch.
2. Record isolated file work only if the worker has one independently timed unit. For a shard, retain group identity and every member; measure per-phase cost and dependency wait independently. Report worker elapsed, critical path, aggregate CPU work and throughput separately; concurrent worker durations are not additive wall time.
3. Rank top 10 measured work units for wave 1, then next 10 for wave 2; tie-break deterministically by canonical ID. Annotate overlapped intervals and unknowns. For files inside shared expensive shards, record size/import metrics and collect actual fine-grained evidence before claiming a file ranking.
4. Use three diagnostic cache states: cold project with runtime/toolchain caches prepopulated, exact warm no-change build, changed file/macro/aspect input. In each lane record direct process time, per-stage samples, peak memory, output and artifact identity, cache actions and input/output digests. Interleave before/after and retain raw receipts.
5. Select concrete improvements using measured repeated scans, quadratic work, duplicate imports/facade loading, generic instantiation or macro/aspect fanout. Do not mechanically split large files or remove needed imports based on proxy counts. Avoid altering the active compiler backend and linker owners without coordination.

## Direct test cases and acceptance

Use modern step-based SSpec under the existing test owners; real assertions and failure controls. Build receipts/fixture IDs must bind the measured artifact. No fallback/seed run can pass an admitted release gate.

| ID | Fixture / acceptance |
|---|---|
| HOT-01 | Rank 20 actual positive intervals from immutable receipts; stable tie order; preserve worker/shard identities, and exclude incomplete, failed, negative, missing or mixed-source records. |
| HOT-02 | Multi-member shard with shared timestamps must produce one shard interval, never 4 independent file costs; overlapping workers report critical path separately. |
| HOT-03 | One-file actual worker, miss and exact hit; correct artifact output, distinct cache rows, no trace work on default build. |
| HOT-04 | Large dispatch file: equivalent accepted/rejected language corpus, generated MIR/diagnostic parity, no uniform output-only shortcut; record source/parse/lower/compile delta. |
| HOT-05 | Import-heavy owner: required direct and re-exported names resolve, duplicate references do not broaden runtime closure, unsupported route remains rejected; measure actual closure and frontend cost, not declaration count alone. |
| HOT-06 | Macro dependency update: unchanged inputs reuse, changed consumed input invalidates relevant sites, unconsumed input does not spuriously invalidate, duplicate/multi-site ownership and fingerprints remain correct. |
| HOT-07 | Aspect no-match fast path plus matching/nonmatching multi-advice ordering, exclusive/conditional rules, required debug/Spy behavior and incremental invalidation. |
| HOT-08 | Safe array access: normal, boundary, negative-index policy, out-of-bounds, zero-trip, mutation/alias cases; only remove redundant checks with proof. |
| HOT-09 | Targeted one-file/shard cold, warm and edit-lane timings; exact output and provenance before speed admission; no hidden full compiler rebuild. |
| HOT-10 | Affected feature and unrelated representative compile paths stay correct; no material compile/runtime memory or tail regression; report unsupported tests explicitly. |

## Execution waves and ownership

- Measurement lane: rank existing comparable receipts, add opt-in individual-file attribution only where missing.
- Proxy investigation lanes: large MIR expression dispatch, import-heavy AOT output, macro reference projector, frontend AOP. Independent isolated worktrees; no shared checker or codegen overlap.
- Measured wave 1 and 2: assign top measured groups to their existing owners, inspect actual phase bottleneck, use component reproduction and modern SSpec. Re-rank after any measured improvement.
- Integration owner: independently review exact staged tree with Astra, preserve other sessions' dirty files and current branch changes, run focused tests and guarded PR flow on release/1.0.0. Keep unqualified full integration and cross-target gates explicit.

Completion requires a reproducible top-20 measured work-unit report, individual-file measurements where available, evidence-backed fixes and regression tests, merged PRs for accepted improvements, and a current admitted end-to-end C/Go/Simple build comparison when the user authorizes rebuilding. No proxy is a completed timing result.

## Authentic SCV inventory row validation — 2026-12-06

A retained immutable generation from the Windows producer source `8dd47263` has
schema `simple-compile-source-inventory-v1`, generation 1, count **49,687**,
and 19,139,604 file bytes. The independently verified SHA-256 equals its
filename, `6a3e253745a50e3a22166545d645dc82ff5a7cd1569b54ff80c9b075c7e4b285`.
It is a genuine prior producer input, not a generated duplicate corpus.
The current source owner inspected/extracted is `fa08a6360c978bf09f6d887c6753d1be8074d50c`:
`compile_source_inventory_decode_row_v1`, decimal parser and unscoped entry
validators from `src/lib/scv/compile_source_inventory{,_core}.spl`, and
`sha256_lower_hex_valid` from `src/lib/common/encoding/sha256_contract.spl`.
The extracted definitions and their source hashes are in `source-receipts.json`.
The diagnostic compiler is the retained Linux x64 LLVM P1 from `0420ce10`,
SHA-256 `765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`;
it is **not** the current admitted product compiler.

The actual native row-only control first rendered and compared all seven
parsed fields of each row byte-for-byte against the authenticated input
(347,809 fields, 19,089,858 row payload bytes after excluding headers and LF),
and checked five malformed rows. The 53 genuine historical hosted runtime
objects matched their retained warm-cache manifest. In this one observation,
prepared row decode plus validation took 0.428550386 s; the complete controller
including input preparation, checking and timing used 154,632 KiB peak RSS
and took 2.76 s. No whole-inventory SHA-256, publication, loader or compiler
startup work was timed inside the row boundary. The object hash was
`ac88ed93681fd04a138944598dacb0a13b4d3ffe1bf1ff11c2da4df6523181ba`.
A separate **non-timing** linker-wrap control on that exact object and input
rechecked the complete oracle, then counted external emitted-runtime calls:

| Runtime call | Count across 49,687 rows |
|---|---:|
| `__simple_rt_string_byte_at` | 12,719,503 |
| `rt_string_len` | 631,436 |
| `rt_string_contains` | 298,122 |
| `rt_string_find` | 49,687 |
| `rt_string_split` | 1 |
| `rt_string_starts_with` | 49,687 |
| `rt_string_ends_with` | 49,707 |

These are counts of wrapped external relocations, not time attribution or
runtime-internal call counts. The existing direct fixed-field slicing and
invalid-row-only delimiter split are effective; do not repeat that change.
An independent byte-exact inventory analysis found 233,491 per-row-distinct
validation candidates, 42,519 instances of the already fast-pathed empty
SHA-256, and 190,972 nonempty candidates with 172,969 distinct values. A
perfect unbounded nonempty memo could avoid only 18,003 validations (9.43%);
a bounded exact LRU of 64 entries hits 11,093 times (5.81%). No memo benefit
is established, and extra hashing/allocation could offset saved scans.

### One measured alternative, not a released ABI

A separate diagnostic candidate changed only the extracted lowercase digest
predicate to call a bulk validator inserted into the historical hosted C text
owner. It reused the existing private counted-string/data-borrow resolver, the
existing foreign NUL-terminated text contract, and the exact length-64 and
`[0-9a-f]` byte conditions. No raw view escapes the function; this is not a
public pointer primitive or a new trusted digest source. The original and
candidate row objects used the same P1, and the candidate runtime text object
was compiled from the exact historical owner using the retained A02 Clang 18.1.3
`-O2 -ffunction-sections -fdata-sections` recipe. Both arms use the same four
real provider objects (baseline/candidate `runtime_native`, common
`runtime_legacy_core`, `runtime_core_intrinsics`, and `runtime_simd_utf8`).
The last provider's exact SHA-256 is
`5f6380b58a2e08b0d3a901fff199d3ca49dd40ef475adad350f35a673f6c8921`; it
supplies both actual slice-audit symbols and has zero external-definition overlap
with the three others. Earlier mixed split/monolithic and incomplete three-object
links were rejected; no duplicate-definition suppression or missing-symbol stub
was used to get this result.

Seven alternating fresh processes per arm used one CPU and the same input. Each
process verified 35 length/representation controls (including counted text,
owned data borrows, literal data, foreign text, zero handle, uppercase, NUL, non-ASCII
and length boundaries), five malformed rows, and all 347,809 parsed fields
**before** timing a warm prepared row decode/validation pass.

| Diagnostic | Median row validation, s | Observed range, s | Median lifecycle peak RSS, KiB |
|---|---:|---:|---:|
| Existing per-byte predicate | 0.4026810 | 0.3855499–0.4487400 | 156,104 |
| Bulk host predicate | 0.3275047 | 0.3136271–0.3432898 | 156,124 |

The median decrease is 18.67% (75.18 ms) with nonoverlapping observed ranges;
median RSS increases by 20 KiB (0.013%). Seven samples describe this diagnostic,
not production p95/p99, and neither the gain nor the full input inventory is
implicitly attributable to a current cold app build. Candidate row object SHA-256
`8aa978b8e3758cf39d9c012a3fd5392c707d227c0c2bb6e96833e735fd0f33e9`,
candidate runtime object `fa7891a19681ac7ddbf3f8dcde54e11bed0e30122b48b7fe881d4a1bb453cf08`.
The linked pair hashes and raw samples are in `artifacts.sha256` and per-arm
`.log`, `.time`, `.rc` files. Raw diagnostic evidence roots are
`C:/dev/wt-perf/scv-authentic-row-baseline-20261206/` and
`C:/dev/wt-perf/scv-bulk-lowerhex-diagnostic-20261206/`; source extract, C
controllers, link commands, provider hashes and failure logs are retained there.

### Production acceptance boundary

Do not expose this diagnostic C symbol through the common validator yet. The
validator appears in 100 source files at the inspected revision, including
assurance/cache contracts. The existing SHA accelerator is not a proven
symbol-availability selector: `sha256_u8_fast_hex` in `sha256.spl` first calls
`rt_tls13_sha256`; only afterward does a nil or non-32-byte result trigger the
pure fallback. The symbol already has C, Rust, interpreter and target-specific
owners (e.g. ARM64 `text_runtime_shims.spl`). An `unsafe[ffi]` block or a nil
fallback cannot repair a missing native symbol. The `rt_text_is_ascii` example
likewise does not establish complete pure-core coverage for a new predicate.

Use one existing text owner/capability contract, not a second SCV validator.
Prefer a verified, target-selected, read-only bounded text predicate operation
with a canonical pure fallback when the operation is not admitted. If the
owner returns a tri-state, distinguish valid, invalid and unavailable; do not
turn invalid input into a capability fallback that might admit it. Preserve
all present error precedence, canonical spellings and source authority checks.
Before wiring the optimized common call, demonstrate the actual symbol/ABI
closure (not just declaration) for hosted C, pure runtime and Rust bootstrap,
interpreter/JIT and selected freestanding targets. Relevant existing integration
owners include `runtime_native.c`/`runtime.h`, `runtime/simple_core/core_string.spl`,
Rust runtime `value/collections.rs` plus exports, seed interpreter/JIT symbol
registration, MIR `text_extern_abi.spl`, native backend declaration/registration
and target runtime providers (including RISC-V32 `core_runtime.spl`). Pure-runtime
foreign/low-value rules are not identical to the C representation; preserve
those target contracts rather than importing a host address assumption.

Acceptance is a modern SSpec with exact length 0/63/64/65 and each boundary
character (`0`, `9`, `a`, `f`), uppercase, embedded NUL, newline, non-ASCII,
malformed digest-in-row and old empty-digest behavior. Add executable provider
controls for counted/tagged text, data borrow with retained count, admitted
foreign text, invalid representation and unavailable-provider dispatch; prove
no borrowed byte pointer escapes or out-of-range read occurs. Run the full
row oracle and matched A/B, artifact/closure size, startup and runtime-memory
measurements on each selected capable backend, including its actual fallback.
Gate full-loader and fresh-app/warm-library improvements separately with exact
SCV identity/options and admitted compiler provenance. This proposal has no
production ABI change, no end-to-end speed claim, and no completion mark for
current release qualification.

### Selected snapshot manifest: same-reader duplicate ingest — 2026-12-06

A distinct current route inspected at `e032f1f9095eb4fe94a9847a6406fa6422dd1cb5`
repeats work on the **selected snapshot manifest**, not necessarily the wider
49,687-row source inventory above. The historical actual
`phase3:cold-hir-receipts:done scope=closure count=2` event in the retained
same-project build establishes receipt capture on that route. The current
`cold_hir_typed_receipts_from_reader_owned_snapshot_v1` in
`cold_hir_semantic_seed_v1.spl` calls `scv_compile_snapshot_open_v1`. Its existing
private `scv_compile_snapshot_open_unscoped_with_rows_v1` reads the bounded
regular/no-follow `SCV_COMPILE_INVENTORY`, verifies the digest, count and row
framing, and validates provenance, owner and receipt. The compact open returns
only `ScvCompileSnapshotV1`, discarding the rows. The receipt reader then reads
the selected manifest again, and `_cold_hir_source_inventory_admit_v1` in
`cold_hir_source_inventory_admission_v1.spl` hashes and splits it again, matching
every selected identity/content digest/byte count against the independently
admitted wider source inventory. The latter membership checks are required and
must not be removed. Existing fresh acquired ownership already rechecks exact
generation/manifest bytes without decoding the wider graph; inherited workers
must still validate their carried authority independently. A parent-set
environment/digest is not proof of a canonical inventory in a new process.

The authentic matching historical producer `8dd47263` retains a selected
manifest under `build/scv/snapshots/scv-revision-v2-e198a908585d7ff8cdb5e3bc154558241b8cfc6d8ab0f805d00fb6394d6751c4/SCV_COMPILE_INVENTORY`.
It contains **19,535 rows, 2,423,930 bytes**; SHA-256
`7483507652d8d6e0bcf1d7ddc75db9c14c27fbf6b0e87b65e74e81d8767b9d87`
matches the retained `SCV_COMPILE_SNAPSHOT` and `SCV_COMPILE_RECEIPT`.
An independent byte-level oracle verifies all 19,535 selected identities are
unique and their exact content SHA/size matches the retained wider 49,687-row
generation (`6a3e253745a50e3a22166545d645dc82ff5a7cd1569b54ff80c9b075c7e4b285`).

The exact current row-validator functions `scv_metadata_path_safe`,
`scv_worktree_path_safe` and `scv_compile_snapshot_inventory_rows_error_v1`
were compiled by the same retained Linux LLVM P1 (`0420ce10`) in a diagnostic
split-and-validate wrapper. Source identity is pinned in `source-receipts.json`;
object SHA-256 `87aca325d28291617c616f433b5d157ab8fd831942a864a83c559162b2a095c2`.
The linked component used the same 53 genuine historical runtime objects,
independently matching the retained warm-cache receipt. A separate native
`rt_string_bytes` + `rt_tls13_sha256` accelerator path checked the exact 32-byte
SHA of the same manifest before timing. This is not the entire `sha256_text`
wrapper or its pure/interpreter fallback. Five fresh pinned-CPU processes each
verified the row count and exact digest plus four malformed-row controls before
measuring these two separate prepared-content operations:

| Prepared diagnostic operation | Median, ms | Observed range, ms |
|---|---:|---:|
| Split text into rows + actual snapshot row validator | 47.142 | 42.901–49.274 |
| Native byte copy + SHA-256 accelerator, including digest check | 27.986 | 25.979–28.859 |

Process lifecycle RSS median was 44,880 KiB, including input preparation,
correctness controls and both operations; it is not the memory for either
operation alone. The five observations are not p95/p99 qualification. The
operations were timed separately rather than as the actual open/capture path;
do not add their medians as a predicted compile saving. This diagnostic
excludes actual file I/O, provenance/receipt checks, wider inventory decode and
native HIR membership construction. The earlier 19.1 MB full-row diagnostic is
also not a measurement of this 2.4 MB selected-manifest pass. Raw files:
`C:/dev/wt-perf/scv-selected-manifest-native-diagnostic-20261206/` contains
`oracle.json`, `source-receipts.json`, `artifacts.sha256`, exact runtime hash
checks, actual `probe.o`, controller, build log and five `.log/.time/.rc` sets.

**Proposed acceptance, not an authority change:** keep the existing private
reader-owned rows helper as the owner. Introduce a scoped same-read handoff only
if the caller can consume the verified rows and exact digest without exporting
a process-global mutable graph or a separately supplied digest/rows pair. The
one bounded no-follow read must retain all provenance/owner/path/count/digest
validation; the consuming HIR membership owner must still validate every row
against the current admitted wider inventory. Preserve old public compact open,
fail-closed diagnostics, and independent new-process verification. No trust in
bare inherited env, no stale generation, no promotion of caller-owned transient
rows. If the language cannot enforce a single reader-owned lifetime/constructor
boundary, retain the separate validation until an equivalent safe owner exists.

Modern SSpec acceptance and actual worker controls must check: same pinned
snapshot with advanced CURRENT still selects the original admitted generation;
wrong owner, missing/altered manifest, malformed/count/duplicate entries, wrong
content SHA/size and forged/mismatched provenance/receipt fail closed; nofollow
symlink/ambiguous path refuses; active or paused caller scope remains owned by
caller; verified rows never outlive that scope. The production positive test
must show one actual selected-manifest ingest per reader context while retaining
all generation/membership/receipt correctness, identical emitted artifacts and
current measured phase/counter receipts. Repeat under a genuine selected worker
and compare direct compile time and memory before/after. Do not claim the 500 ms
fresh-app/warm-library goal from this isolated component; no production API or
cache authority was changed here.


## Measured MIR work in the 51-module Linux diagnostic

The rejected Stage 2 compiler from run 47595713519 (SHA-256 d8bb13a0b0916711971208c3cea2474bbc2984f15163f8813e3e0060b227a985) processed an entry importing 50 source leaves from 3be3083f5bd92d7294f273566c670a18811637d5. This single-worker object-only run used LLVM, the production profile, standard optimization, Linux tmpfs and a Linux-only PATH under WSL. Each duration pairs one module's MIR start and completion and excludes inter-module gaps.

| Module | MIR ms | Functions reported | Source |
|---|---:|---:|---|
| dsl_profile_catalog | 3732 | 29 | src/compiler/00.common/extension_sdk/dsl_profile_catalog.spl |
| policy | 3592 | 26 | src/compiler/00.common/host_access/policy.spl |
| value | 2752 | 91 | src/compiler/10.frontend/core/interpreter/value.spl |
| flight_rules | 2684 | 20 | src/compiler/00.common/assurance/flight_rules.spl |
| generic_subst_model | 2459 | 55 | src/compiler/30.types/generic_subst/generic_subst_model.spl |
| bootstrap_focused_native_build_args | 1222 | 26 | src/app/cli/bootstrap_focused_native_build_args.spl |
| module_path_naming | 1179 | 18 | src/compiler/00.common/module_path_naming.spl |
| data_semantic_type_identity_v1 | 893 | 13 | src/compiler/00.common/data/data_semantic_type_identity_v1.spl |
| const_ref_default | 890 | 11 | src/compiler/35.semantics/lint/const_ref_default.spl |
| custom_primitive_info | 639 | 24 | src/compiler/30.types/custom_primitive_info.spl |

Across the selected modules the 51 paired intervals totaled 25.817 s for 521 functions. The largest inter-module gap lasted 24.599 s before custom_primitive_info and ended with staged native code generation releasing eight modules. The first module began lowering at 19.380 s. Structured MIR progress remained at zero until 79.893 s. A separate liveness line appeared at 50/51. The worker claimed all 51 modules. One module failed MIR lowering at data_semantic_type_identity_v1.spl line 121 while resolving text.from_bytes. Its eight-module batch aborted. The process exited 1 and emitted no object.

The function trace records names without per-function timestamps. Before changing dsl_profile_catalog, measure individual function boundaries with a module-filtered trace to distinguish provider setup from lowering its 29 functions. The measured times establish neither a redundant import nor a semantics-preserving source reduction.

### Isolated catalog module

An object-only control using the same compiler, target, profile and source revision compiled the unmodified 25,938-byte dsl_profile_catalog.spl and a caller on Linux tmpfs. Exit was 0. The 98,184-byte ELF object had SHA-256 2c0655c7de0e21d1a18ae59a7f7d62289e7b4808b93eee9ffd662254c4171031. The module has no imports. This control used line-buffered compiler output and monotonic timestamps from an external observer that sampled the worker spool every 5 ms. The internal module duration was 3,440 ms and the corresponding external interval was 3,443 ms.

| Interval in the source module | Observed duration |
|---|---:|
| Module start to first function marker | 741 ms |
| dsl_profile_descriptors_v1 start to body completion | 613 ms |
| dsl_block_file_mappings_v1 start to body completion | 39 ms |
| Last function body completion to module completion | 1,660 ms |

The descriptor function is the slowest measured body. Lines 124–411 construct 30 profile entries, including eight calls to _with_sc03. The two boundary intervals are larger. Neither interval measures a single operation.

At revision 3be3083f, driver_pipeline_lowering.spl brackets lower_module_transient_scoped and reports 3,433 ms inside that call. In _MirLowering/module_lowering.spl the module-lowering path prepares or reuses the provider session index and processes module and symbol metadata before function bodies. The body-done marker in _MirLowering/function_lowering.spl precedes function finalization. On the scoped path, returned MIR, surviving owner state and registries can require promotion before transient scope teardown. These operations are inside the module timing. Downstream object serialization and staged native code generation occur outside this interval.

The existing SIMPLE_MIR_SCOPE_TRACE_MODULE selector emits decision outcomes for one named module. Those outcomes do not separately time registry promotion or transient scope teardown. The next discriminating measurement on an integrated producer is a scoped interval around lower_module return and around the promotion and scope-end calls. Preserve their existing ownership and failure semantics until observations isolate the cost.

A second bounded build of the identical fixture enabled the existing SIMPLE_MIR_SECTION_PROFILE_FILE sink. Its worker recorded monotonic time and process RSS at each module boundary. Exit was 0 and the object size was again 98,184 bytes. These intervals are from this second build.

| Section boundary interval | Elapsed ms | RSS at end, KiB |
|---|---:|---:|
| Module start through globals | 27 | 83,724 |
| Globals through lowered module | 1,489 | 336,348 |
| Promote returned MIR | 78 | 343,544 |
| Promote surviving owner | 6 | 343,548 |
| Registry promotion markers combined | 0 at ms resolution | 343,548 |
| Registry promotion complete through transient scope end | 1,420 | 128,216 |
| Remaining scope tail | 2 | 128,216 |

Process RSS dropped by 215,332 KiB across the scope-end boundary. The candidate ELF contains the global symbol rt_transient_array_scope_end at 0x43dcb7a. Its sampled symbols identify the Rust simple_runtime implementation in src/compiler_rust/runtime/src/value/collections.rs, alongside the raw scope-end runtime bridge. The C runtime_native.c component is a separate provider. Its standalone scope-cap selfcheck passed 12,856 assertions. Two synthetic array-and-float populations reclaimed 20,000 and 200,000 tracked entries in 1.778 and 23.599 ms, respectively, with zero raw entries. Those counts belong to the standalone C component.

### Native CPU samples during catalog scope teardown

A third build of the same isolated fixture recorded the candidate's existing section events, 5 ms CPU-timer samples from its worker, and elapsed time inside the real glibc malloc_trim through an interposed forwarding call. The build exited 0 and produced a 98,184-byte object. The internal scope-end interval was 1,533 ms and RSS fell from 343,372 to 128,552 KiB. One malloc_trim call took 217.56 ms, about 14% of that interval. The Rust owner requests trimming after sufficiently large decreases in accounted live bytes.

Polling the section events yielded a 1,485 ms observation window containing 297 instruction-pointer samples. Among those, 235 landed in libc, 31 in Rust unregister_heap_ptrs_batch and 15 in Rust free_transient_objects. Of the libc samples, 49 fell inside the exported free function, 13 inside read-write lock operations, six in madvise and one in malloc_trim. Another 166 fell outside exported function ranges. The busiest private file-relative PCs were 0xa9bbd (42 samples), 0xa9d21 (29) and 0xa9cc6 (19) in libc build ID 8cebda42d140fc2b09639f8b13a5d5f2e617ef09. The host lacked matching private debug symbols. PC samples measure where the CPU ran, and do not count allocations or capture inclusive call stacks.

The Rust owner buckets candidates by registry shard, unregisters in batches and frees eligible objects. The allocation mix, exact number of catalog registrations and cost per freed object remain unmeasured. A change to reclaim or trim policy needs a representative integrated comparison covering execution time, peak and retained RSS, promoted references and pinned closures.

## HIR cache cost on the retained Linux compiler from run 47627857821

The full CLI smoke at source 676eb35feeaf2c7c35576942681accd2d67ea7b5 timed out with HIR progress 45/4,265 and 146 cache hits. The hit count accumulates successful cache reads separately from the module cursor. That last progress row does not identify which operation consumed the timeout.

An isolated object-only control used the exact retained compiler (SHA-256 ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd), Linux tmpfs, LLVM and a two-module entry that calls val_count from the pinned src/compiler/10.frontend/core/interpreter/value.spl. Each row below reports one run. The outer interval pairs this module's HIR start and completion events. The inner interval comes from the compiler's HIR profiler. The post-lowering interval uses monotonic timestamps from an external observer sampling the worker spool every 5 ms.

| Configuration | Outer HIR, ms | Profiled lowering, ms | Post-lowering, ms | Cache outcome across both modules |
|---|---:|---:|---:|---|
| Cold, default | 806 | 180 | 619 | 0 hits, 2 misses, 2 stores |
| HIR cache disabled for diagnosis | 300 | 178 | 120 | Cache disabled |
| Cold, decoder text interning disabled | 727 | 156 | 569 | 0 hits, 2 misses, 2 stores |
| Readback of the preceding cache, default interning restored | 284 | — | — | 2 hits, 0 misses, 0 stores |

All four builds exited 0 and produced the same 116,512-byte object, SHA-256 2f99edefd42775076cfd600235cff25851ff6b8b2893a8b398698e75325d8b6f. The cache-off comparison removed 499 ms from the post-lowering interval for this module. Ordinary HIR validation and object generation still ran. At the later MIR progress marker, cold default and cold interning-off both recorded 137 MiB RSS, compared with 135 MiB with the HIR cache disabled. These readings do not establish HIR peak RSS.

The retained value.spl cache entry occupied 410,053 bytes. Its flat-pool payload yielded 126,600 lines, including 17,283 repeat occurrences eligible for interning. A native component compiled by the same retained compiler and diagnostically linked to the captured C runtime compared the production contains-plus-subscript path with a single optional dictionary lookup. Six fresh processes verified every resulting line, line order and the shared-line count. The three production times were 33, 33 and 43 ms. The alternative took 27, 31 and 33 ms. The overlapping ranges and two-millisecond median difference do not explain the cold-store interval.

In the measured revision, registration shares one encoded body between cache and archive publication. The encoded-store path verifies the body and forwards its decode result as already verified, avoiding another normal admission decode. The generic store performs a normal admission decode of newly encoded bytes. Further attribution requires separate intervals for encoding, admission decode, publication and transient scope teardown while preserving the successful default-policy readback above.

## Stage-3 ARM64 Linux per-unit receipt ranking and warm cache diagnosis (2026-12-07)

On `aarch64` Linux using prebuilt `/home/yoon/dev/simple/bin/simple` (`simple-bootstrap 1.0.0-rc.1`, built prior to `a6d7d7489b9`), two Stage-3 `native-build` probes were measured:

1. **Single-unit baseline (`test/fixtures/compiler/jit_loader_acceptance/marker.spl`, `--cache-dir=/tmp/goal-cache-lane-b`)**:
   - Cold build exited 0 in `1m18.111s` real (`1m32.271s` user, `6.691s` sys; link `13,008 ms`; single worker MIR receipt `hir_start=498871004`, `mir_done=498875582` [`4,578 ms`], `obj_done=498879286` [`3,704 ms`]); `/tmp/goal-b-marker` executed and printed `acceptance-user-body-entered`.
   - Warm zero-edit build exited 0 in `25.556s` real (`23.871s` user, `2.431s` sys), still logging `[file-worker] workers=14` and `[file-workers] 0 reused / 1 rebuilt / link=relinked`.
   - Two source-level gaps explained the `25.556s` warm rebuild:
     1. `run_file_worker_pool_v1` (`src/app/cli/native_build_main.spl`) did not clamp worker fan-out to `selected_scope_paths.len()` (`14` workers spawned for 1 unit, 13 idle workers each decoding ~50,680 SCV rows). Added `native_file_worker_clamp_parallel_v1` in `src/compiler/80.driver/driver_build/native_file_worker_v1.spl` and wired it into `run_file_worker_pool_v1`.
     2. `file_worker_inc_commit_v1` (`src/compiler/80.driver/driver_build/native_file_worker_incremental_io_v1.spl`) lost its caller when `a6d7d7489b9` retired `src/app/cli/bootstrap_main.spl`, leaving `file-worker-incremental` stuck in `pending` without promoting `manifest`/`output`. Wired `file_worker_inc_commit_v1` and `FILE_WORKER_LINK_PLACED_ENV_V1` skip-link promotion into `run_native_build_worker_inner` (`src/app/cli/native_build_main.spl`).
2. **Multi-module Stage-3 `mir-queue` receipt ranking (`scripts/perf/rank_native_file_receipts.spl`, `SIMPLE_COMPILER_PHASE_PROFILE=1 SIMPLE_FILE_WORKER_BATCH=1 SIMPLE_KEEP_SHARD_LEDGERS=1`, `--cache-dir=/tmp/goal-cache-lane-b-rank`)**:
   - All 97 `.receipt` files in `mir-queue-4137743-0` recorded `status=PASS` over `13m52.242s` real (`58m45.661s` user; final link exited 1 because `native_file_worker_v1.spl` was edited mid-run, triggering `error: MIR shard ledger inventory does not match this build's sources`).
   - Note: prebuilt `bin/simple` receipts emit `module`, `hir_start_ms`, `mir_done_ms`, `obj_done_ms`, `status`, `object` without `source_path=`, so `scripts/perf/rank_native_file_receipts.spl` (`source_path` ranker) could not ingest them directly; direct field attribution shows each top unit's `mir` span (`mir_done_ms - hir_start_ms`) is dominated (~80–120 s) by per-worker `mir_setup:struct_prescan` + `phase2:surface` setup while `obj` (`obj_done_ms - mir_done_ms`) isolates per-module LLVM codegen:

| Rank | Canonical module | Unit wall (`obj_done - hir_start`, ms) | `mir` (`mir_done - hir_start`, ms) | `obj` (`obj_done - mir_done`, ms) |
|---:|---|---:|---:|---:|
| 1 | `lib.nogc_sync_mut.io.process_ops` | 174,519 | 132,824 | 41,695 |
| 2 | `compiler.frontend.core.parser_preprocessor` | 159,733 | 140,837 | 18,896 |
| 3 | `lib.nogc_sync_mut.io.file_ops` | 158,177 | 151,797 | 6,380 |
| 4 | `compiler.frontend.core.cfg_platform` | 152,329 | 144,590 | 7,739 |
| 5 | `compiler.mir.mir_cfg_select` | 142,581 | 135,726 | 6,855 |
| 6 | `lib.nogc_sync_mut.io.group_process_owner` | 141,567 | 131,878 | 9,689 |
| 7 | `lib.nogc_async_mut.sosix.host_facade` | 140,096 | 130,872 | 9,224 |
| 8 | `lib.nogc_sync_mut.io.file_external_compat` | 137,426 | 132,845 | 4,581 |
| 9 | `lib.nogc_async_mut.sosix.text_boundary` | 136,023 | 130,636 | 5,387 |
| 10 | `lib.nogc_async_mut.io.env_ops` | 134,604 | 129,621 | 4,983 |
| 11 | `lib.nogc_async_mut.io_runtime` | 134,505 | 130,913 | 3,592 |
| 12 | `lib.nogc_async_mut.sosix.stdio` | 134,299 | 130,477 | 3,822 |
| 13 | `lib.nogc_sync_mut.io.linux_process_owner` | 134,150 | 122,050 | 12,100 |
| 14 | `lib.nogc_sync_mut.io.windows_redirected_process` | 133,641 | 129,451 | 4,190 |
| 15 | `lib.nogc_async_mut.io.file_ops` | 132,889 | 129,154 | 3,735 |
| 16 | `lib.nogc_async_mut.io.process_ops` | 131,600 | 127,935 | 3,665 |
| 17 | `lib.nogc_async_mut.sosix.environment` | 126,171 | 121,538 | 4,633 |
| 18 | `lib.io_runtime` | 124,761 | 121,450 | 3,311 |
| 19 | `lib.common.build_manager.group_process_stream_profile_v3` | 103,511 | 97,916 | 5,595 |
| 20 | `lib.nogc_async_mut.io.time_ops` | 102,908 | 99,006 | 3,902 |

Full release compiler rebuild (`TODO725`) and before/after rebuilt `native-build` timings remain pending.
