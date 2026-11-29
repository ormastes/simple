# Unified attributes, layouts and XRay: finite delivery matrix

## V3 canonical type follow-up (source draft)

V2 structural PR [#7561](https://github.com/ormastes/simple/pull/7561) merged as
`9f7c614fe06e66b16c965840525b7b08e6255069`; its 25 cases remain UNEXECUTED.
The next [rich type resolver package](../05_design/compiler/data_schema_v3_exact_type_reducer.md)
uses the separately owned semantic type codec/HIR adapter, a private shared
normalized reducer, shared property checking and one versioned SDN normalizer.
It preserves V1/V2 public outputs/digests and adds a distinct V3 rich surface.

Implementation/test source is approved by Astra; runtime qualification pending.
The dedicated V3 decoder returns explicitly unbound type expressions. Actual
source/config binding and frozen consumer contexts remain the assigned W1b lane;
transport fixtures do not finish that work. Lifecycle/storage/observation and
three-family/native/BuildRunner gates below remain part of the accepted scope.
No work package becomes complete solely because a richer schema record exists.

Date: 2026-11-07. Accepted scope remains the
[consolidated program](../03_plan/compiler/data/data_attributes_layout_containers_xray_2026-11-06.md)
and [selected node requirements](../02_requirements/feature/node_attributes.md).
This file tracks bounded work, not a reduced replacement scope.

## Existing source baseline

Audit baseline: release `98669e12655ab2be54aec09acc118aeb43ee8ff0`.
Retain the landed canonical schema/resolver foundation (`c09d8392cac`, #7220),
construction facts (`3dc26c9c3d5`), reference storage pilot (`9b27558ef06`),
collection adapter foundation (`bb40625fd0e`) and data aggregation/profile work
(`c850d933f80`). They are inputs to integration, not proof of full runtime support.
HIR access-site work (`5a48dc6d48c`, `eab5f542b48`) adds a postpass side table
(`HirAttrAccessV1`, `attr_access_sites.spl`); it does not itself lower managed
places or change MIR. Reuse its canonical site identities instead of adding a
second collector.

## Package matrix and exit evidence

| Package | Required next result | Current qualification |
|---|---|---|
| W0/W1a | Extend existing schema owner with explicit views/property contracts, V2 digest, SPL/SDN equivalence and conflict refusal | V2 source and 25 unit examples approved by Astra, including UTF-8 byte bounds; execution UNEXECUTED |
| W1b | Frontend extraction, exact language type/symbol binding including qualifiers, source/config authority, off/enabled mode, driver freeze and one LSP surface | Remaining integration; no PASS claimed. 2026-11-13: storage-mechanism resolver `data_attr_storage_resolve_v1` landed with the SPL tag reader (`@node_tree` class + `@attr_storage`) in `node_view_gen`; `data_schema_resolver_spec` 10/10 GREEN (interpreter lane) |
| W2a | Reuse existing HIR site identity for real AttrRead/Write places, evaluation order, nested writes, moves, borrows and logical event identity | Site side table already landed; places/lowering remain |
| W2b | Must-resolve construction, executed default commits/retry, cleanup, readiness and interpreter parity | V1 facts landed; no compiler/runtime enforcement proof. **Sub-plan P1** (effective-public definite-initialization verifier → `E_ATTR_REQUIRED_UNINIT` / `E_ASYNC_INIT_MISSING` / `E_ASYNC_INIT_UNSUPPORTED`, behind the §4.3 migration-warning gate with an offender census; ASY-03/04/05, ATTR-01/04) and **P3** (async registered init on the write-once `phase_cell_*_v1` cells of the node-storage lane; ASY-01/02/06/07/08) land here. Immview lane; it consumes `node_construction_*_v1` facts and does not edit `node_lifecycle_contracts.spl` |
| W2c (added 2026-11-13) | `Immutable<T>` live read-only projection (IMM-01/02), then `RevisionImmutable<T>`/`FrozenImmutable<T>` with W8 cache identity (IMM-03/04, REV-01/02); contract in the [sub-plan](../03_plan/compiler/data/immutable_views_async_init_revisions_2026-11-13.md) §2 | Not started; grammar for `Immutable<T>` unverified until P0 probes |
| W3b | Extend existing read pilot through actual writes/construction/retirement and sparse/direct/column exact-value/presence parity | Pilot source exists; broader runtime integration remains. 2026-11-13: storage mechanism per attribute switchable by tag or SDN rule; committed pilot reads `op` through a generated column and `inferred_type` through the sparse hash store with value parity against the AST pool owner (`ast_node_pool_pilot_spec` 6/6 GREEN). Phase B: design note `doc/05_design/compiler/data/node_tree_storage.md` with measured bytes per node (bridge 1.3-1.5 KB/AST node on a cold heap, HIR blob 157-183 B/node) and per-(phase, module) write-once cells (`node_lifecycle_contracts_spec` 14/14). Phase C (AST): in-memory pool snapshot (173-260 B/node) behind the `ast:<module>` write-once cell, materialised `ParserModule` HIR-identical to the cache-hit restore, `compiler.ast` rule selects it, default boxed (`ast_pool_snapshot_spec` 5/5); driver adoption C.2 landed for the node-attr switch 2026-11-15 (`CompilerDriver.create` -> `expr_attr_driver_latch`), not yet for the pool snapshot cell. Sub-plan P4 (one `AttributeSchema` over embedded/SoA/sparse-hash) = node-storage lane 2026-11-14 (lane nodeattr, seed-tip, Windows, EXECUTED): baseline resolver 10/10, v2 25/25 (first execution; was 24/25, fixed a seed match-expr `continue` defect with a tagged workaround), pool pilot 6/6, lifecycle 14/14, pool snapshot 5/5. `AttributeStoreV1` (`00.common/data/attribute_schema_v1.spl`) gives one get/set/has/retire API over embedded/column/sparse-hash, placement resolved once via `data_attr_storage_resolve_v1`; `attribute_schema_v1_spec` 7/7 (authored+executed). Step 4 (branch work/node-attr-apply-20261114): `extra` and `s_val` applied to the real AST pool behind `SIMPLE_NODE_ATTR` (default off), `ast_attr_apply_spec` 7/7, perf noise-level (node_tree_storage.md 7.5). 2026-11-15 (lane nodeattr2, branch work/node-attr-sdn-switch-20261115): switch also selectable by SDN layout rules (`expr_attr_apply_sdn`, rule file env `SIMPLE_NODE_ATTR_SDN`, `SIMPLE_NODE_ATTR` overrides), spec 11/11, 3-round perf with external peak RSS (~231 MB all configs, no measurable change). 2026-11-15 (lane nodeattr-op, branch work/nodeattr-op-20261115): `op` applied (sparse_hash chosen, column parity only), opt-in access counters (`SIMPLE_NODE_ATTR_COUNT=1`, summary via `expr_attr_access_summary`), driver latch C.2 in `CompilerDriver.create`; `ast_attr_op_counters_spec` 6/6, regressions green, perf node_tree_storage.md 7.6. NOT done: default-on, driver printing the counter summary (no end-of-compile hook), counters over HIR-phase reads; the seed field-level `@attr_storage` parser fix is cargo-tested 3/3 but not in a deployed seed, so `node_attr_seed_acceptance_spec` is authored, not executed green. Census table: node_tree_storage.md 7.4 |
| W4b | Apply existing CollectionPlan/adaptive adapter at real source sites with exact result/order/refusal evidence | Foundation landed; source-site integration remains |
| W5b | Bind existing data record/aggregation/profile path to admitted logical emitters and one correlated session/coverage/loss identity | Prior record/profile source exists; emitters/integration remain. Sub-plan P5 (static profile-guided `StoragePolicyId`, PROF-01) spans W5b/W6/W7 |
| W6 | Three-family reference workload, report-only plan, exact next-instance/next-build results and cost/peak-memory report | Depends on W3b–W5b; no combined evidence |
| W7 | Qualified native source bindings and field widths/layouts plus XRay on the same workload and provider/backend combination | Depends on reference result and admitted backend/provider evidence |
| W8 | BuildRunner contexts, cache semantic/physical invalidation, transfer/ownership and LSP adoption | Existing owners retained; adoption evidence remains |
| W9 | Transactional shared live migration, budgets, failure retention and lease/reclamation checks | Deferred under original W6–W8/progress gates. Sub-plan P6 (`ContainerPolicy.selection = runtime`, PROF-02/03) inherits the deferral |
| W10 | Staged provider/platform expansion under the existing shared trace contract | Original platform/evidence gates retained; no Windows/GPU inference |

Every package must record producer path/hash/stage/admission, source revision,
target/backend/provider, actual test inventories/counts, commands, exits and
artifacts when executed. Authored examples, reviewed source and executed runtime
evidence remain different states. Missing runtime never becomes a seed fallback.

## W0/W1a ownership and verification

Implementation: Sol. Architecture and final source review: Astra. Merge owner:
root/packaging through reviewed release PR. Additional sidecars: N/A for this slice.
Owner paths: the three `src/compiler/00.common/data/*_v2.spl` modules and
`test/01_unit/compiler/data/data_schema_resolver_v2_spec.spl`; no frozen V1 edits.

The [detail design](../05_design/compiler/data_schema_v2_contract_extension.md)
records exact semantics and limits. The [input guide](../07_guide/compiler/data_schema_v2_input.md)
describes a dedicated structural API, not shipped driver configuration support.
The [manual](../06_spec/01_unit/compiler/data/data_schema_resolver_v2_spec.md) is
manually maintained with execution/docgen/maintenance explicitly pending.

No full W0/W1, generated accessor, lifecycle, storage, AOP, profile integration,
native layout, BuildRunner adoption or whole-project completion is claimed by
this contract extension. The runtime qualification gate remains open.

## Immutable views / async initialization sub-plan (bound 2026-11-13)

Plan: [`immutable_views_async_init_revisions_2026-11-13.md`](../03_plan/compiler/data/immutable_views_async_init_revisions_2026-11-13.md)
(its §0a holds the phase → package map; this file does not repeat it).
Pin: `origin/release/1.0.0` @ `9100f50e680`. Lane: `work/immutable-views-async-init-20261113`.

| Step | Deliverable | State |
|---|---|---|
| P0 inventory | [symbol-to-requirement map + parser probes](../05_design/compiler/data/immutable_views_async_init_p0_inventory_2026-11-13.md) (`doc/08_tracking/` root is over the fan-out limit, so the map lives under `doc/05_design/compiler/data/`) | done 2026-11-13: no contract implemented; `async <expr>` ctor argument does not parse; `Immutable<T>`/`@support_async_immutable` accepted only by lenience; missing required field is nil/0-filled (`lower_struct_construct`), E1007 unused |
| P1 verifier | SSpec ASY-03/04/05, ATTR-01/04 RED → GREEN; verifier as report over `src/compiler`+`src/lib`+`src/app`; offender count decides gate (warning / opt-in vs error) | landed in #8860 (`988f8ff6755`, spread fix `265b8f42fb3`). P2 review follow-ups landed in #8881 (`eb66cc8e5ed`): gate read once per process, MIR-shaped argument mapping, gate moved to the HIR cache key, `@required_init(error|warning)` module opt-in; spec 16/16. Gate defaults to `off` because the census is non-zero: all 1,291 compiler candidates give 146 rows / 58 sites / 26 classes (130 of all 149 rows are `# DESUGARED` `has_<f>` optional pairs); seeded 200-file samples give lib 1 row, app 0. Detail in plan §0a "P1 census and gate" |
| P3 async registered init | ASY-01/02/06/07/08 | partial 2026-11-14: `async <expr>` ctor argument parses in the pure-Simple parser (desugars to `async_init(<expr>)`, the verifier's binding; `async_ctor_arg_parse_spec` RED 3 failed/4 -> GREEN 4/4); `async_init_registry_v1.spl` adds type match, epoch fence and zero-slot guarantee over the existing `phase_cell_*_v1` cells (spec 11/11). 2026-11-15 immasync: ASY-02 / `E_ATTR_NOT_READY` for direct unawaited reads of a pending field through a same-function constructed local (`attr_not_ready_v1_spec` RED 2 failed/6 -> GREEN 6/6; existing required-init 22/22, async-ctor 4/4, registry 11/11, immutable 8/8 + 9/9 stay green). NOT done: `E_INIT_CAPABILITY_ESCAPE` (plan never defines "region"; open question in `doc/08_tracking/bug/immutable_async_open_questions_2026-11-15.md`), readiness proofs beyond `await` (2026-11-18: a dominating top-level `await local.f` now proves later same-field reads ready, spec 8/8), alias/view flow, scheduler/fiber waiters, Rust seed parser still rejects `async <expr>` as a ctor argument |
| P2 `Immutable<T>` | IMM-01/02; then revision/frozen handles | pending, after P1 review |
| P2a `Immutable<T>` | IMM-01/02 | GREEN 2026-11-14 (`test/01_unit/compiler/semantics/immutable_view_write_spec.spl`, 8/8; RED was 3 failed of 6): `Immutable<T>` lowers to `T` (no more unresolved-type lowering error) and its param/local symbols are recorded in `HirLowering.immutable_view_symbols`; a field/index write rooted at one is `E_IMMUTABLE_WRITE` (`statements.spl` `flag_immutable_view_write`). No seed change: the seed already parses `Immutable<T>`. Not tracked yet: aliasing the view into another binding, mutating methods, `.immutable()` constructor, return/field positions |
| P2b revision/frozen handles | IMM-03/04 | GREEN 2026-11-14 (`revision_frozen_immutable_spec`, 9/9; RED 4 failed of 9): `RevisionImmutable<T>`/`FrozenImmutable<T>` lower to `T`, writes through them are `E_IMMUTABLE_WRITE`, a `var` bound directly from one is `E_FROZEN_ALIAS`; struct bindings are detached copies so the pinned/frozen value is stable. Still W8: revision lease + cache identity (REV-01/02), a class-typed detached-copy producer (`snapshot()`/`frozen_copy()`), frozen payload codec kind (pointer-free, `file_ast_v1` pattern) |
| P3 async-init gate | ASY-01/02/06/07/08 on `phase_cell_*_v1`; reference API `f8db9920671` landed on `release/1.0.0` via #8829 (`04f02062860`), so no longer blocked | pending, after P1 review |

Authored plan text, reviewed source and executed runtime evidence remain
different states; nothing above is complete because the plan exists.

## Owner goal and lane assignment (2026-11-14)

Owner direction, 2026-11-14 (SPipe + TDD; Windows and pure Simple first; perf
measured at every step). Pin: `origin/release/1.0.0` @ `ab253ce1312`. This section
records ASSIGNMENT only — every row below is "started", none is evidence.

1. Check the pure-Simple XRay path and fix what is broken.
2. Container profile switching by config (static and runtime), aspect dynload,
   and log/profile tracing layer-to-layer and feature-to-feature must work on
   Windows; implement what is missing.
3. Node attributes fully implemented and applied to the compiler. Pure Simple
   does the real storage; the Rust seed only has to accept the syntax without a
   compile error. Each attribute is placed on the main node, in an id-indexed
   array, or in a hash map, and array <-> hash is switchable by config. Applied
   one attribute at a time. Finish the immutable-views / async-init sub-plan too.

### Default-on rule (binding)

Managed node-attribute storage stays **default OFF**. It may become default ON
only when all three hold, and the flip itself is an owner decision:

- every related spec is green on the pure-Simple lane (Windows first);
- off-identity is proven for each applied attribute (off = today's behaviour);
- bootstrap phase 3 completes with the storage enabled, with wall time and peak
  RSS recorded against the same run with it disabled (PERF-01).

### Lanes

| Lane | Branch | Packages / IDs | Scope |
|---|---|---|---|
| xraychk | `work/xray-win-check-20261114` | W5b evidence | Run every XRay / trace / aspect / adaptive-container spec on Windows on the pure-Simple lane; classify and fix reds; back the unbacked `spl_ordered_key_cmp` / `spl_collection_capture_*` externs |
| xraywin | `work/xray-win64-native-20261114` | W10, XRay stage 3 | Native-backend COFF sled emission + `.sxray`, Windows route admission (Simple backend, `--backend=native --xray` only), Windows module registration, in-process e2e lane. Detail in the [XRay status doc](../03_plan/compiler/aspect_dynload/xray_v1_integration_status_2026-11-03.md) § "Windows program lanes (2026-11-14)" |
| tracesel | `work/trace-layer-feature-select-20261114` | W5b; P5 (PROF-01), P6 (PROF-02/03) | A: layer-to-layer / feature-to-feature edge selection and log profile as a fold over the raw-edge stream. B: static container selection by config/`.sprof`, then the opt-in runtime switch. P6 was deferred under W9; the owner direction above schedules its opt-in path, default off |
| nodeattr | `work/node-attr-storage-20261114` | W1b, W2a, W3b, P4 (ATTR-02/03/05, PERF-02) | One `AttributeSchema` over embedded / column / sparse-hash with writes, construction and retirement; measured placement census of the AST node; apply attribute by attribute behind the off-by-default rule; then driver adoption C.2 (done 2026-11-15 for the switch: `expr_attr_driver_latch`) |
| immview | `work/immutable-views-async-init-2-20261114` | W2c, W2b P3 (IMM-01..04, ASY-01/02/06/07/08) | `Immutable<T>` projection, async registered init on `phase_cell_*_v1`, revision/frozen handle semantics, P1 census re-run |

### Node-attribute application order (nodeattr lane)

1. Baseline: existing resolver / pilot / lifecycle / snapshot specs executed on
   Windows (the 25 V2 cases have never run), plus a seed-acceptance spec for
   `@node_tree`, `@attr_storage` and the SDN rule.
2. Unified schema with exact-value and presence parity across the three stores;
   array <-> hash switch resolved once, zero per-access cost when off.
3. Placement census — measured population density and access frequency per AST
   field on real compiler inputs, classified main node / array / hash; table
   recorded in [`node_tree_storage.md`](../05_design/compiler/data/node_tree_storage.md).
4. Apply one attribute at a time (pilot pair `op` column and `inferred_type`
   sparse hash first), each with a parity spec, off-identity proof and
   before/after wall time and max RSS on a fixed input.
5. Driver adoption, then the phase-3 run of the default-on rule above.

Not assigned by this section: W6 three-family reference workload, W7 native
field layouts, W8 cache identity (REV-01/02), W9 transactional live migration.

## Revision hooks and capability escape (revhooks lane, 2026-11-15)

| Item | IDs | State |
|---|---|---|
| REV-02 frozen reload | REV-02 | GREEN 5/5 (`test/01_unit/compiler/cache/rev02_frozen_file_ast_codec_spec.spl`): the existing `FileAstV1` codec round-trips byte-identically, is deterministic, rejects truncation/trailing bytes; it had no spec. Generic `FrozenImmutable<T>` codec kind still undefined |
| REV-01 pinned reader reclamation | REV-01 | 1 GREEN / 1 RED (`test/01_unit/lib/scv/rev01_pinned_revision_lease_spec.spl`): SCV lease protects one pinned revision; one lease per process means several pinned revisions are unprotected. Bug `rev01_one_lease_per_process_blocks_multi_revision_pin_2026-11-15`, owner decision pending |
| `E_INIT_CAPABILITY_ESCAPE` | P3 | PROVISIONAL region, default off (`SIMPLE_INIT_CAPABILITY_ESCAPE=on`), `init_capability_escape_v1_spec` RED 1 failed of 4 -> GREEN 4/4; owner to ratify (open-questions doc section 4) |

## Consolidated Wave Delivery Ledger (2026-11-29)

Executed on isolated worktrees branched from `release/1.0.0` (retaining `HIR_CODEC_VERSION` v24, `.sprof-v2` `ext;data_minor=1`, `TaskRunnerV1` journal wire formats, and PR `#12576` Windows XRay files untouched; C9 GPU remains excluded per plan):

- **Wave 1 (PR `#12599`)**: O(1) layout interval check (`reference_conversion.spl`), packed `u8` flags & hash capacity (`runtime_collection_capture_impl.h`, `data_observation_aggregator_v1.spl`), lazy/compacting collections + `sorted_array_map.spl`, single-Dict `node_view_gen.spl`, `AttrIndexCellsV1` `-1` sentinel, `AttrGroupStoreV1` AoS/SoA compaction, `scheduler.spl` `join("")`.
- **Wave 2 (PR `#12600`)**: `decorator_check.spl` (`attr_storage`, `data_policy`), `_FlatAstBridge/module_assembly.spl` forwarding, `embed_attr_or_default_placement_v1`, `data_schema_resolver.spl` `storage`/`placement`, parser error on retired `@collection_site`, 8-op `collection_operations.sdn`, `data_policy_includes_v1.spl`, `collection_feedback`/`collection_static_select_v1` helpers.
- **Wave 3 (PR `#12606`)**: `NotInitNodeV1<T>` / `NodeRegionTableV1` + regenerated `binary_expr_view.spl`, pure-Simple accessor forwarding (`get_`/`is_`/`set_`/RHS-first compound assign, 3/3), HIR W2c `Immutable<T>`/`RevisionImmutable<T>`/`FrozenImmutable<T>` `val` alias propagation & `me` call rejection (4/4), required-field init verifier (3/3).
- **Wave 4 (PR `#12609`)**: `get(...)`/`set(...)` AOP predicates (`aop_predicate_parser.spl`, `aop_support_matrix.sdn`), canonical `get`/`set`/`attr`/`within` & `@semantic_artifact` exclusion (`core/aop.spl`, `interpreter_aop_weave.spl`), `MirModule.attr_sites` MIR weaving (`mir_aop_injection.spl`, `driver_pipeline_aop.spl`).
- **Wave 5 (PR `#12621`)**: Process-local path interning (`span_intern_v1.spl`) in `flat_span_from_id` + `flat_bootstrap_body_at` (`convert_nodes.spl`), sparse `Dict` `expr_asm_*` tables outside `expr_alloc` (`_AstExpr/nodes.spl`), 10 declaration flags compacted into `decl_flags: [i64]` (`_Ast/decl_nodes.spl`, `ast.spl`), `HirColumnArenaV1` (`hir_column_arena_v1_spec.spl` 3/3).
- **Wave 6 (PR `#12626`)**: O(N) XRay worker drain dedup/merge & `sprof-v2` collection ingestion (`collection_site_counters_spec.spl` 4/4), unified SDN/text `data_policy_explain.spl` + three-family slice (`data_three_family_slice_spec.spl` 1/1), un-tagged `collection_plan_cli_spec.spl` (10/10) & `sprof_collection_profile_spec.spl` (22/22), typed storage reads/writes widths 1/2/4/8 & loop blocks (`storage_layout_native_field_rw_spec.spl` 3/3).
- **Wave 7 (`work/data-xray-w7-w8-w9-c7-c10-20261129`)**: BuildRunner isolated data regions (`task_data_region_v1.spl`, `task_runner_data_region_spec.spl`), data-policy cache identity (`data_policy_cache_identity_v1.spl`, `data_policy_cache_identity_spec.spl`), transactional migration (`representation_migration.spl`, `representation_migration_spec.spl`), and adaptation hysteresis (`adaptation_hysteresis.spl`, `adaptation_hysteresis_spec.spl`).

