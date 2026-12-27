# HIR residency is dominated by per-importer replicas of imported declarations

> [!WARNING]
> Default build everywhere (pure-Simple and Rust seed) is `file -> obj` (`--compile-mode=file`, `SIMPLE_FILE_WORKERS=1`). Phased HIR/MIR/OBJ builds are disabled by default and MUST NEVER be used unless the user explicitly allows `SIMPLE_ALLOW_PHASED_DEBUG_BUILD=1`.

Status (2026-12-08): step 1 (identity-only `imported_layouts` rows) landed
2026-11-14; step 2 landed 2026-12-08 in its contained form (option 3, MIR
shard arm, imported callables only; section 4a, with the provider-table read
inventory and native measurements). Steps 3-4 are design only. Older status
(2026-11-14): attribution measured on the run-32 HIR cache; RSS figures in
sections 1-3 are estimates from that era.

Related: `mir_shard_hir_residency_v1.md` (interface-only HIR for unclaimed
modules, opt-in), `per_module_stream_to_object_v1.md` (post-mono batching),
`../memory/build_session_memory_model_v1.md` (session heap, no per-module free),
`doc/08_tracking/bug/stage2_compiler_cli_build_mir_shard_share_unbounded_2026-11-06.md`.

## 1. The numbers to explain

Run 32 (source `2864bc90f8c`, aarch64 Linux, 121 GiB), full CLI build
(`src/app/cli/_CliMain/main_and_help.spl`, 3145 modules), one process,
streaming-surfaces route, cold (`cached=0`, 3136 HIR cache stores):

| point | elapsed | top process RSS | source |
|---|---|---|---|
| process start | 0 s | 1.6 GiB | `bootstrap-progress.log` `top_pid=10380` |
| HIR phase starts (sources, parse, surfaces done) | 594 s | ~4.6 GiB | `[build] phase=hir done=0` + RSS samples at 451 s (3.1) / 691 s (4.6) |
| HIR 3145/3145, MIR setup starts | 5300 s | 23.2 GiB | last sample before the kill |

So: **1.46 MB per module before HIR, 5.9 MB per module added by HIR**
(18.5 GiB / 3145). The "7.7 MB per module" figure is the total divided by the
module count. Growth is linear through the whole phase (one sample per 30 s);
no memory snapshot trace was produced (`trace.tsv` absent, `SIMPLE_MEM_SNAPSHOT_FILE`
unset for the row).

Stage 3 of the same run (1664 modules, retained route): MIR worker 5.3 GiB
after load, ~14 GiB after HIR (5.2 MB per module, cold: the pool's entries
were unreadable, fixed by `70d966fce09`), 18.5 GiB at MIR 1600/1664.
`70d966fce09` removes the ~20 minute HIR redo; it is not shown to reduce the
resident HIR, because a cache hit promotes the decoded module in full.

## 2. What the retained HIR consists of (measured)

Method: the run-32 HIR cache of that build holds one entry per module (3145
files, 2353 MB, **766 KB per module**). The codec writes one field per line
and `hir_module_decode` allocates one object or word per field without
sharing, so the encoded field count is the resident size of a **cache-hit**
load and an upper bound for a cold lowering (which keeps pointer sharing).
A systematic sample (every 100th entry by size, 31 entries, 23.1 MB = 0.98 %
of the bytes, 4.9 M fields) was walked with the generated decoder on the seed
(`build/memwork/hir_entry_probe3.spl`, ad hoc); 30 of 31 entries aligned and
are counted below.

| part of `HirModule` | share of encoded fields | per module | later reader |
|---|---|---|---|
| `symbols.symbols` rows of **imported** declarations | 33.3 % | 926 rows, 57 fields each (71 % are functions/methods with full types) | HIR lowering of this module; MIR lowering of this module resolves calls and types through them |
| `imported_layouts` (field copies of imported structs) | **30.0 %** | 165 rows, 1200 fields, ~33 codec fields per field | **none**: the lint `hir_frontend_type_unresolved` reads key membership only |
| `functions` (signatures and bodies of the module's own code) | 15.5 % | 15 functions | MIR lowering of this module; providers read signatures only |
| symbol table indexes and scopes (`exact_symbols`, `module_callables`, `root_scope_symbols`, `qualified_types`, scopes) | 8.2 % | ~3650 rows | HIR lowering; `relocate_provider_*` in MIR |
| `symbols.symbols` rows without a defining module (locals, parameters) | 7.2 % | 370 rows | MIR lowering of this module |
| `enums` (own and materialized imported enums) | 4.6 % | 16 enums | MIR lowering |
| `symbols.symbols` rows of the module's own declarations | 0.8 % | 19 rows | everything |
| classes, structs, traits, impls, constants, the rest | 0.3 % | | |

Reading: the module's own code is about a quarter of its HIR (functions,
locals, own rows, own enums). **About 70 % is a per-importer replica of
declarations that other modules own**, rebuilt and retained once per importer.
That is why residency scales with (modules x imported surface) and why
dropping function bodies (`SIMPLE_MIR_SHARD_INTERFACE_HIR=1`) measured only
5-11 % per worker.

Growth over one week: the same row of run opus-15 (2026-11-07, source before
`6bf24744e00`, 2688 entries) averages **401 KB per module**; run 32 averages
766 KB (+91 %). `imported_layouts` (added 2026-11-12) is 230 KB of that
increase; the other ~135 KB per module is not attributed here.

Not measured: bytes per category in the native heap. Per encoded field the
run-32 cold figure is 5.9 MB / ~150 K fields = ~39 bytes; the tracked heap
counter covers object headers only (`rt_heap_live_bytes`, Rust runtime), so
the split between payload, allocator overhead and free-but-resident pages is
open (item 2 of the 2026-11-06 record).

## 3. Step 1 (landed in source): identity-only `imported_layouts` rows

`register_imported_symbol` filled `HirModule.imported_layouts` with a full
`HirStruct` per imported struct: one `HirField` per declared field with its
projected type, a `NilLit` default expression, flags and span. Readers in
`src/`: the codec, and `hir_frontend_type_unresolved`
(`35.semantics/lint/hir_frontend_diagnostics.spl`), which asks
`imported_layouts.contains_key(sym)`. Nothing in 50.mir, 60, 70 or 80 names the
field.

Change: `hir_imported_struct_row_v1`
(`20.hir/hir_lowering/imported_layout_row_v1.spl`) builds the row with the
importer SymbolId, the declaring name, visibility, span and generic flag and
`fields: []`. The key set is unchanged, so every lint verdict is unchanged; the
layout stays with its owner (the declaring module's `structs`, which is where
MIR already reads layouts from, through `providers`).

Seed evidence (`test/01_unit/compiler/20.hir/hir_imported_layout_row_spec.spl`):
a row encoded to 65 codec fields for a 1-field struct and 1352 for a 40-field
struct before, 32 and 32 after; the consumer's MIR text is identical with
field-carrying rows, identity rows and no rows.

Expected effect (**estimate**): rows go from ~290 to 32 encoded fields, i.e.
30.0 % -> 3.3 % of the HIR, a 27 % cut of encoded HIR (766 -> ~560 KB per
module, cache on disk 2353 -> ~1720 MB).
- Cache-hit residency (every MIR shard worker, every warm build): 27 % of the
  decoded HIR. No cache-hit RSS exists for this source; with the run-32 cold
  5.9 MB per module as a stand-in that is ~1.6 MB per module, ~4.9 GiB at
  3145 modules.
- Cold residency (the run-32 single-process row): lower, because a cold row
  shares spans and reuses the projected field types' sub-objects; per field it
  retains a `HirField`, a default `HirExpr`, a `HirType` and the projected
  type tree. Estimated 0.4-0.6 MB per module, 1.3-1.9 GiB at 3145 modules.
This is one step: it does not by itself put the full CLI build under 24 GiB
once MIR and codegen are added.

Contract note: the 2026-11-12 record described the side table as carrying the
layout for downstream consumers, and two spec examples asserted the field
payload. No such consumer exists; those two examples now assert the nominal
row (symbol id, name, not in `structs`). A consumer that needs fields should
read the declaring module, not N copies.

## 4. Step 2 (design): stop replicating imported symbol rows

33 % of the HIR is `HirSymbol` rows for imported declarations, 71 % of them
callables whose `type_` is a full function type built per importer. Options,
in order of containment:

1. **Demand registration.** A glob or facade import registers every exported
   callable and every method of every imported class. Register a row when the
   body first resolves the name (the surface already answers "does this name
   exist"). Risk: SymbolId allocation order changes, so MIR ids change;
   needs an A/B object comparison, not byte identity.
2. **Shared declaration table per declaring module.** Rows of module B's
   exports live once (session-owned); importers hold `(module, local id)`
   references. This is the same shape as `providers` in MIR and removes the
   replica for both HIR and the cache. It changes `SymbolTable` and the codec
   (a generator run).
3. **Interface-only residency extended to symbol tables.** For a module a
   process will not lower, keep only its own rows (0.8 %) plus what
   `providers` reads; today the projection keeps the whole table. Needs the
   reader inventory of `provider.symbols` in 50.mir to be closed first.

## 4a. Step 2 (landed in source 2026-12-08): imported-callable replicas in the MIR shard arm

Scope: option 3 above, restricted to the MIR shard arm's cache-hit
interface loads and to foreign **callables** (Function / Method rows). No
SymbolId is reallocated and the cache format is unchanged; a claimed module
is reloaded in full from the cache, so its own lowering sees its whole table.

### Inventory: what reads an interface-only module's symbol table

Traced from `providers: [HirModule]`, `ctx.mir_feed_modules` and
`ctx.hir_modules[k].symbols` through every callee that takes the table as a
parameter (`provider`, `provider_symbols`, `module_symbols`,
`frame.provider.symbols`):

| class | readers | ids come from |
|---|---|---|
| by id | `relocate_provider_type_symbol`, `relocate_provider_callable`, `relocate_provider_default` (provider_metadata.spl); `provider_method_dispatch_key_v1`; `mir_method_receiver_is_handle_word_v1`, `mir_abi_named_param_stand_in_v1` (module_lowering.spl); `prescan_module_struct_names` / `prescan_one_function_v1` (struct, class, return, element and error types); `register_provider_global_bindings` (constant initialisers); `declaration_default_bindings_v1`, `declaration_providers_v1`, `declaration_enum_metadata_v1` (own declaration ids); `_unit_tldr_declaration_symbol_valid_v1` (own ids) | the provider's own retained HIR: declaration keys, signatures, field types, parameter defaults, constant initialisers, impls, kept (generic / inline / extern / forwarder) bodies, imports' `resolved` |
| by name | `mir_provider_declares_value_method_owner` (`lookup_qualified_type_raw`, `lookup_exact_type`) | a TYPE name; type rows are never pruned |
| whole-table iteration | none on a provider table: `mir_imported_extern_consumers_v1`, `mir_visible_scalar_traits_v1`, `verification_source_environment_v1` and the `exact_symbols` sweeps run on the module being lowered (`self.symbols` / `module.symbols`), which is a claimed module reloaded in full | - |
| table install | `register_declaration_enums_v1` installs `provider.symbols` while registering one enum's variants (ids from that enum declaration); `self.symbols = present_direct_hir.symbols` installs the claimed module's full table | - |
| other | `bootstrap_default_provider_register` stores the table for default evaluation (by id, from defaults); `mir_provider_session_content_key_v1` hashes names and paths only | - |

So no MIR reader resolves an imported callable through an interface-only
module's replica row unless an id in that module's retained HIR names it.

### Rule

`hir_interface_symbol_prune_v1` (driver_mir_shard_hir_residency_v1.spl) runs
inside the decode scope, after `hir_module_interface_only_v1`, when
`mir_shard_hir_residency_armed_v1()` and `SIMPLE_MIR_SHARD_SYMBOL_PRUNE` is
not `0`:

1. references = every SymbolId the projected module holds outside its
   table. They come from the generated encoder run over the module with an
   empty table (`HirCodecWriter.create_symbol_id_collector`): every
   SymbolId-typed field is written through one site, so no field is missed.
   The raw-i64 id fields (`nogc_param_effect_symbol_ids`,
   `local_annotation_provenance`) only name own rows, which are never
   candidates.
2. candidates = rows whose kind is Function or Method, whose
   `defining_module` names another module, and that are not referenced.
3. closure: every kept row is encoded with the same collector; a candidate
   it names is revived; repeat to a fixed point.
4. `SymbolTable.prune_symbol_rows_v1` rebuilds the rows and every name index
   and scope without the dropped ids (nothing left dangling).

Any encoder refusal returns the module unchanged. The `[mir-shard]
hir-residency loaded ...` line and the `[hir-cache]` summary report
`symbol_rows_pruned=`. `SIMPLE_MIR_SHARD_SYMBOL_PRUNE=0` turns it off;
`keep:K/N` (equivalence checks only) leaves the modules whose name byte sum
is K mod N unpruned; a malformed value prunes nothing.

### Measured (native, full CLI MIR shard 0/8, 16 GB cap, 2026-12-08)

Replay of tree 099747a0c47 from warm HIR caches (1,895 hits, 1 miss).
Binaries are Stage 2 builds of release/1.0.0 e0e482f3e37 (base,
sha256 c0a447c930bf79d1) and of this change (fix, 76d7008e79ba653a).
Run order: fix, base, fix.

| | base | fix |
|---|---|---|
| RSS at HIR start | 1,607 MiB | 1,614 MiB |
| growth per loaded module | 6,315 KiB | 3,261 KiB |
| RSS at end of HIR load (1,896 modules) | 12,309 MiB | 7,086 MiB |
| `struct_prescan` | 12.1 -> 14.9 GiB (+2.8) at row 2,432/2,483, killed at the cap | 7.0 -> 8.4 GiB (+1.4), done; enum and composite inventories done |
| how far | dies in `struct_prescan` | dies in the first claimed module's MIR lowering (8.2 -> 16.0 GiB in ~40 s, `compiler.mir._MirLoweringExpr.switch_operators_calls`) |
| peak | 15.8 GiB (cap) | 16.0 GiB (cap) |

`errors=1` at `ctx_publish` and the one cache miss are the same in both.
The 2.3 MiB/module target is not met: the fix is 3.2 MiB/module.
`struct_prescan` shrank from +2.8 GiB to +1.4 GiB without being touched,
because it stores the (now smaller) provider tables.

A second fix run (Stage 2 sha256 f9dfd281b5179f7d, with the `keep:` plan)
repeated 3,261 KiB/module, pruned 1,780,532 rows, and printed the same
`aot:mir_setup:inventory_digest` (24,911 rows, sha256 54258cbb...) as the
first. test_runner_new (base vs fix, same tree, fresh caches): 277/277 `.o`
and 265/265 `.smfpart` content-identical; each of 16 MIR shard children
pruned 88,596 rows; sampled peak 2.50 -> 2.19 GB. Both runs end rc=1 at the
same pre-existing LLVM link step.
Full-CLI equivalence (no unpruned run fits in 16 GB): `keep:0/2` and
`keep:1/2` each leave half the modules unpruned (877,404 + 903,128 rows
pruned = the 1,780,532 of the full run) and print the same inventory digest.
The digest covers six of the about 20 registries the MIR setup phases write
(`driver_mir_inventory_digest_v1`), so it proves prescan and inventory
equivalence for those only. Full-CLI object identity is unproved: no run
finishes a module.

## 4b. Step 2b (landed in source 2026-12-08): nested scopes, binding versions, imported layouts, chunked prescan

Profiled base (release/1.0.0 24cdc0a68cd, 471 modules between two heap
dumps, 1,261 MiB attributed): decoding scopes 166 MiB, the row prune
rebuilding every scope's name map 287 MiB, the persistent raw registry of
promoted blocks 192 MiB (runtime lane), struct/enum/symbol decode 205 MiB.
A census of ten full-CLI cache entries: `current_scope` is 0 in all ten,
modules carry 40-967 scopes, nearly all nested ones empty or holding 16-235
local names, and the root's `binding_versions_v1` is about as large as the
root itself (1,000-3,600 entries).

Three more projections run on the MIR shard arm's interface loads, in this
order, before `hir_interface_symbol_prune_v1`:

1. `hir_interface_imported_layouts_drop_v1` empties `imported_layouts`.
   Readers: HIR lowering (writes it), the codec, and the frontend lint
   `hir_frontend_type_unresolved` (key membership, run by the typecheck
   receipt on a freshly lowered module). No 50.mir / 60 / 70 / MIR driver
   reader.
2. `hir_interface_scope_prune_v1` keeps only the chain from `current_scope`
   through its parents plus the root, and empties each kept scope's
   `binding_versions_v1`. Every scope reader walks that chain
   (`synthetic_driver_registration`, the lookup helpers); `binding_version_v1`
   / `lookup_binding_v1` are read only by HIR `module_import_registration`;
   `archive_borrowed_module_v1`, `transient_owner`,
   `verification_source_environment`, `typed_module_owner_v1` and
   `source_union_admission` see claimed or freshly lowered modules only.
   Fail closed: a current scope missing from the table keeps everything.
   A pruned table has gaps below `next_scope_id`, so the range check is no
   longer a substitute for membership (2026-12-09). Every by-id reader
   (`lookup_binding_scope_raw_v1` and the lookups built on it,
   `binding_version_v1`, `lookup_local_or_invalid`, `define_with_binding`,
   `pop_scope`, `mir_visible_scalar_traits_v1`) checks the range, then
   `scopes.has(id)`, and returns its miss value (-1 / `None` / no traits) or
   recovers to the root scope (`define`, `pop_scope`) for a pruned id. Spec:
   `test/01_unit/compiler/hir/symbol_table_scope_gap_spec.spl`.
3. The row prune now rebuilds only the kept scopes.

`struct_prescan` (`driver_pipeline_lowering.spl`, both branches) ends and
reopens its transient scope every `MIR_PRESCAN_SCOPE_CHUNK_V1` (256) modules
when it owns the outermost scope (`mir_prescan_scope_cut_v1`). Its scratch
(provider-function raw registrations, `hir_type_mentions_type_param`,
`compile_source_inventory` strings) was held for the whole phase.

The `[hir-cache]` summary reports `scopes_pruned=` and
`imported_layouts_dropped=`.

### Measured (native, full CLI MIR shard 0/8, 16 GB cap, unprofiled)

Same replay as 4a (tree 099747a0c47, 1,895 hits, 1 miss). Stage 2 of
24cdc0a68cd plus a local, uncommitted build-only patch (690ad2a60ab made
`native_build_main.spl` use `selected_compiler` before its declaration, so
24cdc0a68cd does not build, fixed upstream by 9a84749b639; the patch
passes `None` there): base sha256
355e7a2c12234062, fix 4b3a56da981ec243. Order: fix, base, fix.

| | base (RB1) | fix (RF1) | fix (RF2) |
|---|---|---|---|
| growth per loaded module | 3,232 KiB | 2,038 KiB | 2,037 KiB |
| RSS at end of HIR load | 6,662 MiB | 4,524 MiB | 4,521 MiB |
| `struct_prescan` delta | +1,630 MiB | +309 MiB | +309 MiB |
| `struct_prescan` highest mark | 9,291 MiB | 4,964 MiB | 4,963 MiB |
| `struct_prescan` wall | 95.8 s | 42.7 s | 44.3 s |
| claimed modules lowered | 0 (killed at 16 GiB in the first) | 152 (timeout 2,700 s) | 208 (timeout 2,700 s) |

Both print the same `aot:mir_setup:inventory_digest` (24,911 rows, sha256
54258cbb4c34efa7) and `symbol_rows_pruned=1780532`; the fix also prints
`scopes_pruned=923291 imported_layouts_dropped=508136`.
The fix's peak (15.4 GiB) is the first claimed module's MIR lowering
(`switch_operators_calls`), not HIR load or prescan.

## 5. Step 3 (design): decode without un-sharing

`hir_module_decode` builds a fresh `Span`, `HirType` and default expression
for every occurrence. Interning the three most repeated shapes at decode
(spans by value, `Unit`/`Int`/`Str` types, the placeholder default) would cut
cache-hit residency without touching the format. Contained to
`20.hir/hir_codec*.spl`; needs a native measurement to size.

## 6. Step 4 (redesign, not started): bounded residency

Even with steps 1-3 a process that lowers N modules holds N modules of HIR,
because nothing can be freed (`build_session_memory_model_v1.md`: promoted
graphs are released only at session end). Two routes exist on paper:

- per-module release: make a lowered module's HIR an rc root
  (`rt_rc_share`) and release it after its MIR is emitted, keeping only the
  declaration summary for later consumers. Requires I5 (acyclic) for the
  module graph and the provider reads to go through summaries.
- process-level: per-file units (`native_file_worker_v1.spl`) with the
  module-scoped HIR load closure already restricted by
  `worker_hir_load_allowed_v1`; residency is then one module plus its import
  closure's declarations, and process exit is the release.

## 7. Other findings (not changed)

- **HIR shard worker, retained route (Stage 3):** a claimed module is
  re-parsed with `parse_full_frontend_stage4_streaming` (its own scope, result
  promoted), lowered by `lower_retained_surface_module` (HIR promoted) and
  stored in `phase_hir_modules` (`driver_hir_pipeline_lowering.spl` ~2174-2366);
  the worker then exits at ~2580 without reading that dictionary. The
  streaming route's shard transaction (`:755`) promotes no module. This is why
  a retained-route worker grows with what it lowers (run 32: ~12 GiB at ~415
  modules each). From code reading; not reproduced natively.
- **HIR worker price:** `SHARD_HIR_WORKER_KB_V1 = 9000000`
  (`src/app/cli/shard_mem_clamp.spl:351`), flat in module count, then scaled to
  the live admission budget by `file_worker_pool_hir_budget_kb_v1`
  (`file_worker_pool_refusal.spl:153`; run 32 printed `estimate=7025459 kB`).
  The MIR price is closure-scaled (`SHARD_MIR_WORKER_PER_MODULE_KB_V1`); the HIR
  price is not, although a retained-route worker grows per claimed module.
- **Coordinator:** 2.5 GiB at HIR pool admission (`[hir-shard] admission ...
  coordinator peak 2511172 kB`), 5.5-5.7 GiB flat during the MIR pool. The
  step between the two was not traced to a line. `rt_session_heap_end` trims
  with `malloc_trim`, but session end is opt-in (`SIMPLE_BUILD_SESSION_END=1`).
- **Knobs that are off by default and not set by any bootstrap script:**
  `SIMPLE_MIR_RETRACT_PROVIDER_TYPES` (`287a0d1cb16`),
  `SIMPLE_MIR_SHARD_INTERFACE_HIR`, `SIMPLE_BUILD_SESSION_END`. The full CLI row
  uses none of them.
