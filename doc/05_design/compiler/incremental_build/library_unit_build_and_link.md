# Library Unit Build and Link

**Status:** implemented + wired as Phase 3 (`--mode dynload`) `dyn-lib` default (`library_unit_dynlib_v1.spl`). Updated 2026-11-22.
**User request:** "each lib build than link to binaries (not yet done)".
**See also:** `doc/05_design/lib/stdlib/semantic_library_units.md` — dividing `simple-std` into 54 semantic units (2026-12-07).

Today `native-build` compiles an entry's whole closure as ONE program: one
HIR/MIR pipeline over all ~1650–3134 modules, one object per module, one link.
There is no target model (`lib_only_build_feasibility_2026-08-09.md` §0.1),
`simple.sdn dependencies:` is traversed by no build path (§0.2), and the
`interface_digest_of` machinery (`cache/action_key.spl:184`) is computed by
SIF/SMF but drives no reuse decision. This design builds each **library unit**
once into a reusable archive + interface artifact and links binaries from them.

## 1. Unit model (from `simple.sdn`)

A **unit** is one `simple.sdn` whose `project:` block has `type: library` or
`type: runtime`. `type: application` manifests are **link targets** (they own
an entry and consume units, they are never archived); `type: metadata` is
ignored. Units are named by `project.name`; their source set is
`root`/`source_dir` relative to the manifest directory. Edges come from
`project.dependencies[].project`, a path relative to the manifest directory,
normalised as pure text (no filesystem) to a repo-relative directory and then
matched against the other manifests' directories. Absolute `project:` paths
and a dependency listed twice are refused (`Err`), never re-rooted or collapsed.

Measured drift (2026-11-13), which the planner must **fail closed** on, not
normalise away: `src/lib/simple.sdn` depends on `../../compiler_rust` (resolves
to `compiler_rust`, no manifest there — the manifest is at
`src/compiler_rust`), and `src/app`/`src/compiler` depend on `../../rust`,
which does not exist at all. An unresolvable edge makes the plan `Err`; fixing
those four lines is a prerequisite for turning the flag on, not something the
planner guesses. Measured 2026-11-13 with `library_unit_decl_parse_v1` over all seven
real manifests (the `src/lib` one parses, giant `mc_exceptions:` string included):
`plan-error unit 'simple-app' depends on 'rust' but no manifest declares a unit there`.

Current units/targets: `simple-std` (src/lib, library), `simple-compiler-common`
(src/compiler/00.common, library → ../../lib), `simple.runtime` (src/runtime,
library), `simple-rust-runtime` (src/compiler_rust, runtime), `simple-compiler`
(src/compiler, application → lib), `simple-app` (src/app, application →
compiler, lib). The compiler proper becomes a library unit by changing its
`type` once the Stage 3 binary is expressed as a link target (§6).

## 2. Interface artifact — what a dependency leaks into a unit's objects

Review of slice 1 (HOLD, 2026-11-13) named three things that reach an
importer's OBJECTS and are invisible to `interface_digest_of_source`
(`cache/action_key.spl:227`, extractor `source_interface_parts`, whose own
header says field lines are not captured — LIVE bug
`doc/08_tracking/bug/hir_closure_digest_rekey_blocked_by_incomplete_interface_digest_2026-08-23.md`):

1. **struct/class layouts** — `compute_struct_layout`
   (`_MirLowering/asm_and_targets.spl:34`, `bootstrap_globals.spl:57`): field
   order and types;
2. **enum discriminants** by declaration order
   (`enum_semantic_declarations_v1.spl:301`): only the `enum X:` header is a
   "part";
3. **imported constant VALUES** inlined into importer MIR
   (`provider_globals.spl:241-250`): `val X = 3` is not a header line.

Under-inclusion = a std field reorder / variant insert / `val LIMIT` change
leaves the digest unchanged, a stale archive is reused, and Stage 3 is silently
wrong with every receipt green. So the per-module digest is the COMPLETE,
body-dropping extractor **`native_interface_decls_v1` +
`native_interface_whole_digest_v1`** (`cache/native_interface_slice.spl`): the
source is split into top-level declarations (`fn/me/struct/class/enum/trait/
type/union/bitfield/mixin/actor/val/var/const/macro/impl/extend/use`), each
keeps its header and every nested non-body line IN ORDER (fields, variants,
method signatures with defaults, const lines) and only fn/method bodies are
dropped. Over-inclusion (more rebuilds) is accepted; under-inclusion is not.
**Proved by spec** (`library_unit_iface_v1_spec.spl` "covers every cross-unit
leak"): struct field reorder, enum variant insert, public `val` value change
and method-default change each CHANGE the digest, as do enum variant REORDER
and the body of a multi-line `"""` string constant (review M1: the carrier
previously skipped in-string continuation lines, so `val HELP = """…"""`
digested only its header while private string constants are inlined by value
into importers — fixed in `native_interface_decls_v1`, over-inclusive only for
its other users); fn and method body changes and a module docstring do NOT. (`driver_native_source_interface_text`, `driver_aot_native_output.spl:1346`,
is the same class of extractor; the slice carrier was chosen because it already
digests per declaration and feeds the native module witness.)

Per unit: `interface_digest_of(["simple/library-unit-iface/v1",
"<module>:<module digest>", …])`, stored as `iface.sdn`
(`library_unit_iface_v1.spl`; decode fails closed on format or digest mismatch).
A body-only edit inside a unit leaves every dependent's key intact.

**Generics are NOT a leak** in the default lane: a generic is ONE erased body
(`module_lowering.spl:3276-3281`, `hir_definitions.spl:103
is_generic_template`) and the inliner is module-scoped. Row 20 of
`mir_shard_export_summaries.md` (specialisations inserted into the template
owner) applies only when the `40.mono` archive lane is active; there the
existing generic-instance pre-link lane (`generic_instance_prelink_v1.md`, key
includes the template owner's body digest, COMDAT objects) supplies cross-unit
instances beside the archives — never from a unit archive.

**Still open (blocker for slice 5):** row 22 order-dependent counters
(`canonical_type_symbols`, `mcdc_next_runtime_id`) depend on whole-closure
lowering order; they must become unit-deterministic or be recorded in the
receipt and rejected on mismatch. Symlinked sources are unaddressed (planning
and digests are pure text over the listed tree).

## 3. Archive layout and cache key

Objects land under the existing lane scope, never a new tree:

```
build/bootstrap/native_cache/<lane>/<scope_key>/units/<unit-name>/<unit_key>/
    objects/<module>.o      lib<unit>.a (llvm-ar ONLY via archive_command_build; built at a temp
                            path and renamed into place, write-once; thin `T` later)
    iface.sdn               unit interface digest + per-module digests
    receipt.sdn             producer identity, scope_key, source digest, dep keys, verdict
```

`unit_key = sha256("simple/library-unit/v1" ; frame(producer_identity) ;
frame(unit_source_digest) ; frame(dep_1 iface) ; … )` with dependencies sorted
by name and every component length-framed by `cache_key_frame`
(`incremental.spl:626`) so `("ab","c")` and `("a","bc")` never collide.
`producer_identity` is the existing `native_build_producer_identity` (exe,
compiler, runtime, bundle, ABI); `unit_source_digest` is `library_unit_source_digest_v1`: sha256 over the
unit's sorted, length-framed `(path, sha256(source))` pairs. Dependencies enter only through their
**interface** digest, so a dependency's body change does not rebuild its users.

## 4. Dependency-ordered parallel scheduling

Planning is a pure function (`library_unit_plan_v1`): parse manifests → units →
Kahn order with explicit cycle detection returning `Err` naming the cycle
(`BuildGraph.topological_order` is DFS-with-visited and silently tolerates
cycles, which is why it is not reused for planning). Each unit gets a `level`
(longest path from a root); all units at one level are independent and run
concurrently. Execution reuses `ParallelBuilder`/`BuildGraph` (`parallel.spl`)
with one `BuildUnit` per library unit and the existing process pool
(`native_codegen_pool_v1`, per-file workers) **inside** each unit. Ownership is
by immutable receipt (`receipt.sdn` written once under the final `unit_key`,
same pattern as `native_file_worker_owner_claims_v1`); a second lane finding a
complete receipt reuses it. No new locks — the repo is lockless by default.

## 5. Link

`library_unit_link_set_v1` (`library_unit_link_v1.spl`) derives a link target's
transitive unit closure and each unit's EXPECTED `unit_key` bottom-up from the
CURRENT source and interface digests; archive paths are never an input, so a
stale archive under an old key is unreachable by construction. An `application`
inside a closure is `Err` (it has no archive) — the compiler is retyped to
`library` when Stage 3 adopts this. The caller requires
`library_unit_archive_complete_v1` (verified ok receipt + archive) at every
derived dir and links the entry's own objects plus the units dependents-first,
`lib<leaf>.a` last. **Static archives dead-strip unreferenced members**
(registration tables, extern registries, static initialisers), so Stage 3 links
the receipts' `objects` lists (or `--whole-archive`) until a unit is proven safe
for selective linking. `library_unit_link_key_inputs_v1` folds every
`(unit, unit_key)` into `native_link_key_v1`'s digest slot so a relink is
skipped when the set is unchanged.

**Go-to-end** (`go_to_end.spl`): a unit with any failed module produces **no**
archive; its receipt verdict is `failed` with the per-module manifest, every
dependent unit is poisoned transitively, and link never runs — same "no partial
binary" rule, now at unit granularity, so one broken leaf no longer blocks
building the independent units.

**Per-file route (#8504):** the per-file lane's unit MIR ownership gate applies
*within* a library unit — file units nest inside it and the unit's archive is
only sealed when the gate admits all of its files. Cross-unit MIR reads go
through the dependency's sealed interface, never its shards.

## 6. Adoption behind a flag — and what still blocks it

`SIMPLE_NATIVE_LIBRARY_UNITS=1` or `native-build --library-units`
(`library_unit_mode_enabled_v1`, `LIBRARY_UNITS_ENV_V1`) selects plan → build
units → link; unset keeps today's path byte-for-byte. Stage 3 adopts first
(`simple-std`, `simple.runtime`, then the compiler as a unit); the bootstrap
script's **Stage 4** full-CLI relink reuses the Stage 3 unit archives and builds
only CLI-only units. Receipt-gate and per-lane cache scope rules are unchanged.

**Not wired yet, deliberately.** Two compiler-side prerequisites are recorded in
`doc/08_tracking/bug/library_unit_build_slice5_prerequisites_2026-11-13.md`:
(1) unit-scoped lowering against dependency interface artifacts instead of
provider HIR does not exist — without it a unit build reuses nothing; (2) row 22
order-dependent counters. Both need native-build verification.

## 7. Slices

1. (this change) `library_unit_plan_v1.spl`: manifest → ordered, levelled unit
   plan with cycle detection and fail-closed dependency resolution;
   `library_unit_cache_key_v1`. Specs red→green, no wiring.
2. (done) `library_unit_iface_v1.spl`: unit source digest over the real file
   set; body-free per-module digests; `iface.sdn` writer/reader.
3. (done) `library_unit_archive_v1.spl`: archive writer over `objects/` via the
   existing archiver command builder; write-once `receipt.sdn` (unit_key
   re-verified on read, scope_key recorded); `library_unit_archive_complete_v1`.
4. (done) `library_unit_graph_v1.spl`: plan → `ParallelBuilder` units (ids in plan
   order, fail-closed on a non-dependency-first plan); pure `library_unit_poison_v1`
   / `library_unit_buildable_v1`. Note: `ParallelBuilder.build` records only DIRECT
   failures in `errors` and counts dependents as `Failed("Dependency failed")` in
   `stats.failed`; the poison function is what names them for the manifest.
5. (pure half done) `library_unit_link_v1.spl`: flag predicate, link-set derivation,
   link-key fold. Manifest drift fixed (`5703f224213`). Remaining: unit-scoped
   lowering + row 22 (bug record above), then driver wiring, Stage 3, Stage 4.
