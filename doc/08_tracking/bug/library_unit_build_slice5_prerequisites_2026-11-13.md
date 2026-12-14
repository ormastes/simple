# Library unit build: two prerequisites before Stage 3 links from unit archives

**Status:** verification-pending (re-checked 2026-11-22 against release/1.0.0 d0e85c0518; was CLOSED, lane `work/lane2-p3-lib-dynlib-default-20261122`). **Prior lane:** `work/lib-link-units-20261113`.
**Design:** `doc/05_design/compiler/incremental_build/library_unit_build_and_link.md`.

Slices 1-4 and the pure half of slice 5 are landed as unwired functions
(`driver_build/library_unit_{plan,iface,archive,graph,link}_v1.spl`). Turning
`SIMPLE_NATIVE_LIBRARY_UNITS=1` / `--library-units` on in `native-build` is
blocked on two compiler-side facts, neither of which any digest can paper over.

## 1. Unit-scoped lowering does not exist

`lower_to_mir_with_target_context` lowers module M with `providers = all of
ctx.mir_feed_modules` (the whole closure) plus whole-closure prescans
(`mir_shard_export_summaries.md` §"What MIR lowering of module M reads").
Building a unit ONCE requires lowering its modules against its dependencies'
**interface artifacts only** (`iface.sdn` + the body-free declaration carrier),
never against their HIR. The MIR shard export summary (`driver_mir_shard_export_v1`)
is the intended body-free carrier for rows 1-19 and is the thing to feed a
unit build instead of provider HIR. Until that path exists, a "unit build" is
just the whole-closure build with its objects filed per unit — correct, but it
reuses nothing.

## 2. Row 22: order-dependent counters

`canonical_type_symbols` (`module_lowering.spl:832`) and `mcdc_next_runtime_id`
(`mir_lowering_types.spl:116`) take values from whole-closure lowering ORDER.
Two units lowered in separate processes can collide or disagree. Needed: derive
them from symbol identity (deterministic per unit) or record them in
`receipt.sdn` and refuse a link whose units disagree. Verification: lower the
same unit in two processes with different sibling sets; objects must be
byte-identical.

## Also stated in the design, not blockers

- Static archives dead-strip unreferenced members (registration tables, extern
  registries, static initialisers). Stage 3 links the receipts' object lists
  (or `--whole-archive`) until a unit is proven safe for selective linking.
- Generic monomorphization is NOT a leak in the default erased lane; under the
  `40.mono` archive lane cross-unit instances come from the pre-link instance
  lane, never from a unit archive.
- Symlinked sources are unaddressed (planning and digests are pure text).

## Verification that exists today

Specs under `test/01_unit/compiler/80.driver/library_unit_*_spec.spl` (plan 18,
iface 14, archive 8, graph 6, link 7) on the Rust bootstrap seed; the iface spec
proves struct field reorder, enum variant insert AND reorder, `val` value,
multi-line `"""` string-constant body (review M1 fix in `native_interface_decls_v1`)
and method default changes each change the unit interface digest while
fn/method bodies and module docstrings do not. Unit archives require llvm-ar
(`library_unit_archiver_v1`), never binutils `ar`.

## Row 22 status (2026-11-15, lane detids)

FIXED: `canonical_type_symbols` ids. `canonical_mir_type_symbol_for_key_v1`
(`module_lowering.spl`) now calls `canonical_type_symbol_id_v1`
(`src/compiler/50.mir/canonical_type_symbol_id_v1.spl`): the id is a digest
(djb2) of the canonical type key in [1000000000, 1000000000 + 2^30), so
visit/sibling order no longer changes it. Spec:
`test/01_unit/compiler/mir/canonical_type_symbol_id_spec.spl` (shuffled
insertion order, range/uniqueness, idempotence, collision re-hash).

REMAINS:
- Collisions: on a 30-bit slot clash the later key in visit order re-hashes
  (attempt >= 1), so those rare keys are still order dependent. Closing it needs
  a per-unit sorted pre-pass or a recorded id table in `receipt.sdn`.
- `next_canonical_type_symbol` (dead field and nested-lowerer sync copies) was
  removed 2026-11-15 (slice E cleanup).
- MC/DC: `mcdc_runtime_decision_id_v1` is already a digest of (path, span
  start), so it is order independent, but it is 31-bit with NO collision
  handling, and `mcdc_next_runtime_id` is still an ordered counter for
  synthetic decisions (`span.start < 0`). Not changed here.
## Closure (2026-11-22, Phase 3 `dyn-lib` default lane)

1. **Sorted canonical type-symbol pre-pass (`canonical_type_symbol_table_sorted_v1`)**:
   `MirLowering.preseed_canonical_type_symbols_v1` collects and lexically sorts all declared type keys across the scheduled/provider modules before per-module MIR lowering, making 30-bit slot collision resolution 100% deterministic and visit-order independent.
2. **Deterministic synthetic MC/DC decision IDs (`mcdc_synthetic_runtime_decision_id_v1`)**:
   `MirLowering.lower_module_guarded_v1` resets `mcdc_next_runtime_id = 1` per module and `lower_mcdc_decision` hashes `(authored_path, current_module_id, ordinal)` when `span.start < 0`, eliminating whole-closure lowering-order dependence.
3. **Unit interface skeleton & `dyn-lib` shared-library wiring (`library_unit_dynlib_v1.spl`)**:
   Each library unit publishes `iface.sdn`, materialized body-stripped `iface_root/` skeletons, write-once `receipt.sdn` (`artifact_kind: "dynlib"`), and a verified shared library (`lib<unit>.dylib` / `lib<unit>.so` / `<unit>.dll`). Phase 3 `--mode dynload` defaults to `DynLibUnits` (`SIMPLE_STAGE3_LIB_DYNLIB` default `"1"`, opt-out via `SIMPLE_STAGE3_LIB_DYNLIB=0` or `--mode one-binary`).

## Re-check against release/1.0.0 (2026-11-22, lane vm1)

Status per prerequisite is verification-pending: each fix is present in the tree and its spec is green on the interpreter, but nothing here proves two-process byte-identical native objects (the stated verification).

1. Unit-scoped lowering (prereq 1): verification-pending. `library_unit_{archive,link,dynlib,drift}_v1_spec` pass (10/10, 12/12, 8/8, 6/6), but they cover plan/iface/archive/link/dynlib, not lowering against interface artifacts only; no spec lowers a unit without provider HIR.
2. Row 22 `canonical_type_symbol_ids`: verification-pending. `preseed_canonical_type_symbols_v1` + `canonical_type_symbol_table_sorted_v1` present; `canonical_type_symbol_id_spec` 6/6.
3. `mcdc_next_runtime_id`: verification-pending. It is still an i64 field (`mir_lowering_types.spl:127`) but is reset to 1 per module (`module_lowering.spl:3124`) and used only as an ordinal inside `mcdc_synthetic_runtime_decision_id_v1`, which digests `(authored_path, owner_module, ordinal)`. No whole-closure order dependence remains; ids are not globally content-digested, the ordinal depends on decision order within one module, which is fixed by that module's source. No failing spec could be written, because the existing `mcdc synthetic runtime decision ids` example in `canonical_type_symbol_id_spec` already passes, so no change was made.

## Stage 2 design note (2026-12-10, lane `work/lib-unit-iface-lowering-20261210`)

Scope: `doc/05_design/lib/stdlib/semantic_library_units.md` §5 items 1-3.
Compiler under test: Stage 2 self-hosted `simple` (aarch64, sha256
`e47a527bf20dd816…`, built 2026-12-09 by another lane and copied read-only;
no Stage 2 rebuild of this branch exists). Interpreter specs ran on the Rust
seed `bin/local/simple` (55214880 bytes, 2026-12-07). Every number below says
which one produced it.

### Where provider HIR is pulled in (call path)

1. **Selection.** `src/app/cli/native_build_parse_closure_owner.spl:448`
   (`[parse-closure] … selected=N`) selects the entry's whole transitive
   import closure; every provider module is parsed.
2. **HIR.** Every selected module is lowered to full HIR into
   `ctx.hir_modules`. Only a per-file worker restricts loads
   (`worker_hir_restrict_loads_v1`, `driver_worker_surface_closure_v1.spl:463`),
   and only a MIR shard worker projects unclaimed modules to interface-only
   HIR (`driver_mir_shard_hir_residency_v1.spl`, default on since 2026-12-07).
3. **MIR.** `lower_to_mir_with_target_context`
   (`80.driver/driver_pipeline_lowering.spl:1005`) sets `mir_feed_modules` to
   every `ctx.hir_modules` value (`:1027-1030`) and hands that array to
   `lower_module_transient_scoped(hir, providers, …)` (`:2221-2230`); only a
   scoped per-file unit (`driver_mir_unit_scoped_v1`) passes its held subset.

So a unit build that starts from the whole entry closure holds every
provider body at steps 1-3, which is what `selected=4275` measures.

### Carrier choice

Three body-free carriers already exist; no fourth is added:

| carrier | consumer today | needs a compiler redeploy? |
|---|---|---|
| `iface_root/` source skeletons (`library_unit_iface_v1`) | dynlib per-unit project build (`library_unit_dynlib_build_project_v1`): stages own sources + dependency skeletons, child `native-build` | no |
| interface-only HIR (`hir_module_interface_only_v1`) | MIR shard residency | yes |
| MIR shard export declaration records (`driver_mir_shard_export_v1`) | admission only; "summary-only lowering" unwired, qualification rows 12-14, 20, 23 open | yes |

This lane uses the skeletons, because an unmodified Stage 2 compiler lowers
against them today. A skeleton is not body-free: it keeps generic, `@inline`,
`const fn`, trait-default and inferred-return bodies, which are provider
bodies. The design doc names the declaration carrier, and moving to it stays
the follow-up. The measurements below show what skeletons do and do not buy.

### What the skeleton carrier lacked (fixture probes, Stage 2 binary)

Two units, `lib_leaf` (provider) and `lib_mid` (consumer); the consumer's object was compared
across (A) full provider source, (B) provider skeleton and (C) full source plus an
unreferenced extra sibling module.

| construct | before slice 1 | after |
|---|---|---|
| non-generic trait default body, inherited by an impl in the consumer | stubbed; the consumer's `MidThing.scored` called `rt_panic` | kept; byte-identical |
| fn with no `->` (inferred return type) | stubbed; `x + untyped()` dropped the operand | kept; byte-identical |
| generic fn calling a private provider helper | kept; calls the helper by symbol | unchanged |
| class / impl methods with declared types | called by symbol | unchanged |
| extra sibling module in the provider unit (C) | consumer object byte-identical to (A) | same |
| macros | not probed | — |

### Gaps outside the carrier (measured)

- The staged workspace is not a git repository, so Stage 2 `native-build`
  refuses it (`SCV-E-ADMISSION: source-inventory-root-not-git`). Without
  `--source src/lib`, a tree that has only `src/lib` fails
  `SOURCE_ROOT_MAPPING_MISSING: src/app`. The dynlib e2e spec is macOS-only,
  so this was never seen on Linux.
- `_project_compile_unit_objects_v1` runs one child per uncompiled root, not
  one per unit, and each child lowers and codegens the dependency skeleton
  modules too (they are discarded).
- `std-crypto` (105 files under `crypto`, `jwt`, `aes`, `bcrypt`,
  `crypto_accel`, `cert`) has 6 files that import `os.*` upward, and 4 more
  that reach them. The Stage 2 parser rejects
  `src/os/crypto/ecdh_p256.spl:188` (brace `if`). Stage 2 also fails MIR on
  `src/lib/common/crypto/sha256_simd.spl:90` (`w.get(i)`: "unresolved method call:
  get"), the same in the whole-closure build. The measured unit is the remaining
  94 modules.
- The Rust seed as the child compiler: its `native-build` cache rows never match
  the lane's object lookup ("produced no cached object"), so the isolated lane
  needs a self-hosted child. The e2e spec runs only when
  `SIMPLE_STAGE3_TEST_COMPILER` names one.

### Plan (each slice lands alone)

1. Skeleton fidelity: the trait-default and inferred-return bodies (landed,
   see slice log).
2. One process per unit: git-admitted staged workspace, one generated unit
   root per unit, `--source` roots, objects picked by own path, child peak RSS
   reported (landed). Not yet: the receipt does not store the peak RSS.
3. Unit admission price: not done; see "Item 3" below.
4. Next: the child must lower and codegen only its own modules (today all
   209 selected modules are lowered and codegen'd, skeletons included), and
   the codegen transient has to be bounded. Both are compiler changes that need
   a Stage 2 rebuild of this branch.

### Measured: std-crypto unit, Stage 2 binary, `--threads 1`, `MemoryMax=6G MemorySwapMax=0`

The own set is the 94 std-crypto modules left after the exclusions above. A
generated root imports all of them, and `selected=209` in every row (94 own +
115 dependencies). Peak RSS is `/usr/bin/time -v`, equal to the child's own
`peak_kib`. These are fixture workspaces staged by hand (every other `src/lib`
file as a skeleton, `--source src/lib`), not runs through
`library_unit_isolated_compile_v1`. The wall times come from runs under
different concurrent load, so they are not a time claim.

| build | workspace | deps | rc | peak RSS | MIR-phase RSS | wall |
|---|---|---|---|---|---|---|
| whole closure | full repo checkout (17k-file inventory) | full source | 0 | 4,854,152 kB | 2,966 MiB | 5:41 |
| same shape | `src/lib` only, git-admitted | full source | 0 | 4,575,692 kB | 2,437 MiB | 5:36 |
| isolated unit | `src/lib` only, git-admitted | skeletons (10,334 files) | 0 | 4,373,236 kB | 2,127 MiB | 4:24 |

- Skeleton dependencies cut peak RSS by 4.4% against the same workspace
  shape, and by 10% against the whole-repo build. MIR-phase RSS falls by 13%.
- The peak is not provider HIR. It is a codegen transient inside one 8-module
  serial batch (`aot:native_compile:collect`: peak 2,769,380 -> 4,373,236 kB
  while resident stays ~1.9 GB). std-crypto is one of the smallest units and
  already uses 73% of 6 GB, so skeletons alone do not show the larger units
  fitting.
- Determinism on real sources: all 86 own modules that emit an object are
  byte-identical between the skeleton build and the full-source build. The
  other 8 are `export use` facades with no object in either build.
- Sibling-set independence on real sources: a root over 47 of the 94 own
  modules (skeleton workspace, same binary, peak 3,640,344 kB) gives 47 of 47
  objects byte-identical to the 94-module build.
- A two-unit fixture through `library_unit_isolated_compile_v1`: 1 child,
  62,068 kB peak.

### Item 3 (admission price): not done, and why

The unit child passes exactly one memory gate: codegen pool sizing
(`80.driver/driver_aot_codegen_pool_v1.spl:236-246`). With `--threads 1`,
`workers < 2` falls to the serial in-process lane, which never refuses. Inside
the 6 GB scope it read the cgroup (`cgroup_spare_kib=3942336`). The 9.0 GB MIR
floor (`shard_mem_clamp.spl` `SHARD_MIR_WORKER_FLOOR_KB_V1`) prices MIR shard
workers of a whole-closure build, which really hold the whole HIR. It is left
unchanged, because no unit build reaches it. No unit price is added: the lane
builds units one at a time, so nothing would consume it (no unused code). The
inputs a parallel unit scheduler would need are the rows above: 62 MB for a
2-module unit, and 4.37 GB for 94 own + 115 interface modules, dominated by a
codegen transient rather than by a per-module term.

### Gaps stated plainly

- No bootstrap or `native-build` path runs the isolated compile. Its callers
  are `library_unit_dynlib_build_project_v1` (spec-only) and the new spec. The
  static `--library-units` lane is unchanged, so the full-CLI 6 GB verdict
  above is unchanged.
- The macOS dylib e2e in `library_unit_dynlib_v1_spec` was not run (no macOS host).
- Macros were not probed against the skeleton carrier.
- Skeleton shapes still stubbed (Fable review of `9eb817bf90e`, not fixed):
  a nested typed `fn` inside a kept body is still replaced by the
  `panic("library-unit-iface-stub")` stub; so are methods of generic enums and
  methods in `extend X<T>` blocks. An importer that lowers any of them gets
  the stub, not the body.
- The iface digest ignores the bodies the skeleton keeps, so a dependent unit
  is reused stale after a trait-default or inferred-return edit. Filed as
  `library_unit_iface_digest_ignores_kept_bodies_2026-12-10` (static lane too).

### Slice log

- Slice 1 (`6c128927cc0`): skeleton keeps trait defaults and inferred-return
  bodies. `library_unit_iface_v1_spec` went from 19/22 (red on base) to 22/22 (seed
  interpreter). `library_unit_dynlib_v1_spec` stays 9/9. The consumer object against
  the skeleton is byte-identical to the one against full source (`8f0e08cd…`).
- Slice 2 (`464cbbd0ccd`, `c3cad3e753b`, `253e31e5da6`): one child per
  library unit (`library_unit_isolated_compile_v1`), git-admitted staging,
  `--source` roots, and `scv-snapshot:` cache keys matched.
  `library_unit_isolated_compile_v1_spec` went from red (symbols absent) to 5/5
  with the Stage 2 child. Across two dependency sibling sets, `child_runs == 1`
  and both own objects compare equal with `cmp`.
- Slice 2 follow-up: the e2e is gated on `SIMPLE_STAGE3_TEST_COMPILER`, with no
  `bin/simple` fallback (the seed as child goes red, see above). The design note
  and comments are corrected, and the measurements are recorded here.
- Slice 2 review fix: git admission and the child compiler ran with the
  inherited environment, so a `GIT_DIR` / `GIT_INDEX_FILE` from a git hook
  committed "library unit stage" onto the caller's real repository and wrote
  its index. Every `git rev-parse --local-env-vars` variable is now removed for
  the three admit calls and for the child, then restored; `git add -f` stages
  past a global `build/` ignore. Spec: red (real HEAD and index changed, stage
  empty), then 6/6 green with the Stage 2 child.
