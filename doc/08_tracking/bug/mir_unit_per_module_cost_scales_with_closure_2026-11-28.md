# Per-file worker unit: per-module MIR cost scales with the unit's HIR closure

- **Found:** 2026-11-28, manual full-CLI build with the admitted Stage 2 compiler
  (`c7c151462a20…`, source `38cb1016a31`, aarch64 Linux, llvm backend, `--mode dynload`).
- **Status:** root cause confirmed 2026-12-07; the dominant term is fixed on
  branch `work/mir-per-module-closure-cost-20261207` (pending review, needs a
  Stage 2 rebuild to take effect). The underlying runtime defect stays open:
  see "2026-12-07 (round 3)" and the tag census in "(round 4)" at the end.
  Round 5: per-block pointer maps (owner option 2) are implemented on branch
  `work/runtime-int-alias-ptrmap-20261207`, enforcement off until a census run.

## Symptom

`SIMPLE_FILE_WORKER_BATCH` larger than the adaptive 16 does not amortise the
per-unit fixed cost; it makes every module slower.

| run | batch | unit HIR closure | `[mir-slow]` for the same module |
|---|---|---|---|
| official `compiler_cli_build` | 16 | 50-70 | `compiler.frontend.core._Ast.decl_nodes` 2.5 s, `lexer_struct` 2.3 s, `hir_lowering.types` 2.9 s |
| manual run1 | 256 | 478 | 17.2 s, 17.6 s, 15.6 s |

In run1 every module, including small ones (`lib.common.binary_inspect`,
`lib.common.base_encoding.utilities`), cost 12-17 s of single-threaded MIR
lowering, flat across the unit (10-module means 12.1, 15.0, 14.4, 13.9, 14.1,
14.0 s). 32 modules took ~570 s (MIR ~450 s + codegen ~100 s); the official
run lowers 16 modules in ~48 s.

The unit's fixed part also grows with the closure: parse+HIR for the
256-claim unit took 16-19 min (closure 478) against ~4 min at closure ~60.

## Measurements of the MIR child (run1, 22 GB RSS, 17.5 GB brk heap)

- ~84,000 minor faults/s, user:system CPU about 1:1.
- `LD_PRELOAD` no-op `malloc_trim` + `MALLOC_TRIM_THRESHOLD_=1GiB` (run2):
  faults fell to ~10,000/s and system time to ~0, but the same modules got
  SLOWER (20-28 s) and the tree peak rose to 42 GB. The trim is not the cause;
  the shim is not a usable workaround and was dropped.

So the cost is user-time work proportional to the loaded closure, done once
per lowered module (candidates, unverified: the consumer-local trait lookup
tables "rebuilt at the start of every lower_module", provider table
relocation/retraction, transient scope promotion).

## Consequence

Throughput of one worker is bounded near 11-12 s/module whatever the batch
(batch 16: ~363 s fixed per unit; batch 256: ~15 s/module), i.e. 13 h+ for the
4,220-module full CLI on one worker. More workers need ~22-25 GB each because
every unit child reloads all 7,194 sources.

## Next step

Enable the MIR section profile (`mir_section_profile_mark`) on one 256-claim
unit and find which section carries the closure-proportional term.

## 2026-12-07: section profile on the in-process lane; dominant term is s3 over setup-filled tables

**Status unchanged: open, needs an owner call (see "Fix options").** No code
change landed; this entry is measurement only.

### Method

- Binary: the admitted Stage 2 compiler
  `build/boot-20261204-1/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
  (sha256 `207ba81d94d1d623…`, 128,159,488 bytes, mtime 2026-12-04 17:42,
  source pin `286f3f83cd89`). The MIR files differ from release/1.0.0
  `0647bcb53ef` mainly in `returned_struct_free_v1.spl`; `transient_owner.spl`
  (+6 lines) and `provider_metadata.spl` (+18) changed only slightly.
- Positional route: `SIMPLE_FILE_WORKERS=0 SIMPLE_MIR_SECTION_PROFILE_FILE=…
  simple native-build <entry>.spl`, under `systemd-run --scope -p MemoryMax=20-24G`,
  one run at a time, private `SIMPLE_CACHE_SCOPE`.
- Entries and closures:
  - `use std.common.base_encoding.{base64_encode}`: closure 7
  - 59 top-level `std.common` modules: closure 182
  - `compiler.frontend.frontend` + `compiler.hir.hir_lowering.types`: closure 513
- NOT measured: the Stage 3 bootstrap capsule lane (`SIMPLE_BOOTSTRAP=1`,
  `SIMPLE_BOOTSTRAP_STAGE3=1`) that produced the 45 s/module figure, and the
  per-file unit lane (`mir_unit_scoped`) from the original report.

### Per-module cost, native

Per-module `p0_start..s5_scope_end` mean:

| closure | modules profiled | mean ms/module |
|---|---|---|
| 7 | 6 | 567 |
| 182 | 181 | 556 |
| 513 | 183 (run stopped at 184 of 513) | 1572 |

The modules differ between runs. For the same 58 modules lowered at both
closure 182 and closure 513:

| section | closure 182 (ms) | closure 513 (ms) | delta (ms) |
|---|---|---|---|
| total | 521 | 1158 | +637 |
| s3_promote_owner | 52 | 302 | +250 |
| p5a_provider_loop | 8 | 151 | +143 |
| s4b_scope_end_only | 176 | 284 | +109 |
| s1_lowered | 169 | 256 | +88 |
| p1_native_traits | 8 | 16 | +8 |
| p5_provider_layouts | 13 | 21 | +8 |

- The slope is about 2 ms per closure module (+637 ms over +331 modules),
  not the 27-30 ms per closure module reported above. On this lane, closure
  513 costs about 1.2-1.6 s per module, against 12-17 s at closure 478. The
  magnitude in this report therefore does not reproduce on the positional
  lane. It must come from the capsule or unit lane, or from the
  swap/concurrency environment noted in the R9 probe.
- s3 and p5a are high from the very first modules at closure 513 and do not
  grow with module order: 255 ms for modules 0-29, 290-420 ms later. The
  cost is closure size at setup, not accumulation.
- An interpreted repro on the seed has providers that each carry a trait and
  an impl, which over-represents traits: the compiler tree has only 45 traits
  and 69 trait impls. It made p1 superlinear (529 ms at P=50, 4987 ms at
  P=200). Natively p1 is 8-16 ms. Do not chase p1 from interpreter numbers.

### s3 attribution (gdb, one module at closure 513)

Method: break on `MirLowering.promote_transient_owner` and time every call to
`promote_and_release_transient_owner_roots`. The call ordinals are mapped to
the pinned source order: 359 calls, with the 3 session roots that the rebuild
flag already guards skipped. The run was not attached to an existing
process. The numbers are from one invocation: the first with the rebuild
flag clear, early in the module loop. s3 that module was 272 ms, including
about 0.05 ms of gdb overhead per call.

| roots | ms |
|---|---|
| `struct_field_hir_type` | 27.2 |
| `struct_field_default_expr` | 25.1 |
| `struct_field_array_elem_type` | 21.0 |
| `symbols` | 17.8 |
| `callable_link_names` | 12.8 |
| all `struct_field_*`, `symbols`, `callable_link_names` and `enum_*` roots | 160.7 |
| the 28 unguarded provider-session-index tables (`provider_method_row_*`, `provider_enum_row_*`, `provider_trait_*row*`, `provider_layout_row_*`, `provider_session_names`, `provider_session_links_ready`, `provider_session_trait_ambiguous_keys`) | 34.5 |

### Root cause (mechanism)

- `rt_transient_heap_promote` (`src/runtime/runtime_native.c:4252`) classifies
  a registered persistent array or dict as traversable and walks every
  child. It does this even when the container was promoted at an earlier
  module boundary and holds no transient child.
- `promote_transient_owner` (`src/compiler/50.mir/_MirLowering/transient_owner.spl:13`)
  promotes about 360 lowering roots at every module boundary.
- Before the module loop, the driver's closure-wide struct prescan fills the
  `struct_field_*` registries for every HIR module
  (`src/compiler/80.driver/driver_pipeline_lowering.spl:1427`, `mir_setup:struct_prescan`,
  `prescan_module_struct_names`), and the enum inventory does the same.
  Every module's s3 therefore re-walks closure-sized tables. This also
  confirms the "consumer-local tables" and "provider table relocation"
  candidates above.
- p5a (+143 ms) is the per-consumer enum-row replay plus the provider loop.
  Which branch the 513 run took (session fast path or per-provider loop)
  was not determined.

### Fix options (owner call)

1. **Guard the 28 session-index tables** under the existing
   `if self.provider_session_needs_promotion:` (`transient_owner.spl:207`).
   - The writers were audited, including alias and indexed stores. Every
     write sits in `ensure_provider_session_v1`,
     `build_provider_layout_index_v1` or `build_provider_trait_impl_index_v1`.
     Nested lowerers only borrow these tables.
   - Saves about 35 ms of s3 per module at closure 513 (about 13% of s3,
     about 3% of the module).
   - Needs `scripts/check/check-mir-transient-scope-boundary.shs` to accept
     a larger guarded set; today it pins exactly three roots.
   - It was implemented and reverted: the gain is small, and it widens a
     memory-safety allowlist that no native run here could exercise.
2. **Skip re-walking unchanged cumulative tables** (`struct_field_*`,
   `symbols`, `callable_link_names`, `enum_*`). This is the dominant share.
   It needs either a dirty or epoch signal at every writer (at least 10 sites
   for `struct_field_default_expr` alone; `rti` already uses this pattern via
   `rti_promote_spare_v1`), or a runtime-level "written in this scope" bit on
   persistent containers.
3. **Bound p5a's per-consumer enum replay** after confirming its branch.

### Other observations

- **RSS climbs during MIR at closure 513:** from 6.3 GiB at module 40 to
  11.0 GiB at module 184, about 34 MiB per module. Retained MIR or a leak:
  undetermined.
- **MIR specs fail on the seed at base:**
  `test/01_unit/compiler/50.mir/function_inventory_scope_retirement_spec.spl`
  fails with `function sffi_env_get not found`. The seed does not resolve the
  aliased re-export `export use …system_env_core.{env_get_nilable as sffi_env_get}`
  in `src/lib/nogc_sync_mut/sffi/system.spl`. A local wrapper made it pass;
  the wrapper was not committed.
- **The boundary checker already fails at base:**
  `check-mir-transient-scope-boundary.shs` reports `FAIL`
  (owner-field-inventory-drift; reverse-abort-helper-invalid;
  unpaired-error-returns=9) on release/1.0.0 `0647bcb53ef`. It is an advisory
  push row.

## 2026-12-07 (round 3): root cause on the real Stage 3 lane, and the fix

This section supersedes the "Root cause (mechanism)" and "Fix options" above
for the closure-1649 lane. Those describe the closure-513 run, whose heap was
too small to show the effect below.

### Repro and binary identity

- Compiler: the admitted Stage 2 binary of the Stage 3 lane,
  `…/pinned-e816c36e78f5/.simple/storage/build/bootstrap/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
  (sha256 `43ec763a4daa1ad4…`, 128,776,264 bytes, mtime 2026-12-05 11:23:48).
  It links the Rust runtime.
- Source: detached `e816c36e78f5`. Direct replay of MIR shard worker 0/9 with
  the transcript argv and environment, closure 1649 modules, under
  `systemd-run --user --scope -p MemoryMax=40G`, private cache scope, no write
  into the Stage 3 storage.
- Instrument: gdb breakpoints on `MirLowering.promote_transient_owner`,
  `promote_and_release_transient_owner_roots` and `rt_transient_heap_promote`.
  Memory is read and patched from gdb; the binary is unchanged.

### Root cause

1. `canonical_type_symbols: Dict<text, i64>` and its inverse
   `canonical_type_symbol_names: Dict<i64, text>` hold 36,136 canonical type
   ids. An id is `1000000000 + (digest & 0x3FFFFFFF)`
   (`src/compiler/50.mir/canonical_type_symbol_id_v1.spl:16`), and the runtime
   stores an integer as the tag-0 word `id << 3`. All 36,136 value words are
   tag 0 and lie in `0x1dcd7b8a0..0x3dcd61ba8`, that is 7.45 to 15.45 GiB.
2. The promote walk asks `rt_transient_raw_words` about every child word
   (`src/compiler_rust/runtime/src/value/collections.rs:4138`). That function
   accepts tag 0 and tag 1, masks the tag, and answers "raw block" when the
   address is the exact start of a block in the transient table, the
   persistent raw registry or the struct allocation registry
   (`src/runtime/runtime_memory.c:189-224`). It cannot tell an integer from a
   pointer. The C twin (`runtime_native.c` `rt_core_transient_classify`) and
   the Simple twin (`core_memory.spl` `transient_classify`) have the same rule.
3. The worker's brk heap covers that band (`[heap]` = `0x05f89000..0x2cd311000`
   after setup, `..0x3c1d37000` after the first module). So a share of the ids
   equals a live block address, and the walk follows each one into the
   persistent graph. The walk has no write barrier and by design does not stop
   at persistent nodes, so one false edge is enough to walk a large graph.

| when | heap end | ids that resolve as a raw block | words in those blocks | root 139 (`canonical_type_symbols`) |
|---|---|---|---|---|
| setup (invocation 3) | 11.2 GiB | 772 of 36,136 | 3,747 | 64.5 ms |
| after module 1 | 15.0 GiB | 2,557 | 17,772 | 58,994 ms |
| after module 2 | 15.0 GiB | 2,905 | 20,046 | (patched, below) |
| after module 3 | 15.0 GiB | 3,474 | 23,107 | (patched, below) |

The dict itself did not change: same handle (`0x2b612d951`), same length
(36,136), no mint in the first three modules. Only the heap around it grew.
This also explains the closure scaling in the original report: the false-edge
count depends on how much of the 7.45-15.45 GiB band the heap occupies. The
closure-513 worker (6-11 GiB RSS, heap end not recorded) can reach little of
it and its s3 is 272 ms, which is consistent; the
closure-478 unit child with a 17.5 GB brk heap pays 12-17 s; the closure-1649
worker pays 44-60 s.

### Causal check (same process, values rewritten in gdb)

Rewriting only the integer words to a non-walkable tag (`word | 2`) just
before the promote call, and restoring them right after, moves the cost with
the integers:

| invocation | change | root 139 | root 140 (`canonical_type_symbol_names`) |
|---|---|---|---|
| 4 | none | 58,994 ms | 0.3 ms (already committed in the share window) |
| 5 | colliding values of root 139 rewritten | 65.7 ms | 60,288 ms |
| 6 | values of 139 and keys of 140 rewritten | 38.3 ms | 28.0 ms |

A second run without the per-slot scan gives clean totals for the whole
`promote_transient_owner` call (365 or 362 roots):

| invocation | integers | total |
|---|---|---|
| setup 1-3 | as is | 0.9 / 0.9 / 1.1 s |
| 4 (module 1) | as is | 44.4 s |
| 5-8 | rewritten in both dicts | 1.08 s / 0.03 s / 0.98 s / 0.97 s |

No other root takes the cost over. Worker RSS is unchanged: `rss_kib` at the
first three `s3_promote_owner` marks is 23,167,728 / 19,324,676 / 18,838,072
in the unmodified run and 23,557,024 / 19,644,012 / 19,177,072 in this one
(module 1 is unmodified in both).

Raw data and the gdb scripts: `/home/yoon/dev/mirprof-20261207/round3/`
(`inspect4.txt` = collision scan and causal check, `inspect5.txt` = clean
totals, `hits_inv3.txt` / `hits_inv4.txt` = the colliding words).

### Fix (branch `work/mir-per-module-closure-cost-20261207`)

The runtime cannot make this walk precise without type information, so the
fix is on the Simple side, where the types are known. It follows the existing
`rti` precedent (`module_lowering.spl`, `rti_promote_spare_v1`).

- `MirLowering` counts every change of the two dicts in
  `canonical_type_symbols_epoch` (`canonical_type_symbols_touch_v1`, called at
  the mint, the legacy reverse fill and the preseed) and records the count at
  which the owner promotion last retained them
  (`canonical_type_symbols_promoted_epoch`, -1 = never).
  `promote_transient_owner` walks the two dicts only when the counts differ.
  Unchanged dicts hold no key the current scope allocated, so skipping them
  promotes the same set. Any change keeps today's full walk. The counter is
  explicit, like `rti.mutation_epoch`: a first version compared `Dict.len()`,
  and a wrong native length on a struct-field receiver
  (`doc/07_guide/language/dict_native_pitfalls.md`) would have skipped every
  later walk.
- A nested lowering shares the dicts and used to assign them back
  unconditionally (`switch_operators_calls.spl:10764`). It now gets them
  through `canonical_type_symbols_lend_v1`, which counts a change up front,
  and returns them through `adopt_canonical_type_symbols_v1`. Only an adoption
  where neither side changed anything undoes that count and keeps the retained
  dicts. A nested lowering that exits early, or that inserted through shared
  handles, therefore forces the next walk; and in a lane where a dict
  assignment copies (the seed interpreter does) a same-content copy never
  replaces the retained dict.
- `check-mir-transient-scope-boundary.shs` accepts exactly this second guarded
  group, requires the record after every root was retained, and pins the
  counter helpers and the five count sites. It rejects a missing record,
  another root inside the group, any other guard, a missing count site and a
  missing counter (6 new fixtures, 41 total).

Why not the runtime: making `rt_transient_raw_words` ignore tag-0 words would
remove every false edge, but it is only sound if no raw struct pointer is ever
stored untagged in a walked slot. The one carrier element inspected
(`self.builder`) is tagged 1 and the Rust tests model struct references as
`ptr | 1`, but the function deliberately accepts tag 0, the C lane stores
untagged text data pointers in struct fields, and a missed real edge is a
use-after-free in the bootstrap. That change needs a census of tag-0 words
that resolve as raw blocks across a whole run, and an owner decision.

### Verification

- Seed used for specs: `/home/yoon/dev/simple/bin/local/simple`
  (sha256 `1d9d1ae141b9cf557782…`, 54,601,824 bytes, mtime 2026-12-04 11:43:01).
- `test/01_unit/compiler/mir/transient_owner_canonical_symbols_witness_spec.spl`:
  0 passing before the fix, 13 of 13 after.
- `transient_owner_promotes_every_field_spec`: 10 of 10 (on a base that
  contains `01232b46796`).
- `check-mir-transient-scope-boundary.shs --selftest`: PASS, 41 fixtures. The
  tree scan reports only the two failures of the base
  (`reverse-abort-helper-invalid`, `unpaired-error-returns=9`), no inventory
  drift.
- Related specs, all passing: `rti_mutation_epoch_spec` 6/6,
  `mir_setup_inventory_phase_scope_spec` 3/3,
  `bootstrap_fixed_closure_scoped_lowering_spec` 6/6,
  `canonical_type_symbol_id_spec` 6/6; and with the local `sffi_env_get`
  wrapper (not committed, see "Other observations"):
  `generic_tail_unwrap_record_spec` 9/9,
  `lambda_lift_if_enum_capture_scan_spec` 9/9,
  `generic_then_lambda_slot_coalesce_spec` 2/2,
  `mir_extern_fn_symbols_site_spec` 3/3,
  `function_inventory_scope_retirement_spec` 1/1.
- Failing the same way without the fix: `mir_lowering_new_spec` 30/32,
  `mir_canonical_type_reverse_lookup_spec` 2/6 (it still expects sequential
  ids).
- The runtime is unchanged, so no runtime test was run.
- No fixed binary exists for the real lane: the change is compiled into
  Stage 2. The "after" numbers above are the gdb emulation, which still walks
  the two dicts (about 55 ms); the fix skips them.

### Risks of the fix

- **It removes an accidental safety net.** The old walk reached the
  persistent graph on every module and so promoted every scope-owned object
  reachable from it. A root that is missing from the owner list was kept alive
  by that; it would now dangle. At the first base of this branch
  (`7ee2bddc547`) 43 `MirLowering` fields were such roots; `01232b46796` on
  release/1.0.0 added them. **A Stage 2 for this fix must be built from a tree
  that contains both.** If Stage 3 still crashes inside MIR after picking this
  up, look for another unpromoted root first.
- **The guard has only run under the seed, in specs.** No native binary
  contains it yet.

### What is still open

- **The runtime defect is general.** Any promoted graph that holds an integer
  word equal to a live block address pays the same walk. In the emulated run
  one module of five (`compiler.backend.linker.elf.elf_static_link`) paid
  49.3 s in s2 (`transient_heap_promote_v1(lowered)`, the MIR module itself)
  instead of s3. Over the eight modules profiled in both runs that is one
  occurrence, so the expected residue is of the order of 6 s per module
  against 44 s; the sample is small.
- **A module that mints a new canonical key** still walks both dicts once.
  None of the first three modules did.
- `s4b_scope_end_only` (2-30 s per module) and `s1` are separate costs and are
  not touched here.

### Picking the fix up

The fix is Simple source only: no runtime, seed or ABI change. The Stage 3 lane
needs a Stage 2 rebuilt from a tree that contains it (the seed does not need
a redeploy), then a Stage 3 restart from that Stage 2.

## 2026-12-07 (round 4): tag census for the runtime fix; no runtime-only fix is sound

**Status: runtime defect still open; needs an owner decision between the
options below. No runtime code changed in this round.**

Question: can the promote walk stop following tag-0 words (or use any other
bit-level rule) so that an integer `id << 3` is never taken for a raw block?
Answer: no. A read-only census of both code generators at `e448b2cd341`
shows that an untagged struct pointer in a walked slot is the normal case on
the LLVM lane, not an exception.

### How each lane writes a struct pointer

| lane | struct value word | evidence |
|---|---|---|
| pure-Simple LLVM (AOT; the bootstrap default backend for Stage 2-4) | bare `rt_alloc` pointer, tag 0 | `70.backend/backend/_MirToLlvm/aggregate_intrinsics.spl:208-221` (`call ptr @rt_alloc`, verbatim field stores, no `or 1` anywhere in `_MirToLlvm`) |
| pure-Simple Cranelift adapter | `ptr \| 1` | `70.backend/backend/cranelift_codegen_adapter.spl:1215-1216` |
| Rust seed (Cranelift and LLVM) | `ptr \| 1` at `StructInit` | `codegen/instr/closures_structs.rs:840-841`; untagged exceptions: global struct literals (`common_backend.rs:3980,3989`), extern direct records (`instr/mod.rs:610-615`), raw tuple result blocks (`sffi/env_process.rs:2110`) |

MIR boxing leaves a record word unchanged at every container boundary
(`50.mir/_MirLoweringExpr/expr_dispatch.spl:3221-3223`), so the word above is
what lands in the slot.

### What each walked slot can hold (LLVM lane)

| slot | struct pointer | i64 |
|---|---|---|
| array element | tag 0 | `n << 3` |
| dict value | tag 0 | `n << 3` |
| enum / Option single payload | tag 0 (`Some` of a struct not traced separately) | raw, unshifted (`switch_operators_calls.spl:7114-7118`) |
| closure capture | tag 0 | raw, unshifted (`:10889-10891`) |
| tuple element | tag 0 (LLVM aggregate path; runtime `Object` fields not traced) | shifted only when provably signed int (`:9661-9663`) |
| struct field (raw block word) | tag 0 | raw, unshifted |
| generic `T` extern argument (the promote root) | tag 0 | `n << 3` |

The contract is written down: "Struct, class, enum and heap pointers are
stored **unshifted**" (`doc/04_architecture/compiler/array_value_abi_contract.md:53-56`),
and `returned_struct_free_v1.spl:17-21` accepts "untagged LLVM rt_alloc
pointers (tag 0) and tagged heap pointers (tag 1)". The C selfcheck
`src/runtime/test/rt_transient_persistent_raw_root_selfcheck.c` pins both
forms in dict values and array elements, from a real use-after-free
(`s3_binding_versions_keys_freed_transient_scope_2026-11-19.md`).

So in every walked slot a struct pointer and an integer can be the same bits.
Consequences:

- **Ignoring tag-0 words is unsound.** It drops real edges in LLVM-built
  binaries, which is a use-after-free in the bootstrap.
- **Both forms coexist in one binary.** Round 3 read the `[self.builder]`
  carrier element of the real Stage 2 as `0x2c02be721`, tag 1
  (`round3/inspect4.txt`), although the bootstrap default backend is LLVM and
  no `or 1` was found in `_MirToLlvm` or in MIR record boxing. Where that tag
  comes from was **not traced** (candidates: a class-instance path, or the
  seed-built Stage 1 runtime helpers). It does not change the verdict: a
  mixed population is enough to make a tag rule unsound.
- **Requiring tag 1 does not remove aliasing either.** Enum payloads, closure
  captures and struct fields hold raw unshifted integers; any `n` with
  `n & 7 <= 1` whose masked value is a block start still aliases. Canonical
  type ids kept in MIR struct fields (0.93-1.93 GiB as addresses, inside the
  brk heap) are a likely source of the `elf_static_link` s2 residue; not
  measured.
- **No stricter provenance test exists at the bit level.** An aliased block is
  a live, registered block with a valid start address, exactly like a real
  target.
- **A false edge over-retains; no free of a live object was found.** It
  promotes scope-owned blocks that should have been reclaimed at scope end
  (`rt_transient_raw_promote`, `release_reachable`, session adopt), i.e. a
  leak plus the walk cost. Those three paths were read for this claim only
  as far as the promote function itself (`collections.rs:4168-4193`).

### Options (each needs a codegen change; none is runtime-only)

1. **Typed leaf containers (smallest).** A dict/array created with a
   statically scalar value type gets a "no pointers in values" header flag
   that the walk honours, like the existing byte/u64-packed array skip. New
   additive runtime entry points, one flag bit in `RuntimeDict` and
   `RtCoreDict`. Opt-in: an unflagged container walks as today, so the
   lanes can adopt it one at a time. Covers `Dict<text,i64>`,
   `Dict<i64,text>` keys, `[i64]`. Does not cover integers in struct
   fields, enum payloads or captures. Open soundness question: a statically
   `Dict<text,i64>` must never receive a pointer word through an erased or
   `any` path; not checked.
2. **Per-block pointer maps.** `rt_alloc` for a struct/tuple carries a layout
   bitmap (or a layout id) so raw block words are walked by type. Covers
   struct fields; with option 1 it makes the walk precise. Changes the
   struct allocation ABI in all three code generators and both runtimes.
3. **Uniform tagging.** The LLVM lane tags struct pointers like Cranelift,
   and raw unshifted integers are banned from walked slots. Largest change:
   every field access, extern boundary and the array ABI contract.

Until one is chosen, the Simple-side pattern of round 3 (epoch-guard a table
whose values are known integers) is the only safe mitigation, per table.

### Recommendation and next step

Do not change the runtime walk now. The dict case is already covered on the
Simple side (#15121), and which option pays off depends on one fact that is
not known: the slot kind of the aliasing words in the `elf_static_link` s2
residue. Measure it once the heavy slot is free: replay that module under
gdb as in round 3 and classify each tag-0/1 word that resolves as a raw
block by its parent (dict/array slot, enum payload, capture, raw block
word).

- Mostly dict/array slots of scalar type: do option 1.
- Mostly raw block words (the expected outcome, from canonical type ids in
  MIR struct fields): option 1 does not help; do option 2, starting with a
  layout id on struct allocation in the LLVM lane only (opt-in per block,
  unmapped blocks walk as today).
- Option 3 is not recommended: it rewrites the array ABI contract and every
  field access for the same result as 1 + 2.

## 2026-12-07 (round 5): option 2 implemented, enforcement off until a census

**Status: per-block pointer maps are implemented on branch
`work/runtime-int-alias-ptrmap-20261207` and verified at unit level. Not yet
run in a native build. The walk still behaves as before by default; honouring
the maps is a runtime switch, to be turned on after the census below.**

Owner decision (2026-12-07): option 2 of round 4.

### Design

- **Map.** One bit per 8-byte word: set = the word may hold a reference and is
  walked as before; clear = the word is a declared scalar and is never
  followed. Blocks of 1..30 whole words can be mapped. Anything else, and
  every block allocated with plain `rt_alloc`, is unmapped and walked
  conservatively, word by word, as before.
- **Where it lives.** In spare bits of the size word of the block's registry
  entry (`src/runtime/rt_ptrmap.h`: bit 62 mapped, bits 32-61 the map, bits
  0-31 the size). No side table, no extra memory, no extra hash probe: the map
  is created with the entry, moves with it from the transient table to the
  persistent raw registry on promotion, and is dropped by `rt_free` and
  `rt_realloc`. 4,693 of 4,721 struct/class declarations in `src/compiler`
  have 30 fields or fewer.
- **ABI.** `rt_alloc_ptrmap(size: i64, ptrmap: i64) -> ptr` next to
  `rt_alloc`. `rt_transient_raw_owner_register_state` / `_query` carry the
  size word unchanged (decode with `rt_ptrmap_size`).
- **Walk.** `spl_transient_raw_words_ptrmap_v1` returns the word array plus
  the map. The Rust walk (`collections.rs` promote and adopt) and the C walk
  (`runtime_native.c` promote and adopt, both owner modes) skip the clear
  words. The Simple twin (`core_memory.spl`) registers every block unmapped,
  so it keeps the conservative walk.
- **Codegen (pure-Simple LLVM lane, hosted targets only).**
  `MirTypeDef.scalar_word_mask` is computed at struct/class lowering from the
  DECLARED HIR field types (`mir_declared_scalar_word_mask_v1`): only
  `Int`, `Float`, `Bool`, `Char` are scalar. It is not derived from
  `MirFieldDef.type_`, because `lower_type` erases unresolved, generic and
  nominal types to `I64`. The struct aggregate emits `rt_alloc_ptrmap` when the
  module has the typedef, the operand count equals the declared field count
  and at least one word is scalar; a declared-scalar word built from a
  pointer-typed value stays a reference word. SimpleOS, WASI and bare-metal
  targets keep `rt_alloc` (their runtimes have no such entry).
  Emission is OPT-IN: only `SIMPLE_LLVM_STRUCT_PTRMAP=1` in the compiler's
  environment emits `rt_alloc_ptrmap`; otherwise the IR is unchanged. It stays
  opt-in until steps 1-2 below have linked and run the call. The variable is
  not part of any object cache key: use a private `SIMPLE_CACHE_SCOPE`.
- **Switch.** `SIMPLE_TRANSIENT_PTRMAP` (read once by the runtime): unset =
  maps recorded, walk conservative; `enforce` = scalar words not followed;
  `census` = conservative walk, and every declared-scalar word that resolves
  to a live raw block or a live runtime heap object is logged, by the Rust
  walk and by the C walk alike (core-C owner composition tested; the
  non-owner `runtime_native.c` fallback is syntax-checked only)
  (`[ptrmap-census] block= words= map= slot= word= ...`, first 4,096 hits).

### Why enforcement is not the default yet

A field declared `i64` may hold a real reference: an `rt_alloc` result or an
extern handle kept as an integer (14 files in `src/compiler` and 73 in
`src/lib` call a raw allocator). With enforcement such a block is no longer
promoted through that field and is reclaimed at scope end: a use-after-free
where today there is only over-retention. No unit test can prove the absence
of such fields in the compiler. The census measures it on a real run.

A census hit is either an integer that aliases a block (the defect) or a real
reference in a scalar-typed field. They differ in shape: a real reference
shows on every instance of one `(words, map, slot)` layout; an alias is
scattered. Group the log by those three fields.

### Measured (unit level, aarch64 host, Rust runtime tests)

| case | before (conservative) | after (`enforce`) |
|---|---|---|
| 256 mapped structs, each with an i64 equal to the head of a 2,048-block chain: chain blocks wrongly promoted | 2,048 | 0 |
| same: promote time | 360-550 µs | 21-37 µs |
| `rt_alloc` vs `rt_alloc_ptrmap`, 48-byte block, 2M allocations | 199-200 ns alloc, 177 ns free | 199-202 ns alloc, 176-179 ns free |

### What this does not cover

- Integers in dict values and array elements (`id << 3`): option 1 of round 4.
  #15121 covers the canonical type tables.
- Tuples, closure captures and enum payloads: still unmapped.
- Struct copies and resized blocks made through plain `rt_alloc` /
  `rt_realloc`: unmapped (conservative).
- Typedefs rebuilt by `loop_module_shape_projection_v1` carry mask 0, and a
  struct whose typedef is not in the module's `types` is unmapped. Whether
  the Stage 3 shard lane reaches the backend with the masks was **not
  measured**; the census run shows it (`blocks=` stays 0 if not).
- The Rust seed's code generators and the pure-Simple Cranelift adapter do not
  emit `rt_alloc_ptrmap`.

### Pending native verification (heavy slot)

Run from the branch worktree, each under
`systemd-run --user --scope -q -p MemoryMax=12G`.

1. Build a Stage 2 from the branch (the sanctioned script, receipt-free stop):
   `sh scripts/bootstrap/bootstrap-from-scratch.sh --stop-after-stage2`.
   Steps 2-4 then run that compiler with `SIMPLE_LLVM_STRUCT_PTRMAP=1` and a
   private `SIMPLE_CACHE_SCOPE`; without the variable no map is emitted and
   the census is vacuous.
2. IR check on a small program with a struct that has an `i64` field:
   `SIMPLE_LLVM_STRUCT_PTRMAP=1 SIMPLE_BOOTSTRAP=1 <stage2>/simple native-build <prog.spl> -o /tmp/ptrmap_probe`
   and confirm the binary references the entry (`nm /tmp/ptrmap_probe | grep rt_alloc_ptrmap`);
   run it.
3. Census: replay MIR shard worker 0/9 of the closure-1649 lane as in round 3
   with `SIMPLE_TRANSIENT_PTRMAP=census`, stderr to a file, then
   `grep -o 'words=[0-9]* map=0x[0-9a-f]* slot=[0-9]*' census.log | sort | uniq -c | sort -rn | head -40`.
   The run must print `[ptrmap-census] summary mapped_blocks=N` lines (at 1,
   2, 4, ... mapped blocks per thread). No such line means no mapped block
   reached the walk, and the census proves nothing. The replay argv and
   environment are those of the round 3 transcript; they are not repeated
   here, so this step is not copy-paste exact.
| sort | uniq -c | sort -rn | head -40`.
4. If `mapped_blocks` is above 0 and no layout shows a systematic hit: the same replay with
   `SIMPLE_TRANSIENT_PTRMAP=enforce`; compare s2/s3 section times and RSS
   with the unset run, and run the Stage 2 sanity suite under `enforce`.
5. One shard replay has dynamic coverage only (review F5: about 620 fields
   named like `ptr/handle/addr/buf: i64` exist). Before any default flips, run
   the census over a full bootstrap plus the test suite, or add a static rule
   (an explicit field opt-out, or no `rt_alloc`/extern result stored into a
   mapped scalar word).
6. Only then make emission and `enforce` the default (one line in `rt_ptrmap_mode`,
   `src/runtime/rt_ptrmap.h`) and admit a Stage 3.

### Tests

- `src/runtime/test/rt_ptrmap_selfcheck.c` via
  `sh src/runtime/test/check_rt_ptrmap.shs` (core-C lane, promote and adopt).
- `cargo test -p simple-runtime --lib ptrmap` (Rust lane, 7 tests, one
  ignored allocation-cost benchmark).
- `test/01_unit/compiler/backend/llvm_struct_ptrmap_spec.spl` (IR text, mask
  derivation, portable codec).
