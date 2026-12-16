# MIR shard child grows ~1 GB per staged batch: what is resident (2026-12-07)

Status: verification-pending. Landed on release/1.0.0, none re-measured on a
full-CLI or 260-module run: the SMF half (#15288, merge `408c76c6d6c1`), the
record-time `.tldr` emit (#15285, merge `3b9a6c98ec77`; a different change: the
native-build BuildCache binds no companion root), one MIR lowering allocator
("Follow-up 2"), provider-session instrumentation (#15879, merge
`d792a9952e51`; no behaviour change), transient raw index shrink and memtrack
tombstone churn (#15881, merge `39e415e84871`), raw-struct children reclaim
(#15882, merge `ba01784c83ff`; opt-in `SIMPLE_RC_RAW_GRAPH=1`, see "Follow-up 3").
#15884 (merge `ae3747748a86`) is an alloc-scope boundary lint, a guard and not a
fix for this peak. Open: the rest of the lowering growth and the full-CLI worker
floor. Gate hardened 2026-12-08, see "Follow-up". Remaining verification is listed
in "Verification pending (2026-12-10)" at the end of this file.

## Symptom

`native-build --entry src/app/test_runner_new/main.spl --entry-closure
--backend=llvm --mode dynload`, 260 modules, 8 MIR shard children, staged
codegen in batches of 8. Each child re-runs the frontend (about 1.55 GB at
`aot:staged_codegen:schedule`) and then grows with every batch it flushes.
The largest child (shard 3, 32 modules, the `test_runner` and
`compiler.frontend.core` modules) reaches 5.8-6.0 GB. Nothing drops at
`evict_mir_modules`: the no-GC runtime frees only what a transient scope
owns.

## Attribution

Measured with `SIMPLE_PHASE_RSS=1` and temporary phase marks that also
printed the runtime's heap-object count and container-buffer bytes
(`rt_heap_registry_count`, `rt_heap_aux_live_bytes`). Stage2 built from
release/1.0.0 `09b6f3a9a50` plus those marks (`0ed8a294484bc17f`).

Shard 3, from `aot:staged_codegen:schedule` (1,554 MiB, 3.65 M heap objects)
to the last `batch:done` (5,773 MiB, 16.18 M heap objects), summed over its
four batches:

| segment | what runs | RSS | heap objects | container buffers |
|---|---|---|---|---|
| lowering (`schedule`/`batch:done` -> `batch:start`) | per-module scoped MIR lowering, MIR promoted | +970 MiB (23 %) | +1.51 M | +34 MiB |
| `batch:start` -> `pool_prefetch:done` | MIR verify, borrow check, cache probe, capsule freeze, LLVM IR emission, `llc`/`clang` children | +2 MiB | +0.65 M | +30 MiB |
| `pool_prefetch:done` -> `build:done` | publish and collect each object | +2,486 MiB (59 %) | +5.26 M | +1,353 MiB |
| `build:done` -> `cache_save:done` | cache manifest | +91 MiB | +0.03 M | +34 MiB |
| `cache_save:done` -> `batch:done` | SMF half | +670 MiB (16 %) | +5.08 M | +172 MiB |
| total | | +4,219 MiB | +12.5 M | +1,623 MiB |

About half of the RSS growth is in the two tracked counters (object headers
are not in either); the other half is not attributed below segment level.

The split inside the two large segments was measured on shard 1 (28 modules,
smaller ones; stage2 `ab28b0fafcb677f9` and `3a2c5f6a92f56e4e`) and is
extrapolated to shard 3:

1. **Record-time `.tldr` companion emit (the collect segment).** Every
   collected module goes through `build_cache.update_entry` ->
   `incremental_macro_input_root_record_v1` -> `macro_rr_module_state_refresh_v1`
   -> `module_artifacts_reemit_v1`, which runs `parse_full_frontend` on the
   module source. That entry parses with no transient scope
   (`parse_and_build_module_with_scope_owner` opens one only for
   `streaming_scope`), so the whole parse and the `ParserModule` stay. Shard 1:
   +429 MiB and +1.42 M heap objects at the parse, +31 MiB in the projection,
   render and publish after it; everything else in the collect callback
   (capsule lease check, object fingerprint, receipt, fsync, the two
   companion state reads) adds under 25 MiB per step.
2. **SMF half (the last segment).** `smf_record_module_parts_v1` compiles
   every module a second time through the in-memory lane
   (`compile_module_with_backend_scoped_v1`). Its scope policy is opt-in for
   every backend but Cranelift, so on the built-in llvm lane the storage
   lowering, the optimization copy, the IR text and the object read were
   never freed. Shard 1: +447 MiB and +2.25 M heap objects; with
   `SIMPLE_CODEGEN_MODULE_SCOPE=1`, +44 MiB and no new heap objects.

### The three suspects

- **MIR bodies kept after codegen.** Kept (eviction only drops the dict
  entry) but small: the lowering segments add 1.5 M heap objects and 34 MiB of
  container buffers for 32 modules. Their +970 MiB of RSS is mostly not tracked
  heap: one large module raises RSS by ~370 MiB while it lowers and gives
  ~190 MiB back at scope end; the rest stays resident.
- **LLVM/Cranelift objects.** None in the native half: IR emission is scoped
  per module and the object tool runs in child processes (+2 MiB across the
  pool prefetch). The SMF half held its in-process codegen scratch (item 2).
- **Buffered object bytes.** Not in the native half (objects are at most 2 MiB
  and are hashed by `rt_file_hash_sha256`). The SMF half reads each object
  into a `[u8]`; that read now dies with the module scope. What is left
  (+44 MiB in shard 1) includes the promoted result handed to the spool.

## Fix (SMF half)

`codegen_smf_part_scope_enabled_v1` (`backend_helpers.spl`): the SMF part
compile takes the per-module scope by default on the built-in llvm lane, off
only with `SIMPLE_CODEGEN_MODULE_SCOPE=0`, like the native half
(`compile_llvm_module_to_object_path`, `llvm_module_ir_to_path_v1`). The
scoped compile now applies that lane's recipe for llvm: the object-tool cache
is warmed before the scope and the bootstrap string-global cache is retained
before scope end. The shared policy (`codegen_module_scope_enabled_for_v1`)
keeps the opt-in. The default also holds under `SIMPLE_BOOTSTRAP=1`, the lane
the sanctioned Stage 3 uses: an A/B there over two shards (66 modules, scope
unset against `SIMPLE_CODEGEN_MODULE_SCOPE=1`, before the default changed)
took the SMF segments from 535 to 147 MiB with all 66 SMF parts
byte-identical and no scope warning.

## Result

Same compiled tree for base and fix, fresh caches, 12 GB cgroup.

| | base | fix |
|---|---|---|
| **release/1.0.0 `2f39e749db4`** | stage2 `bee9d40f001e8bc7` | stage2 `45a987bceb449764` |
| largest process, peak RSS (`time -v`) | 5,971 MiB | 5,459 MiB |
| shard 3 at its last `batch:done` | 5,958 MiB | 5,115 MiB |
| shard 3 growth from `schedule` (32 modules) | 4,550 MiB | 3,714 MiB |
| **release/1.0.0 `09b6f3a9a50`** | stage2 `f13bea50e049ee9f` | stage2 `1741609627580b91` |
| largest process, peak RSS (`time -v`) | 5,787 MiB | 5,137 MiB |
| shard 3 at its last `batch:done` | 5,775 MiB | 4,932 MiB |
| shard 3 growth from `schedule` (32 modules) | 4,218 MiB | 3,383 MiB |

Growth from `schedule` to the last `batch:done` at `2f39e749db4`, per shard
(MiB):

| shard | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|---|
| base | 877 | 1,375 | 1,554 | 4,551 | 2,269 | 1,283 | 2,011 | 1,500 |
| fix | 714 | 1,016 | 1,201 | 3,715 | 1,601 | 972 | 1,288 | 1,569 |

Output, compared as content-hash multisets (object file names carry the
per-run cache scope):

- `2f39e749db4`: 272 objects, 260 SMF parts and 229 `.tldr` companions are
  byte-identical. All 8 shard workers pass in both runs; both then fail the
  final link on the same undefined `rt_font_load_bytes`, so there is no linked
  app to compare at this commit.
- `09b6f3a9a50`: 284 objects, 260 SMF parts, 229 `.tldr` companions, the
  linked `app`, its launch descriptor and the 4 shared libraries are
  byte-identical. That fix binary predates dropping the `SIMPLE_BOOTSTRAP=1`
  exclusion; the lane it measured is unchanged by it.

No run printed a `[codegen-scope] WARNING`.

Gate: `test/05_perf/compiler/driver/mir_staged_batch_rss_budget.shs`. As landed
it judged the growth from `aot:staged_codegen:schedule` to the highest
`batch:done` against `1024 MiB + 93,000 KiB per released module`; see
"Follow-up" for its current rules and budget.

## Not fixed

1. **Record-time `.tldr` emit: ~59 % of the growth.** A scope around
   `_module_artifacts_emit_impl_v1` is not safe as written: the parse entry
   would run unscoped inside it and leave scope-owned values in process
   state that outlives the scope (the frontend capture record table, the
   module-loader caches `_interp_module_cache`, `_dir_list_cache`,
   `_dir_exists_cache` filled through `resolve_module_path`). It needs the
   borrowed-scope parse entry plus an enumerated escape set, or the companion
   should be emitted from the phase-3 parse, where the `ParserModule` already
   exists.
2. **Lowering high-water mark: ~23 %.** Mostly not tracked heap; not
   attributed further.
3. **The 9.0 GB MIR worker floor stays.** At 5,459 MiB for 32 owned
   modules of a 260-module closure the floor cannot be lowered yet.

## A 6.7 GB child reported on an earlier tip

The SCV lane measured the largest MIR shard child at 6,543 MiB at its last
`batch:done` (7,048 MiB by `time -v`), with stage2 `7a334cc30dfd6f34` on the
older input tree `ef9d37bf43a`, against 5,517 MiB for a stage2 built from
that tree. That is not reproduced at `2f39e749db4`:

| shard 3 at its last `batch:done` | MiB |
|---|---|
| stage2 `98c8e97cf4578c3b` (built from `ef9d37bf43a`), input `ef9d37bf43a` | 5,517 |
| stage2 `7a334cc30dfd6f34` (SCV lane), input `ef9d37bf43a` | 6,543 |
| base stage2 `bee9d40f001e8bc7`, input `2f39e749db4` | 5,958 |
| fix stage2 `45a987bceb449764`, input `2f39e749db4` | 5,115 |
| fix stage2 `45a987bceb449764`, input `ef9d37bf43a` | 5,107 |

The input tree does not matter (5,115 against 5,107). In the 6,543 MiB run
the last batch alone added 1,131 MiB (482 MiB with the old binary, 617 MiB
with the current base). Which commit removed that again was not bisected. The
current base is 441 MiB above the old binary at this mark: 183 MiB of it is
already there at `schedule` (before MIR), the rest is spread over the four
batches.

## Measurement vehicle

The `09b6f3a9a50` pair could not reach parse with a self-hosted stage2: the
SCV projected inventory read was O(entries x prefixes) (fixed by
`93a9ba1ae45`, #15258). Both binaries of that pair carry the same local,
uncommitted bypass of that read (it falls through to the full admitted-digest
read). The `2f39e749db4` pair has no local change.

## Follow-up (2026-12-08): the gate was fail-open

Review of #15288 after it merged found six ways the gate printed PASS for a
log it had not judged. Each has a fixture in the selftest (27 fixtures) and is
now a FAIL or an ERROR:

| log | as landed | now |
|---|---|---|
| a child that dies before its end mark at 10 GB | PASS | FAIL (growth against the budget of what it released) |
| two interleaved children | PASS | ERROR (two different `batch:done` lines for one index) |
| RSS below the schedule value (swapped run) | PASS | ERROR (more than 64 MiB below; 4 MiB of allocator trim is real) |
| peak inside a batch, every `batch:done` low | PASS | FAIL (the highest phase line of the process counts) |
| a failed or withheld batch | PASS, modules credited | ERROR (`batch:done` now carries `ok=`; anything but `ok=true` is refused) |
| a missing batch index | PASS | ERROR (indices must be 1..n) |

A process now ends at the next schedule line or at the first line of another
process, so a link child's lines are not charged to the last shard. Its end
mark is `aot:mir_diagnostics:errors:start`. A log of a compiler that predates
`ok=` is an ERROR.

Budget re-centred on release/1.0.0 `622a42a3866` (after #15285): `256 MiB +
23,000 KiB per released module`. test_runner_new, stage2 `57d57c5cd6fd4e9f`:
8 processes, growth 263-860 MiB, worst 860 MiB against 974 MiB (920 MiB under
`SIMPLE_BOOTSTRAP=1`); largest
process 2,836 MiB by `time -v`.

Compiler side, `compile_module_with_backend_scope_decided_v1`:

- a failed string-global retention panics, as both native llvm lanes do; it
  used to return Err, and a staged driver then went on over the dangling
  cache;
- the llvm lane is derived from the resolved backend
  (`backend_helper_resolves_to_llvm_v1`: `auto` and `""` outside a release
  build), not from the literal name;
- sha256's round-constant table is filled once before the first scope (the
  opt-in DCE validation and result-ABI capture digest inside it).

Evidence for the follow-up, test_runner_new at `622a42a3866` (260 modules, 8
shards, fresh caches, 12 GB cgroup, content-hash multisets):

| run | stage2 | largest process | gate | output |
|---|---|---|---|---|
| base (release tip) | `5f2de5a62380a6cd` | 2,833 MiB | ERROR (no `ok=`) | reference |
| follow-up | `57d57c5cd6fd4e9f` | 2,836 MiB | PASS, 860 MiB | 272 objects and 260 SMF parts identical to base |
| follow-up, `SIMPLE_BOOTSTRAP=1` | same | 2,903 MiB | PASS, 920 MiB | reference for the next row |
| follow-up, `SIMPLE_BOOTSTRAP=1 SIMPLE_CODEGEN_MODULE_SCOPE=0` | same | 4,136 MiB | FAIL, 2,695 MiB | 272 objects and 260 SMF parts identical |

All 8 shard workers pass in every run. Every run then fails the final link on
the same undefined `rt_font_load_bytes` (base included), so there is no linked
app to compare at this commit. No run printed a `[codegen-scope] WARNING`.

The `SIMPLE_BOOTSTRAP=1` pair is the whole 260-module closure with the SMF
scope on and off, which replaces the 66-module A/B the default was first
changed on. A Stage 2 build through `bootstrap-from-scratch.sh
--stop-after-stage2` cannot test it: Stage 2 is compiled by the Rust seed,
which never runs this driver code. The lane that does is Stage 3 (the
self-hosted compiler over the full CLI), which was not run here.

## Follow-up 2 (2026-12-08): what the growth is, and the full CLI

Release/1.0.0 `099747a0c47`, stage2 `45c4b5e7c0cc2de0` (base). All rows below
run with `SIMPLE_BOOTSTRAP=1 MALLOC_ARENA_MAX=2 MALLOC_TRIM_THRESHOLD_=0`, as
Stage 3 does. Two lanes, named per row:

- **clean** (`env -i`): the HIR warm-up pool runs and MIR children load HIR
  from the cache. The before/after table, the retraction row and the
  per-module kept figures ran here.
- **refused**: with the caller's environment, or with `LD_PRELOAD` or a knob
  the pool does not list, the pool is refused (`unsupported HIR worker
  environment key`) and every MIR child lowers HIR itself. The segment split,
  the trim and reclaim rows and the heap profile ran here, as did the earlier
  rows of this record. Shard growth is the same in both lanes within 1 %
  (915 against 919 MiB).

### Review items of #15310

- `codegen_smf_part_scope_enabled_v1` takes the release flag and asks
  `backend_helper_resolves_to_llvm_v1`: `auto` and `""` outside a release build
  take the default-on scope. No `--backend=auto` build was run through it
  (`native-build` refuses `auto` in the pure-Simple command path); the unit spec
  is the evidence.
- The gate's `batch:failed` rule matched no line the driver prints. The real
  shape is the early return of `native_staged_codegen_flush_v1` (malformed
  typed storage registry): `batch:start`, no `batch:done`, no end mark, because
  the caller stops the phase. The gate read that process as cut short and
  judged the others. The early return now prints `batch:done ... ok=false`.
- The header's "about 6 %" is 13 % (6 % under `SIMPLE_BOOTSTRAP=1`).

### Where the growth is

All of it is in the lowering segments; a batch flush is net zero or negative
(test_runner_new shard 4: `module:start -> module:done` +2,040 MiB,
`module:done -> next module:start` -1,168 MiB, the flush marks -90 MiB).

It is not spread over the modules. Kept RSS per lowered module (next
`module:start` minus this `module:start`), 151 modules of five shards: 32
modules keep more than 20 MiB each and hold 1,982 of 2,004 MiB. The largest:
`app.test_runner_new.test_runner_main` 232 MiB, `test_runner_async` 139,
`lib.nogc_sync_mut.io.process_ops` 130, `lib.common.crypto.sha512` 103.

A call-stack heap profile (an `LD_PRELOAD` shim; 16-byte header per block, 1
in 4 small blocks and every block of 64 KiB or more records five frames) names
what stays live after those modules' scopes end:

| module | live after its scope | call stack |
|---|---|---|
| `lib.common.crypto.sha512` | 256.0 MiB | `rt_alloc` < `MirLowering.copy_assignment_short_provenance` < `lower_assign_var` |
| `test_runner_main` | 128.0 MiB | `rt_alloc` < `text_accum_release_v1.tar_inst_shape` < `text_accum_release_v1` |
| (whole shard 4, +800 MiB) | 192.0 MiB | `rt_transient_raw_promote` < `rt_transient_heap_promote` (promoted raw structs) |
| | 39.8 MiB | `rt_file_read_text` < `hir_cache_load_in_owned_scope` < `hir_cache_load` (the claim-loop body reload) |
| | 32.0 MiB | `rt_alloc` < `var_reassign_ssa._ssa_collect_raw_operand_local` |
| | 22.6 MiB | `rt_string_bytes` < `sha256_text` < `driver_mir_inventory_digest_v1` |

The round figures are raw-struct blocks in 16 MiB steps that are still
allocated after the scope that used them has ended. Why they stay was not
established: the runtime side was not inspected (see "Dead ends"), and
lowering the demand of one such allocator (the fix below) cut that module's
spike by 134 MiB and what it keeps by only 14.

### Fix: one assignment no longer copies every local

`MirLowering.copy_assignment_short_provenance` ran on every assignment and
bound every element of `builder.locals` to a `MirLocal` in two loops. It now
calls `MirBuilder.copy_local_short_provenance`, which resolves both locals
through the dense LocalId position and reads the three flags in place.

test_runner_new, 260 modules, 8 shards, fresh caches, 12 GB cgroup, growth
from `schedule` to the highest phase line per shard (MiB):

| shard | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | sum |
|---|---|---|---|---|---|---|---|---|---|
| base `45c4b5e7c0cc2de0` | 231 | 345 | 410 | 915 | 497 | 346 | 631 | 437 | 3,812 |
| fix `ebe8104634706e63` | 239 | 315 | 348 | 842 | 491 | 346 | 505 | 435 | 3,521 |

The branch head builds stage2 `d47226d866578400` (the same change; comment
lines moved): growth 240 314 352 844 491 347 503 438, sum 3,529 MiB, largest
process 2,708 MiB, user time 1,182 s against 1,237 s for base on a quieter
host, and the same byte-identical outputs.

Largest process of the run (`time -v`): 2,884 MiB base, 2,703 MiB fix. 272
objects, 260 SMF parts and the 4 output files are byte-identical (content-hash
multisets); no `[codegen-scope] WARNING`. Both runs fail the final link on the
same undefined `rt_font_load_bytes`, as before.

Per module the fix cuts the lowering spike, not what is kept: sha512 spikes
207 MiB instead of 341 and keeps 89 instead of 103; `process_ops` spikes 258
instead of 384 and keeps 132 (130 before); `test_runner_main` is unchanged
(its allocator is `tar_inst_shape`). The gate takes the highest phase line
of a process, so the worst shard drops 73 MiB (8 %) through its spike.
sha512 lowers in 3.7 s instead of 7.4 s. Whole-run timing was not
comparable: other builds shared the host (user time 1,237 s base, 1,328 s
fix). Byte-identity covers these 260 modules, not the full CLI.

Gate budget lowered from 23,000 to 20,000 KiB
per released module (881 MiB for 32 modules): the base log FAILs at 914 MiB,
the fix log PASSes at 842 MiB.

### Dead ends (measured, not fixed)

- **Freed-but-resident memory.** A thread calling `malloc_trim(0)` every 3 s
  changed nothing (917 against 919 MiB in the worst shard); `mallinfo2` shows
  the growth as in-use bytes.
- **`SIMPLE_BATCH_MIR_RECLAIM=1`.** Reclaims 14,672 bytes for 8 modules: the
  rc graph does not traverse raw structs, and a MirModule's bodies hang off
  them. Growth unchanged (167 against 165 MiB).
- **`SIMPLE_MIR_RETRACT_PROVIDER_TYPES`.** Off is 71 MiB lower in the worst
  shard (844 against 915 MiB) and equal elsewhere, with identical objects and
  SMF parts: `retract_symbol_rows_v1` rebuilds three dictionaries of the
  module's symbol table after the scope has ended, and the old ones are never
  freed. Not changed here (`Dict.remove` differs between the interpreter and
  native lanes).
- **Runtime instrumentation.** A C change under `src/runtime` never reaches a
  stage2 built with `--runtime-path <seed runtime>`: the runtime is the frozen
  hosted archive of the seed. Runtime-side changes cannot be tested through
  this vehicle.

### Full CLI (`src/app/cli/main.spl`, 1,896 closure modules, 8 MIR shards)

Stage 3 argv and environment, base stage2, 12 GB cgroup and tree budget:

| process | peak RSS (1 s sampler) |
|---|---|
| coordinator | 6,586 MiB (`time -v` 6,611) |
| HIR warm-up worker, first (CRASH after 1,080 of 2,484 claims, 58 min) | 4,013 MiB |
| HIR warm-up worker, second | 4,762 MiB |

The run ends before any MIR worker starts: `[mir-shard] memory budget cannot
fit a MIR worker alongside the coordinator` (coordinator peak 6,770,524 kB
plus the 9.0 GB admission floor against 12 GB). Wall 1 h 54 min. Two modules
failed in the HIR pool on base (`60.mir_opt/mir_opt/pattern_dispatch.spl`
CRASH, `70.backend/backend/sdn.spl` FAILED).

MIR shard 0/8 replayed alone on that run's caches, 16 GB cgroup. Its argv and
environment are those of a MIR worker captured from an earlier run of the
same binary in the refused lane, filtered to `SIMPLE_*`, `MALLOC_*` and
`LLVM_*`; they are not what this coordinator would have handed out. The
worker re-runs the frontend and loads HIR from the cache (`hir-residency
armed`, no `hir-cache-store` line: it lowered none). It
is at 9,448 MiB after 985 of 1,896 modules, 11,794 MiB after 1,318 and
16,381 MiB after 1,816, where it was terminated (rc 143; by what was not
established). It never printed
`aot:staged_codegen:schedule`. About 7.2 to 8.6 MiB stays resident per loaded
closure module. (Corrected 2026-12-08: the three figures above were first
printed as the sampler's KiB values read as MiB, e.g. 16,775,020 KiB as
"16,775 MiB"; see `hir_cache_entry_text_outlives_decode_scope_2026-12-08.md`.)

So on the full CLI the MIR stage itself was not reached under 16 GB, and its
growth could not be measured there. What blocks 6 GB per worker, in order:

1. the frontend re-run inside every MIR worker: more than 16.0 GiB before MIR
   starts, against 1.44 GB for test_runner_new's 260 modules;
2. the coordinator: 6.6 GB while it supervises the HIR pool; per-poll garbage
   of the pool loop, fixed 2026-12-08 (coordinator 583,156 kB at MIR admission,
   one MIR worker admitted under 12 GB):
   `hir_pool_coordinator_unscoped_poll_growth_2026-12-08.md`;
3. the MIR stage: on test_runner_new 239 to 842 MiB per 32 modules after this
   fix, set by the allocators in the table above and by promoted raw structs.

The 9.0 GB admission floor is unchanged: no measurement here supports a lower
value.

### Not done

- **Stage 3 byte-compare with the SMF scope on and off.** The HIR pool
  admission refuses `SIMPLE_CODEGEN_MODULE_SCOPE`, so the knob cannot reach a
  MIR worker of the pooled lane, and a replayed full-CLI worker does not reach
  MIR under 16 GB. The 260-module pair of "Follow-up" is still the only on/off
  evidence.
- **The two HIR-pool module failures and the first HIR worker's crash on
  base** were observed, not diagnosed.
- **Next allocators**, by size: `text_accum_release_v1.tar_inst_shape`
  (128 MiB after `test_runner_main`); the other loops in
  `mir_lowering_stmts.spl` that bind every local to a `MirLocal`
  (`ownership_assignment_is_short`, `ownership_assignment_requires_move`);
  `retract_symbol_rows_v1` (71 MiB); the claim-loop reload text (40 MiB);
  `_ssa_collect_raw_operand_local` (32 MiB).

## Follow-up 3 (2026-12-10): rc graph walks raw-struct children

Status: **verification-pending** (runtime fix + C repro landed; not re-measured
on a MIR worker).

Dead end "`SIMPLE_BATCH_MIR_RECLAIM=1` reclaims 14,672 bytes" had a runtime
cause: `core_rc_collect` (`runtime_native.c`) only followed registered heap
nodes, so a raw struct (`MirFunction` inside `MirModule.functions`) ended the
walk and every container behind it leaked on `rt_rc_release`.

Fix: with `SIMPLE_RC_RAW_GRAPH=1`, a **persistent** raw block reached as a
child (never as a root) is walked through its pointer map like the transient
promote walk, counted by `rt_heap_graph_bytes`, and freed with `rt_free` after
the lifecycle lock is dropped. Scope-owned transient raw blocks are not
claimed. The OWNER lane reads the registry through the new
`spl_persistent_raw_stored_v1` (`runtime_memory.c`). Opt-in because
`global_dataset.spl` also uses `rt_rc_release` and raw structs may be aliased
across graphs; a reclaim run must set both `SIMPLE_BATCH_MIR_RECLAIM=1` and
`SIMPLE_RC_RAW_GRAPH=1`.

Repro: `src/runtime/test/rt_rc_selfcheck.c` section (g). Before: 2 FAIL
(graph bytes 64 instead of 168; release freed 1 of 3 objects). After: PASS on
the OWNER lane (llvm-mingw clang 23, Windows), also under
`-fsanitize=address`. Non-owner lane: `clang -fsyntax-only` clean.

Verification step still open: rebuild the runtime archive and re-run the
test_runner_new 260-module lane with both knobs; compare growth to the
167/165 MiB row above and byte-compare objects.

### Known limits of the raw walk (review of #15882)

These are why `SIMPLE_RC_RAW_GRAPH` stays opt-in:

- **(a) An integer can look like a pointer.** A word with tag 0 or 1 that
  equals a registered persistent-raw address is treated as an edge. Tag 0 is
  also the integer tag, so an `i64` field whose value happens to equal such an
  address is followed, and that block is **freed**. The promote walk only
  promotes such a block, so it was never exposed this way. Blocks allocated
  with `rt_alloc_ptrmap` mark their scalar words and are safe;
  `RT_PTRMAP_ALL` blocks are not. Restricting the walk to declared pointer
  fields needs pointer maps on every MIR struct allocation. Not done here.
- **(b) Raw blocks have no refcount.** A raw block reachable from two rc
  roots is freed by the first release. The second release is saved only
  because the registry lookup misses. If the address is reused in between,
  the second release frees a live block. Validating against this needs the
  zero-cross-module-alias Stage-3 run already required by
  `batch_memory_reclaim_v1.spl`.
- **(c) A foreign thread cannot free owner blocks.** On the OWNER lane,
  `rt_free` does nothing when `rt_transient_raw_owner_thread_allows()` fails.
  Release now checks this before unregistering: such a block stays registered
  and live, is not freed, and is counted in `core_rc_raw_release_skipped`.
  It is not leaked silently.

## Follow-up 4 (2026-12-13): raw walk made conservative (limit (a) narrowed)

Status: **verification-pending**. Both knobs stay opt-in; no default changed.

- `core_rc_child_node` (`runtime_native.c`) now walks a persistent raw child
  only when its registry entry is MAPPED, and always uses the recorded map
  (previously the map was dropped unless `SIMPLE_TRANSIENT_PTRMAP=enforce`).
  A declared-scalar raw word is never an edge; an unmapped block is left live
  (leak, never wrong-free). No skip counter: this helper also serves share,
  graph-bytes and cycle walks, so a counter there would overcount.
- Cost: unmapped blocks are no longer reclaimed: plain `rt_alloc`,
  all-reference structs (`rt_ptrmap_pack` stores an all-reference map as
  unmapped), blocks over 30 words or not a multiple of 8 bytes. Struct maps
  are only emitted under `SIMPLE_LLVM_STRUCT_PTRMAP=1`; without it the raw
  walk reclaims nothing behind raw structs.
- Still open in (a): array/dict/enum/closure slots carry no map, so an
  integer there equal to a mapped raw address is still followed.
- `scripts/release/cross-compile-platform-rc.shs` forwards
  `SIMPLE_BATCH_MIR_RECLAIM`, `SIMPLE_RC_RAW_GRAPH`,
  `SIMPLE_MIR_RETRACT_PROVIDER_TYPES` across `env -i` when set (selftest
  case added). `SIMPLE_LLVM_STRUCT_PTRMAP` is not forwarded (changes objects).

Repro: `rt_rc_selfcheck.c` new section (h); section (g)'s raw struct is now
`rt_alloc_ptrmap(16, 1)`. Before: (g) PASS, (h) 4 FAIL. After: 0 failures,
also under `-fsanitize=address`, and with `SIMPLE_TRANSIENT_PTRMAP=enforce`.
OWNER-lane build (Windows, llvm-mingw clang 23.1.2; the capsule script
refuses Windows):

```
clang -std=gnu11 -O1 -g -DSIMPLE_CORE_C_STANDALONE=1 -DSIMPLE_RUNTIME_MEMORY_OWNER=1 \
  -Isrc/runtime -Isrc/runtime/platform src/runtime/test/rt_rc_selfcheck.c \
  src/runtime/{runtime_native,runtime_memory,runtime_legacy_core,runtime_simd_utf8,runtime_simd_dispatch,runtime_process,runtime_process_owned,runtime_memtrack,runtime_process_tree}.c \
  -lm -lpthread -lws2_32 -lwinhttp
```

Non-owner lane: `clang -fsyntax-only` clean only. Limit (b) aliasing and the
default flip remain open: they need the Linux Stage-3
zero-cross-module-alias run and the 260-module replay below.

## 2026-12-10: provider-session experiment (instrumentation, no behaviour change)

Goal: decide between "rebuild on identical key" and "large but built once"
before choosing a fix for the 15.4 GiB first-claimed-module peak.

Static audit (inferred, not measured):
- Every production site seals `mir_provider_session_content_key_v1` ONCE per
  `MirLowering` (`driver_pipeline_lowering.spl` bootstrap/direct/fallback
  lanes) and passes the same provider list to every `lower_module` call of
  that lane, so `ensure_provider_session_v1` (`provider_metadata.spl`) should
  build once and hit afterwards. Lifted children copy the parent's rows and
  key verbatim (`switch_operators_calls.spl`), so they hit too. No
  identical-key rebuild found statically.
- `build_provider_layout_index_v1` stores provider-wide rows once per
  session (not per consumer); per-consumer state is only the demand sets
  (`provider_layout_consumer_names`, `_materialized`).
- Promotion of the session index happens only when `needs_promotion` is set
  by a rebuild (`transient_owner.spl`).
- So the peak is more likely "one very large index on the first module"
  (plus first-module materialization) than a repeated rebuild. Unconfirmed.

Instrumentation added: per-lowering counters `provider_session_build_count /
hit_count / last_reason / promotion_count`, reason codes from
`mir_provider_session_reuse_reason_v1`; the direct MIR lane emits one
`provider_session` row per module via `mem_snapshot_record_provider_session`
(`driver_mem_snapshot.spl`, existing SIMPLE_MEM_SNAPSHOT_FILE owner; no-op when
disabled). Column map is documented at that function.

Spec: `test/01_unit/compiler/50.mir/mir_provider_session_rebuild_count_spec.spl`
(identical key -> 1 build + hits; empty key -> rebuild each call). NOT RUN on
the Windows host: the deployed `bin/simple` fails to parse the current tree
(`required_field_init_v1.spl:135`, unrelated) before any spec executes.

Still needed: a Linux full-CLI replay with SIMPLE_MEM_SNAPSHOT_FILE set; if
the first `provider_session` row shows builds=1 and later rows only hits,
the fix target is the size of the one index, not reuse.

## Verification pending (2026-12-10)

Nothing in this file is "fixed" until these runs pass on Linux:

1. **Linux full-CLI replay with `SIMPLE_MEM_SNAPSHOT_FILE` set**, to attribute
   the 15.4 GiB first-claimed-module MIR peak. Read the `provider_session` rows:
   builds=1 on the first module and hits-only afterwards means the target is the
   size of the one provider index; repeated builds mean a rebuild on an
   identical key.
2. **260-module replay (test_runner_new, dynload) with
   `SIMPLE_BATCH_MIR_RECLAIM=1 SIMPLE_RC_RAW_GRAPH=1`**, after rebuilding the
   runtime archive. Compare growth to the 167/165 MiB row above and byte-compare
   the objects against a run without the knobs. Both knobs must be set together;
   the raw walk is opt-in for the limits listed under "Known limits" (a, b, c).
   Since Follow-up 4 the compiler under test must also be built with
   `SIMPLE_LLVM_STRUCT_PTRMAP=1`, or unmapped raw structs are not reclaimed.

## Follow-up 5 (2026-12-15): provider link tables built on demand

Change (branch `work/rel100-provider-index-demand-20261215`):
`ensure_provider_session_v1` (`provider_metadata.spl`) no longer builds a
`mir_provider_function_name` link table (`Dict<i64, text>`, one mangled name
per function) for every provider of the session. The session keeps only
`provider_session_links_ready` (which providers pass the
classes/enums/structs/impls gate). The table of a provider is built by
`provider_links_for_v1` the first time the module being lowered requests that
provider (row materialization, layout demand, trait-row relocation, or the
eager provider loop in `lower_module`), cached per module in
`provider_links_demand_cache`, and dropped with the other per-module demand
state before the scope pauses. A provider no module requests never gets a
table. Entries are the same `mir_provider_function_name` values as before, and
a provider that fails the gate still yields `{}`.

What stays eager, and why: the row-key index (`provider_method_row_keys`),
the layout `rows_by_name` index and the trait-impl index. A key lookup needs
the rows of every provider in the eager registration order, and the
inherent/trait-ambiguity sets and the `class_type_names` edits are
cross-provider facts that lookups observe. So this is the "keys eager, values
lazy" reduction, not a fully demand-driven index.

Trade-off: the per-module cache means a provider requested by many modules
has its table rebuilt once per module (CPU), instead of once per session.
This was chosen over a session-lifetime memo because the session carriers
are promoted once at rebuild and treated as never mutated; writing a
later-scope table into them would need a promotion protocol change.
The eager provider loop in `lower_module` (`module_lowering.spl`, the
non-fast-path `else` branch) requests every ready provider, so on that loop
each module now builds all P tables where the session built them once
(N x P CPU). Production lanes reach that loop only for the ambient bootstrap
ENTRY module (one module); multi-module runs reach it only under the A/B and
trace knobs `SIMPLE_MIR_EAGER_PROVIDER_METHODS=1`,
`SIMPLE_MIR_EAGER_PROVIDER_LAYOUT(S)=1`, `SIMPLE_MIR_EAGER_TRAIT_IMPLS=1`,
`SIMPLE_ENUM_REG_TRACE=1` (`declaration_repository` has no non-`None`
setter in `src/`). Lifted lambdas share the parent module's cache.
Not exercised: the natively compiled compiler (all runs below are the Rust
seed interpreting the tree), including the class-field
`Dict<i64, Dict<i64, text>>` read.

Measured (exit 0, 4/4, job peak 2177 MB): spec `mir_provider_session_rebuild_count_spec.spl` (new case: no
table after `ensure`, exactly the requested provider's table after one
request, same entries as `mir_provider_function_name`), Windows host,
Dec-10 Rust seed `C:/dev/simple/src/compiler_rust/target/bootstrap/simple.exe`
(sha256 prefix `f9e2a738355ca9ee`).

**Not measured: the RSS effect.** Nothing shows how much of the 15.4 GiB
first-claimed-module peak (or the ~22.7 GB single-worker VmHWM) the link
tables were. The eager loop still walks every provider function to build the
owner rows. The win is unknown until the Linux full-CLI replay in
"Verification pending" item 1 runs; it was not run here (the WSL VM was busy
and was not used).
