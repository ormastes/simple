# MIR shard child grows ~1 GB per staged batch: what is resident (2026-12-07)

Status: FIXED for the SMF half (#15288) and the record-time `.tldr` emit
(#15285, a different change: the native-build BuildCache binds no companion
root). The lowering high-water mark is open. Gate hardened 2026-12-08, see
"Follow-up".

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
