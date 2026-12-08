# Native-build worker RSS grows per module with the tip-built builder (rel7 OOM at 800/1672)

- **Date:** 2026-12-07
- **Severity:** high. The P4a Stage-4 build OOMs at 51 GB. The owner rule is that a build over 6 GB RSS is a bug.
- **Status:** root cause found (2026-12-08, §0). Workaround landed (#15285): native-build opens its BuildCache with an empty `.tldr` companion root, so macro RR is off in native-build. Mechanism fix in review (`work/emit-parse-free-20261208`, §0 "Emit release"): the emit now runs in a transient scope it owns. The root stays unbound in native-build until an RSS run on a rebuilt builder shows the record path flat (pending the free build slot after P4b). Plain-mode growth (§5) is open. §6 (2026-12-08): the MIR-shard `build10` plateau is the per-worker frontend re-run on a builder older than the shard-retention fixes; every environment read leaked its UTF-8 admission (~20 KiB native), fixed in `sosix_env_get_nullable` (a side leak, not the plateau cause; release tip is still projected over 6 GB in the shard worker), whole-build check pending the next builder. §6.4 (2026-12-08): `sha256_text` now digests in its own scratch scope (seed JIT: 5 -> 2 objects, 33 -> 0.1 KiB per 4 KiB digest; native pending). §6.5: per non-owned module a MIR shard worker keeps the surface and the interface HIR, not the AST or the source text; the interface HIR's imported symbol rows are the lever, and no frontend change was safe to make without a rebuilt builder.
- **Area:** in-process MIR lowering and staged codegen in the `native-build` process (`SIMPLE_NATIVE_GO_TO_END=1` lane). Runtime raw-block registries.

## 0. Root cause (2026-12-08)

7b98b135dd0 ("wire BuildCache tldr_root from SIMPLE_FRONTEND_CACHE_DIR") made every
`BuildCache.load`/`.empty` bind `tldr_root` from `SIMPLE_FRONTEND_CACHE_DIR`
(`src/compiler/80.driver/driver_build/incremental.spl` `_incremental_default_tldr_root_v1`).
The P4 lane sets that variable. From then on every native `update_entry` runs:

`build_cache_record_entry_with_fp` -> `incremental_macro_input_root_record_v1`
-> `macro_rr_module_state_refresh_v1` (`cache/macro_rr_inventory_v1.spl`)
-> `_module_artifacts_emit_impl_v1` (`cache/module_artifacts_v1.spl`).

That is a second full `parse_full_frontend` of the module, plus macro projection
and section rendering, to write a `.tldr` companion. It runs outside any transient
scope, so none of it is reclaimed.

Evidence, all from the new builder on the §2 fixture with the lane env:

| run | change from lane env | RSS at module 64 / 96 / 120 |
|---|---|---|
| old builder | none | 3.31 / 3.32 / 3.62 GB |
| new builder | none | 3.96 / 4.48 / 6.13 GB |
| new, old runtime objcache hand-linked | runtime objects only | 3.26 (at codegen start) -> OOM at 8 GB (rc 137) |
| k1 | drop STAGE4, STREAMING_SURFACES, GO_TO_END | 4.13 at 64; 4.64 at 96 (bad) |
| k2 | drop frontend/HIR cache, arena decls, stub, cold-init | 3.31 / 3.33 / 3.63 (good) |
| k4 | drop HIR cache only | 3.96 at 64 (bad) |
| k5 | drop `SIMPLE_FRONTEND_CACHE(_DIR)` only | 3.31 / 3.33 (good, no `.tldr` written) |
| k6 | `SIMPLE_FRONTEND_CACHE=0`, dir kept | 3.60 / 4.52 / 5.88 (bad, `.tldr` written) |
| gdb: skip `_module_artifacts_emit_impl_v1` after the first call | none | **3.32 / 3.34 / 3.64** (good) |

The runtime objcache is not the cause, and neither is the frontend artifact cache.
The `.tldr` companion root is the trigger, and the emit is the mechanism.

Live-heap retention, measured with `malloc_info` at entry and return of each call
under gdb, over 71 records: the record path kept **845 MB**, which is 69% of all
in-use growth over that span. That is about 12 MB per module. For 26 records broken
down, the record path kept 375 MB: the emit 330 MB (88%) and `parse_full_frontend`
alone 209 MB (56%). Over 800 modules, 12 MB each is about 10 GB, which matches
rel7's +10 GB IR-phase excess (§1).

**Fix (owner decision):** `driver_aot_native_output.spl` opens its cache with
`build_cache_open_native_v1` = `build_cache_open_with_tldr_v1(path, "")`, which is
what the old builder did. REQ-MACRO-RR-001 is unchanged, because the generic
`build_cache_open` still binds from the env. The cost is no macro RR invalidation
in native-build; `macro ` header edits are still caught by `source_interface_parts`.

**Emit release (2026-12-08, `work/emit-parse-free-20261208`).**
`_module_artifacts_emit_impl_v1` now owns a transient scope around the parse, the
macro projection and the publish. It follows the discard protocol of
`driver_frozen_semantic_prerequisites_v1.spl`:
1. `ast_prepare_persistent_owner_v1()`, then begin the scope.
2. Parse with `parse_full_frontend_in_borrowed_scope` and do all the reads of
   the parser pools inside the scope.
3. Pause. Promote the result text and the process-lived owners the parse grew:
   `frontend_promote_retained_parse_owners_v1` (as the driver does), plus two
   owners no scoped caller promoted before. These are the flat-pool capture
   registry (`_fab_captured_paths/_keys`, which takes a scope-born key on a cache
   miss) and the `module_loader_resolve` memos (`resolve_module_path` for the
   imports). Both are dirty-gated, so a clean owner is not walked.
4. End the scope, then replace the coverage, placeholder, lexer, interner and
   AST owners outside it, in the same order as `driver_end_transient_parse_scope`.

Under a caller's live scope the emit keeps the old unscoped path, and a fresh
companion still skips the parse before any scope opens. Pinned by
`test/01_unit/compiler/cache/module_artifacts_emit_scope_v1_spec.spl`: the scoped
branch is taken, the bytes match the unscoped path, emits do not poison each
other, and the fallback leaves a foreign scope intact. It was red 1/3 before the
change and green 3/3 after. That spec ran on the seed interpreter, which does
not prove native reclamation.

Residual retention, from code reading: `parser_promote_transient_owners` keeps
one file's parser, type, decl and pending pools alive at each scope end. The
driver's own per-file parse does the same. Whether that is small enough to
rebind the root is what the pending RSS run decides.

**rel7c stop-gap (unmeasured, not applied):** relaunch without
`SIMPLE_FRONTEND_CACHE_DIR`.
- It is in `NATIVE_BUILD_MODULE_EXCLUDED_FIELDS_V1`, so the cached `.o` files should survive.
- Zero-work admission and the frontend parse cache are lost (k5 wrote no artifacts).

## Builders compared

| name | binary sha256 | built by | from source |
|---|---|---|---|
| old | `84d614c3…` (`handlink-rel2-p4a/simple-debug`) | `fa94b08d…` (source `3036d54c9ef` era) | `3218affcdc0` (reltip2) |
| new | `7f567aed…` (`handlink-rel6-p4a/simple-debug`) | old builder `84d614c3` | `35861602ee8` (reltip5) |

`84d614c3` is a **binary hash, not a commit**. The two builders differ on three axes, not one:
1. builder source `3218affcdc0..35861602ee8` (1,238 commits);
2. C runtime objects (objcache `1763c6ff…` vs `b1f49e3e…`; the object set is identical, the content is not);
3. the compiler that generated each builder (`fa94b08d` vs `84d614c3`).

Do not attribute the regression to axis 1 alone.

## Evidence

### 1. Lane logs: the same input, split by phase

Per batch of about 32 modules, from `[NATIVE] codegen: … resident_kib=` (before IR translation) and `[codegen] N/N rss_mib=` (after it):

| run | builder | modules translated | MIR phase growth | IR-translation growth | RSS start→end |
|---|---|---|---|---|---|
| rel6 | old | 1553 (54 batches) | +29.1 GB (including a one-time 16.7 GB load and a +6.8 GB step at batch 21) | **+0.9 GB total** (about +1 MiB per batch) | 16.7 → 30.0 GB |
| rel7 | new | 800 (25 batches), then OOM | +40.4 GB | **+10.0 GB** (+300–1000 MiB per batch) | 14.2 → 50.4 GB |

Both phases grow with the new builder. Both builders also show the batch-21 step.

### 2. A/B reproduction: 180 modules, one host, 8 GB scope

The fixture is `.scv-seed/many.spl` (it imports `std.common.json`, `std.common.crypto.sha256` and `compiler.mir.mir_types`), giving a 180-module closure. It ran in a worktree at `35861602ee8` under `systemd-run --user --scope -p MemoryMax=8G -p MemorySwapMax=0 timeout 900`, with a fresh `SIMPLE_CACHE_SCOPE` and `MALLOC_ARENA_MAX=2`.

| mode | builder | `[mir]` 50→180 RSS | peak RSS |
|---|---|---|---|
| plain `native-build` | old | 3.2 → 6.0 GB | 6.2 GB |
| plain `native-build` | new | 3.9 → 6.4 GB | 6.7 GB |
| P4 lane env + `--profile=dev --debug --no-strip --xray --mode one-binary` | old | 2.7 → **3.5 GB (flat after 100)** | **3.8 GB** |
| same | new | 2.8 → **7.6 GB** | **8.3 GB** (at the cap) |
| P4 lane env, **without** debug/xray flags | new | 2.8 → 7.6 GB | 8.3 GB |

The lane env is the `cli-debug` block of `build-phase3-phase4.shs`: `SIMPLE_BOOTSTRAP=1 SIMPLE_BOOTSTRAP_STAGE4=1 SIMPLE_STAGE4_STREAMING_SURFACES=1 SIMPLE_NATIVE_GO_TO_END=1 SIMPLE_FRONTEND_CACHE=1 SIMPLE_HIR_CACHE=1 SIMPLE_NATIVE_ARENA_DECLS=1 SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_PACKAGE_INDEX_COLD_INIT=1 SIMPLE_FILE_WORKERS=1`, `--runtime-bundle core-c-bootstrap`.

What this shows:
- The regression needs the lane env. In plain mode both builders grow about the same (+2.5–2.8 GB), and that is already a 6 GB-rule violation for both.
- **Debug/xray is not the cause.** Dropping `--debug --xray` leaves the new builder's growth unchanged. The release-mode CLI path has the same profile.

### 3. MIR section profile (`SIMPLE_MIR_SECTION_PROFILE_FILE`), RSS delta summed over 180 modules

| section transition | old | new |
|---|---|---|
| `p7_globals > s1_lowered` (body lowering in the module scope) | 1469 MiB | 2884 MiB |
| `s1_lowered > s2_promote_mir` (promote lowered `MirModule`) | 34 MiB | 873 MiB (105 MiB without debug) |
| `s2_promote_mir > s3_promote_owner` (`promote_transient_owner`) | 4 MiB | **24 MiB** |
| `s4_promote_registries > s4b_scope_end_only` (scope end) | −920 MiB | −920 MiB |
| `s5_scope_end > p0_start` (between modules: residency reload, staged codegen flush) | 309 MiB | 2109 MiB (2859 without debug) |

The growth arrives in steps of roughly a power of two, not as a smooth slope:
- promotion of `xxh3.spl`: +512 MiB;
- promotion of `file_text_session.spl`: +256 MiB;
- gap before `file_bytes.spl`: +1338 MiB, against +259 MiB on the old builder.

### 4. Large allocations under gdb (`break mmap if $x1 >= 128 MiB`)

Both builders show the same set of large allocations:
- persistent raw-registry table resizes to 512 MiB (`rt_persistent_raw_resize_locked` ← `rt_raw_register_alloc` ← `rt_alloc`);
- transient raw-registry growth to 128–256 MiB (`rt_core_transient_raw_grow`) from MIR lowering `rt_alloc` sites;
- seven 148 MiB `rt_array_repeat` allocations in `text_bytes._text_to_bytes_pure` before MIR.

The per-byte struct copy in `lib.common.encoding.host_text_boundary_v1.host_input_byte_v1` (`rt_alloc` per call: `span: HostTextByteSpanV1` passed by value) is present in **both** binaries.

So the regression is **not** a new large table. It is in sub-128 MiB allocations, which this probe does not see.

## Ruled out

- **#15095** (`promote_transient_owner` promotes 43 more fields): it is in the new builder, but the owner promotion section measures 24 MiB over 180 modules. Reverting it would bring back the use-after-free, so it is not a fix.
- **#15158** (enum `to_text`, `native_trait_thunks` registry) and **#15129**: they merged after `35861602ee8`, so they are **not** in this builder.
- **#15121** (canonical-type epoch skip): it changes the `s3` walk only; see the 24 MiB above.
- **Debug/xray/spy instrumentation**: §2.
- **llc pool / IR emission scope** (`llvm_module_ir_to_path_v1`, `backend_helpers.spl`): unchanged in range. In the 180-module run, codegen-phase growth is about 0 for both builders.
- **New module-level caches in MIR/backend/driver**: none added in range, apart from the interpreter-only ones.

## Why the per-worker budget does not stop it (task item 3)

- rel7 runs the default compile mode (`SIMPLE_FILE_WORKERS=1`, `SIMPLE_MIR_SHARDING` unset). MIR lowering and staged codegen therefore run **in the native-build process itself**. `[shard] threads=2 … worker budget=9333333 kB` applies only to HIR shard workers.
- `SIMPLE_MIR_SHARD_WORKER_KB` is priced only for MIR shard workers: `src/app/cli/native_build_main.spl:2123-2134` and `src/app/cli/file_worker_pool_refusal.spl:236-238`.
- `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB` is read in the staged lane only at `src/compiler/80.driver/driver_aot_codegen_pool_v1.spl:207-208`, to size the llc pool (`native_codegen_pool_workers_v1`).
- Nothing compares the process's own RSS against that budget. rel7 printed `budget_kib=25165824 resident_kib=50266756` and kept going until the cgroup OOM-killed it at 51.3 GB.
- Re-checked 2026-12-08 at `eab83452e14`, and the four points above still hold. `budget_kib` and `resident_kib` are only inputs to `native_codegen_admission_summary_v1` and the llc pool size (`native_codegen_pool_v1.spl`). The per-file pool (`run_file_worker_pool_v1`, which `native_build_unit_pool_entered_v1` marks) prices its children with `file_worker_pool_live_unit_*_budget_kb_v1` at admission; that sets how many children to spawn, not when to stop one. The only self-probe in the tree is the MIR fork child's `native_mir_fork_budget_cap_v1` (`/proc/self/smaps_rollup`, which stops claims when over budget). Neither the in-process staged lane nor a file-worker child has one. Adding one is an owner decision: a fail-closed abort would stop every build that is over the cap today. It is not done here.

## Applying a fix to the running rel7

Not possible. The growth is in the builder binary `handlink-rel6-p4a/simple-debug`. A fix needs:
1. land the change;
2. a builder built from a tree with the fix, i.e. a P4a rebuild with the old builder (`84d614c3`, about 6 h; its own peak is about 30 GB);
3. hand-link it as for rel6;
4. relaunch rel7 from its warm cache. The 800 cached objects are keyed by compiler fingerprint, so a new builder recompiles all of them.

A stop-gap that does not raise caps is a smaller closure per process: `--compile-mode shard` (`SIMPLE_MIR_SHARDING=1`), so `SIMPLE_MIR_SHARD_WORKER_KB` governs each MIR worker. That has not been measured on this tree.

## Next steps

1. Done (2026-12-08): the runtime objcache is cleared (§0, hand-linked hybrid).
2. Done (2026-12-08): knob bisection -> `SIMPLE_FRONTEND_CACHE_DIR` -> `.tldr` emit (§0).
3. Catch sub-128 MiB growth: `break rt_persistent_raw_register` with a hit counter per caller, sampled during `phase=native_staged`. Walk the frame-pointer chain; gdb's unwinder stops at the first Simple frame.
4. Separately, from the 6 GB rule: both builders grow about 15–18 MB per module in plain mode, and `process_ops.spl` lowering alone takes +829 MiB on both. See §5.

## 5. Plain-mode growth (no frontend cache): code reading, 2026-12-08

Not measured: a heavy bootstrap held the host. What the code says:

- **Unscoped allocation is permanent.** The runtime has no collector
  (`build_cache_persist`'s comment in `incremental.spl` says so). Every
  `rt_alloc` made outside a transient scope lives until an explicit `rt_free`.
  Per-module work that runs outside the MIR module scope therefore accumulates.
  That work includes the §3 "between modules" segment (residency reload and
  staged-codegen flush) and the capsule admission and record path in
  `driver_aot_native_output.spl`.
- **The 512 MiB table is a count of small leaks, not a big buffer.**
  `persistent_raw_registry_impl.h` uses 16-byte slots and doubles at 70% load
  (live plus tombstones). It purges tombstones in place only while live entries
  are under 60%, and it never shrinks. A 512 MiB table is 2^25 slots, so the
  previous 2^24 table held at least ~10M live, unscoped, unfreed `rt_alloc`
  blocks when it doubled. The growth is millions of small blocks.
- **Most likely source of those blocks: by-value struct copies.**
  `native_struct_arg_per_call_leak_2026-12-01.md` lists what the pure-Simple
  twin now frees: non-escaping parameter copies, and returns that the caller
  drops or only reads fields of. Result/Option-wrapped struct returns (#W) are
  still freed only by the seed. The compiler code is mostly
  `Result<..>`/`T?`-returning, so every such call made outside a module scope
  leaks one box. `host_input_byte_v1` (§4) is the same class, per byte.
- **Ruled out by reading:** `FileFingerprint.from_file` hashes in the runtime
  (`rt_file_hash_sha256`, with no text copy). `build_cache_persist` is already
  scoped. The native `update_entry` sites pass `dependencies = []`, so
  `dep_iface_gate_record_v2` does no per-dependency work.

Next measurement, to confirm or kill the hypothesis: count
`rt_persistent_raw_register` hits by caller between `s5_scope_end` and the next
`p0_start` (step 3). If struct boxes dominate, the fix is the #W port to the
pure-Simple twin (`returned_struct_free_v1.spl`) rather than more scopes.

## 6. MIR shard lane (`build10`) and the environment-read leak, 2026-12-08

### 6.1 Where the 21 GB is: the frontend re-run, not MIR or codegen

Log: `p4rel-lane-20261205/handlink-rel9-p4a/build10.log`, read only. Builder
`handlink-rel6-p4a/simple-debug` (sha256 `7f567aed…`, source `35861602ee8`).
Shard lane: `[mir-shard] shards=4 parallel=1`, 1,872 modules, 468 per shard.
The HIR-shard admission priced a MIR worker at 33,000,000 kB.

| shard | first sample (`[codegen] 32/32`) | at 468/468 | growth |
|---|---|---|---|
| 0 | 21,725 MiB | 21,849 MiB | +124 MiB over ~436 modules |
| 1 | 21,093 MiB | 21,222 MiB | +129 MiB |

- `rss_mib` is current `VmRSS` (`rt_process_rss_kib`), not the peak.
- MIR and staged codegen add about 0.3 MiB per module. The growth is not a
  per-module leak in MIR or codegen, and it has no per-module spikes.
- The 21 GB is already there at the first sample. Before its first `[mir]`
  line, every shard worker re-runs `load_sources`, `parse` (1,872 files),
  `surface_build`, `surface_alias` and `hir` (1,872 modules, all cache hits).
  That re-run takes ~1,404 s. The log has no RSS sample inside it.
- `[transient-scope] WARNING scope … tracks more than 16777216 objects` fires
  in every worker during the frontend and just after MIR entry.
- The builder predates the fixes that target exactly this plateau
  (`hir_mir_shard_retention_symbol_tables_2026-12-07.md`). None of these is in
  `35861602ee8`:
  - `51d4f0bf563`: interface-only HIR on by default in a MIR shard worker;
  - `driver_scratch_sha256_text_v1`, `hir_cache_env_scratch_v1`;
  - the shared alias index `preclosed_alias_index_queue_v1`.

  So `build10`'s MIR workers hold full-body HIR of all 1,872 modules on top of
  the unscoped pre-HIR floor. That document's full-CLI numbers project a release-tip shard worker at
  ~3.5 GB pre-HIR plus ~2 MiB per HIR module: still over 6 GB at 1,872 modules.
  This is an estimate, not a measurement.

The per-worker budget (33 GB here) still only sets the worker count
(§ "Why the per-worker budget does not stop it"). Enforcing it is an owner
decision. It is not done here.

### 6.2 Bounded measurement on this host (plain lane, 182 modules)

Same builder, 8G scope, the §2 `many.spl` fixture, lane env without
`SIMPLE_FRONTEND_CACHE_DIR`, `SIMPLE_PHASE_RSS=1`:
- `load_sources:start` 826 MiB, `parse:start` 1,159, `parse:returned` 1,537;
- HIR loop done 2,055 MiB;
- `[mir] 50/182` 2,616, `100/182` 3,259, `150/182` 3,517, `182/182` 3,492;
- peak `VmHWM` 3,774 MiB.

The shard lane cannot be measured on 182 modules under 8G. The coordinator
prices a MIR worker at 26.4 GB and refuses: `memory budget cannot fit a MIR
worker alongside the coordinator`.

### 6.3 A leak fixed here (not the plateau's cause): every environment read kept its UTF-8 admission

`sosix_env_get_nullable` (`src/lib/nogc_async_mut/sosix/environment.spl`) admits
the key and the value as strict UTF-8. Each admission builds the following, and
keeps none of them:
- a widened `[u8]`;
- the pure-Simple scalar validation;
- an `ExternalText`;
- a `Result`.

Outside a transient scope the runtime frees none of it. `src/compiler` and
`src/app` call this getter at 217 places (import lines excluded).

Scope of the gain, stated rather than assumed:
- On release tip, the hottest per-module readers already read inside their
  own scratch scope: the HIR cache key and `hir_cache_env_scratch_v1`, and
  `_driver_physical_source_key`. Under a caller's scope this getter takes the
  plain path, so those sites do not change.
- The reads still unscoped are mostly one-shot driver gates, such as
  `SIMPLE_PHASE_RSS` in `driver_pipeline_lowering.spl` and the
  `driver_source_pipeline_loading.spl` setup reads.
- How much of a whole build this recovers was **not measured**. It is
  probably a small share of the shard plateau in §6.1, whose cause is the
  stale builder plus the per-worker frontend re-run.
- The fix applies to every process that reads the environment, including
  every interpreted tool, because `src/lib` is read as source.
Fix: each admission runs in its own scratch scope, and only the `bool` verdict
leaves it.
- The provider read (`env_get_nullable`) stays outside the scope, so the value
  returned is ordinary heap and nothing is promoted.
- The plain path runs in these cases:
  - under a caller's scope;
  - when no scope opens;
  - when admission refuses, so the panic still carries its message;
  - on the first call of the process, so any table the admission fills lazily
    is persistent before a scope could free it.
- No new allocation on the hot path. The two scope begin/end pairs replace
  ~50 retained objects.

Native A/B. Probe `envprobe.spl`: 20,000 reads of `SIMPLE_LIB` (48 bytes), then
20,000 `sha256_text` of 4 KiB. Both probes were built by the same builder `7f567aed`, base vs fixed
`environment.spl`:

| per env read | base (`cfd975ba…`) | fix, final source (`8b8563ff…`) |
|---|---|---|
| heap objects retained | 54 | 2 (value text + `Some`) |
| RSS retained | 20.3 KiB | 0.16 KiB |
| probe max RSS (`time -v`) | 586 MB | 185 MB |
| probe wall (2 runs) | 3.43 / 3.50 s | 3.33 / 3.39 s |

Probe source (`<wt>/.scv-seed/envprobe.spl`, not committed):

```simple
use std.nogc_async_mut.sosix.environment.{sosix_env_get_nullable}
use std.common.crypto.sha256.{sha256_text}

@unsafe(reason: "probe", capabilities: [ffi])
extern fn rt_heap_registry_count() -> i64
@unsafe(reason: "probe", capabilities: [ffi])
extern fn rt_process_rss_kib() -> i64

fn objs() -> i64:
    var n: i64 = 0
    unsafe(capabilities: [ffi]):
        n = rt_heap_registry_count()
    n

fn rss() -> i64:
    var n: i64 = 0
    unsafe(capabilities: [ffi]):
        n = rt_process_rss_kib()
    n

fn main() -> i64:
    val n: i64 = 20000
    var hits: i64 = 0
    val o0 = objs()
    val r0 = rss()
    var i: i64 = 0
    while i < n:
        if val v = sosix_env_get_nullable("SIMPLE_LIB"):
            hits = hits + v.len()
        i = i + 1
    val o1 = objs()
    val r1 = rss()
    print "[probe] env n={n} objs/call={(o1 - o0) / n} rss_kib/call_x1000={(r1 - r0) * 1000 / n} hits={hits}"
    i = 0
    val body = "x".repeat(4096)
    while i < n:
        hits = hits + sha256_text(body).len()
        i = i + 1
    val o2 = objs()
    val r2 = rss()
    print "[probe] sha4k n={n} objs/call={(o2 - o1) / n} rss_kib/call_x1000={(r2 - r1) * 1000 / n} hits={hits}"
    0
```

Built with `SIMPLE_BOOTSTRAP=1` and no Stage-4 env, so it links:
`systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 timeout 900 <builder> native-build --runtime-bundle core-c-bootstrap --mode one-binary --threads 4 --cache-dir <out>/cache .scv-seed/envprobe.spl -o <out>/envprobe`.

Seed interpreter (`bin/simple run`, 200 reads each): present 72 → 2 objects
per read, absent 38 → 0.

Spec: `test/01_unit/lib/nogc_async_mut/sosix/environment_scratch_spec.spl`.
- Base: red (`expected 400 to be less than 21` on the absent reads).
- Fix: green. `environment_spec.spl` is still green.

Not fixed by that change, same probe: `sha256_text` kept 6 objects and ~9 KiB per 4 KiB
digest, about 2.2× the input. Fixed in §6.4.

**Pending: the whole-build check.** The getter is in `src/lib`, but the builder
is a native binary, so the fix reaches a build only through the next builder.
That builder must come from a tree carrying this change, and the next
P4a/builder run has to measure it. How much of the shard worker's plateau is
environment reads was not measured: a per-caller count needs a call counter
in a rebuilt builder.

### 6.4 `sha256_text` digests in its own scratch scope (2026-12-08)

`sha256_text` (`src/lib/common/crypto/sha256.spl`) widened the text to a
`[u8]` and got a 32-byte digest array back from `rt_tls13_sha256`. Outside a
transient scope neither was ever freed. About 3,100 call sites in ~1,070
files under `src/` call a function by that name; only the driver's own scratch wrappers (`driver_scratch_sha256_text_v1`,
`hir_cache_sha256_scratch_v1`) contained it.

Fix:
- The fast path runs in its own scratch scope. Only eight 32-bit digest words
  (scalars) leave it; they are read inline from `digest`, which is never handed to a helper. The hex text is built after the scope ends, so nothing
  is promoted. Allocations inside the scope (widening, digest) are the same as
  the plain path's; they were not counted separately.
- The plain path, unchanged, runs in these cases:
  - under a caller's scope, including a paused one (state 2);
  - on the first call of the process, so any lazy table is persistent;
  - when no scope opens. Known limit: the C runtime's scope owner is
    process-wide, so while one thread is inside `sha256_text`'s scope another
    thread's `begin` (in `sha256_text` or elsewhere) is refused and takes its
    plain path.
  - when the accelerator does not answer 32 bytes (the pure-Simple fallback).
- The three scope probes are declared in `sha256.spl` itself, not imported
  from `std.nogc_sync_mut.sffi`. The module is in freestanding kernel
  closures, which define every extern a linked module names:
  - arm64 fs-exec: pure-Simple shims in `src/os/kernel/arch/arm64/text_runtime_shims.spl`;
  - x86_64: C stubs in `examples/09_embedded/simple_os/arch/x86_64/boot/baremetal_stubs.c`;
  - riscv64 already had them.

  Each answers "no scope", which keeps the plain path. Not run: the arm64
  link gate (`check-simpleos-arm64-user-elf-link.shs`) and an x86_64 kernel
  link. The x86_64 C file passes `clang --target=x86_64-unknown-none
  -fsyntax-only`, as the base does.

Measured on the **seed JIT** only (`bin/local/simple`, sha256 `c51f041049ac5486`,
`SIMPLE_EXECUTION_MODE=jit`), base vs fix `sha256.spl`, same seed, runs alternated:

| 4 KiB digest | base | fix |
|---|---|---|
| heap objects retained per call | 5 | 2 (hex text + its 64-byte buffer) |
| RSS retained per call | 33.3-33.4 KiB | 0.05-0.19 KiB |
| 20,000 calls, process max RSS | ~700,000 KB | ~37,000 KB |
| 20,000 calls, wall (two alternated pairs) | 1.07 / 1.04 s, 1.18 / 1.21 s | 0.88 / 0.87 s, 0.87 / 0.87 s |

The seed interpreter (`bin/simple test`) keeps these arrays out of the heap
registry, so an in-process count reads 0 on both. The spec shells out to the
JIT for that reason.

**Native before/after: pending.** The seed could not produce a native probe on this host:
- run from the worktree, `native-build` exits 0 and writes no artifact;
- run from a scratch git root, it interprets the shared checkout's
  `src/app/cli` (`/home/yoon/dev/simple/src`, not this branch) and fails
  there (`policy_names.spl:56`). That failure says nothing about this change.

No pure-Simple builder is deployed on this host (`bin/simple` is the Rust seed).
The §6.3 probe recipe applies to the next builder.

Spec: `test/01_unit/lib/common/crypto/sha256_text_scratch_spec.spl`, with
fixture `test/fixtures/crypto/sha256_text_retention_probe.spl`.
- Base: red (`expected 5000 to be less than 2501` objects per 1000 calls,
  `expected 32216 to be less than 1000` RSS with the first bound; the
  committed RSS bound is 8 KiB per call, still under base's ~32 KiB).
- Fix: green, all four examples. These cover the FIPS vectors, a caller's
  scope, a caller's paused scope, and JIT retention.
- `sha256_text_provider_parity_spec`, `sha256_boundary_vectors_spec`,
  `sha256_core_vectors_spec` and `arm64_kernel_text_runtime_shims_spec`
  (which gained a case) are green.

The x86_64 and arm64 stubs are real definitions, not fabrications: the
freestanding fabricated-stub gate (native_build wiki, "Freestanding linkage")
refuses a link that would invent weak 0-returning bodies, and asks for the
symbol in `baremetal_stubs.c`. Here 0 is the intended answer ("no scope").
Neither `check-simpleos-fabricated-rt-elf.shs` nor an ELF link was run.

Not changed: `check-no-direct-rt.shs --roots src` is already red on release
(6381 > baseline 6290). This change adds 4 counted sites in `sha256.spl`: the
three scope probes and the scoped `rt_tls13_sha256` call.

### 6.5 Shard worker frontend: what a non-owned module keeps (2026-12-08, code reading)

Route: a MIR shard child (`SIMPLE_MIR_SHARD`, streaming surfaces, lane env with
`SIMPLE_FRONTEND_CACHE=1`). Read on release `0f20d42b804`; nothing below was measured.

| per non-owned module | retained after HIR? | where |
|---|---|---|
| AST | no | `ctx.modules = {}` and `ast_reset()` before HIR (`driver_source_parse_streaming.spl` ~799); each file's parse scope ends in `parse_full_frontend_in_borrowed_scope_selected_v1` |
| source text | no, freed after HIR | `reclaim_source_contents`, `reclaim_streaming_source_contents_owner` and `evict_sources` call `rt_string_free` (`driver_hir_pipeline_lowering.spl` ~1985); about 13 KiB per row |
| token text | interned strings only | the token interner keeps ~0.32 M strings on the full CLI, 15 MiB |
| `ModuleSurface` | yes, never freed | promoted per file, then the registry is deep-promoted (`driver_source_parse_streaming.spl` 500-534). Setting `module_surfaces = None` after HIR drops the reference only. The surface builders' own blocks (`convert_flat_type`, `module_surface_from_owner`, `module_surface_callable_from_header`, `flat_ast_to_module_body`) are ~190 MiB on the full CLI, ~26 KiB per row (parse doc, "Loop growth is allocation") |
| runtime bookkeeping | yes | heap-pointer sets, persistent raw-block table and transient tracking list: ~680 MiB of the full-CLI parse loop, sized by live block counts and the largest scope, not by any one module |
| interface-only HIR | yes | ~1.1-2.0 MiB per module, about 70 % of it per-importer replicas of imported symbol rows (`hir_import_replica_residency_v1.md` §2) |

Candidates looked at, none implemented:
1. **Skeleton parse in MIR shard workers.** HIR shard workers use it through
   `driver_surface_parse_text_v1`. It would be a no-op in this lane:
   - with the frontend cache on, the streaming route deliberately reuses the
     warm full-source cache entry (`driver_parse_shard_entry.spl` 309-313);
   - it would not change the retained surface either.
2. **Drop `imported_layouts` from the interface projection.** It is about 3 %
   of the interface HIR, ~100 MiB at 1,872 modules. Its only reader outside
   HIR lowering of its own module is the lint
   `hir_frontend_type_unresolved` (`hir_frontend_diagnostics.spl:171`, key
   membership), reached from the typecheck pass over every module in
   `hir_modules` (`driver_hir_pipeline_passes.spl`). **Not confirmed:**
   whether that pass runs over cache-loaded interface modules in a MIR shard
   child, and whether the lint walks kept generic bodies. If both hold,
   dropping the field changes lint findings. Not implemented.
3. **Interface-only symbol tables** (`hir_import_replica_residency_v1.md`
   step 2, option 3). This is the lever that matters. It needs the reader
   inventory of provider symbol tables in `50.mir` closed first (73 read
   sites), and byte-identical objects on a rebuilt builder. Out of reach in
   this change.
4. **Per-surface scopes for the registry freeze.** Up to 562 MiB retained and
   a 1.5 GB transient peak on the full CLI. It is risky for two reasons:
   - `module_surface_registry_index` drops its hash memo whenever the scope
     identity changes, so each surface would rebuild it;
   - the outer freeze scope would have to nest.

Per-row re-derivation of the shard worker estimate. `build10` loads 2,455
source files (`load_sources done=2455`; 1,978 alias rows) and 1,872 modules
reach MIR. The gates count source rows, not files: the full CLI has 7,271
rows for 4,278 selected sources (1.70 rows per file). So `build10` has
somewhere between 2,455 and ~4,170 rows. The rates are the full-CLI
measurements in `hir_mir_shard_retention_symbol_tables_2026-12-07.md` and
`parse_phase_rss_growth_2026-12-07.md` (newest tip figure: parse growth
1,938-1,976 MiB), scaled by row count. That is an estimate, not a measurement.

| step | rate | 2,455 rows | ~4,170 rows |
|---|---|---|---|
| `load_sources:start` | fixed | ~0.36 GB | ~0.36 GB |
| to `parse:start` | ~131 KiB per row (933 MiB / 7,271) | +0.31 GB | +0.52 GB |
| parse | ~270 KiB per row (1,957 MiB / 7,271) | +0.63 GB | +1.08 GB |
| interface HIR, 1,872 modules | 1.1-2.0 MiB per module | +2.0-3.7 GB | +2.0-3.7 GB |
| MIR + staged codegen, 468 owned modules | ~0.3 MiB per module | +0.14 GB | +0.14 GB |
| **total** | | **~3.4-5.1 GB** | **~4.1-5.8 GB** |

These totals come before the claim-time full-body reloads (1/4 of the closure
per shard here). The "~3.5 GB pre-HIR" in §6.1 was the full CLI's 7,271-row
floor. At `build10`'s size the frontend before HIR is ~1.3-2.0 GB, and the
interface HIR is the dominant term: 50-70 % of the worker. A rebuilt builder decides whether
one worker fits under 6 GB. Measuring the whole-compiler shard RSS needs that
builder; it is **pending**.

## Repro

```bash
git worktree add --detach <wt> 35861602ee8
mkdir -p <wt>/.scv-seed && cat > <wt>/.scv-seed/many.spl <<'EOF'
use std.common.json.{escape_json}
use std.common.crypto.sha256.{sha256_text}
use compiler.mir.mir_types.{MirType}

fn main() -> i64:
    print "many {escape_json("a")} {sha256_text("x").len()}"
    0
EOF
# lane env from the build-phase3-phase4.shs cli-debug block, plus
# SIMPLE_MIR_SECTION_PROFILE_FILE=<out>/sect.txt; then, per builder:
systemd-run --user --scope -q -p MemoryMax=8G -p MemorySwapMax=0 timeout 900 \
  <builder> native-build --runtime-bundle core-c-bootstrap --mode one-binary \
  --threads 8 --cache-dir <out>/cache --runtime-path <s2>/runtime .scv-seed/many.spl -o <out>/many
grep '^\[mir\] ' <log>   # old: 2.7 -> 3.5 GB; new: 2.8 -> 7.6 GB
```

The link step fails with `Stage4 strict profile requires an authorized compiler entry`. That is expected for a non-CLI entry and happens after the measured phases.
