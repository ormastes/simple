# Feature Expert: Memory Analysis Infra (M1-M8)

## What this is
Backend-agnostic memory-analysis/hardening infra covering all four Simple
allocator models (malloc-backed nogc, GC tier, index-based arenas/slotmaps,
static pools) through one instrumentation shape (alloc/free/owner/bytes),
gated `OFF` by default. Successor to the stage-4 L1-L7 lanes (shared
foundation: CowEnv dirty-tracking, byte-level heap counters — see
`.spipe/stage4_memory_harden/state.md`). Four layers:
1. **Counters/attribution (M1)** — per-owner byte accounting keyed on
   `CURRENT_EXEC_MODULE`.
2. **Harden/guard (M2)** — GWP-ASan-style sampled guard pages + Zig-GPA-style
   quarantine/poison, plus the arena-generation harden extension.
3. **`--mem-infra=` interface (M3)** — capability-matrix resolver
   (backend x allocator-model), envs are the load-bearing mechanism today,
   CLI flag is a planned alias.
4. **`simple mem` CLI (M8)** — post-mortem snapshot inspection
   (top/diff/help), SIGUSR2 live-dump prep.

## Source of truth
- Research (gap vs Rust ecosystem, tool survey): `doc/01_research/runtime/memory_analysis/memory_infra_gap_and_tools_2026-07-29.md`
- Plan (M1-M8 scope, cross-cutting rules, overhead measurements): `doc/03_plan/runtime/memory_analysis/memory_infra_next_phase_plan_2026-07-29.md`
- Design: `doc/05_design/runtime/memory_analysis/m2_guard_and_harden_design.md`,
  `doc/05_design/runtime/memory_analysis/gc_gpu_instrumentation_design.md` (M7 + GC verdict),
  `doc/05_design/compiler/interpreter/m5_strict_interpreter_mode_design.md`,
  `doc/05_design/app/mem_cli/m8_simple_mem_cli_design.md`
- Predecessor research: `doc/01_research/compiler/bootstrap/stage4_memory_ownership_research_2026-07-29.md`
- Requirements: `doc/02_requirements/runtime/memory_analysis/feature_per_owner_allocation_attribution.md`,
  `feature_backend_memory_infra_toggle.md`, `feature_simple_mem_cli.md`

## Code map
| File | Role |
|---|---|
| `src/compiler_rust/runtime/src/value/heap.rs` | Heap-registry choke point; M1 `note_attr_alloc`/`note_attr_free`/`set_current_owner`, `ATTR_ENABLED: OnceLock<bool>`, `rt_heap_top_owners`, `rt_mem_attr_set_owner` (JIT text-arg fix, `(ptr,len)` span not C-string — see Landmines) |
| `src/compiler_rust/compiler/src/interpreter_extern/memory.rs` | Hosted `rt_alloc`/`rt_free`; M2 quarantine ring (256 slots/1 MiB, `SIMPLE_MEM_HARDEN=1`, 0xDE poison-on-free, `rt_mem_harden_check` write-after-free detector) |
| `src/compiler_rust/compiler/src/interpreter_extern/mem_guard.rs` | M2 sampled guard-page allocator (`SIMPLE_MEM_GUARD_RATE=N`, mmap + `PROT_NONE` on free, right-align overflow placement, owner recorded per slot from M1, `rt_mem_guard_stats`) |
| `src/compiler/10.frontend/core/_AstExpr/nodes.spl` | L6/M2 arena-generation counter: `ast_gen_slot`, `ast_generation_bump()`, `ast_gen_check_index()` (`SIMPLE_AST_GEN_CHECK=1`, diagnosis-only; `SIMPLE_AST_GEN_HARDEN` is the planned block-on-stale-read upgrade, not yet landed) |
| `src/compiler/80.driver/session/build_session.spl`, `src/compiler/20.hir/hir_lowering/_Items/bootstrap_hir_store.spl` | BSM P2: `BuildSession` (heap id, `SIMPLE_BUILD_SESSION=0` kill-switch, no `end()` until P6) opened in `CompilerDriver.compile()`; `BootstrapHirStore` replaces the 7 flat-HIR globals; with a session a row is staged in the running scope and `publish_pending` adopts it then appends under `rt_session_alloc_*` (no outer-array walk; replaces O(N^2) `promote_last`). No session = `promote_last_legacy` (old behaviour) |
| `src/compiler/50.mir/_MirLowering/bootstrap_mir_store.spl` | BSM P3: `BootstrapMirStore` owns the 20 flat bootstrap MIR registries (function/static rows, function-value names, callable dicts); `bootstrap_globals.spl` helpers forward to it. With a session, rows added while the module scope runs are staged (read-through), and `bootstrap_mir_registries_promote` (scope paused) adopts only the staged payloads then appends under `rt_session_alloc_*`, committed counts last; no outer-array walk. No session = `promote_legacy`. `_bootstrap_fn_*` keep their existing delta-journal promote. Spec `test/01_unit/compiler/mir/bootstrap_mir_store_spec.spl` |
| `src/lib/nogc_sync_mut/mem/gen_arena.spl` | M6 `GenArena<T>` — stdlib generational slotmap (Vale-style); stale handle -> nil after slot reuse; `SIMPLE_GEN_ARENA_CHECK=1` diagnostic |
| `src/lib/nogc_sync_mut/mem/dump.spl` | M8-prep v1 TSV snapshot writer (`KIND`/`OWNER`/`RSS` rows), `SIMPLE_MEM_SNAPSHOT`/`SIMPLE_MEM_DUMP_PATH` |
| `src/lib/nogc_sync_mut/mem/global_dataset.spl` | BSM P5 `GlobalDataset` (tier T2): bounded by `SIMPLE_GLOBAL_DATASET_MAX_ENTRIES`/`_MAX_BYTES` (<=0/absent = unbounded), LRU clock, evicts only rc==1 entries (rc>1 pinned, I8), injectable `RcPort` over `rt_rc_*`/`rt_heap_graph_bytes`; no consumer wired until P6 sessions. Spec `test/01_unit/lib/mem/global_dataset_spec.spl` |
| `src/compiler/80.driver/session/build_session.spl` (`end`/`end_with`, `SessionEndPort`) | BSM P6: `end(kept)` rt_rc_shares kept values leaves-first (errors, warnings, visibility_warnings, products when config `build-session-retain-products=1`, CompileResult last) then `rt_session_heap_end`; any share failure => session stays live, log `build-session: end skipped reason=...`; idempotent; OPT-IN via `SIMPLE_BUILD_SESSION_END=1` until a green s3 run; after end resets HIR/MIR stores + 4 frontend registries (`build_session_end_reset_globals_v1`). Under the interpreter (`simple run`) shares fail, so end is skipped. Spec `test/01_unit/compiler/driver/build_session_end_spec.spl` |
| `src/lib/nogc_sync_mut/io/signal_handlers.spl` | SIGUSR2 hook added for M8 live-dump trigger |
| `src/lib/common/mem_infra/config.spl` | M3 capability matrix — 7 rows (attr/guard/harden/genarena/strict/asan/memprof) x 3 backends; pure functions only, no env reads, **not yet wired** into CLI/build |
| `src/app/mem/main.spl` | M8 `simple mem` CLI: `top --profile` (post-mortem file mode), `diff`, `help`, and `top --pid <P> [--path F] [--wait-ms N]` (live SIGUSR2 poll of a running process via `src/app/mem/live_poll.spl`, landed `0a4c3f64129` — that file was previously a real orphan, never called from `main.spl`) |
| `src/app/memstat/main.spl` | L5 out-of-process RSS sampler feeding the stage-4 gate |
| `scripts/check/check-stage4-memory-gate.shs` | CI RSS gate over `memstat` output; PASS/FAIL verdict line |
| `src/runtime/runtime_native.c` (block after `rt_string_free`) + `src/compiler_rust/runtime/src/value/rc_graph.rs` | BSM P4 object-graph refcount twins: `rt_rc_share`/`rt_rc_retain`/`rt_rc_release`/`rt_rc_count`/`rt_heap_graph_bytes`. **Ownership rule:** an object is owned by exactly one of {transient scope, session, rc root, process (tag 0, rc 0)}; a sub-object shared by two rc roots must itself be an rc root retained by each parent. rc lives in a pointer-keyed side table (layouts frozen, I6); `SIMPLE_RC_CYCLE_CHECK=1` refuses cyclic graphs at share (I5). Tests: `src/runtime/test/rt_rc_selfcheck.c`, `value/rc_graph_tests.rs`. Design: `doc/05_design/compiler/memory/build_session_memory_model_v1.md` §4 |
| `scripts/perf/measure-peak-rss.shs` | BSM P0: wall + peak RSS of one command (`--label X -- cmd`), last line `peak-rss: ... method=gnu-time\|proc-sample\|ps-sample`, fail-closed exit 2, `--selftest`; Rust `TransientHeapScope.promoted` defers ambiguous-index compaction to ONE filter at `rt_transient_array_scope_end` (`collections.rs`) |
| `src/runtime/runtime_native.c` + `src/compiler_rust/runtime/src/value/collections.rs` | BSM P1 session heap (T1), dual-implemented: `rt_session_heap_begin() -> u32` / `rt_session_heap_end(u32)` (one sweep, I4), `rt_session_alloc_begin/end` (depth-counted, I3), `rt_transient_heap_adopt(v)` (module→session retag, prunes at non-module nodes, I2), `rt_session_heap_id()`; promote retags to the session (full walk) while one is live. C state `rt_core_session_heap_*` + `RT_CORE_STRING_FLAG_SESSION`; Rust `SESSION_HEAP` thread-local. Selfcheck `src/runtime/test/rt_session_heap_selfcheck.c`; Simple externs in `src/lib/nogc_sync_mut/sffi/transient.spl` |

## Env gates
| Env | Layer | Default | Status |
|---|---|---|---|
| `SIMPLE_MEM_ATTR=1` | M1 attribution | off | Landed (b44b07cd2869); +36.6% measured overhead on alloc-heavy probe, target <15%, OPEN for sharding |
| `SIMPLE_MEM_HARDEN=1` | M2 quarantine+poison (hosted); also gates GC-sweep poison | off | Landed hosted path (0917eee9b93d); GC-sweep poison not applicable — GC tier is vestigial (see Known limits). A second free of a still-quarantined block prints `SIMPLE_MEM_HARDEN: double free of block <addr>` and exits **86** (C `runtime_memory.c` = JIT lane, Rust `memory.rs` = interpreter; todo 704). C `rt_free`/`rt_realloc` also exit 86 on an untracked or foreign pointer instead of reading a bogus header at `ptr-8`. Not caught: a double free after ring eviction (todo 698) |
| `SIMPLE_MEM_GUARD_RATE=N` | M2 sampled guard pages (hosted) | disabled (unset) | Landed hosted path (0917eee9b93d); native C `rt_alloc` (`runtime_memory.c`) mirror not yet ported |
| `SIMPLE_AST_GEN_CHECK=1` | L6 arena generation diagnostic | off | Landed (stage-4 L6), diagnosis-only |
| `SIMPLE_GEN_ARENA_CHECK=1` | M6 stdlib `GenArena<T>` diagnostic | off | Landed (0917eee9b93d) |
| `SIMPLE_MEM_SNAPSHOT` | L5/M8 snapshot capture trigger | off | Landed (L5 driver line + M8 `dump.spl`) |
| `SIMPLE_STRICT_MEM=1` | M5 Miri-lite interpreter mode | off | **Planned** — design done (`m5_strict_interpreter_mode_design.md`), no implementation yet |

Not requested above but load-bearing today: `SIMPLE_AST_GEN_HARDEN` (M2's
block-on-stale-read extension, planned), `SIMPLE_MEM_QUARANTINE_BYTES` /
`SIMPLE_MEM_ARENA_DELAY_SLOTS` (M2 ring sizing, planned). All gates are a
single `OnceLock<bool>`/module-flag read at first use, never per-alloc — the
plan's "zero-overhead-when-off" hard rule.

## How to verify
```
bin/simple test test/03_system/check/mem_attr_report_spec.spl        # M1: 2/2
bin/simple test test/01_unit/lib/mem/gen_arena_spec.spl              # M6: 5/5
bin/simple test test/01_unit/lib/mem/mem_dump_spec.spl               # M8-prep: 3/3
bin/simple test test/01_unit/compiler/ast_arena_generation_spec.spl  # L6: 5/5
bin/simple test test/01_unit/lib/mem_infra/config_spec.spl           # M3 resolver: 12 its
bin/simple test test/03_system/app/mem_cli_spec.spl                  # M8 CLI: 7/7 (LANDED ef00d5e2094)
cargo test -p simple_compiler interpreter_extern::mem_guard          # M2 guard: 10/0
cargo test -p simple_compiler interpreter_extern::memory             # M2 harden: 7/0
sh scripts/check/check-stage4-memory-gate.shs                        # PASS peak_rss_kb=71048 (observed)
```

## Known limits
- **JIT-vs-interpreter extern marshalling family.** `rt_mem_attr_set_owner`
  was declared `*const c_char` but native codegen passes `text` externs as a
  raw `(ptr, len)` span — same convention as `rt_file_exists`/`rt_env_get` —
  so the JIT engine silently dropped the owner name while the interpreter was
  correct. Fixed (630deb4571ee): `(name_ptr: *const u8, name_len: u64)` +
  `text_arg_indices` entry + `RuntimeFuncSpec` row. **Any new extern that
  takes a `text` argument must follow the span convention, not C-string** —
  see `doc/08_tracking/bug/mem_attr_set_owner_jit_text_arg_dropped_2026-07-29.md`.
  This is one instance of a wider family (native vs interpreter marshalling
  mismatches) — treat every new mem-infra extern as a candidate for the same
  bug class before trusting a JIT-path result.
- **GC tier is vestigial for program values.** Grepping
  `src/compiler_rust/runtime/src` for `mark`/`sweep`/`collect_garbage` finds
  no tracing collector over the runtime's own value heap: `heap.rs`
  tri-color bits are defined but nothing drives a mark phase (objects are
  freed manually, the M1 nogc path); `gc_barrier.rs` is barrier scaffolding
  with no collection cycle; `memory/gc.rs`'s real `abfall` mark-sweep only
  serves the compiler pipeline's own internals, never a program `Value`. The
  GC row of the M1-M8 allocator-model matrix is satisfied trivially, not
  because GC instrumentation was built.
- **LLVM lane (M4) — LANDED 2026-08-06 (was "does not compile").** Both ASan
  (`13348d0fc46`) and memprof (`5029d3feade`) are real: `SIMPLE_MEM_ASAN`/
  `SIMPLE_MEM_MEMPROF` env gates in `codegen/llvm/backend_core.rs`,
  `-fsanitize=address`/`-fmemory-profile` link flags, `--sanitize`/`--memprof`
  and `--mem-infra=asan`/`=memprof` CLI flags. **Pipeline-alias gotcha:** the
  bare `"memprof"` LLVM pass-pipeline alias resolves to FUNCTION-SCOPED ONLY
  on LLVM 18.1.8 (`opt -print-pipeline-passes` shows `function(memprof),
  verify,print` — never emits `memprof.module_ctor`/`__memprof_init`); the
  correct string is `"function(memprof),module(memprof-module)"` explicitly.
  Always ground-truth an LLVM pass-pipeline alias with `opt
  -print-pipeline-passes` before trusting it — the same trap likely applies
  to other single-word aliases (`asan`, `tsan`, `msan`). Still open: the
  plan's full exit bar (memprof profile from a real stage-2 compile) is
  blocked on a separate, pre-existing bug
  (`doc/08_tracking/bug/seed_stage2_llvm_method_symbol_lowering_2026-07-17.md`)
  — both fixes so far are standalone-fixture-level only, matching M4's own
  original scoping.
- **+36.6% ON cost, M1 attribution, measured pre-any-lock-sharding.** The
  `SIMPLE_MEM_ATTR=1` path takes one global `Mutex<HashMap>` lock per heap
  alloc/free; on an allocation-heavy probe (90k-element array push+sum) the
  in-process median went 1302.5ms -> 1779.5ms (wall-clock: +31%). This is a
  real, allocation-rate-proportional cost, not a rounding error — documented
  as such rather than "small". OFF path is a single cached bool read (no
  lock/map ever touched) and is indistinguishable from a clean-env baseline.
  No sharded/lock-free map has been built; if a lower-overhead ON path is
  needed later, sharding the global lock/map is the first place to look.
  **Current status: OPEN ITEM, target <15% still unmet.**
- **Memory-extern parity incomplete in seed interpreter.** Three externs —
  `rt_mem_attr_enabled`, `rt_mem_guard_stats`, `rt_mem_harden_check` — log
  'unknown extern function' and silently return 0 when called from interpreted
  code in the Rust seed. Pure-Simple interpreter has these defined correctly.
  **Current status: OPEN ITEM, seed interpreter missing wiring for three
  mem-infra externs.**

- **Signal-callback context under the interpreter only resolves `rt_`/`spl_`-
  prefixed externs.** Found wiring M8 live-poll's SIGUSR2 handler
  (`src/lib/nogc_sync_mut/mem/dump.spl`): calling a bare-named function like
  `memory_usage()` from inside a signal callback crashes with `unknown
  extern function` because `rt_interp_call` (the signal-dispatch path) only
  resolves `rt_`/`spl_`-prefixed names. Split into an RSS-free variant
  (`mem_dump_tsv_no_rss()`) for the signal path; the ordinary
  `simple mem snapshot` command still gets the real RSS row. Also:
  `use std.io_runtime.{thread_sleep}` silently fails to resolve under the
  interpreter (the `io_runtime.spl` shim doesn't re-export it) — import from
  `std.nogc_sync_mut.io_runtime` directly instead.

## Build session memory model (compiler, 2026-10-25)
`doc/05_design/compiler/memory/build_session_memory_model_v1.md` — three
lifetimes (module transient scope, `BuildSession` heap, bounded
`GlobalDataset`) plus object-graph refcount (`rt_rc_*`, registry meta row,
layout ABI frozen). Promotion becomes "move to parent tier", publish is
adopt-then-append under the session allocator, which removes the O(N²)
`bootstrap_hir_modules_promote_last` walk. Packages P0..P6 in §7.

## Update Rule
When a new M-phase lands, gains a design doc, or an env gate's status
changes, update the Code map / Env gates / Known limits tables above and the
`## M-plan status` section in `.spipe/stage4_memory_harden/state.md` in the
same change.

## Native session allocator residency (2026-10-30)

Session object reclamation and resident memory release are separate checks.
`rt_session_heap_end` now requests glibc `malloc_trim(0)` after successful
reclamation and lifecycle unlock. Other allocators retain their existing path;
module transient scope ends do not trim. The real owner fixture
`test/01_unit/runtime/session_heap_reclaim_test.c` checks live survivors and
invalid/active/repeated-end guards. Run
`scripts/check/check-session-heap-reclaim.shs` on the selected host.
The controlled actual-owner experiment reduced RSS from 66,509 to 467 pages
with identical live heap totals; this does not qualify the full native manager.
See `doc/01_research/local/native_session_allocator_residency_2026_10_30.md`.

### P2 provider correction (2026-10-30)

The affected P2 compiler selects the Rust session owner from `native_all`, not
the C owner. Rust `collections.rs::rt_session_heap_end` explicitly drops session
bookkeeping before Linux GNU `libc::malloc_trim(0)`. Check the final artifact's
symbol/disassembly; allocator imports alone cannot identify its owner. The
same real-owner fixture accepts `--runtime-archive PATH` for the Rust archive.
Rust heap snapshot bytes count headers; backing bytes are a separate counter.
The C experiments do not establish P2 improvement. The rebuilt Rust archive
ABI fixture and focused Rust unit now pass; final P2 linkage and manager RSS
remain pending. See the provider correction in the linked research evidence.

## Large module scratch residency (2026-10-30)

The actual Rust module owner can reclaim objects while libc retains resident
pages inside a live build session. The isolated fix requests glibc trim after
successful scope/raw retirement when tracked reclaimed bytes reach 16 MiB; it
preserves raw ownership and avoids tiny-scope sweeps. The focused Rust unit,
actual archive ABI fixture and LLDB boundary control pass. Rebuilt manager
acceptance remains pending. See
`doc/01_research/local/native_module_scope_allocator_residency_2026_10_30.md`.

## Packed encoder growing-buffer copies (2026-10-30)

Do not alias-copy a growing owned byte array inside each scalar append helper.
The packed frontend encoder's private helpers now take explicit mutable owned
buffers; public input arrays and tail buffers remain readonly. LLDB isolated
packed-store RSS growth and verified the mutable helper avoids per-append array
allocation. Production format tests pass under seed diagnostics; full native
encoder qualification remains pending. See
`doc/08_tracking/bug/packed_encoder_repeated_buffer_copy_2026_10_30.md`.

## Staged codegen eager MIR fingerprint (2026-11-13)

Staged native codegen (`phase=native_staged`) grew ~0.5 GiB per 8-module batch
on the Phase 3 build. Lowering is not the holder: per-module transient scopes
retain ~0 bytes across a batch. The batch flush runs outside any scope, so
everything it allocates is permanent. The largest flush allocation was
`mir_module_canonical_fingerprint_v1`, the whole module serialized to canonical
JSON. It was an eager argument to `driver_native_prelower_record_v1` at three
per-module sites in `_compile_to_native_with_backend_session`, and the record
discards it unless a pre-lowering key is pending. Only an admitted
`SIMPLE_NATIVE_PRELOWER_CACHE=1` build has a pending key, never a staged,
emit-object or bootstrap build. Now gated by
`driver_native_prelower_mir_fingerprint_v1`.

Trap: an argument the callee might ignore is still built and kept. In flush
code (no transient scope), gate anything expensive before the call.

Method, since `ptrace_scope=1` blocks gdb attach: LD_PRELOAD a sampling malloc
profiler that walks frame pointers (Cranelift and clang aarch64 code both keep
them), and dump live bytes by stack at each `staged_codegen:batch:start/done`
log line. Then symbolize with `llvm-symbolizer --obj=<stage2>`. Do not trust
`heap_live_bytes`: it missed about two-thirds of the in-use malloc that
`mallinfo2` reports. A further check: patch the suspect function's entry to
`mov x0,#0; ret` in a copy of the stage2. On an 86-module closure, growth dropped from
~104 to ~43 MB/batch with 84/84 objects byte-identical. On a 329-module closure
(lint) it dropped from ~204 to ~100 MB/batch (10.2 to 5.9 GB at batch 41), with
318/320 objects identical. The other two differ only in `rt_enum_new` id
immediates. Object bytes from the unmodified binary also vary with process
state: 43/84 changed when one diagnostic env var was added.
What remains is runtime registry side tables, `mir_verify` scratch and backend
session byte copies.

## String temporaries in the pure-Simple twin (2026-12-01)

Self-hosted native builds now free consumed concat temporaries (see
`layer_expert/mir_lowering/skill.md`, 2026-12-01 entry). Measured on
Stage 2 (aarch64, LLVM): `"k{i}_v"` x200k peak RSS 45.9 MB -> 14.6 MB;
`terminal_ansi_throughput` 8.0 MB -> 2.2 MB. Outputs did not change.
The rest of the probe's memory is probably named locals that are never
released.

## Dropped returned structs and Result/Option wrappers (seed, 2026-12-02)

The seed frees the outer block of a returned struct, and the box plus outer
payload block of a returned `Result<Struct, E>`/`Option<Struct>`, when the
caller drops it (`compiler/src/mir/lower/returned_struct_free.rs`). Trap: an
enum box is NOT private even when the callee builds it fresh. `rt_enum_new`
interns by payload (first 4096 keys), shares unit-payload singletons, and
registers every box. Never `rt_free` an enum box; use the fail-closed
`rt_enum_release_fresh` (C + Rust twin), which refuses shared or scoped boxes.
`descriptor_stat_snapshot_v1` went from 299 to 149 B/call. Record:
`doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md`.

## Fresh struct call-argument temporaries; RSS steps (seed, 2026-12-03)

`f(g(x))` with `g` fresh and `f` taking its site-J entry copy: the caller
frees the temporary after the call (`compute_entry_copy_params`,
`release_struct_arg_temps`). `relay(make(i))` x2M: live blocks 6.0M -> 2.0M,
577 -> 145 MB. Trap when measuring: native RSS is dominated by the `rt_alloc`
registries (x2 growth at 0.7 load), so it is a STEP function of live blocks
(steps near 2.9M / 5.9M / 11.7M). A correct free can leave RSS unchanged and
an unrelated one can halve it. Count live blocks with a malloc-interposing
shim and sweep the loop count before reading an RSS pair. Record: the
"Fresh call argument temporary" section of
`doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md`.

## In-place literals, lent entry copies, heap-`Err` results (seed, 2026-12-03)

Three per-call leaks closed in the seed: an inline struct-literal field is
built in place (no site-F copy, no leaked source block); a by-value struct
parameter passed only to copying parameters is freed on exit, with its
deep-copied inner blocks when every other mention is a scalar read; and
`Result<S, text>` results are released, the payload free gated on the `Ok`
variant. 2M-iteration probes: `make(i)` 2.0M live blocks -> 10 (145 -> 1 MB),
`drop_relay(make(i))` 6.0M -> 10 (577 -> 1 MB), text-`Err` `make_ok(i)` 8.0M
-> 20 (702 -> 1 MB). Still leaking: a named literal local bound in a loop, an
`Err` payload nobody else holds, blocks below the first inner level. Record:
"Inline literal built in place", "Entry copy lent to a copying parameter" and
"Heap `Err` payload" in
`doc/08_tracking/bug/native_struct_arg_per_call_leak_2026-12-01.md`.

Seed, 2026-12-04: a callee's `var x = m` of a by-value struct parameter frees
both the entry copy (#14205) and `x` (a confirmed `AggregateCopy` Let joins the
literal-local release, `StructReturnReleases::bind_locals`), and a parameter
whose only bare mention is that binding is a lendable entry-copy parameter, so
the caller's literal is freed too: `l_copy` 8.0M live blocks -> 10 (577 -> 1
MB). Trap: a lambda in the frame keeps everything (0 frees). Twin not ported.
Record: "Bound local freed, literal lent to a bound-then-dead parameter".

## Full-CLI MIR worker HIR load (2026-12-08)

A full-CLI MIR shard worker loads all 1,896 closure modules from the HIR
cache, interface-only. Before these fixes it grew 8.4 MiB per module and died
at 16 GiB before MIR. Two owners are fixed, and the run gets 25 % lower at
1,800 modules (16,267 -> 12,201 MiB):

- `hir_cache_entry_read_v1` reads scope-owned text. `rt_file_read_text`
  results are never freed.
- `hir_cache_load` shares decoded texts across entries through a table tied
  to the build session id.

Traps:

- The build session heap is ON by default. Code that refuses while a session
  is live silently never runs in a real compile.
- `rt_transient_heap_promote` adopts heap objects in place, so heap-profile
  stacks under `hc_dec_*` are the promoted projection, not leaked scratch.
- The phase sampler prints KiB, not MiB.
- Anything allocated while a scope is PAUSED and a session is live is
  session-owned and lives until session end: promote carriers built after a
  pause pin every page the scope frees. Free them after the promote
  (`rt_enum_box_free` frees an enum box, never its payload, and is allowed for
  session-owned boxes; `rt_enum_release_fresh` refuses that case). Example:
  `module_surface_root_carrier_free` in
  `src/compiler/20.hir/hir_lowering/module_surface_registry.spl`.
- Free a box's payload only after `rt_enum_box_free` returned exactly 1. With
  no session and a paused scope the C runtime interns the box and the free is
  refused (0); the box then outlives the loop and still points at its payload.
  The bootstrap weak stub returns 3, so test `== 1`, not `!= 0`.

Still open: symbol-table replicas (about 6 MiB per module) and
`struct_prescan` (+2.8 GiB). Record:
`doc/08_tracking/bug/hir_cache_entry_text_outlives_decode_scope_2026-12-08.md`.
