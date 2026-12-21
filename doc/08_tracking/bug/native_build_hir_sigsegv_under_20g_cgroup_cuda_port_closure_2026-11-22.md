# native-build worker SIGSEGVs at HIR 82/514 only under a 20 GiB cgroup (CUDA port closure)

- **Date:** 2026-11-22
- **Status:** fix-implemented-verification-pending (2026-11-26: root cause found in
  the Rust runtime's transient scope; fix + unit test implemented in 22fb17305f0 + 794d8c100d7 (unpushed), producer rebuild pending).
  The cgroup cap is not the cause; see "Root cause (2026-11-26)".
- **Severity:** P2. Blocks the end-to-end native link of the CUDA backend port
  closure, and with it the verification of `cuda_optimizer_surface_owner_2026_10_10`
  and `cuda_port_imported_method_surface_type_owner_2026_10_16`.
- **Found by:** lane `work/cuda-compiler-bugs`.

## Repro

- **Producer:** integ25 Stage 2 admitted native-build
  (`build/bootstrap-s2probe-integ25/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
  under the integ5 pinned-src tree), sha256
  `ef46f0d2ab4274c4550530851db407bf9bad7f21bfabd50f9b56e87e77fd58d6`.
- **Runtime:** sibling `stage2-runtime-authority`.
- **Host:** Linux aarch64 (NVIDIA GB10). Source base `release/1.0.0` `3c2e4556b6d`
  plus the owner-import removal.

```
SIMPLE_BOOTSTRAP=1 SIMPLE_NATIVE_GO_TO_END=1 SIMPLE_FILE_WORKERS=0 SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 \
  systemd-run --user --scope -q -p MemoryMax=20G -p MemorySwapMax=0 <stage2> native-build \
  --source src/compiler --source src/app --source src/lib --source src/plugins/backend_cuda \
  --source src/compositions/kernel_llvm_cranelift --source test/native/cuda_compiler_bugs/port_owner \
  --entry-closure --entry test/native/cuda_compiler_bugs/port_owner/main.spl \
  --runtime-path <stage2-runtime-authority> --cache-dir <fresh> --output <out>
```

## Observed

| cgroup / config | result | peak RSS (`/usr/bin/time -v`) |
|---|---|---|
| 20G, default threads (HIR worker pool sized to 1) | `native-build worker terminated with signal 11 (SIGSEGV)`, worker exit -139, build rc 117, at HIR 82/514 | 4.01 GB |
| 20G, `--threads 1` | same, HIR 82/514 | 4.01 GB |
| 20G, `SIMPLE_SHARD_TREE_MEMORY_BUDGET_KIB=8388608` (HIR in-process, `[shard] threads=0`) | same, HIR 82/514 | 4.01 GB |
| 8G, unchanged (control, run twice) | passes HIR 82; one run completed HIR 514/514 | n/a |

- Only the cgroup `memory.max` differs between the crashing and passing runs,
  and peak RSS is far below either cap. So this is a compiler crash that depends
  on the cgroup limit, not memory pressure.
- In the 20G runs the HIR module order diverges right after
  `lib.nogc_sync_mut.io.process_ops`: the next module is
  `compiler.mir_opt.perf_facts` instead of `lib.nogc_sync_mut.sffi.runtime`, and
  the crash follows.
- **Candidate:** code that sizes or orders work from `shard_cgroup_memory_max_kb()`
  (`src/app/cli/shard_mem_clamp.spl`) or reads the cgroup limit elsewhere. Not yet
  bisected.

## Crash artifact

Crash report file:
`/var/crash/_home_yoon_dev_simple-integ5-20261116_build_bootstrap_pinned-src_pinned-c1a10190b978_build_bootstrap-s2probe-integ25_stage3_aarch64-unknown-linux-gnu_stage2-admitted_simple.1000.crash`.
It was written by the 20G runs. Get a backtrace from it before it rotates.

## Root cause (2026-11-26, lane work/bug-cuda-segv-20261126)

Host aarch64 GB10. Producer unchanged (`ef46f0d2…`, Rust runtime linked in).
Source tree `847afe06a41` (the 2026-11-22 base plus the owner-import removal).

### The cap only selects the parse-shard count

| run | parse shards | frontend cache | result |
|---|---|---|---|
| 20G, default | 3 (`[shard] threads=3`) | warmed by shards, `hits=384` | HIR 82/514 `process_ops`: rc 1, "frontend registry promotion failed during retained HIR lowering" (same module, checked-failure form) |
| 20G, `SIMPLE_PARSE_SHARDING=0` | 0 | `hits=0` | HIR 514/514, MIR passed, reached native_compile |
| **8G**, frontend cache copied from the 20G run, `SIMPLE_HIR_CACHE=0` | 0 | `hits=514` | **SIGSEGV at HIR 82/514 (`process_ops`), worker -139, rc 117** |

At 20G the cap admits 3 parse shards. They fill the frontend parse cache, so the
HIR coordinator lowers modules from cache hits, and that changes the allocation
pattern. Under 8G there is one parse thread, so there are no shards and no warm
cache. Reproduce at any cap: copy a warm `default/frontend` into a fresh
`--cache-dir`, then set `SIMPLE_HIR_CACHE=0`.

### Backtrace (core from 2026-11-22 09:20, and again from the 8G repro 2026-11-26 17:18)

```
#0 compiler.frontend.join_point_attr_registry.join_point_attr_promote_transient_owner  (ldr x0,[x9,x6,lsl #3], x9=0x1)
#1 compiler.frontend.retained_parse_owners_v1.frontend_promote_parse_registry_owners_v1
#2 compiler.driver.driver_source_parse_support.driver_promote_frontend_registry_owners
#3 CompilerDriver.lower_retained_surface_module
#4 CompilerDriver.lower_and_check_retained_owner_impl
```

The loop is `for dirty_fn in join_point_attr_dirty_fn_names`. The global
(`.bss` 0x26bc5f9) points at a header whose memory now holds unrelated words:
`len` = 0x73e51231 and data pointer = 1.

### Who freed the header (gdb hardware watchpoints, ASLR on, 8G recipe)

`join_point_attr_promote_transient_owner` is the writer of the global. Its
`_join_point_attr_clear_dirty()` allocates a fresh `[]` while the per-module
scope is *paused*, so the header is meant to be persistent. 68 such headers
survived. The header from module 81 (`compiler.mir.intrinsics`) did not: that
module's own scope end freed it.

```
HDRW addr=0xeaadf540
#0 _int_free (p=0xeaadf530)
#2 simple_runtime::value::collections::free_transient_objects
#3 rt_transient_array_scope_end
#5 driver_end_transient_parse_scope
#6 driver_publish_reverse_reference_parse_scope_v1
#7 CompilerDriver.lower_retained_surface_module
```

`track_transient_heap` never records paused allocations. So the scope's object
list held a **stale entry**: some object tracked earlier in that scope was freed
mid-scope, and the allocator then gave its address to the paused-born header.
`free_transient_objects` frees by registry membership of the address, so it
freed the live persistent header. Module 82 then crashed iterating it.

Only `rt_array_free` removed a freed object from the scope/session lists
(`transient_untrack_freed`). Every other single-object free went through
`unregister_heap_ptr` / `unregister_heap_ptr_checked` without untracking:
`rt_string_free`, `rt_array_free_deep`, tuple/dict/object frees, and about 20
call sites.

Which free path supplies the address: a second gdb run logged every
`unregister_heap_ptr*` entry, with its caller, after the 55th header write.
Out of 123 paused-born headers, 12 landed on an address that had just been
freed. 10 of those frees came from `rt_string_free`, the untracked path; 2 came
from `rt_array_free`, which already untracks. That run was slowed by the
logging and did not crash, so it shows the reuse pattern, not the crashing
instance itself.

The C runtime lane does not have this hole. In `core_reclaim_tracked_object_locked`,
scope end compares each array, dict, enum, closure or boxed scalar against its own
`transient_scope_id`. Strings use flags instead: a string born while the scope is
paused carries either no flag (no live session) or `TRANSIENT|SESSION`, and
scope-end reclaim skips both.

### Fix

`src/compiler_rust/runtime/src/value/heap.rs` now calls the untrack hook from
both single-object registry erases. The hook is
`collections::transient_untrack_freed_addr`, the same address-keyed tombstoning
that `rt_array_free` already did. Scope-end and session-end batch frees use
`unregister_heap_ptrs_batch` with the slot already taken, so they are unaffected.

Rust unit test
`value::collections::transient_scope_stale_entry_tests::freed_string_address_reused_while_paused_survives_scope_end`:
red on base ("persistent string freed by scope end"), green with the fix.

### Verification pending

The crashing producer embeds the old runtime. This closes when a Stage 2
producer built with the fix runs the 8G warm-cache recipe above past HIR 82/514.

### Residual holes (not closed by this fix; tracked as `transient_scope_untrack_skipped_cross_thread_or_borrowed_2026-11-26`)

The untrack still does not run in three cases:

- a free on another thread, since the scope is thread-local;
- a free while this thread's scope slot is borrowed, because `try_borrow_mut` declines;
- raw `dealloc` that bypasses `unregister_heap_ptr*`.

Any of these can still leave a stale entry. Once an address is duplicated, the
scope index is marked ambiguous for the rest of that scope, and every untrack
in that scope becomes an O(n) scan. Before this fix only `rt_array_free` paid
that scan; now every free type does. The main source of duplicates (frees that
did not untrack) is gone, but the fallback cost is still there.

#### 2026-11-29 fix (`transient_scope_untrack_skipped_cross_thread_or_borrowed_2026-11-26`)

Closed all three residual holes in the Rust runtime (`src/compiler_rust/runtime/src/value/collections.rs`, `src/compiler_rust/runtime/src/value/objects.rs`):

1. **Cross-thread free**: Added a shared `ForeignUntrackInbox` registry (`ACTIVE_UNTRACK_INBOXES`) keyed per live `TransientHeapScope` / `SessionHeap` thread with atomic active-owner fast path (`ACTIVE_SCOPE_OR_SESSION_COUNT`). When `transient_untrack_freed` runs on a different thread (or while a thread's slot is borrowed), it posts `addr` into active foreign inboxes; `TransientHeapScope` and `SessionHeap` drain both thread-local pending queues and foreign inboxes before ownership queries, `adopt`, `track_transient_heap`, `rt_transient_array_scope_pause`, `rt_transient_array_scope_end`, and `rt_session_heap_end`.
2. **Borrowed slot (`try_borrow_mut` failure)**: Replaced no-op skip with thread-local pending-untrack queues (`PENDING_SCOPE_UNTRACK` / `PENDING_SESSION_UNTRACK` + `Cell<bool>` fast-path flags `HAS_PENDING_*`) drained before any read/adoption/release/end.
3. **Raw `dealloc` bypasses in `objects.rs`**: Guarded `rt_object_free`, `rt_closure_free`, `rt_unique_free`, `rt_shared_release`, `rt_weak_free`, and `rt_handle_free` with `unregister_heap_ptr_checked` before `std::alloc::dealloc`, which runs `transient_untrack_freed` and prevents double-free/dangling scope pointers. (Audited remaining `value/` raw dealloc sites: `channels.rs`, `async_gen.rs`, `dict.rs`, `contracts.rs` manage non-`HeapHeader` / `Vec` / `Box` / channel allocations.)

Verified with `cargo test -p simple-runtime --lib transient_scope -- --nocapture` (`20 passed; 0 failed; 3 ignored`) and `cargo test -p simple-runtime --lib bsm -- --nocapture` (`15 passed; 0 failed; 0 ignored`), covering 6 new tests in `value::collections::transient_scope_stale_entry_tests`:
- `cross_thread_free_address_reused_while_paused_survives_scope_end`
- `cross_thread_free_address_reused_survives_session_end`
- `borrowed_scope_slot_free_address_reused_while_paused_survives_scope_end`
- `borrowed_session_slot_free_no_longer_owns_freed_object`
- `object_free_unregisters_and_untracks_from_scope`
- `closure_free_unregisters_and_untracks_from_scope`

## Addendum 2026-12-08 (lane goal-a2-v6)

- Confirmed `super::collections::transient_untrack_freed_addr` present in `src/compiler_rust/runtime/src/value/heap.rs:576,611,648` alongside cross-thread/borrowed-slot/raw-dealloc fixes in `collections.rs` and `objects.rs`.
- Status remains `fix-implemented-verification-pending` (`wait-verify`): requires Stage 2 producer rebuild embedding the updated Rust runtime and running the 8G warm-cache CUDA port closure `native-build` past HIR 82/514.

## Addendum 2026-12-19 (Wave C-CUDA)

- Confirmed `STAGE2_PURE` (`7c97737256b962fc0e5e8c42617ee28e0b48456534c12283ee7a1e84fa700323`) embeds `simple_runtime::value::collections::transient_untrack_freed_addr` (verified via binary `strings` and pinned `src/compiler_rust/runtime/src/value/heap.rs:596,631,673`) and completed uncapped 397-module `test/native/cuda_compiler_bugs/port_owner/main.spl` `native-build` + run with zero SIGSEGVs (`COLD_PORT_OWNER_MATCH_OK`).
- Attempted `MemoryMax=20G` with `SIMPLE_HIR_CACHE=0`, which exited immediately because the per-file worker pool refuses `SIMPLE_HIR_CACHE=0` (`HIR sharding is disabled by SIMPLE_HIR_CACHE=0`).
- Status remains `fix-implemented-verification-pending` (`verification_pending`) because the exact 8G/20G warm-frontend-cache whole-program recipe was not re-executed.

## Addendum 2026-12-21 (Lane T3, `linux_aarch64` `thor`, base `7bf91b58f28c0db48d56e0d9598718690489e36b`)

- **Rust runtime unit tests (`simple-runtime`):**
  - `CARGO_TARGET_DIR=/tmp/cargo-t3-target cargo test --jobs 4 --manifest-path src/compiler_rust/Cargo.toml -p simple-runtime --lib transient -- --test-threads=1`: **35 passed, 0 failed, 3 ignored** (0.12s), including `freed_string_address_reused_while_paused_survives_scope_end`, cross-thread, borrowed-slot, and object/closure untrack tests.
  - Default multi-threaded run hit a shared-state race in `string_free_contract_tests::transient_concat_chain_reclaims_each_result` (`left: 3, right: 4`) plus 4 cascading `PoisonError`s; all 9 `transient_scope_stale_entry_tests` passed in both parallel and single-threaded runs.
  - Verified all three single-object erase paths in `src/compiler_rust/runtime/src/value/heap.rs:596,631,673` invoke `super::collections::transient_untrack_freed_addr(ptr as usize);`.
- **Simple specs on seed interpreter (`/home/yoon/dev/simple/bin/local/simple`, sha256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`, `MC/DC absent`):**
  - Added `test/01_unit/runtime/transient_untrack_freed_addr_prevention_spec.spl`: **3 passed, 0 failed** (700ms).
  - Existing `test/01_unit/compiler/bootstrap/frontend_registry_transient_owner_spec.spl`: **2 passed, 0 failed** (818ms).
- **`port_owner` under `systemd-run --user --scope -p MemoryMax=20G -p MemorySwapMax=0` using `/home/yoon/dev/simple/bin/simple` (`release/aarch64-unknown-linux-gnu/simple-runtime`, sha256 `ffd2e43618884402d13a46895a3d9c4369015f5a6ecba1900bdc92e72235f857`):**
  - Note: this binary links the **C runtime** (`core_reclaim_tracked_object_locked`), not the Rust runtime (`transient_untrack_freed_addr` absent).
  - **Phase 1 (default per-file worker pool):** `P1_RC=0`, `completed_workers=1 failed_workers=0 failed_modules=0 unfinished=0`, `0 reused / 396 rebuilt / link=relinked`, `tree budget=20971520 kB (cgroup memory.max 20971520 kB)`, measured worker peak commit `57336728 kB`. Resulting binary ran with `RUN_RC=0`, stdout `cuda port desc name=cuda` (exact match to `expected_output.txt`).
  - **Phase 2 (warm `default/frontend` copied from Phase 1 into fresh `--cache-dir`, `SIMPLE_FILE_WORKERS=0 SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 SIMPLE_HIR_CACHE=0`):** `[frontend-cache] hits=319 misses=77 parses=123`, `[hir-cache] disabled reason=off`, `phase=hir` complete (`498.5s`, passed `lib.nogc_sync_mut.io.process_ops`), `phase=mir` `396/396` (`1468.0s`), `phase=native_compile` `396/396` (`2656.8s`), `364` `[llvm-tools] llc-object` emissions, **0 SIGSEGVs**; exited `P2_RC=143` (`Terminated`, SIGTERM at 50m25s wall clock during final link/cleanup).
- **Status remains `verification_pending` per §9:** `bin/simple` embeds the unaffected C runtime (not the fixed Rust runtime), and Phase 2 exited `143` rather than `0`. Closing requires running the warm-frontend-cache `SIMPLE_HIR_CACHE=0` `port_owner` recipe to exit `0` on a Rust-runtime Stage 2 producer embedding `transient_untrack_freed_addr`.
