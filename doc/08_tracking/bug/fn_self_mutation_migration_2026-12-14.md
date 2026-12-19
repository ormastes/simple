# fn_self_mutation_migration_2026-12-14 — plain-`fn` self mutation migration (census)

**Severity:** P2 · **Ruling:** Fable, 2026-12-14
Status: OPEN (P2) — 2026-12-19 w2b-reconcile: moved from blocked (no missing physical HW)
**Plan:** `doc/03_plan/language/memory_safety/fn_self_mutation_migration_plan_2026-12-14.md`
**Todos:** 1458 (src/lib + src/os stores), 1451 (mutator calls), 1452 (legacy
`src/compiler_rust/lib/std`), 1453 (lenient-exemption flip, both lanes, one PR),
1454 (seed redeploy), 1455 (remaining src/compiler sites + Stage 2 verification),
1456 (class stores: warn, migrate, later flip), 1457 (mutator precision on class fields)

## Ruling

A struct `fn` method's receiver is a value copy
(`doc/07_guide/quick_reference/syntax_quick_reference.md:1828-1838`); mutators
must be `me`. A direct `self.f = v` / `self.f[i] = v` in a plain `fn` is refused
by the strict seed (E1052, `src/compiler_rust/compiler/src/hir/lower/memory_check.rs`
`check_self_mutation_in_fn_method`), but the native/run lanes set
`lenient_types` (`pipeline/native_project/compiler.rs:830`,
`pipeline/execution.rs:1221`) and skip it (`memory_check.rs:327`), so the lanes
diverge. A mutator call on a self field in a plain `fn` mutates only the local
copy and is invisible to E1052. E1052 itself has no struct/class test
(`has_self && !is_me_method`). Class ruling (Fable, 2026-12-14): a class `fn`
store is visible but breaches the "`fn` is non-mutating" contract; no permanent
exemption, but the struct flip is not gated on the 1117 class sites — E1052
gets a receiver-kind test and flips for structs first (todo 1453); classes get
warn-level `W-FN-SELF-CLASS-STORE`, a mechanical `me` migration and a later
flip (todo 1456). `W-FN-SELF-MUTATOR` precision on class-typed fields: todo 1457.

Measured on the seed (2026-12-14): `BackendOptions.jit().with_coverage(true)`
mutated the RECEIVER binding (the builder wrote through `self`), pinned red by
`test/01_unit/compiler/backend/backend_options_builder_value_spec.spl` before
the rewrite.

## Diagnostic

`W-FN-SELF-STORE` / `W-FN-SELF-MUTATOR` (rule `fn_self_mutation`, warn),
`src/compiler/35.semantics/lint/fn_self_mutation.spl`, wired into `simple lint`
only (not the compile path); spec `test/01_unit/compiler/lint/fn_self_mutation_spec.spl`.
Repo census driver: `src/app/fn_self_lint/fn_self_scan.spl`.

## Authoritative census (2026-12-14, release/1.0.0 + this branch)

Two runs on the seed (`bin/local/simple`), because the legacy tree reuses
type names (indexing it with the live tree dropped 93 legacy stores to
struct/class name collisions):

```
fn_self_scan.spl -- --list --root=src/lib --root=src/os --root=src/compiler   # 15,027 files
fn_self_scan.spl -- --list --root=src/compiler_rust/lib/std                   # 726 files
```

| root | STORE (struct) | MUTATOR (struct) | files | class plain-fn stores (E1052 flip scope) |
|---|---|---|---|---|
| src/lib | 50 | 19 | 14 | 343 |
| src/os | 47 | 21 | 12 | 130 |
| src/compiler (after this branch) | 32 | 4 | 2 | 47 |
| src/compiler_rust/lib/std (legacy) | 247 | 47 | 57 | 597 |
| **total** | **376** | **91** | **85** | **1117** |

Unresolved kinds: an `impl X` whose name is declared both `struct` and `class`
is resolved by the declaration in its own directory; still skipped: 19 impl
blocks (live roots), 7 (legacy).

Differential against the earlier line-anchored awk census
(`~/.claude/handover/sub4-20261213/fnself_census/`, 272 sites): 42 awk sites
are not reported here, all explained — 7 migrated compiler sites, functional
forms (`X(f: self.f.push(..))`, `Ok(T(f: self.f.push(..)))`), a docstring
example (`core/dsl.spl:362`), an `impl Trait for X` the awk attributed to the
trait (`fb_backend.spl`, `FramebufferBackend` is a class), and bound results of
non-element mutators (`val prev = self._map.insert(..)`). The awk missed
impl-in-another-file blocks (e.g. `ModuleResolver`, 32 stores), multi-line
stores, and header-continuation methods.

The 7 compiler sites it named are migrated by this branch (six
`BackendOptions.with_*` builders -> copy-and-return; `ModuleLoader.begin_bound_execution_v3`
/ `associate_final_unpin_v3` and their `moduleloader_*` wrappers -> `me`).

## Per-file counts

```
4 W-FN-SELF-MUTATOR src/compiler/10.frontend/core/lexer_struct.spl
32 W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl
4 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/examples/ui_counter_app.spl
1 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/examples/ui_todo_app.spl
3 W-FN-SELF-STORE src/compiler_rust/lib/std/examples/ui_todo_app.spl
3 W-FN-SELF-STORE src/compiler_rust/lib/std/examples/vulkan_gui_demo.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/bare/async/executor.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/bare/async/waker.spl
1 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/cli/file.spl
4 W-FN-SELF-STORE src/compiler_rust/lib/std/src/cli/file.spl
1 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/cli/parser.spl
1 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/cli/types.spl
4 W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/actors.spl
2 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/concurrency/channels.spl
6 W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/channels.spl
5 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array_ops.spl
7 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array.spl
4 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/collections.spl
5 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/context.spl
9 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/dsl.spl
3 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/iter.spl
32 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl
3 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/core/list.spl
10 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/arena.spl
1 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/core_nogc/arena.spl
1 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/core_nogc/bump.spl
6 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/bump.spl
11 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl
22 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc_immut/static_string.spl
2 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc_immut/static_vec.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/small_vec.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/set.spl
8 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/string_ops.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/string_traits.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/traits.spl
2 W-FN-SELF-STORE src/compiler_rust/lib/std/src/file/async_handle.spl
4 W-FN-SELF-STORE src/compiler_rust/lib/std/src/file/mmap.spl
12 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl
5 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/buf.spl
13 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/ops.spl
2 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/term.spl
2 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/fs_sffi.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/progress_style.spl
2 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/spinner.spl
2 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/io/styled_string.spl
10 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/style.spl
4 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/ftp.spl
8 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/http.spl
9 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/net/http.spl
5 W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/sync_nogc_mut/io/fs/file.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/alloc.spl
1 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/infra/atomic.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/concurrent.spl
4 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/infra/concurrent.spl
5 W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/hash.spl
3 W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/parallel.spl
5 W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/synchronization.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/mcp/mcp_binary.spl
1 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/mcp_context.spl
1 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/mcp_extended.spl
2 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/multi_lang/rust_mcp.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/mcp/tooling.spl
8 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/tooling.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/net/udp.spl
6 W-FN-SELF-STORE src/compiler_rust/lib/std/src/sdn/handler.spl
1 W-FN-SELF-STORE src/compiler_rust/lib/std/src/spec/arch.spl
4 W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/spec/arch.spl
1 W-FN-SELF-STORE src/lib/common/game/progress.spl
1 W-FN-SELF-STORE src/lib/core/iterator.spl
1 W-FN-SELF-STORE src/lib/hardware/riscv_common/memory.spl
5 W-FN-SELF-STORE src/lib/hardware/riscv_common/platform.spl
3 W-FN-SELF-STORE src/lib/hardware/riscv_common/registers.spl
2 W-FN-SELF-STORE src/lib/nogc_async_mut/async_embedded.spl
16 W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl
2 W-FN-SELF-STORE src/lib/nogc_async_mut/async/runtime.spl
3 W-FN-SELF-STORE src/lib/nogc_async_mut/db_atomic.spl
18 W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl
2 W-FN-SELF-MUTATOR src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl
1 W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/memory.spl
5 W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/platform.spl
3 W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/registers.spl
3 W-FN-SELF-STORE src/lib/nogc_sync_mut/db_atomic.spl
1 W-FN-SELF-MUTATOR src/lib/nogc_sync_mut/driver/registry.spl
2 W-FN-SELF-STORE src/lib/nogc_sync_mut/driver/registry.spl
3 W-FN-SELF-MUTATOR src/os/apps/hello_world/ecs/world.spl
2 W-FN-SELF-STORE src/os/apps/shell/shell_async.spl
3 W-FN-SELF-STORE src/os/drivers/nvme/nvme_async.spl
6 W-FN-SELF-STORE src/os/drivers/virtio/virtio_net_async.spl
1 W-FN-SELF-STORE src/os/drivers/virtio/_VirtioNet/driver_operations.spl
5 W-FN-SELF-MUTATOR src/os/kernel/replay/checkpoint/checkpoint_types.spl
1 W-FN-SELF-MUTATOR src/os/services/nvfs/core/dedup.spl
4 W-FN-SELF-STORE src/os/services/nvfs/core/dedup.spl
4 W-FN-SELF-MUTATOR src/os/services/nvfs/core/ns_tree.spl
4 W-FN-SELF-STORE src/os/services/nvfs/core/ns_tree.spl
10 W-FN-SELF-STORE src/os/services/nvfs/core/reflink.spl
3 W-FN-SELF-MUTATOR src/os/services/nvfs/core/reflink.spl
4 W-FN-SELF-STORE src/os/services/nvfs/driver/fs_driver_impl.spl
2 W-FN-SELF-MUTATOR src/os/services/nvfs/posix/fd_table.spl
5 W-FN-SELF-STORE src/os/services/nvfs/posix/fd_table.spl
3 W-FN-SELF-MUTATOR src/os/services/nvfs/posix/fs_driver_impl.spl
8 W-FN-SELF-STORE src/os/services/nvfs/posix/fs_driver_impl.spl
```

## Site list

```
W-FN-SELF-STORE src/lib/common/game/progress.spl:184 Pickup.claim self.tx.violation
W-FN-SELF-STORE src/lib/core/iterator.spl:29 ArraySliceIter.next self.index
W-FN-SELF-STORE src/lib/hardware/riscv_common/memory.spl:78 FlatMemory.write_byte self.data[off]
W-FN-SELF-STORE src/lib/hardware/riscv_common/platform.spl:125 DualArchStatus.mark_rv32 self.rv32_ready
W-FN-SELF-STORE src/lib/hardware/riscv_common/platform.spl:126 DualArchStatus.mark_rv32 self.rv32_platform
W-FN-SELF-STORE src/lib/hardware/riscv_common/platform.spl:130 DualArchStatus.mark_rv64 self.rv64_ready
W-FN-SELF-STORE src/lib/hardware/riscv_common/platform.spl:131 DualArchStatus.mark_rv64 self.rv64_platform
W-FN-SELF-STORE src/lib/hardware/riscv_common/platform.spl:135 DualArchStatus.add_note self.notes
W-FN-SELF-STORE src/lib/hardware/riscv_common/registers.spl:130 RegisterFile.write self.regs[index]
W-FN-SELF-STORE src/lib/hardware/riscv_common/registers.spl:138 RegisterFile.write_pc self.pc
W-FN-SELF-STORE src/lib/hardware/riscv_common/registers.spl:142 RegisterFile.advance_pc self.pc
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:107 Runtime.spawn self.tasks.insert
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:108 Runtime.spawn self.in_queue.insert
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:109 Runtime.spawn self.ready_queue.push
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:120 Runtime._drain_wakers self.in_queue.insert
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:121 Runtime._drain_wakers self.ready_queue.push
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:139 Runtime.spawn_sleep self.tasks.insert
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:141 Runtime.spawn_sleep self.timers.push
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:159 Runtime._fire_due_timers self.tasks.insert
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:161 Runtime._fire_due_timers self.in_queue.insert
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:162 Runtime._fire_due_timers self.ready_queue.push
W-FN-SELF-STORE src/lib/nogc_async_mut/async/runtime.spl:165 Runtime._fire_due_timers self.timers
W-FN-SELF-STORE src/lib/nogc_async_mut/async/runtime.spl:208 Runtime.run_once self.ready_queue
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:209 Runtime.run_once self.in_queue.remove
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:228 Runtime.run_once self.completed.insert
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:229 Runtime.run_once self.tasks.remove
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:253 Runtime.block_on self.awaited.insert
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:260 Runtime.block_on self.completed.remove
W-FN-SELF-MUTATOR src/lib/nogc_async_mut/async/runtime.spl:261 Runtime.block_on self.awaited.remove
W-FN-SELF-STORE src/lib/nogc_async_mut/async_embedded.spl:201 EmbeddedJoinSet.try_join_next self.completed_mask
W-FN-SELF-STORE src/lib/nogc_async_mut/async_embedded.spl:281 EmbeddedFuturesUnordered.try_next self.active_mask
W-FN-SELF-STORE src/lib/nogc_async_mut/db_atomic.spl:413 AtomicTable.reload self.columns
W-FN-SELF-STORE src/lib/nogc_async_mut/db_atomic.spl:414 AtomicTable.reload self.rows
W-FN-SELF-STORE src/lib/nogc_async_mut/db_atomic.spl:415 AtomicTable.reload self.dirty
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:199 FreeListAllocator.init self.free_list
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:200 FreeListAllocator.init self.allocated
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:201 FreeListAllocator.init self.num_blocks
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:250 FreeListAllocator.alloc self.num_blocks
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:263 FreeListAllocator.alloc self.free_list
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:265 FreeListAllocator.alloc self.allocated
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:285 FreeListAllocator.dealloc self.allocated
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:295 FreeListAllocator.dealloc self.num_blocks
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:313 FreeListAllocator.coalesce_with_prev self.num_blocks
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:410 FixedBlockAllocator.init self.free_list
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:411 FixedBlockAllocator.init self.allocated
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:427 FixedBlockAllocator.init self.free_list
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:428 FixedBlockAllocator.init self.allocated
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:440 FixedBlockAllocator.alloc self.free_list
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:441 FixedBlockAllocator.alloc self.allocated
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:449 FixedBlockAllocator.dealloc self.free_list
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:450 FixedBlockAllocator.dealloc self.allocated
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:488 MultiPoolAllocator.init self.sizes
W-FN-SELF-MUTATOR src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:496 MultiPoolAllocator.init self.pools.push
W-FN-SELF-MUTATOR src/lib/nogc_async_mut_noalloc/baremetal/allocator.spl:500 MultiPoolAllocator.init self.counts.push
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/memory.spl:78 FlatMemory.write_byte self.data[off]
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/platform.spl:125 DualArchStatus.mark_rv32 self.rv32_ready
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/platform.spl:126 DualArchStatus.mark_rv32 self.rv32_platform
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/platform.spl:130 DualArchStatus.mark_rv64 self.rv64_ready
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/platform.spl:131 DualArchStatus.mark_rv64 self.rv64_platform
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/platform.spl:135 DualArchStatus.add_note self.notes
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/registers.spl:130 RegisterFile.write self.regs[index]
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/registers.spl:138 RegisterFile.write_pc self.pc
W-FN-SELF-STORE src/lib/nogc_async_mut_noalloc/baremetal/riscv_common/registers.spl:142 RegisterFile.advance_pc self.pc
W-FN-SELF-STORE src/lib/nogc_sync_mut/db_atomic.spl:406 AtomicTable.reload self.columns
W-FN-SELF-STORE src/lib/nogc_sync_mut/db_atomic.spl:407 AtomicTable.reload self.rows
W-FN-SELF-STORE src/lib/nogc_sync_mut/db_atomic.spl:408 AtomicTable.reload self.dirty
W-FN-SELF-MUTATOR src/lib/nogc_sync_mut/driver/registry.spl:49 DriverRegistry.register self.entries.append
W-FN-SELF-STORE src/lib/nogc_sync_mut/driver/registry.spl:71 DriverRegistry.init_all self.entries[i]
W-FN-SELF-STORE src/lib/nogc_sync_mut/driver/registry.spl:79 DriverRegistry.init_all self.entries[i]
W-FN-SELF-MUTATOR src/os/apps/hello_world/ecs/world.spl:29 HelloWorldWorld.spawn_greeting self.greetings.insert
W-FN-SELF-MUTATOR src/os/apps/hello_world/ecs/world.spl:30 HelloWorldWorld.spawn_greeting self.versions.insert
W-FN-SELF-MUTATOR src/os/apps/hello_world/ecs/world.spl:37 HelloWorldWorld.spawn_sys_info self.sys_infos.insert
W-FN-SELF-STORE src/os/apps/shell/shell_async.spl:60 CommandFuture.poll self.completed
W-FN-SELF-STORE src/os/apps/shell/shell_async.spl:61 CommandFuture.poll self.exit_code
W-FN-SELF-STORE src/os/drivers/nvme/nvme_async.spl:73 NvmeAsyncCompletion.poll self.completed
W-FN-SELF-STORE src/os/drivers/nvme/nvme_async.spl:74 NvmeAsyncCompletion.poll self.status
W-FN-SELF-STORE src/os/drivers/nvme/nvme_async.spl:76 NvmeAsyncCompletion.poll self.queue
W-FN-SELF-STORE src/os/drivers/virtio/_VirtioNet/driver_operations.spl:344 VirtioNetDriver.wait_for_tx_completion self.tx_last_used
W-FN-SELF-STORE src/os/drivers/virtio/virtio_net_async.spl:69 VirtioNetRecvFuture.poll self.rx_last_used
W-FN-SELF-STORE src/os/drivers/virtio/virtio_net_async.spl:88 VirtioNetRecvFuture.poll self.completed
W-FN-SELF-STORE src/os/drivers/virtio/virtio_net_async.spl:89 VirtioNetRecvFuture.poll self.frame_data
W-FN-SELF-STORE src/os/drivers/virtio/virtio_net_async.spl:167 VirtioNetSendFuture.poll self.submitted
W-FN-SELF-STORE src/os/drivers/virtio/virtio_net_async.spl:176 VirtioNetSendFuture.poll self.tx_last_used
W-FN-SELF-STORE src/os/drivers/virtio/virtio_net_async.spl:177 VirtioNetSendFuture.poll self.completed
W-FN-SELF-MUTATOR src/os/kernel/replay/checkpoint/checkpoint_types.spl:102 ProcessSnapshot.add_register self.register_names.push
W-FN-SELF-MUTATOR src/os/kernel/replay/checkpoint/checkpoint_types.spl:103 ProcessSnapshot.add_register self.register_values.push
W-FN-SELF-MUTATOR src/os/kernel/replay/checkpoint/checkpoint_types.spl:106 ProcessSnapshot.add_page self.memory_pages.push
W-FN-SELF-MUTATOR src/os/kernel/replay/checkpoint/checkpoint_types.spl:109 ProcessSnapshot.add_fd self.fd_table.push
W-FN-SELF-MUTATOR src/os/kernel/replay/checkpoint/checkpoint_types.spl:188 ContainerCheckpoint.add_process self.processes.push
W-FN-SELF-MUTATOR src/os/services/nvfs/core/dedup.spl:157 DedupTable.dedup_insert self.entries.push
W-FN-SELF-STORE src/os/services/nvfs/core/dedup.spl:172 DedupTable.dedup_insert_or_bump self.entries[idx]
W-FN-SELF-STORE src/os/services/nvfs/core/dedup.spl:196 DedupTable.dedup_release self.entries[idx]
W-FN-SELF-STORE src/os/services/nvfs/core/dedup.spl:202 DedupTable.dedup_release self.entries
W-FN-SELF-STORE src/os/services/nvfs/core/dedup.spl:205 DedupTable.dedup_release self.entries[idx]
W-FN-SELF-STORE src/os/services/nvfs/core/ns_tree.spl:125 Namespace._alloc_ino self.next_ino
W-FN-SELF-MUTATOR src/os/services/nvfs/core/ns_tree.spl:129 Namespace._insert_inode self.inodes.push
W-FN-SELF-STORE src/os/services/nvfs/core/ns_tree.spl:137 Namespace._remove_inode self.inodes[idx]
W-FN-SELF-STORE src/os/services/nvfs/core/ns_tree.spl:143 Namespace._remove_inode self.inodes
W-FN-SELF-MUTATOR src/os/services/nvfs/core/ns_tree.spl:174 Namespace._dir_insert self.dirs.push
W-FN-SELF-MUTATOR src/os/services/nvfs/core/ns_tree.spl:176 Namespace._dir_insert self.dirs[idx].entries.push
W-FN-SELF-STORE src/os/services/nvfs/core/ns_tree.spl:189 Namespace._dir_remove self.dirs[idx]
W-FN-SELF-MUTATOR src/os/services/nvfs/core/ns_tree.spl:203 Namespace._ensure_dir_node self.dirs.push
W-FN-SELF-MUTATOR src/os/services/nvfs/core/reflink.spl:76 ReflinkTable.bump self.refs.push
W-FN-SELF-STORE src/os/services/nvfs/core/reflink.spl:80 ReflinkTable.bump self.refs[idx]
W-FN-SELF-STORE src/os/services/nvfs/core/reflink.spl:101 ReflinkTable.drop self.refs[idx]
W-FN-SELF-STORE src/os/services/nvfs/core/reflink.spl:107 ReflinkTable.drop self.refs
W-FN-SELF-STORE src/os/services/nvfs/core/reflink.spl:110 ReflinkTable.drop self.refs[idx]
W-FN-SELF-STORE src/os/services/nvfs/core/reflink.spl:125 ReflinkTable.replace_arena self.refs[old_idx]
W-FN-SELF-STORE src/os/services/nvfs/core/reflink.spl:131 ReflinkTable.replace_arena self.refs
W-FN-SELF-MUTATOR src/os/services/nvfs/core/reflink.spl:133 ReflinkTable.replace_arena self.refs.push
W-FN-SELF-MUTATOR src/os/services/nvfs/core/reflink.spl:221 DedupRefcountTable.bump self.refs.push
W-FN-SELF-STORE src/os/services/nvfs/core/reflink.spl:225 DedupRefcountTable.bump self.refs[idx]
W-FN-SELF-STORE src/os/services/nvfs/core/reflink.spl:240 DedupRefcountTable.dec self.refs[idx]
W-FN-SELF-STORE src/os/services/nvfs/core/reflink.spl:246 DedupRefcountTable.dec self.refs
W-FN-SELF-STORE src/os/services/nvfs/core/reflink.spl:249 DedupRefcountTable.dec self.refs[idx]
W-FN-SELF-STORE src/os/services/nvfs/driver/fs_driver_impl.spl:182 NvfsDriver.mount self.mounted
W-FN-SELF-STORE src/os/services/nvfs/driver/fs_driver_impl.spl:183 NvfsDriver.mount self.read_only
W-FN-SELF-STORE src/os/services/nvfs/driver/fs_driver_impl.spl:190 NvfsDriver.unmount self.mounted
W-FN-SELF-STORE src/os/services/nvfs/driver/fs_driver_impl.spl:195 NvfsDriver.remount self.read_only
W-FN-SELF-STORE src/os/services/nvfs/posix/fd_table.spl:72 FdTable.open self.free_slots
W-FN-SELF-STORE src/os/services/nvfs/posix/fd_table.spl:73 FdTable.open self.entries[idx as i64]
W-FN-SELF-MUTATOR src/os/services/nvfs/posix/fd_table.spl:76 FdTable.open self.entries.push
W-FN-SELF-STORE src/os/services/nvfs/posix/fd_table.spl:112 FdTable.dup self.entries[idx]
W-FN-SELF-STORE src/os/services/nvfs/posix/fd_table.spl:135 FdTable.close self.entries[idx]
W-FN-SELF-MUTATOR src/os/services/nvfs/posix/fd_table.spl:137 FdTable.close self.free_slots.push
W-FN-SELF-STORE src/os/services/nvfs/posix/fd_table.spl:153 FdTable.mark_dead self.entries[idx]
W-FN-SELF-STORE src/os/services/nvfs/posix/fs_driver_impl.spl:71 NvfsPosixDriver._remove_name self.names[idx]
W-FN-SELF-STORE src/os/services/nvfs/posix/fs_driver_impl.spl:77 NvfsPosixDriver._remove_name self.names
W-FN-SELF-STORE src/os/services/nvfs/posix/fs_driver_impl.spl:88 NvfsPosixDriver.mount self.mounted
W-FN-SELF-STORE src/os/services/nvfs/posix/fs_driver_impl.spl:89 NvfsPosixDriver.mount self.read_only
W-FN-SELF-STORE src/os/services/nvfs/posix/fs_driver_impl.spl:93 NvfsPosixDriver.unmount self.mounted
W-FN-SELF-STORE src/os/services/nvfs/posix/fs_driver_impl.spl:97 NvfsPosixDriver.remount self.read_only
W-FN-SELF-MUTATOR src/os/services/nvfs/posix/fs_driver_impl.spl:125 NvfsPosixDriver.open self.names.push
W-FN-SELF-MUTATOR src/os/services/nvfs/posix/fs_driver_impl.spl:374 NvfsPosixDriver.rename self.names.push
W-FN-SELF-MUTATOR src/os/services/nvfs/posix/fs_driver_impl.spl:403 NvfsPosixDriver.link self.names.push
W-FN-SELF-STORE src/os/services/nvfs/posix/fs_driver_impl.spl:452 NvfsPosixDriver._publish_arena self.fd_table.entries[fd_idx]
W-FN-SELF-STORE src/os/services/nvfs/posix/fs_driver_impl.spl:466 NvfsPosixDriver._publish_arena self.names[i]
W-FN-SELF-MUTATOR src/compiler/10.frontend/core/lexer_struct.spl:631 CoreLexer.char_slice self.slice_parts.clear
W-FN-SELF-MUTATOR src/compiler/10.frontend/core/lexer_struct.spl:634 CoreLexer.char_slice self.slice_parts.push
W-FN-SELF-MUTATOR src/compiler/10.frontend/core/lexer_struct.spl:641 CoreLexer.char_slice self.slice_parts.clear
W-FN-SELF-MUTATOR src/compiler/10.frontend/core/lexer_struct.spl:644 CoreLexer.char_slice self.slice_parts.push
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:33 ModuleResolver.resolve self.resolve_count
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:42 ModuleResolver.resolve self.cache_hit_count
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:61 ModuleResolver.resolve self.resolution_cache[cache_key]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:73 ModuleResolver.resolve self.resolution_cache[cache_key]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:90 ModuleResolver.resolve self.resolution_cache[cache_key]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:111 ModuleResolver.resolve self.resolution_cache[cache_key]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:150 ModuleResolver.resolve self.resolution_cache[cache_key]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:164 ModuleResolver.resolve self.resolution_cache[cache_key]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:176 ModuleResolver.resolve self.resolution_cache[cache_key]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:190 ModuleResolver.resolve self.resolution_cache[cache_key]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:196 ModuleResolver.resolve self.resolution_cache[cache_key]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:203 ModuleResolver.cached_dir_list self.dir_list_call_count
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:205 ModuleResolver.cached_dir_list self.dir_cache[dir_path]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:278 ModuleResolver.tiers_for_import_v1 self.tier_import_query_cache_v1[cache_key]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:280 ModuleResolver.tiers_for_import_v1 self.tier_multiplicity[dotted]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:285 ModuleResolver.clear_cache self.resolution_cache
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:286 ModuleResolver.clear_cache self.dir_cache
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:287 ModuleResolver.clear_cache self.tier_map_built
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:288 ModuleResolver.clear_cache self.tier_multiplicity
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:289 ModuleResolver.clear_cache self.tier_import_query_cache_v1
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:290 ModuleResolver.clear_cache self.tier_warned
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:291 ModuleResolver.clear_cache self.tier_warn_count
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:292 ModuleResolver.clear_cache self.tier_warn_mode_cache
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:294 ModuleResolver.clear_cache self.resolve_count
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:295 ModuleResolver.clear_cache self.cache_hit_count
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:296 ModuleResolver.clear_cache self.dir_list_call_count
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:343 ModuleResolver.tier_warn_mode self.tier_warn_mode_cache
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:356 ModuleResolver.record_tier_module self.tier_multiplicity[dotted]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:358 ModuleResolver.record_tier_module self.tier_multiplicity[dotted]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:395 ModuleResolver.build_tier_multiplicity self.tier_map_built
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:438 ModuleResolver.maybe_warn_tier_ambiguity self.tier_warned[warning_key]
W-FN-SELF-STORE src/compiler/99.loader/module_resolver/resolution.spl:439 ModuleResolver.maybe_warn_tier_ambiguity self.tier_warn_count
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/examples/ui_counter_app.spl:39 CounterState.increment self.count.set
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/examples/ui_counter_app.spl:44 CounterState.decrement self.count.set
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/examples/ui_counter_app.spl:47 CounterState.reset self.count.set
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/examples/ui_counter_app.spl:50 CounterState.set_step self.step.set
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/examples/ui_todo_app.spl:53 TodoAppState.add_todo self.todos.push
W-FN-SELF-STORE src/compiler_rust/lib/std/examples/ui_todo_app.spl:54 TodoAppState.add_todo self.next_id
W-FN-SELF-STORE src/compiler_rust/lib/std/examples/ui_todo_app.spl:55 TodoAppState.add_todo self.input_text
W-FN-SELF-STORE src/compiler_rust/lib/std/examples/ui_todo_app.spl:67 TodoAppState.remove_todo self.todos
W-FN-SELF-STORE src/compiler_rust/lib/std/examples/vulkan_gui_demo.spl:92 CounterApp.increment self.count
W-FN-SELF-STORE src/compiler_rust/lib/std/examples/vulkan_gui_demo.spl:95 CounterApp.decrement self.count
W-FN-SELF-STORE src/compiler_rust/lib/std/examples/vulkan_gui_demo.spl:98 CounterApp.reset self.count
W-FN-SELF-STORE src/compiler_rust/lib/std/src/bare/async/executor.spl:29 SimpleTask.poll self.state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/bare/async/waker.spl:132 YieldNow.poll self.yielded
W-FN-SELF-STORE src/compiler_rust/lib/std/src/cli/file.spl:191 FileValidator.require_exists self.must_exist
W-FN-SELF-STORE src/compiler_rust/lib/std/src/cli/file.spl:196 FileValidator.require_readable self.must_be_readable
W-FN-SELF-STORE src/compiler_rust/lib/std/src/cli/file.spl:201 FileValidator.require_writable self.must_be_writable
W-FN-SELF-STORE src/compiler_rust/lib/std/src/cli/file.spl:206 FileValidator.with_extensions self.allowed_extensions
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/cli/file.spl:250 FileStager.add_validator self.validators.insert
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/cli/parser.spl:220 ArgParser.file_option_custom self.args.push
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/cli/types.spl:181 SubcommandSpec.with_alias self.aliases.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/actors.spl:29 ActorState.update self.value
W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/actors.spl:43 ActorState.set self.value
W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/actors.spl:98 Supervisor.reset self.restart_count
W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/actors.spl:122 Supervisor.start self.restart_count
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/concurrency/channels.spl:140 BoundedChannel.send self.buffer.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/channels.spl:152 BoundedChannel.close self.closed
W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/channels.spl:158 BoundedChannel.close self.closed
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/concurrency/channels.spl:214 UnboundedChannel.send self.buffer.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/channels.spl:222 UnboundedChannel.close self.closed
W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/channels.spl:228 UnboundedChannel.close self.closed
W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/channels.spl:277 Oneshot.send self.value
W-FN-SELF-STORE src/compiler_rust/lib/std/src/concurrency/channels.spl:278 Oneshot.send self.completed
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array.spl:225 Array.set self.data[idx]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array.spl:232 Array.swap self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array.spl:233 Array.swap self.data[j]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array.spl:238 Array.fill self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array.spl:242 Array.fill_with self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array.spl:258 Array.sort self.data[j]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array.spl:259 Array.sort self.data[j - 1]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array_ops.spl:32 Array.set_unchecked self.data[idx]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array_ops.spl:46 Array.copy_from_slice self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array_ops.spl:132 ArrayIter.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array_ops.spl:385 Array.swap self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/array_ops.spl:386 Array.swap self.data[j]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/collections.spl:363 Enumerate.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/collections.spl:544 SliceIter.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/collections.spl:728 MutSlice.set self.backing
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/collections.spl:798 MutSliceIter.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/context.spl:33 Timer.__enter__ self.start_time
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/context.spl:125 Lock.acquire self._guard
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/context.spl:130 Lock.release self._guard
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/context.spl:206 TransactionContext.commit self.committed
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/context.spl:210 TransactionContext.rollback self.rolled_back
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/dsl.spl:28 ContextBuilder.__init__ self.data
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/dsl.spl:166 DynamicProxy.__init__ self.handler
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/dsl.spl:235 AttributeDict.__init__ self.data
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/dsl.spl:398 QueryBuilder.__init__ self.select_fields
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/dsl.spl:399 QueryBuilder.__init__ self.table
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/dsl.spl:400 QueryBuilder.__init__ self.where_clause
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/dsl.spl:401 QueryBuilder.__init__ self.order_field
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/dsl.spl:402 QueryBuilder.__init__ self.limit_count
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/dsl.spl:546 Pipeline.__init__ self.data
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/iter.spl:95 SkipIterator.next self.remaining
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/iter.spl:107 TakeIterator.next self.remaining
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/iter.spl:155 RangeIterator.next self.current
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:76 List.reserve self.cap
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:79 List.shrink_to_fit self.cap
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:83 List.swap_unchecked self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:84 List.swap_unchecked self.data[j]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:145 List.merge_range self.data[left + k]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:393 List.set self.data[idx]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:400 List.swap self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:401 List.swap self.data[j]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:406 List.fill self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:410 List.fill_with self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:460 List.retain self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:553 List.push self.data[self.len]
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/core/list.spl:555 List.push self.data.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:556 List.push self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:558 List.push self.cap
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:563 List.pop self.len
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/core/list.spl:568 List.push_front self.data.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:573 List.push_front self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:575 List.push_front self.data[0]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:576 List.push_front self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:578 List.push_front self.cap
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:586 List.pop_front self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:587 List.pop_front self.len
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/core/list.spl:594 List.insert self.data.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:598 List.insert self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:600 List.insert self.data[idx]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:601 List.insert self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:603 List.insert self.cap
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:612 List.remove self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:613 List.remove self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:618 List.clear self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:640 List.truncate self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:736 List.drop self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:752 ListIter.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/list.spl:848 List.dedup self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/set.spl:199 SetIter.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/string_ops.spl:24 text.reserve self.data
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/string_ops.spl:25 text.reserve self.cap
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/string_ops.spl:31 text.push_byte self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/string_ops.spl:248 text.push self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/string_ops.spl:255 text.push_str self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/string_ops.spl:267 text.pop self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/string_ops.spl:272 text.clear self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/string_ops.spl:277 text.truncate self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/string_traits.spl:99 StringCharIter.next self.byte_index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core/traits.spl:215 ArraySliceIter.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/arena.spl:119 Arena.alloc self.offset
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/arena.spl:161 Arena.reset self.current_chunk
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/arena.spl:162 Arena.reset self.offset
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/core_nogc/arena.spl:186 Arena.grow self.chunks.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/arena.spl:187 Arena.grow self.current_chunk
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/arena.spl:188 Arena.grow self.offset
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/arena.spl:286 TypedArena.alloc self.count
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/arena.spl:290 TypedArena.alloc_copy self.count
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/arena.spl:298 TypedArena.reset self.count
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/arena.spl:346 ScopedArena.drop self.arena.current_chunk
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/arena.spl:347 ScopedArena.drop self.arena.offset
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/bump.spl:97 BumpAllocator.alloc self.ptr
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/bump.spl:183 BumpAllocator.reset self.ptr
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/bump.spl:192 BumpAllocator.reset_to self.ptr
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/bump.spl:362 BumpPool.alloc self.current
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/bump.spl:375 BumpPool.reset self.current
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/core_nogc/bump.spl:382 BumpPool.grow_with_size self.allocators.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/bump.spl:383 BumpPool.grow_with_size self.current
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl:127 FixedString.push_byte self.data[self.len]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl:128 FixedString.push_byte self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl:137 FixedString.push_char self.data[self.len]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl:138 FixedString.push_char self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl:146 FixedString.push_str self.data[self.len + i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl:147 FixedString.push_str self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl:161 FixedString.pop_byte self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl:166 FixedString.clear self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl:171 FixedString.truncate self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl:253 FixedString.make_uppercase self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_string.spl:260 FixedString.make_lowercase self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:118 FixedVec.push self.data[self.len]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:119 FixedVec.push self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:126 FixedVec.try_push self.data[self.len]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:127 FixedVec.try_push self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:134 FixedVec.pop self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:173 FixedVec.clear self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:178 FixedVec.truncate self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:188 FixedVec.insert self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:191 FixedVec.insert self.data[index]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:192 FixedVec.insert self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:204 FixedVec.remove self.data[i]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:206 FixedVec.remove self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:215 FixedVec.swap_remove self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:218 FixedVec.swap_remove self.data[index]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:228 FixedVec.retain self.data[write]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:230 FixedVec.retain self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:267 FixedVec.sort self.data[j]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:269 FixedVec.sort self.data[j]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:277 FixedVec.reverse self.data[left]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:278 FixedVec.reverse self.data[right]
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:367 FixedVec.clear self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/fixed_vec.spl:440 FixedVecIter.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc/small_vec.spl:66 SmallVec.pop self.len
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc_immut/static_string.spl:440 StaticStringIter.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc_immut/static_vec.spl:366 StaticVecIter.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/core_nogc_immut/static_vec.spl:379 StaticVecIter.next_back self.vec
W-FN-SELF-STORE src/compiler_rust/lib/std/src/file/async_handle.spl:154 AsyncFileHandle.start_loading self.state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/file/async_handle.spl:206 AsyncFileHandle.cancel self.state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/file/mmap.spl:282 OpenOptions.with_mode self.mode
W-FN-SELF-STORE src/compiler_rust/lib/std/src/file/mmap.spl:287 OpenOptions.with_async self.async_loading
W-FN-SELF-STORE src/compiler_rust/lib/std/src/file/mmap.spl:292 OpenOptions.with_prefault self.prefault
W-FN-SELF-STORE src/compiler_rust/lib/std/src/file/mmap.spl:297 OpenOptions.with_advice self.advice
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:166 File.stage_auto self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:188 File.stage_mmap self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:206 File.stage_mmap self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:217 File.stage_mmap_shared self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:235 File.stage_mmap_shared self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:246 File.stage_prefetch self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:267 File.stage_prefetch self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:281 File.unstage self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:404 File.stage_mmap_sync self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:410 File.stage_mmap_shared_sync self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:419 File.stage_prefetch_sync self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_gc_mut/io/fs/file.spl:427 File.stage_prefetch_sync self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/buf.spl:26 BufReader.fill_buf self.cap
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/buf.spl:27 BufReader.fill_buf self.pos
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/buf.spl:32 BufReader.consume self.pos
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/buf.spl:164 BufWriter.flush self.pos
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/buf.spl:180 BufWriter.write self.pos
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:191 File.stage_auto self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:215 File.stage self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:266 File.stage_mmap self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:286 File.stage_mmap self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:300 File.stage_mmap_shared self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:320 File.stage_mmap_shared self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:334 File.stage_prefetch self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:357 File.stage_prefetch self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:374 File.unstage self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:502 File.stage_mmap_sync self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:508 File.stage_mmap_shared_sync self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:517 File.stage_prefetch_sync self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/file.spl:525 File.stage_prefetch_sync self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/fs/ops.spl:25 DirEntries.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/term.spl:40 Terminal.enable_raw_mode self.raw_mode
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/async_nogc_mut/io/term.spl:51 Terminal.disable_raw_mode self.raw_mode
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/fs_sffi.spl:91 DirEntries.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/fs_sffi.spl:100 DirEntries.next self.index
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/progress_style.spl:81 ProgressStyle.with_width self.width
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/spinner.spl:26 Spinner.next self.current
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/spinner.spl:30 Spinner.reset self.current
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/style.spl:34 Style.fg self.fg
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/style.spl:39 Style.bg self.bg
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/style.spl:44 Style.bold self.bold
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/style.spl:49 Style.dim self.dim
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/style.spl:54 Style.italic self.italic
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/style.spl:59 Style.underline self.underline
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/style.spl:64 Style.blink self.blink
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/style.spl:69 Style.reverse self.reverse
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/style.spl:74 Style.hidden self.hidden
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/io/style.spl:79 Style.strikethrough self.strikethrough
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/io/styled_string.spl:9 StyledString.push self.parts.push
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/io/styled_string.spl:13 StyledString.push_styled self.parts.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/ftp.spl:554 FtpClient.set_transfer_mode self.transfer_mode
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/ftp.spl:559 FtpClient.set_passive self.passive
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/ftp.spl:592 FtpClient.quit self.connected
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/ftp.spl:595 FtpClient.quit self.connected
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/http.spl:32 Headers.set self.entries
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/net/http.spl:33 Headers.set self.entries.push
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/net/http.spl:37 Headers.append self.entries.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/http.spl:41 Headers.remove self.entries
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/net/http.spl:99 HttpRequest.header self.headers.set
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/http.spl:104 HttpRequest.body self.body
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/net/http.spl:109 HttpRequest.json_body self.headers.set
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/http.spl:110 HttpRequest.json_body self.body
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/net/http.spl:115 HttpRequest.form_body self.headers.set
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/http.spl:123 HttpRequest.form_body self.body
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/http.spl:128 HttpRequest.timeout self.timeout
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/http.spl:133 HttpRequest.no_follow_redirects self.follow_redirects
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/common/net/http.spl:138 HttpRequest.max_redirects self.max_redirects
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/net/http.spl:143 HttpRequest.bearer_auth self.headers.set
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/net/http.spl:150 HttpRequest.basic_auth self.headers.set
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/net/http.spl:239 HttpClient.set_default_header self.default_headers.set
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/host/common/net/http.spl:244 HttpClient.set_user_agent self.default_headers.set
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/sync_nogc_mut/io/fs/file.spl:161 File.stage_mmap self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/sync_nogc_mut/io/fs/file.spl:167 File.stage_mmap_shared self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/sync_nogc_mut/io/fs/file.spl:176 File.stage_prefetch self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/sync_nogc_mut/io/fs/file.spl:184 File.stage_prefetch self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/host/sync_nogc_mut/io/fs/file.spl:191 File.unstage self.stage_state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/alloc.spl:580 BumpAllocator.alloc self._offset
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/infra/atomic.spl:594 Spinlock.release self._flag.clear
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/infra/concurrent.spl:206 ConcurrentSet.remove self._map.remove
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/infra/concurrent.spl:219 ConcurrentSet.clear self._map.clear
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/infra/concurrent.spl:471 ConcurrentVec.push self._data.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/concurrent.spl:486 ConcurrentVec.set self._data[index]
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/infra/concurrent.spl:496 ConcurrentVec.clear self._data.clear
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/hash.spl:359 FnvHasher.write self._state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/hash.spl:360 FnvHasher.write self._state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/hash.spl:380 FnvHasher.reset self._state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/hash.spl:445 SipHasher.write self._state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/hash.spl:462 SipHasher.reset self._state
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/parallel.spl:501 ParallelConfig.set_threads self.num_threads
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/parallel.spl:516 ParallelConfig.set_chunk_size self.chunk_size
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/parallel.spl:531 ParallelConfig.set_ordered self.ordered
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/synchronization.spl:122 Mutex.with_lock self._value
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/synchronization.spl:206 RwLock.with_write self._value
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/synchronization.spl:328 Once.call self._completed
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/synchronization.spl:335 Once.call_once self._completed
W-FN-SELF-STORE src/compiler_rust/lib/std/src/infra/synchronization.spl:395 Lazy.get self._value
W-FN-SELF-STORE src/compiler_rust/lib/std/src/mcp/mcp_binary.spl:227 McpStream.next_chunk self.position
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/mcp_context.spl:22 ContextPack.add_symbol self.symbols.push
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/mcp_extended.spl:62 McpCache.set self.entries.insert
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/multi_lang/rust_mcp.spl:9 McpOutput.add_item self.items.push
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/multi_lang/rust_mcp.spl:13 McpOutput.merge self.items.push
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/tooling.spl:167 McpTooling.run_compile self.task_manager.running_tasks.insert
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/tooling.spl:180 McpTooling.run_compile self.task_manager.task_logs.insert
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/tooling.spl:200 McpTooling.run_test self.task_manager.running_tasks.insert
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/tooling.spl:217 McpTooling.run_test self.task_manager.task_logs.insert
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/tooling.spl:237 McpTooling.run_deploy self.task_manager.running_tasks.insert
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/tooling.spl:250 McpTooling.run_deploy self.task_manager.task_logs.insert
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/tooling.spl:456 McpTooling.retry_task self.task_manager.running_tasks.insert
W-FN-SELF-STORE src/compiler_rust/lib/std/src/mcp/tooling.spl:472 McpTooling.configure_pipeline self.task_manager.pipeline_config
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/mcp/tooling.spl:485 McpTooling.configure_pipeline self.task_manager.pipeline_stages.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/net/udp.spl:92 UdpSocket.connect self.is_connected
W-FN-SELF-STORE src/compiler_rust/lib/std/src/sdn/handler.spl:110 NoopHandler.begin_dict self.depth
W-FN-SELF-STORE src/compiler_rust/lib/std/src/sdn/handler.spl:114 NoopHandler.end_dict self.depth
W-FN-SELF-STORE src/compiler_rust/lib/std/src/sdn/handler.spl:118 NoopHandler.begin_array self.depth
W-FN-SELF-STORE src/compiler_rust/lib/std/src/sdn/handler.spl:122 NoopHandler.end_array self.depth
W-FN-SELF-STORE src/compiler_rust/lib/std/src/sdn/handler.spl:126 NoopHandler.begin_table self.depth
W-FN-SELF-STORE src/compiler_rust/lib/std/src/sdn/handler.spl:130 NoopHandler.end_table self.depth
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/spec/arch.spl:41 LayerRef.may_only_access self.rules.push
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/spec/arch.spl:46 LayerRef.may_not_access self.rules.push
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/spec/arch.spl:51 LayerRef.may_not_be_accessed_by self.rules.push
W-FN-SELF-MUTATOR src/compiler_rust/lib/std/src/spec/arch.spl:56 LayerRef.may_only_be_accessed_by self.rules.push
W-FN-SELF-STORE src/compiler_rust/lib/std/src/spec/arch.spl:235 Architecture.layer self.layers[name]
```
