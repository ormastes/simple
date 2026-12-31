# runtime Layer Expert

## Role

Maintain process knowledge for the `runtime` layer: owned source, architecture links, expected tests, and boundary rules. Use this skill when a task changes `src/runtime` or depends on its public behavior.

## Pipeline Links

- [research](../skill_command/skills/pipe/research/skill.md)
- [design](../skill_command/skills/pipe/design/skill.md)
- [impl](../skill_command/skills/pipe/impl/skill.md)
- [verify](../skill_command/skills/pipe/verify/skill.md)
- [release](../skill_command/skills/pipe/release/skill.md)

## Layer Links

- [Source](../../../src/runtime/)
- [Architecture index](../../04_architecture/README.md)
- [Architecture modules](../../04_architecture/architecture_modules.md)
- [Design docs](../../05_design/)
- [Specs](../../06_spec/)

## Boundary Rules

- [Text-hash provider ABI](../../../07_guide/tooling/windows_phase2_runtime_capsule.md#text-hashing-across-runtime-providers):
  `rt_hash_text` consumes a tagged handle and hashes all bytes, including embedded
  NUL. C `rt_str_hash` consumes a raw C string; the same symbol is not ABI-uniform
  across providers. Preserve raw callers and verify repaired typed calls with
  the exact runtime/producer pair before claiming native parity.

- Pure Simple first: never a C implementation where pure Simple can do it; the C runtime is a boundary, not a place for logic. Bootstrap-required C keeps a pure-Simple twin (`scripts/check/check-dual-run-shadow.shs`). HAL code minimizes inline asm (typed register views > optimization-restraining tags > intrinsics > asm for irreplaceable ops only). Full policy: [pure_simple_hal.md](../../../07_guide/os/hal/pure_simple_hal.md).

- Every `rt_*` symbol is expected in BOTH lanes (Rust runtime and C runtime); `scripts/check/check-rt-dual-implementation-ratchet.shs` freezes the single-lane set and blocks pushes that add one. It matches C definitions per line via `rt_NAME(...) {`, so a wrapped C signature is invisible (why `rt_mem_snapshot_record`, defined at `src/runtime/runtime.c:2078`, is baselined as rust-only). Write single-line C signatures, and define strong symbols after the `#undef SPL_HOSTED_UNAVAILABLE_WEAK` at `src/runtime/runtime_native.c:675`. Details: [binary_runtime_hardening](../../feature_expert/binary_runtime_hardening/skill.md) § rt_* dual-lane ratchet landmines.
## Update Rule

When project work changes this layer's public contract, source ownership, tests, architecture, or verification requirements, update this skill with current links and handoff notes.

Template: [layer_skill.md](../../template/layer_skill.md)

## Session update 2026-09-06 — two heap tag spaces are overlaid on the same byte

**Hosted and freestanding number heap kinds differently, and they SWAP dict and
closure.** Both schemes live in the first byte of a heap object header, so a
reader that does not know which runtime allocated the object cannot tell them
apart:

| kind | hosted Rust runtime | core C / freestanding |
|---|---|---|
| String | `0x01` | magic `"STR1"` = `0x53545231` |
| Array | `0x02` | `0x02` |
| Dict | **`0x03`** | **`0x06`** |
| Closure | **`0x06`** | `0x03` |
| Enum | `0x07` | `0x04` |

- Hosted: `HeapObjectType` in `src/compiler_rust/runtime/src/value/heap.rs`
  — `Dict = 0x03` (`:11`), `Closure = 0x06` (`:14`).
- Freestanding: `src/runtime/runtime_native.c` —
  `RT_VALUE_HEAP_CLOSURE 0x03` (`:250`), `RT_VALUE_HEAP_DICT 0x06` (`:252`).

### Where it bites: the Cranelift inline `.len()` fast path

`src/compiler_rust/compiler/src/codegen/instr/helpers.rs` builds `.len()` inline
by loading the header byte and branching on it. It has BOTH numbering schemes in
one dispatch:

- `:74` `is_dict` — `object_type == 3`, documented as `RuntimeDict`, len at
  offset 8.
- `:81` `is_spldict` — `object_type == 6`, documented as
  "simple-core SplDict (freestanding / SimpleOS native-build)", len at offset
  **16**.

**The `:81` arm is scoped to freestanding IN ITS COMMENT ONLY.** Nothing in the
emitted code checks which runtime allocated the object, so a *hosted* closure
(`HeapObjectType::Closure = 0x06`) takes the SplDict arm. `RuntimeClosure`
(`src/compiler_rust/runtime/src/value/objects.rs:12-21`) is
`HeapHeader` (8 bytes: `object_type`, `gc_flags`, `reserved: u16`, `size: u32` —
`heap.rs:57-66`) + `func_ptr @8` + `capture_count: u32 @16`. So the offset-16
load returns **`capture_count`** — `0` for a non-capturing lambda — instead of
the contracted `-1` invalid sentinel. A `.len()` on a closure silently answers
`0` and reads as an empty collection.

Filed as PR <https://github.com/ormastes/simple/pull/403> (`docs(bug): Cranelift
inline len conflates hosted/freestanding heap tag spaces`). The record lands with
that PR as
`doc/08_tracking/bug/cranelift_inline_len_heap_tag_space_collision_dict_closure_2026-09-06.md`;
it is NOT on `main` yet, so do not follow that path until #403 merges.

### LANDMINE — the obvious fix is wrong

Gating the `object_type == 6` arm on `Target::is_baremetal()` (or any other
target-triple predicate) **regresses hosted-plus-C builds**. The axis is *which
runtime allocated the object*, not the target triple, and a single hosted binary
routinely contains both runtimes:
`src/compiler_rust/compiler/src/pipeline/native_project/linker.rs` appends the
core-C runtime archive alongside the Rust `native_all` archive for the Stage-2
`bootstrap_main` link (`:1642`; the Stage-4 sibling supplement is at `:1587`).
Its own comments record that archive members resolve at OBJECT granularity, so
pulling `runtime_native.obj` drags in **~514 symbols `native_all` also defines**
(`:1649`), and `/FORCE:MULTIPLE` takes the first definition so `native_all`
wins (`:1654-1668`). (That block is the clang-cl/MSVC branch; the ~514 figure was
measured there, not on every platform — but the layering, and therefore the
mixed-runtime hazard, is not Windows-specific.)

A correct fix has to discriminate on the object itself — a per-runtime magic, a
disjoint tag space, or a header bit — not on where the code is being compiled to
run.
- 2026-09-08 SIMD symbol ownership: compiled Simple `rt_simd_*` tagged-value
  ABI exports are owned solely by `src/runtime/runtime_simd_dispatch.c`. Rust
  SIMD lane helpers must retain mangled Rust symbols; adding `#[no_mangle]` to
  those helpers recreates the 23-symbol runtime-cdylib link failure.
- 2026-12-18 engine2d span routes: the percent-opacity, coverage and glyph-mask
  span externs and `rt_engine2d_box_blur_rect_u32` are declared only in
  `src/lib/nogc_sync_mut/gpu/engine2d/simd_span_routes.spl`, which registers each
  in the kernel table per size bucket only when it is bit-exact against
  `common/gpu/engine2d/scalar_oracle.spl` and faster. The C kernel lives in
  `runtime_simd_dispatch.c`; the seed's twin is
  `src/compiler_rust/compiler/src/interpreter_extern/simd.rs`. A seed without a
  twin exits on the first call of an unbacked extern, so a new extern stays
  behind an opt-in (`SIMPLE_2D_BOX_BLUR_KERNEL=1`) until the spec seed has it.
  Numbers: `doc/10_metrics/ui/cpu_simd/cpu_simd_blur_span_routes_2026-12-18.md`.

## Windows owned-scope admission (2026-10-25)

`rt_dir_create_cpath` now shares the recursive worker instead of trying to mkdir
`C:`. An actual native probe progressed beyond capture-directory creation and
failed environment validation. Checked admission preserves its reason; existing
token APIs retain their signatures. This is partial evidence, not child-launch
PASS. See [bounded owner evidence](../../../08_tracking/bug/windows_owned_scope_admission_2026_10_25.md).

## Darwin descendant retirement (2026-10-29)

The snapshot process owner retains an unreaped leader while observing group
retirement. A repeated SIGKILL EPERM after successful delivery and leader exit
is an observation retry, bounded by cleanup_deadline. Never infer retirement
from that signal result. The deterministic signal-race selfcheck covers retained
authority, persistent-denial timeout, and propagation of initial EPERM; the
native component still verifies actual descendants are retired.

## Live Linux containment evidence (2026-10-29)

The cgroup owner now has live setsid-descendant retirement and kernel OOM
fixtures. Run `scripts/check/check-linux-capacity-containment.shs` only with an
already-delegated isolated memory controller; missing prerequisites are errors.
Native C evidence remains distinct from the authored, unexecuted SSpec and full
BuildRunner qualification. See `doc/08_tracking/bug/buildrunner_linux_containment_evidence_2026_10_29.md`.

## Completed session page release (2026-10-30)

The native C session owner requests `malloc_trim(0)` only on glibc, after
successful `rt_session_heap_end` reclamation and after releasing its lifecycle
lock. A trim failure is advisory; ownership and session completion are unchanged.
Do not move this into hot per-module boundaries without separate evidence.
`scripts/check/check-session-heap-reclaim.shs` links the actual runtime and checks
surviving unrelated allocations, refused ends and one trim per successful end;
its advisory push gate is `push-session-heap-reclaim`. Non-glibc hosts exercise
the unchanged owner path. Controlled RSS evidence and remaining native manager
qualification are recorded in
`doc/01_research/local/native_session_allocator_residency_2026_10_30.md`.

### Rust hosted owner parity (2026-10-30)

P2 bootstrap entry selection resolves `rt_session_heap_end` from the Rust
`native_all` archive. Its implementation now drops session bookkeeping and
requests glibc trim on Linux GNU after TLS and registry locks end. This is
separate from the valid C-owner fix above. Require archive-linked owner tests
and final compiler disassembly before attributing manager behavior to either
implementation. `check-session-heap-reclaim.shs --runtime-archive PATH` links the
explicit archive through the same scalar public ABI; the default still tests C.
The source-matched Rust archive fixture and focused ownership unit have passed;
its RSS probe releases resident pages at session end. Final P2 linkage and
actual manager memory qualification remain separate required observations.

## Windows descriptor snapshot include order

`runtime_native.c` selects the existing `_WIN32_WINNT` floor 0x0602 before
any includes; preserve explicitly newer values. The defensive definition in
`runtime_fd_stat_v1.h` alone is too late after transitive Windows includes.
Check the production translation unit as well as the standalone header:
header-first selfchecks cannot reproduce this include-order defect. GNU Clang
syntax and native fd-stat selfcheck evidence do not establish runner admission.

## Large module scratch residency (2026-10-30)

The actual Rust module owner can reclaim objects while libc retains resident
pages inside a live build session. The isolated fix requests glibc trim after
successful scope/raw retirement when tracked reclaimed bytes reach 16 MiB; it
preserves raw ownership and avoids tiny-scope sweeps. The focused Rust unit,
actual archive ABI fixture and LLDB boundary control pass. Rebuilt manager
acceptance remains pending. See
`doc/01_research/local/native_module_scope_allocator_residency_2026_10_30.md`.

## C twins: which body runs (2026-11-28)

The ordinary hosted bundle compiles `runtime.c` and `runtime_native.c` together
and 95 symbols have two definitions. A strong definition beats a weak one;
between two strong ones the first object on the link line wins, and that is
`runtime.o` on ELF. On Mach-O the `SPL_RUNTIME_NATIVE_TWIN` copies are weak. So
a fix made only in `runtime_native.c` may never run in a Stage 2 native binary,
and a selfcheck that links one file proves nothing about the other.

- Edit BOTH bodies, or run `sh scripts/check/check-runtime-c-twin-bodies.shs`:
  it fails when a differing pair has no row in
  `scripts/check/runtime_c_twin_allowlist.txt`, or when a listed body changed.
- `--rows` prints current hashes. Read both bodies before updating a row.
- A twin whose owner holds private state gets `SPL_RUNTIME_OWNER_TWIN` (weak on
  ELF too) in `runtime.c`, not a second implementation.
- Record: `doc/08_tracking/bug/runtime_c_twin_first_definition_wins_linux_divergence_2026-10-20.md`.

## Option local raw-f64 & scope-token reclaim guard (todo 1384, 2026-12-15)

`rt_option_release_local` (`src/runtime/runtime_native.c:15535`) checks
`core_rc_is_rooted(e)` before unregistering/freeing `RT_ENUM_FLAG_RAW_F64_PAYLOAD`
Option boxes, and both `runtime_native.c` (`!core_rc_is_rooted(wide)`) and
`src/compiler_rust/runtime/src/value/objects.rs` (`!rc_is_rooted(payload)`)
preserve RC-rooted `HeapInt`/`HeapUInt` payloads when releasing an unrooted
outer `Option` box (`src/runtime/test/rt_option_release_local_selfcheck.c`).

## Pure `simple_core` Allocation Generations, Indexed Invocation Arrays, & Packed `[f64]` (2026-12-15)

- **Registry mutex & generation claim lifecycle (`core_array.spl`):** All `array_registry_head` and `snapshot_array_index` mutations run under `array_registry_enter()`/`array_registry_leave()` (slot 1), never overlapping slot-0 `core_runtime_allocation_generation_{register,live,claim,cancel,finish}_v1`.
- **O(1) invocation array unlink (`core_array.spl`, `core_snapshot_transfer.spl`):** Extended invocation headers (`owner != 0`) allocate 56 bytes (`@48` predecessor link) and register into `snapshot_array_index`, checked via `snapshot_array_owner_indexed`.
- **Split timed/file-view Linux AArch64 runtime:** `core_file_view_*_linux_aarch64.spl`, `core_timed_*_linux_aarch64.spl`, `core_process_*_linux_aarch64.spl`, and `core_runtime_*_linux_aarch64.spl` compose cleanly with `simple-core-array-ops-authority.shs` and `simple-core-bdd-authority.shs`.

## Isolated-thread worker arguments (2026-12-22)

A raw i64 worker needs both boxed integer forms undone: the immediate `v << 3`
and the heap box of |v| >= 2^60. `rt_native_worker_arg`
(`src/runtime/runtime_thread.c`) does it once, on the spawner thread, because the
box can belong to the spawner's transient scope. Coverage:
`src/runtime/test/rt_thread_raw_worker_arg_selfcheck.c`, run by
`check-rt-thread-owner-contract.shs`. The Rust twin is `native_worker_arg` in
`executor.rs`, covered by `executor_tests.rs`. Never allocate a runtime object
inside a `with_typed_ptr` closure: it holds a registry shard lock.
An object a thread uses later must be pinned (`heap_pin` in `value/objects.rs`):
the spawner's transient scope may end first. Tests that need exact live-object
counts, or that cannot be undone, use `own_process_test.rs`, never `fork`.

The closure word of a spawn or pool submit must name code or a readable record of
code. `spl_native_callable_shape` (`rt_native_code_probe_private.h`) is the one check;
spawn and `rt_pool_submit` return 0 for anything else, state submits -3. Callers must
test the handle: 0 never ran the closure. On Linux that needs `/proc/self/maps`, because JIT code
is in no ELF segment. The BSDs cannot tell and take the word as given. `done` is
release/acquire and `joined` is swapped: keep any new field of `RtThreadData`
either atomic or written before the handle is published. Reach it only through
`spl_thread_data_acquire`, which holds a reference: another thread may free the handle
during a join. The Rust twins are `native_callable` and `thread_of` in `executor.rs`;
isolated and limited threads share one table there.

## Tables keyed by an object's address (2026-12-30)

`rt_pointer_hash` (`src/runtime/rt_pointer_hash_private.h`) depends on malloc's smallest
distance between blocks. On 64-bit glibc (32 bytes) the objects of 256 bytes stay together,
so neighbours in memory share cache lines in the table; scattering each object made scope
ends four times and a native program with 4 million structs 13 % slower. The windows are
spaced evenly by a searched multiplier, with an offset per 64 MiB heap; at random places
they pile up (1 KiB windows: runs of 3,000 slots, #22542). Elsewhere (macOS: 16 bytes) each
object is scattered, because several dense heaps make any window cost 14 probes and more.
Change it only with `rt_pointer_hash_clustering_selfcheck.c`, which sweeps table sizes,
distances and heaps: three hand-picked sizes hid a bad multiplier. Not for the heap
registry: `core_dict_scope_read_heap_v1` gives up after 64 slots, so it needs short runs. Tables and arrays from 4 MB up
ask for huge pages (`rt_huge_pages`, `runtime_oom_private.h`). A changing 1280x800 web
page went from 65 to 49 ms and at 4K from 116 to 86 ms, with the same pixels, together
with fewer copies in the font renderer and in `_html_draw_ir_resolved_text_command`.
On the hosted native lane a changing web frame still keeps about 36 MB: objects are not
freed there.
