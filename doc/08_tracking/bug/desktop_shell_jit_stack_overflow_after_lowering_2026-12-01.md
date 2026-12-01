# Bug: desktop-shell unit overflows the stack on the seed JIT once it lowers (2026-12-01)

Status: OPEN (compiler/runtime). Follows
`desktop_shell_jit_lowering_blockers_2026-12-01.md` (PR #13332).
Seed: `bin/local/simple` sha256 `2452139b6d7fa17e` (vulkan,cuda, seed-rev
`50b59eccbfd`), lane `work/pixel-buffer-capability-trait-20261201`.

## Where the census stands

Run: `SIMPLE_JIT_SPEC_ENTRY=1 <seed> run test/01_unit/os/compositor/desktop_shell_jit_entry_spec.spl`
(the spec from PR #13332, without `@tag:in-development`).

Every HIR-lowering blocker in the census is cleared on this lane, one commit each:

| blocker | fix |
|---|---|
| `cap_read_pixel` / `cap_*` untyped `backend` (`struct 'ANY' field 'width'`) | `CompositorPixelBuffer` capability trait, `backend: CompositorBackend` |
| `draw_text_*` untyped `backend` | same capability |
| `NvmeQueueResources.sq_dma_handle` | a real missing field: the driver passed `sq_dma_handle`/`cq_dma_handle` that the struct never declared; added and propagated |
| clock + WM `ComponentStore<T>.dense[i].field` (`struct 'ANY' field ...`, 12 typed locals in 6 files) | typed local (`val wid: WinId = store.dense[i]`) |
| `load_repositories`: `no method split on Result<..>` | real bug: `read_text` returns a `Result`; now matched |

With those, the unit produces **no** `[jit-fallback]` line. The run then dies:

```
[engine-demotion] reason=hybrid-interp-splice detail=rt_dma_virt_of,rt_oneapi_compile_spirv,...
thread 'simple-main' (...) has overflowed its stack
fatal runtime error: stack overflow, aborting
```

`simple-main` is the driver thread with a fixed 64 MB stack
(`src/compiler_rust/driver/src/main.rs:1183`, `DESIRED_STACK`), so it cannot
be raised from the environment. Not yet known whether the recursion is in
codegen (MIR -> CLIF over the whole unit) or in the JIT-compiled shell code at
run time; attach-based profiling is blocked on this host (`ptrace_scope=1`).
Next step: a seed build that logs the phase before the overflow (or raises
`DESIRED_STACK` for one diagnostic run) to tell the two apart.

## Open root cause: `ComponentStore<T>.dense[i]` element typed `ANY`

Inside the desktop-shell unit, `self.world.states.dense[slot].value` and
`world.stopwatches.dense[i].running` lower with an `ANY` element type. Not
reproduced in isolation: one module, three modules (component struct, world
struct, system fn) and three co-loaded `ComponentStore` definitions all lower
and run correctly on the same seed. The typed-local workaround is sound (the
element is read, never written through the local), but the inference gap is
still a compiler bug; only functions reachable from the shell were fixed, so
unreachable siblings (`find_owner_port`, `window_ids_for_port`, ...) keep the
untyped form.

## Related: `Option<trait>` returns grow RSS under the JIT

A JIT loop of 1M calls to a function returning a CACHED `CompositorPixelBuffer?`
(no new object) still grows max RSS by ~59 B/call (140 -> 199 MB); returning an
`i32` from a trait method grows ~4 B/call (132 -> 137 MB). Seed `2452139b`. The
pixel-buffer adapter is cached per backend for that reason; the residual growth is
a JIT runtime issue for the frame-memory lane.
