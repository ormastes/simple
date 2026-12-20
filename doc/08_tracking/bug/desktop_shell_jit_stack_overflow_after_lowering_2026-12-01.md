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
| `NvmeQueueResources.sq_dma_handle` | a real missing field: the driver passed `sq_dma_handle`/`cq_dma_handle` that the struct never declared; added and propagated in the separate PR on `work/nvme-io-queue-dma-handles-20261201` (needs it to lower) |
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

## Related: short-lived class instances are not freed under the JIT

A JIT loop of 1M iterations, seed `2452139b`, max RSS (`/usr/bin/time`), 0 -> 1M
iterations; baselines vary 110-185 MB between runs on this shared host:

| per iteration | growth |
|---|---|
| construct a one-field class `Plain(v: i)` and read the field | +77 / +89 MB |
| construct the pixel-buffer adapter, call it directly | +44 MB |
| same, through a `PxBuf` trait-typed local | +70 MB |
| same, returned as `Some(adapter)` (`PxBuf?`) | +46 MB |
| `width()` through a trait, no allocation | +4 MB |

So any temporary class instance survives its last use under the JIT (~45-90 B
each). The pixel-buffer adapter is still built per call: caching it in the
backend would make a backend -> adapter -> backend reference cycle that no-GC
refcounting never frees, and `-T` weak references are not enforced yet. The
temporary-instance leak belongs to the frame-memory lane.
