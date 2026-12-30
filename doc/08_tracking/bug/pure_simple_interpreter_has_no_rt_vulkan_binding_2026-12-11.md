# Pure-Simple interpreter has no rt_vulkan_* binding, so Vulkan is unavailable under self-hosted `run`

- **ID:** pure_simple_interpreter_has_no_rt_vulkan_binding_2026-12-11
- **Status:** verification_pending (2026-12-19 Lane G2: `STAGE2_TIP run interpreter_vulkan_abi_spec.spl` 2/2 PASS & `vk_diag.spl` `rc=0` confirm `spl_dlopen`/`rt_vulkan_*` are bound, failing closed with `vulkan runtime provider unavailable`; headless `thor` has `VK_ERROR_INCOMPATIBLE_DRIVER` and no `libsimple_vulkan_runtime_provider_v1.so`, so `VK_PROBE PASS` remains pending)
- **Severity:** P2. No Vulkan program can run under the self-hosted `run`.
  The library fails closed with an error rather than crashing.
- **Found by:** sub4-p2-deep lane, 2026-12-11, while diagnosing the
  `INIT_FAIL` left over from `stage2_binary_vulkan_backend_init_segfault_2026-08-09`.
- **Area:** `src/compiler/70.backend/backend/interpreter_run_abi.spl`
  (the extern dispatch table of the pure-Simple HIR interpreter), as it
  interacts with `src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl`.

## Symptom

`VulkanBackend.init(64, 64)` returns false on the self-hosted binary.
`VulkanSession.init()` returns status 1 with `init_error = "availability"`,
and `last_error` reads `Vulkan shared session initialization failed: availability`.
NVIDIA and lavapipe fail the same way, because no driver call is ever made.

The Rust seed (`SIMPLE_EXECUTION_MODE=interpret`) prints `VK_PROBE PASS`
on the same host.

## Root cause

The self-hosted `run` executes user code in the pure-Simple HIR interpreter,
for the default lane and for `SIMPLE_EXECUTION_MODE=jit` and `=cranelift`
alike. Evidence: `rt_atomic_int_new` returns a handle from
`INTERP_ATOMIC_HANDLE_BASE` (2097152), and `rt_is_interpreter_runtime()` is true.

That interpreter binds externs only through its ABI table
(`try_owned_run_abi_typed`). The table has no `rt_vulkan_*` entries, so a
call raises `unbound extern function: rt_vulkan_is_available (no runtime binding)`
(`interpreter_calls.spl:656`; owner decision 2026-12-04 made this an error
rather than a silent nil). This is true even though the binary itself links
real `rt_vulkan_*` symbols.

`sffi_vulkan.spl` checks for this case first, with `_vk_is_pure_hir_interpreter()`
(added in `96d21cd1011`, 2026-12-09). `vulkan_sffi_is_available()` then
returns false before any extern call, which `VulkanSession.init` reports as
`availability`. CUDA behaves the same way: `interpreter_cuda_abi` returns
only "unavailable" sentinels.

So this is neither a codegen bug nor a Vulkan-library bug. The pure-Simple
interpreter has no Vulkan extern surface.

## Reproducer

This runs from inside the checkout, because `run` and `native-build` refuse
an entry outside the git root. The file used was `build/vkprobe/vk_diag.spl`,
which is gitignored, so it is inlined here:

```simple
use std.nogc_sync_mut.sffi.concurrent.{atomic_int_new, atomic_int_free}
extern fn rt_is_interpreter_runtime() -> bool
extern fn rt_vulkan_is_available() -> bool
extern fn rt_vulkan_init() -> bool
extern fn rt_vulkan_device_count() -> i64
extern fn rt_vulkan_get_last_error() -> text
fn main() -> i64:
    val probe = atomic_int_new(0)
    print "DIAG atomic_probe={probe} pure_hir={probe >= 2097152 and probe < 3145728}"
    print "DIAG rt_is_interpreter_runtime={rt_is_interpreter_runtime()}"
    print "DIAG rt_vulkan_is_available={rt_vulkan_is_available()}"
    print "DIAG rt_vulkan_init={rt_vulkan_init()}"
    print "DIAG rt_vulkan_device_count={rt_vulkan_device_count()}"
    print "DIAG last_error=[{rt_vulkan_get_last_error()}]"
    0
```

**Self-hosted binary:** stage2-admitted
`/home/yoon/dev/simple-stage2-unblock/build/s2tip/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
(132965360 B, mtime 2026-12-11 09:36, sha256 `b7e200439cbbe154…`), source
`fd1e1692036`, run under `MemoryMax=12G`. The output was the same with no
mode set, with `SIMPLE_EXECUTION_MODE=jit` and with `=cranelift`:

```
DIAG atomic_probe=2097152 pure_hir=true
DIAG rt_is_interpreter_runtime=true
Runtime error in build/vkprobe/vk_diag.spl: Interpret error in build.vkprobe.vk_diag: unbound extern function: rt_vulkan_is_available (no runtime binding) at :3:8
rc=1
```

**Seed control:** `bin/local/simple` (55214880 B, mtime 2026-12-07 14:41,
sha256 `c51f041049ac5486…`), run with `SIMPLE_EXECUTION_MODE=interpret`:

```
DIAG atomic_probe=1 pure_hir=false
DIAG rt_is_interpreter_runtime=true
DIAG rt_vulkan_is_available=true
DIAG rt_vulkan_init=true
DIAG rt_vulkan_device_count=1
DIAG last_error=[]
```

The full `VulkanBackend` probe, run on stage2 with `session.init_error` and
`backend.last_error` printed, gives `session status=1 valid=false err=[availability]`
and then `VK_PROBE INIT_FAIL last_error=[Vulkan shared session initialization failed: availability]`.
It took 324 s wall and 2.44 GB RSS.

## Fix direction (not attempted)

There are two options:

- Bind the linked `rt_vulkan_*` symbols into the interpreter ABI table, or
  through a generic native-symbol bridge.
- Run Vulkan programs through the self-hosted AOT path: `native-build` the
  probe, then run the executable.

Either needs a compiler rebuild and redeploy, which this lane was not allowed
to do.

Close this record on `VK_PROBE PASS` from a self-hosted binary, on either
the run path or the AOT path. That close criterion is carried over from
`stage2_binary_vulkan_backend_init_segfault_2026-08-09`.

A SIGSEGV on the self-hosted AOT native-build VK probe reopens
`stage2_binary_vulkan_backend_init_segfault_2026-08-09`.

## Fix & Verification (2026-12-13, wt-w5, linux aarch64 GB10 Vulkan 1.4.328)

- Wired `rt_vulkan_*` ABI dispatch (`interpreter_vulkan_abi`) and `spl_dlopen` /
  `spl_dlsym` / `spl_dlclose` / `spl_wffi_call_i64` in
  `src/compiler/70.backend/backend/interpreter_run_abi.spl` via lazy DSO
  loading of `libsimple_vulkan_runtime_provider_v1.so` (using
  `env_get_unchecked`, zero static `rt_vulkan_*` link dependencies).
- Removed the `_vk_is_pure_hir_interpreter()` availability suppression from
  `vulkan_sffi_is_available()` in
  `src/lib/nogc_sync_mut/gpu/engine2d/sffi_vulkan.spl`.
- Added reproducer `test/01_unit/compiler/backend/interpreter_vulkan_abi_spec.spl`
  and prevention `test/01_unit/lib/gc_async_mut/gpu/vulkan_pure_interpreter_init_prevention_spec.spl`:
  - `.cargo-target-w1/bootstrap/simple test ... --mode=interpreter`: `2/2 PASS` and `1/1 PASS` (real `VulkanBackend.init(64, 64)`, clear/draw/readback on GB10).
  - `sh scripts/census/interpreter_extern_arm_census.shs` reports 0 unbound `rt_vulkan_*` symbols.
  - Dec 11 `stage2-admitted/simple run` of `interpreter_vulkan_abi_spec.spl` still hits `unbound extern function: spl_dlopen` because that binary embeds the pre-fix Dec 11 `interpreter_run_abi`; status is set to `verification_pending` until a rebuilt Stage 2 binary runs both specs cleanly.
- **2026-12-19 Lane G2 (`thor`, `4157005c745`):**
  - `STAGE2_TIP` (`7c977372`) `run test/01_unit/compiler/backend/interpreter_vulkan_abi_spec.spl`: `2 total, 2 passed, 0 failed` (`rc=0`) — `spl_dlopen` and `rt_vulkan_*` are now bound.
  - `STAGE2_TIP run` `vk_diag.spl`: `atomic_probe=2097152 pure_hir=true`, `rt_is_interpreter_runtime=true`, `rt_vulkan_is_available=false`, `last_error=[vulkan runtime provider unavailable]` (`rc=0`; capsule lacks `libsimple_vulkan_runtime_provider_v1.so`).
  - `SEED_TIP` (`59dced1d`) `test`: `interpreter_vulkan_abi_spec.spl` 2/2 PASS (`rc=0`); `vulkan_pure_interpreter_init_prevention_spec.spl` hits `[vulkan] rt_vulkan_init failed at vkCreateInstance: VK_ERROR_INCOMPATIBLE_DRIVER (-9)` followed by child `free(): invalid pointer` (`rc=134` -> `rc=1`) because headless `thor` only has `nvidia_icd.json` (`libGLX_nvidia.so.0` missing `vkCreateInstance`, no `lvp_icd.json`).
  - Remains `verification_pending` until verified on a Vulkan-capable host with `libsimple_vulkan_runtime_provider_v1.so` for `VK_PROBE PASS`.

## Update 2026-12-22 (Windows, AMD Radeon 8065S)

- 2026-12-22 gpu-lane (windows_x86_64, AMD Radeon(TM) 8065S, Vulkan 1.4, base d1e6b8052f9 plus provider C fix, seed sha256 6a41f4bbd2b67f60, provider DLL sha256 afd8472849d3415c): with the provider DLL loaded, interpreter_run_abi hosted by the Rust seed gave is_available=true, init=true, device_count=1, 16-byte buffer write/readback of 0x11 0x22 0x33 0x44; interpreter_vulkan_abi_spec 2/2 PASS. Not a self-hosted VK_PROBE PASS: bin/release/x86_64-pc-windows-gnu/simple.exe (sha256 fa360e85c385cf73) run of vk_diag.spl timed out after 900s with no output. Record stays verification_pending.
- Windows build finding: `scripts/bootstrap/build-vulkan-runtime-provider.shs` needs
  `CC` set to llvm-mingw clang here (the PATH clang is ROCm, MSVC target, no Visual Studio).
  The provider also failed `-Werror` under `_WIN32` (`ext_enabled` unused); fixed.
- The ABI spec also passes without a provider DLL, so a bare 2/2 is not live Vulkan evidence.
