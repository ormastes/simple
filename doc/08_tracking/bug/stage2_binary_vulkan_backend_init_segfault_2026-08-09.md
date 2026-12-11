# Stage2 self-hosted binary segfaults in VulkanBackend.init; seed interprets it correctly

## Triage 2026-09-13
OPEN, out of scope for this lane: needs a working self-hosted stage2 binary
(build/bootstrap/stage3/.../stage2-runtime-authority/simple) plus a Vulkan
GUI backend to reproduce -- this worktree has no self-hosted stage2 artifact.
Left OPEN.


- **ID:** stage2_binary_vulkan_backend_init_segfault_2026-08-09
- **Status:** SUPERSEDED 2026-12-11 by
  `pure_simple_interpreter_has_no_rt_vulkan_binding_2026-12-11` (see the last
  section). If the self-hosted AOT native-build VK probe hits a SIGSEGV, reopen
  this record. Earlier status: OPEN — p3fix-lane BLOCKED, verbatim grant
  recorded 2026-11-11.
- **Found by:** gui/web/2D vulkan showcase sweep, 2026-08-09
- **Area:** pure-Simple self-hosted runtime (stage2 authority binary) ×
  `std.gpu.engine2d.backend_vulkan` SFFI path
- **Severity:** high for the self-hosted lane — any engine2d Vulkan render
  under `build/bootstrap/stage3/x86_64-unknown-linux-gnu/stage2-runtime-authority/simple`
  crashes; the same source runs correctly under the Rust seed

## Symptom

`web_standards_showcase_gui.spl` with `SIMPLE_GUI_BACKEND=vulkan` exits
silently with code 101 (no error line, log ends after module-init warnings)
under the stage2 binary. Minimal reproducer exits 139 (SIGSEGV):

```simple
use std.gpu.engine2d.backend_vulkan.{VulkanBackend}
fn main() -> i64:
    var backend = VulkanBackend.create()
    if not backend.init(64, 64):        # <- segfaults here (stage2)
        return 1
    backend.clear(0xFF204060u32)
    backend.draw_rect_filled(8, 8, 16, 16, 0xFFCC3020u32)
    val px = backend.read_pixels()
    if px[16 * 64 + 16] == 0xFFCC3020u32 and px[0] == 0xFF204060u32:
        print "VK_PROBE PASS"
        return 0
    3
```

## Control (same probe, Rust seed
`src/compiler_rust/target/bootstrap/simple` after the 2026-08-09
flat-namespace fixes)

No crash; `VK_PROBE PASS` — init/clear/rect/readback all correct on the
llvmpipe device. So the Vulkan backend and its SFFI bindings are sound; the
defect is in the stage2 binary's execution of this path (its interpreter or
the code it JITs — the probe logs the known
`Engine2DReadback.device_identity` HIR field-inference fallback first, so the
module runs interpreted in both binaries).

## Notes

- The stage2 binary predates the 2026-08-09 seed fixes; the pure-Simple
  compiler likely carries the same flat-registry assumptions
  (seed_flat_namespace_trait_struct_collision_2026-08-09). Whether this
  segfault is that same family or a separate runtime bug is undiagnosed —
  the self-hosted redeploy is blocked by the bootstrap repair lane, so no
  fixed self-hosted binary exists to bisect with.
- The deployed `bin/simple` (2026-07-16) segfaults even on
  `run`-ing a hello-world — a separate, older staleness symptom.

## Repro

```
S=build/bootstrap/stage3/x86_64-unknown-linux-gnu/stage2-runtime-authority/simple
$S run /tmp/vk_probe2.spl        # exit 139, prints "create..." "init..." then dies
src/compiler_rust/target/bootstrap/simple run /tmp/vk_probe2.spl   # VK_PROBE PASS
```

## Triage 2026-11-11 (p3fix lane boot24)

**Verdict: BLOCKED (verbatim grant). Fresh re-verification at tip
6233df4b9f9ea — reproduction still requires a bootstrap-produced
self-hosted stage2/stage3 artifact plus a Vulkan-capable host; neither
is reachable from this Windows p3fix worktree (in-lane bootstrap runs
forbidden by campaign policy; no Vulkan device exercised here).**

Fresh checks this pass:

- No self-hosted artifact in-tree: `build/bootstrap/` does not exist in
  a fresh checkout of this tip, so there is no stage2 binary to bisect
  against. Prior-lane dispositions agree and are re-confirmed rather
  than re-diagnosed: 2026-11-05 bs-worker ("deferred: many Vulkan
  landings since; not re-verified on stage2") and 2026-11-06 bsB ("left
  open: needs GPU host + stage2 run; non-bootstrap-blocking").
- `std.gpu.engine2d.backend_vulkan` remains substantially evolved at
  this tip (`VulkanBackend` class at `backend_vulkan.spl:228`,
  `create()` at :565, headless/window/external SFFI init variants at
  :80-81), so the 2026-08-09 symptom may or may not survive on the
  current frozen stage2 — unverifiable without the artifact.

Grant carried verbatim for the sanctioned bootstrap/stage-chain lane
(Vulkan-capable host, llvmpipe acceptable; probe source in the Symptom
section above):

```
S=build/bootstrap/stage3/x86_64-unknown-linux-gnu/stage2-runtime-authority/simple
$S run /tmp/vk_probe2.spl        # expect VK_PROBE PASS, not exit 139
src/compiler_rust/target/bootstrap/simple run /tmp/vk_probe2.spl   # control: VK_PROBE PASS
```

Re-run against the CURRENT frozen stage2 (or first admitted stage3) so
the "many Vulkan landings since 2026-08-09" question is answered with
evidence; close this record only on `VK_PROBE PASS` from the
self-hosted binary.

## 2026-11-26 attempt on Linux aarch64 NVIDIA GB10 (gpuvk lane) — still unverified on Stage 2

Host: real NVIDIA Vulkan driver (`nvidia_icd.json`, PCI `10de:2e12`), worktree on release/1.0.0
`79445b063c4`. The probe is the Symptom section's program plus progress prints. Place it under the
checkout, because `native-build` refuses an entry outside the git root (`SCV-E-ADMISSION:
source-inventory-scope-unsupported`):

```simple
use std.gpu.engine2d.backend_vulkan.{VulkanBackend}
fn main() -> i64:
    print "create..."
    var backend = VulkanBackend.create()
    print "init..."
    if not backend.init(64, 64):
        print "VK_PROBE INIT_FAIL"
        return 1
    backend.clear(0xFF204060u32)
    backend.draw_rect_filled(8, 8, 16, 16, 0xFFCC3020u32)
    val px = backend.read_pixels()
    if px[16 * 64 + 16] == 0xFFCC3020u32 and px[0] == 0xFF204060u32:
        print "VK_PROBE PASS"
        return 0
    print "VK_PROBE WRONG_PIXELS"
    3
```
(this run used the path `build/vkprobe/vk_probe2.spl`).

**Control (Rust seed `/home/yoon/.cache/cargo-target-wr-seed1126b/release/simple`, sha256 prefix
`fb80903917d6d5f5`):**

- `SIMPLE_EXECUTION_MODE=interpret seed run`: `create...` `init...` `VK_PROBE PASS`.
  The backend and its SFFI are sound on this host.
- `seed run` (default JIT lane): `VK_PROBE INIT_FAIL` (rc=1, no crash). This is the existing
  record `vulkan_instance_init_fails_under_run_but_not_test_2026-08-25`, not this one.

**Stage 2 lane mismatch:** the admitted aarch64 Stage 2 binary (sha256 `53e9e2e7513658f1…`,
built from `4995f23e7ccd`, receipts `stage2-admission` / `stage2-sanity: pass`) is the bootstrap
CLI. It exposes only `compile` and `native-build`, so this record's `$S run` repro cannot be
replayed as written. The closest self-hosted path is `SIMPLE_BOOTSTRAP=1 $S native-build` of the
probe followed by running that executable. That tests the AOT code the self-hosted compiler emits,
not an interpreter.

**Result:** the native-build was killed by its 3600 s timeout before it linked. The probe's
closure is 402 modules; parse, closure and HIR finished, and 74 per-module `mir-child` native
compiles completed in the hour. So there is no executable yet, and **neither 139 nor PASS has
been observed** from a self-hosted binary. Status stays **open**.

Close only on `VK_PROBE PASS` from the Stage 2-built executable. An exit of 139 confirms this
record. `INIT_FAIL`, or unresolved `rt_vulkan*` symbols at link, means the record cannot be
verified on this artifact; name that gap rather than closing.

## 2026-12-07 Re-verification (goal-a3-a2-4, linux-aarch64 NVIDIA Thor)

- Host ICD `/etc/vulkan/icd.d/nvidia_icd.json`: `NVIDIA Thor` (`vendorID = 0x10de`, driver `595.78`).
- Rust seed `SIMPLE_EXECUTION_MODE=interpret`: `VK_PROBE PASS` (exit 0). `SIMPLE_JIT_STRICT=1`: `INIT_FAIL` (`[engine-demotion] reason=hybrid-interp-splice detail=rt_bytes_alloc,rt_vulkan_selected_device_index`, exit 1).
- `test/01_unit/lib/gc_async_mut/gpu/engine2d/backend_vulkan_drawing_spec.spl` (seed interpreter): `44 passed, 0 failed`.
- Prebuilt Stage-3 CLI (`/home/yoon/dev/simple/bin/simple`) exposes only `compile` and `native-build` (no `run`); `timeout 300s` `native-build` of `vk_probe2.spl` exited `124` after 1 of ~215 modules. Status remains **OPEN**.

## 2026-12-08: `VulkanBackend.init` pre-session guards & prevention spec (`work/goal-fix-p2-opt-struct-20261208`)

- Inspected `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan.spl` post-PR #15466 (`bacbb1d886b`) and `src/lib/gc_async_mut/gpu/engine2d/vulkan_session.spl`:
  - `init` and `_init_shared` previously constructed and initialized a native `VulkanSession` before `_init_with_session_impl` checked `self.initialized`, `self.owns_session`, and `width <= 0 or height <= 0`; `_init_with_session_impl` also lacked the `total_i64 > 2147483647` i32 overflow guard before calling `vulkan_sffi_create_buffer`; and `read_pixels_with_source` did not fail-closed when `not self.initialized` (outside active `completion_unknown` quarantine).
- Added `_validate_init_preconditions(width, height)` and wired it into `_init_shared`, `init`, and `_init_with_session_impl`, plus fail-closed `not self.initialized or self.w <= 0 or self.h <= 0` handling (after `completion_unknown` quarantine check) in `read_pixels_with_source`.
- Added prevention spec `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_init_guard_prevention_spec.spl`.
- Verified (`--mode=interpreter`):
  - `test/01_unit/lib/gc_async_mut/gpu/engine2d/vulkan_init_guard_prevention_spec.spl`: 5/5 PASS
  - `test/01_unit/lib/gc_async_mut/gpu/engine2d/backend_vulkan_drawing_spec.spl`: 44/44 PASS
- Stage2 status: prebuilt `/home/yoon/dev/simple/bin/simple --help` continues to expose only `compile` and `native-build` (no `run`), so Stage2-built `VK_PROBE PASS` verification remains pending. Status stays **OPEN**.

## Update 2026-12-11 (sub4-p2-native-verify, linux aarch64) — SIGSEGV gone, init fails; stays OPEN

- **Binary:** the deployed `bin/simple` is the Rust seed, so it was not used
  for the self-hosted leg. The self-hosted leg used the stage2-admitted binary
  `/home/yoon/dev/simple-stage2-unblock/build/s2tip/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`:
  132965360 B, built 2026-12-11 09:36 from `8a7484785a2`, sha256 `b7e200439cbbe154…`.
  It has `run` and 150 real `rt_vulkan_*` symbols. Source: release/1.0.0
  `6cba93d6007`. Every run was capped with `MemoryMax=12G`.
- **Run 1** (the reproducer above, plus INIT_FAIL/MISMATCH prints) failed at HIR
  with rc=1: 19x `E_ATTR_REQUIRED_UNINIT` in
  `src/lib/gc_async_mut/gpu/engine2d/backend_vulkan_spirv.spl`. Its two
  `BackendProbeResult(...)` constructions omitted the required
  `has_compute`/`has_graphics`/`has_present`. Fixed in this branch, with the
  same values `BackendProbeResult.create` uses.
- **Run 2** (after the fix): **no SIGSEGV**. It prints `INIT_FAIL`, taking
  4:13 wall and 2.36 GB RSS.
- **Run 3** (`VK_ICD_FILENAMES=.../lvp_icd.json`): `INIT_FAIL`.
- **Control:** the seed with `SIMPLE_EXECUTION_MODE=interpret` on the same
  probe prints `VK_PROBE PASS`.
- **Side finding:** the stage2 process exited 0 even though `main` returned 1.
- **Remaining:** `VulkanBackend.init` returns false only on the self-hosted
  binary. Diagnosing why is the next step.

## 2026-12-11 sub4-p2-deep: SUPERSEDED by the pure-HIR interpreter rt_vulkan record

- **Binary:** stage2-admitted
  `/home/yoon/dev/simple-stage2-unblock/build/s2tip/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
  (132965360 B, mtime 2026-12-11 09:36, sha256 `b7e200439cbbe154…`). Source
  was worktree `fd1e1692036`, and every run was capped at `MemoryMax=12G`.
- **No SIGSEGV.** The probe was extended to print `session.init_error` and
  `backend.last_error`. It gave `session status=1 valid=false err=[availability]`,
  then `VK_PROBE INIT_FAIL last_error=[Vulkan shared session initialization failed: availability]`.
  The process exited 0 (see `stage2_admitted_run_exit_code_ignores_main_return_2026-12-11`).
- **Failing step:** step 1, `vulkan_sffi_is_available()`. The self-hosted `run`
  executes user code in the pure-Simple HIR interpreter on every lane we tried:
  the default, `SIMPLE_EXECUTION_MODE=jit` and `=cranelift` all report
  `rt_atomic_int_new` = 2097152 (`INTERP_ATOMIC_HANDLE_BASE`). That interpreter
  has no `rt_vulkan_*` ABI binding, so a direct call raises
  `unbound extern function: rt_vulkan_is_available (no runtime binding)`.
  `_vk_is_pure_hir_interpreter()` in `sffi_vulkan.spl` (`96d21cd1011`,
  2026-12-09) catches this first and reports the backend as unavailable. The
  seed interpreter binds the same externs natively and passes, with
  `rt_vulkan_is_available=true` and `device_count=1`.
- **Verdict:** neither a codegen bug nor a Vulkan-library bug, so `src/` is
  unchanged. This record's close line asks for `VK_PROBE PASS`. That cannot
  be met on this lane, because the extern surface does not exist there. The
  criterion therefore moves to
  `pure_simple_interpreter_has_no_rt_vulkan_binding_2026-12-11`, which has the
  full reproducer and both outputs.
- **Why the SIGSEGV is gone (inferred, not proven):** in 2026-08, an unbound
  extern returned a silent nil (unregistered_extern_silent_nil class), which
  was then used as a Vulkan value. The 2026-12-04 owner decision made unbound
  externs an error, and the 2026-12-09 gate stops before any such call. The
  crash site is now unreachable on every self-hosted run lane, so no
  reproducer or prevention spec can exercise it.
- **Not tested:** the self-hosted AOT path, i.e. `native-build` the probe and
  run the executable. That build exceeded 3600 s on 2026-11-26. This check now
  belongs to the new record.
