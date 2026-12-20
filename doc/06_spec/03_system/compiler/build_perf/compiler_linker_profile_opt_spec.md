# Build Performance Wave 4B: Compiler & Linker Profile Optimizations

**Spec:** [compiler_linker_profile_opt_spec.spl](../../../../test/03_system/compiler/build_perf/compiler_linker_profile_opt_spec.spl)

## Scenarios Verified

1. **Strict Prebuilt Stdlib Interface Digest Admission (`REQ-BP-W4B-001`)**
   - Rejects placeholder `iface_digest: "unknown"` via `std_archive_admit_strict_v1`.
   - Computes real canonical `iface_digest` from `.spl` unit interface layers and passes strict admission.
2. **Clean No-Git Native SCV Mode (`REQ-BP-W4B-002`)**
   - Keeps default `source-inventory-root-not-git` refusal intact on non-Git trees.
   - Admits clean exported trees cleanly via `SIMPLE_SCV_MODE=native` / `--scv-native` with 0 `git` spawns.
3. **3-Way Packaging Orthogonality & Phase Spans (`REQ-BP-W4B-003`)**
   - Separates compiler packaging (`standalone`/`bootstrap`), linker invocation (`external`/`lld`/`internal`), and target runtime linkage (`static`/`shared`) in `NativeBuildPackagingContractV1` SDN output alongside `PhaseSpanTrackerV1`.
4. **Minimal `rt_core` vs `rt_full` C Runtime Archive Split (`REQ-BP-W4B-004`)**
   - Separates UI/GPU/media C owners (`runtime_glfw`, `runtime_sdl2`, `runtime_sdl3`, `runtime_audio`, `runtime_image`, `runtime_font`, `runtime_framebuffer`, `runtime_directx_core`, `runtime_rocm`, `runtime_renderdoc`) out of `rt_core` and binds split identity into runtime object cache keys, failing closed to `rt_full` on uncertain inputs.
5. **Linker Strategy & SDN Replay Manifests (`REQ-BP-W4B-005`)**
   - Resolves `auto` -> `latency` (`<= 8` objects) vs `throughput`, applies bounded `--threads=2` only on LLD/mold, and emits SDN replay manifests when `SIMPLE_LINK_REPLAY_MANIFEST_OUT` is configured.
