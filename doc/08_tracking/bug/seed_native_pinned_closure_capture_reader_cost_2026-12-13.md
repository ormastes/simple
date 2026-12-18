# Fixed · Pinned C closure capture reads cost 35% more CPU on the tight reader fixture

**Status:** FIXED (P2).

Todo 1125. On Linux AArch64, an 80-million-call reader took median user CPU from 0.69 s to 0.93 s when generated Cranelift closure operations used the verified C descriptor. The retained-argument check and numeric output agreed. This measures a hot loop repeatedly reading one captured integer, with no text allocations inside that loop.

## Reproduce

Start with `test/fixtures/native/pinned_c_closure/captured.spl`. Replace `f(source.substring(0))` with `f(source)`, increase the reader count from 1,000 to 80,000,000, and set the expected sum to 480,000,000. The file used here has SHA-256 `e0d851c78d4790f5ef904a17751968a512c8c07efc450fd5d74d46b2a32bc2fd`.

Compile both executables using the same seed and `compile --native --backend=cranelift --no-strip --map`. For the legacy executable set `SIMPLE_CORE_RUNTIME_PATH` to the capsule directory. For the pinned executable supply `--c-runtime-capsule=DIR`. Inspect both linker maps to establish the selected C archive. Warm both binaries and alternate six timed runs each. All runs printed `read=480000000 kept=24 count=2`.

| Input or output | SHA-256 |
| --- | --- |
| Development seed at measurement | `2c26e690f65b0568bea0a93abb32c7e559140bc8429d664b0584746ac9594bf4` |
| C archive for both links | `38cb9788e2662f1ed06e039f258831059ecf4382cb1baf52f4b41b24f56deda3` |
| Capturing legacy ELF | `4c5b70b8298730b1a3bb95e9d874feddcd011679dc8f74a8b161457609b5eba3` |
| Capturing pinned ELF | `f940da1577369ecddd936369543b2730347e` |

| Calls | Legacy user seconds | Pinned user seconds |
| --- | --- | --- |
| Capturing callback | 0.69, 0.69, 0.67, 0.70, 0.69, 0.69 | 0.93, 0.93, 0.93, 0.95, 1.85, 0.93 |
| Named callback without captures | 0.52, 0.53, 0.53, 0.53, 0.51, 0.53 | 0.55, 0.53, 0.53, 0.53, 0.54, 0.53 |

The named callbacks add or subtract three directly. Their legacy object has no get/set-capture relocations. The capture-bearing pinned loop goes through the C descriptor and its registry-validating getter for each hydration. The measurements do not separate dispatch from validation cost. Median RSS for the capturing binaries was 902 and 1,104 KiB respectively.

## Resolution evidence

Compare matched C-backed binaries on both fixtures, preserving the tagged capture bits, shared registry checks, foreign-handle refusal and authored extern linkage. Any amortized capture access needs a lifetime proof from the C allocation owner. A C layout change must remain independent of the Rust closure layout.

### Root cause and fix (2026-12-18)

1. **Root cause:** In `Pinned` mode (`--c-runtime-capsule`), Cranelift skipped the direct inline closure capture read path and emitted `rt_seed_closure_abi_v1()` + `abi->get_capture(closure, idx)` per capture access (twice per iteration in `callback_outlined_7`: `offset` and `STASH`), paying two indirect ABI lookups, two function calls, and two full `rt_core_is_registered_immortal_ptr` scans per loop iteration.
2. **C-owned layout & MRU fast validation (`src/runtime/runtime.h`, `src/runtime/runtime_native.c`):**
   - Preserved `RtSeedClosureAbiV1` (`rt_seed_closure_abi_v1`) unchanged.
   - Exported `rt_seed_closure_layout_v1` (40-byte reloc-free `.rodata` `RtSeedClosureLayoutV1` descriptor carrying ABI version, struct size, `RT_VALUE_TAG_MASK`/`RT_VALUE_TAG_HEAP`, `kind`/`capture_count`/`captures` offsets, `RT_VALUE_HEAP_CLOSURE`, count width flag, MRU slot count, and `__libc_single_threaded` support flag) with `_Static_assert` verification.
   - Exported `_Alignas(64) _Atomic uintptr_t rt_seed_closure_st_recent_v1[4]` (`core_immortal_st_recent`) and maintained MRU promotion to slot `0` on `rt_core_closure_create` and `core_immortal_st_recent_has` hits, plus fail-closed eviction (`core_immortal_st_recent_forget`) on `rt_closure_release_fresh` and `rt_transient_array_scope_end`.
3. **Capsule discovery & Cranelift guarded fast path (`capsule.rs`, `closure_abi.rs`, `body.rs`, `pinned_fold.rs`):**
   - `NativeCapsule::open` verifies `rt_seed_closure_st_recent_v1` and parses `rt_seed_closure_layout_v1` from `runtime_native.o` (C layout remains 100% independent of Rust closure structs).
   - `ClosureOp::bind_get_capture` emits an inline fast path guarded by `*__libc_single_threaded != 0`, heap-tag check, `ptr == rt_seed_closure_st_recent_v1[0]`, `actual_kind == closure_kind` (checked in `hdr_block` *before* entering `cnt_block` so smaller non-closure immortals never read `count_offset` OOB), and unsigned/signed `idx < capture_count`, reuses per-block `ValidatedClosure` validation across sequential reads of the same closure, and falls back to `rt_seed_closure_abi_v1()->get_capture` (`emit_pinned_slow`) on any miss, multi-threaded execution, or out-of-bounds/invalid pointer. `check_definitions` protects `rt_seed_closure_layout_v1`, `rt_seed_closure_st_recent_v1`, and `__libc_single_threaded` against authored overrides.

### Paired Linux x86_64 80M-call results (before vs after)

Seed binary after fix: `5cbc04e853c5cf0e083a10946e1b161bd29e64ef3c99493cab5958c7c13431c1` (`target-closure/release/simple` built from `65eede6440b70567afe773d51f74aed656cd3365`); verified C archive: `d5cee3fa6800b9669b66ba067e525f6951948250fcb2ed6d9a2aa68a0a562197`; 80M fixture SHA-256: `e0d851c78d4790f5ef904a17751968a512c8c07efc450fd5d74d46b2a32bc2fd`. All runs printed `read=480000000 kept=24 count=2`.

| Phase (Linux x86_64) | Legacy user seconds (median, max RSS) | Pinned user seconds (median, max RSS) | Pinned / Legacy |
| --- | --- | --- | --- |
| Baseline capturing (`base_cap_*`) | 2.08, 2.09, 2.08, 2.06, 2.08, 2.08 (**2.08s**, 1628 KiB) | 3.37, 3.19, 3.36, 3.19, 3.14, 3.17 (**3.19s**, 1628 KiB) | **1.534x** (+53.4%) |
| Baseline named control (`base_named_*`) | 1.83, 1.71, 1.71, 1.76, 1.74, 1.72 (**1.73s**, 1628 KiB) | 1.72, 1.70, 1.72, 1.79, 1.72, 1.73 (**1.72s**, 1628 KiB) | 0.994x |
| After fix capturing (`p1_cap_*`) | 1.98, 1.94, 1.96, 1.96, 1.96, 1.97 (**1.96s**, 1628 KiB) | 1.87, 1.87, 1.84, 1.85, 1.84, 1.85 (**1.85s**, 1628 KiB) | **0.944x** (**-42.0%** vs 3.19s; **0.889x** vs 2.08s; RSS **1.00x**) |
| After fix named control (`p1_named_*`) | 1.60, 1.63, 1.63, 1.60, 1.61, 1.60 (**1.605s**, 1628 KiB) | 1.65, 1.65, 1.66, 1.63, 1.64, 1.63 (**1.645s**, 1628 KiB) | 1.025x |

- Isolated capture-read delta (`capturing - named`): **+0.205s** (pinned: `1.85 - 1.645`) vs **+0.355s** (legacy: `1.96 - 1.605`), eliminating the +1.12s baseline capture-read penalty.
- Note: Linux AArch64 hardware was not re-measured in this Linux x86_64 lane.

### Verification

- `cargo test -p simple-compiler --lib closure`: `102 passed; 0 failed; 1 ignored` (includes `fast_get_capture_executes_custom_layout_and_fails_closed`, `fast_get_capture_checks_kind_before_loading_count_and_avoids_oob`, and `check_definitions_rejects_authored_fast_descriptor_override`).
- `cargo test -p simple-compiler --lib native_binary`: `58 passed; 0 failed`.
- `src/runtime/test/rt_closure_fast_abi_safety_selfcheck.c` + `test/02_integration/runtime/pinned_closure_fast_abi_safety_spec.spl`: `32/32 ok`, `SELFCHECK PASSED (0 failures)` (valid MRU promotion, forged, released, scope-reclaimed, corrupted `kind`/`capture_count`, non-closure handle, out-of-bounds, and multi-threaded `pthread_create` fail-closed fallback).
- `scripts/check/build-core-c-bootstrap-runtime-capsule.shs`: `80` checks executed, `repeated_build_equal=true`, `rt_closure_fast_abi_safety_selfcheck=pass`.
- `scripts/check/check-native-c-runtime-capsule-binding.shs`: `STATUS: PASS native C capsule binding`.
- `test/01_unit/compiler/backend/cranelift_pinned_closure_fast_abi_spec.spl` (4/4 passed) & `test/03_system/check/core_c_bootstrap_runtime_capsule_contract_spec.spl` (6/6 passed).
- All 5 fixtures under `test/fixtures/native/pinned_c_closure/*.spl` compiled and passed with `--c-runtime-capsule`.
