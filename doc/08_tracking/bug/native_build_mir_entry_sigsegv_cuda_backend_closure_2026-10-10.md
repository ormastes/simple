# native-build SIGSEGV entering MIR lowering on the CUDA backend closure (exit 139)

- **Date:** found 2026-10-10. Filed as its own record 2026-11-22, because until
  then it was tracked only inside `cuda_optimizer_surface_owner_2026_10_10.md`.
- **Status:** open, reproducibility untested. A current producer has not reached
  this point: the 2026-11-22 runs stopped earlier, from OOM at MIR 200/514 under
  8G and from SIGSEGV at HIR 82/514 under 20G.
- **Severity:** P2. Blocks a native object for `src/plugins/backend_cuda/cuda_backend.spl`.

## Original evidence (2026-10-10, recorded in cuda_optimizer_surface_owner_2026_10_10.md)

- Producer: an unadmitted pure-Simple explicit-call-types diagnostic candidate,
  sha256 `72b495b3f2cbb72b3a1f8c6bf01e7962a4d38fda17d905a2c7a0e004c066c6a5`.
- Recipe: `native-build --source src/compiler --source src/app --source src/lib
  --source src/plugins/backend_cuda --source src/compositions/kernel_llvm_cranelift
  --entry-closure --entry src/plugins/backend_cuda/cuda_backend.spl --threads 10`
  with `SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_SCV_INVENTORY_COLD_INIT=1`.
- HIR 157/157 passed. Monomorphization: 2 generic functions, 24 calls,
  9 specializations, 0 unresolved.
- Then the worker died with SIGSEGV (exit 139, build exit 117) during MIR
  lowering, and no binary was produced.
- An independent SMF path (producer sha256 `8288ec48e1ee0ef9...`) failed the same
  way: SIGSEGV entering MIR lowering.

## Next step
Re-run the recipe on a current producer, without the 8G cap and without the
20G HIR crash (`native_build_hir_sigsegv_under_20g_cgroup_cuda_port_closure_2026-11-22`),
and see whether MIR entry still crashes. If it does, take a backtrace.

## Update 2026-12-08 (ARM64 Linux, `work/goal-fix-p2-coverage-seed-20261208`)

- **Rust seed `native-build` diagnostic:** Ran `SIMPLE_NATIVE_BUILD_RUST=1`
  `native-build --source src/compiler --source src/app --source src/lib --source src/plugins/backend_cuda --source src/compositions/kernel_llvm_cranelift --entry-closure --entry src/plugins/backend_cuda/cuda_backend.spl --threads 4 --output /tmp/cuda_rust_v.out`:
  - Compiled `498/498 (178 cached, 320 fresh, 0 failed)` modules including
    `[entry] src/plugins/backend_cuda/cuda_backend.spl` in `114.1s` with **no SIGSEGV** at HIR or MIR entry.
  - Failed at the final link step only because `clang++` is not installed on
    this ARM64 host (`failed to spawn clang++ ... _main_stub.c: No such file or directory (os error 2)`).
- **Pure-Simple `native-build`:** exited `0` without diagnostics after
  `enum-bare-name-ambiguous` warnings and produced no output artifact.
- **Interpreter check:** `test/01_unit/compiler/backend/cuda_backend_port_spec.spl --mode=interpreter`
  passed `3 total, 3 passed, 0 failed`.
- **Status:** stays `open` (2026-10-10 MIR-entry SIGSEGV no longer reproduces in
  Rust seed compile; full native link on ARM64 awaits `clang++` / pure-Simple output verification).

## Update 2026-12-11 (sub4-p2-native-verify, linux aarch64, release/1.0.0 `6cba93d6007`)

Both runs were capped with `MemoryMax=12G` and run serially.

- **Rust leg:** the note-4 recipe, run with the deployed seed `bin/local/simple`
  (sha256 `c51f041049ac5486…`, seed-rev `02c60c366cd`).
  - Exit 0: compiled 497/497 with 0 failed and **no SIGSEGV**, and **linked via
    clang** to a 241 KB binary.
  - Time 239.9 s (230.7 compile + 9.1 link); max RSS 0.56 GB.
  - The binary runs with rc=0. `cuda_backend.spl` has no `main`, so only the
    stub main executed.
- **Pure-Simple leg:** the same recipe, run with the stage2-admitted binary
  `/home/yoon/dev/simple-stage2-unblock/build/s2tip/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
  (sha256 `b7e200439cbbe154…`, built from `8a7484785a2`).
  - Environment: `SIMPLE_PARSE_SHARDING=0 SIMPLE_BOOTSTRAP=1 SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1
    SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_SCV_INVENTORY_COLD_INIT=1`, with a cold
    cache scope.
  - HIR passed 497/497. MIR was **entered without SIGSEGV** and reached
    320/497 with 0 failed.
  - It then hit the 2400 s timeout (rc=124; max RSS 0.92 GB). Single MIR
    modules took up to ~165 s.
- **Status:** stays open. The MIR-entry SIGSEGV did not reproduce on either
  producer. Closing still needs a completed pure-Simple build artifact, which
  needs more than 40 min or a faster MIR.
