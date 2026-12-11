# native-build SIGSEGV entering MIR lowering on the CUDA backend closure (exit 139)

- **Date:** found 2026-10-10. Filed as its own record 2026-11-22, because until
  then it was tracked only inside `cuda_optimizer_surface_owner_2026_10_10.md`.
- **Status:** RESOLVED-DISAPPEARED 2026-12-11. A pure-Simple producer completed
  MIR 498/498 and codegen 447/447 with no SIGSEGV (see the last section).
  Earlier status: open, reproducibility untested.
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

## 2026-12-11 sub4-p2-deep: RESOLVED-DISAPPEARED

- **Producer:** the pure-Simple stage2-admitted binary
  `/home/yoon/dev/simple-stage2-unblock/build/s2tip/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`
  (132965360 B, mtime 2026-12-11 09:36, sha256 `b7e200439cbbe154…`).
  Source: worktree `fd1e1692036` (release/1.0.0).
- **Recipe:** the same as the 2026-12-11 pure-Simple leg above (`--threads 4`),
  with `SIMPLE_PARSE_SHARDING=0 SIMPLE_BOOTSTRAP=1 SIMPLE_BOOTSTRAP_WHOLE_PROGRAM=1 SIMPLE_NO_STUB_FALLBACK=1 SIMPLE_SCV_INVENTORY_COLD_INIT=1`
  and a fresh `SIMPLE_CACHE_SCOPE`. The run was capped at `MemoryMax=12G` with a 7200 s timeout.
  - Other runs from this lane overlapped the HIR phase:
    - one stage2 Vulkan probe (about 5 min, 2.4 GB);
    - three stage2 diagnostic runs of about 7 s each;
    - one seed interpret control.
- **Result:**

  | Phase | Result |
  |---|---|
  | HIR | 498/498 |
  | MIR | 498/498 succeeded, `failed=0`, done at 3297 s |
  | LLVM codegen | 447/447 objects |

  - Wall time 1:18:15; max RSS 10.6 GB.
  - The finished log was grepped for SIGSEGV, Segmentation, signal 11, exit
    code 139 or 117, and Killed. There were **0 matches**. Every non-zero exit
    in the log is the code-1 link failure.
  - Caveat: the worker-stderr replay had about 1.19 MB truncated from its middle.
- **Exit 1 is at link only:** `ld.lld: error: undefined symbol: __simple_main`.
  `cuda_backend.spl` defines no `main`; that much is verified. The link failure
  comes from the entry's shape, not from the MIR crash.
- **Parity gap, not a bug:** the Rust leg silently adds a stub when `main` is
  missing, while the pure-Simple leg fails the link on `__simple_main`. The
  pure-Simple behaviour is the correct one.
- **Why resolved-disappeared, with no reproducer or prevention spec:** the
  crash no longer occurs on the Rust seed (2026-12-08, 2026-12-11) or on the
  pure-Simple producer (this run). The only trigger ever observed is a
  498-module closure MIR lowering, which takes about 55 min. A spec cannot
  run that, and a smaller closure has never crashed. The original root cause
  was never identified.
