# Agent Task Breakdown — Pure Simple Runtime, Startup & Bootstrap (Carbon)

**Date:** 2026-12-10 (synchronized 2026-12-11 KST)  
**Target Branch:** `release/1.0.0` (synced `b3e6a1b885d`)  
**Sidecar Lanes:** Bounded mechanical sidecars (census extraction, script/workflow reachability scans, `objdump`/relocation table diffs) permitted **after** high-capability schema freeze; high-capability review is **mandatory** before accepting any exclusion, generated manual, family cutover, or done mark.  
**Merge Owner:** Primary execution session per milestone wave (`PRSB-W0`..`PRSB-W9`)  
**Final Reviewer:** High-capability review against `gh pr diff`, link maps, separate-artifact dual-run, and dual-baseline perf/memory/storage gates (`P0=0`, `P1=0` required before merge)  
**Carbon Replan:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md)

---

## Wave-by-Wave Agent Assignment (`PRSB-W0`–`PRSB-W9` / `M0`–`M5`)

| Wave | Milestone | Parallel? | Owner Lane | Concrete Deliverables | Verification Gate |
|---|---|---|---|---|---|
| **PRSB-W0** | **M0** | Sequential Gate | Release + Compiler + Tooling Lead | Pin `release/support.sdn` channel matrix, `v1` ABI promises, build/SDK/seed identities, `simple-script-disposition/v1` full tree census, process traces, and dual-baseline budgets; seed 4 negative controls. | Every Tier-1 cell has baseline or named blocker; all 4 negative controls fail cleanly (`missing_provider`, `forbidden_interpreter`, `slow_path`, `oversized_bundle`). |
| **PRSB-W1** | **M1 (Pilot 1)** | Parallel with W2, W3 | Runtime Core Owner (`simple_common` / `simple_core`) | Extend `llvm_native_link_runtime_owner.spl` for family-granular `simple` selection; strip libc & `spl_load_*` externs from `core_array.spl`; align `simple.dense.array_len` fast path & cold path. | `rt_array_len` parity across interpreter/JIT/AOT relocations; invalid-input & allocation count == 0; paired speed & bytes `<=` C/Rust baselines. |
| **PRSB-W2** | **M1 (Pilot 2)** | Parallel with W1, W3 | Startup & MIR Target Owner (`compiler_mir`, `compiler_codegen`) | Promote `mir_target_hir_asm_guard.spl` to authoritative target selection; retire `CMakeLists.txt` pointer-size fallback; qualify Linux x86_64 `@naked` `start.spl` + pure-Simple `crt_common`. | `check-naked-no-prologue.shs`, `objdump` relocations, `argv`/init/fini/exit output, wrong-target & unwanted-`ret` negative controls, cold start & size PASS. |
| **PRSB-W3** | **M1 (Pilot 3)** | Parallel with W1, W2 | Bootstrap & SOSIX Owner (`simple_nogc_async_mut`, `app/shs`) | Qualify `tool-code-authority.spl` & `hello-sanity-matrix.spl` on earliest seed; implement SOSIX `ProcessSessionSupervisorV1` (POSIX `setsid`/cgroup + Windows Job Object, zero MSYS `sh.exe`/Perl). | Runaway grandchild reaping, interrupted-run cleanup, exact exit propagation, and whole-tree memory accounting match independent oracle. |
| **PRSB-W4** | **M2** | Depends on W2, W3 | Bootstrap + Packaging Owner | Ship external-trust-anchored `phase1.sh`/`phase1.bat`, equivalent `phase1.shs`, genuine SHS `bootstrap.shs` + compiled `src/app/bootstrap_manager/`; produce Simple-built seed & offline kit. | Native vs SHS cold-start convergence; P1–P5 & optional P6/P7 offline; clean SDK creates, builds, tests, and packages a fresh project; two-root identical-config payload parity. |
| **PRSB-W5** | **M3 (Values & Memory)** | Depends on W1, W4 | Runtime Memory & Collections Owners | Migrate bytes, UTF-8, integer/hash kernels, then `ownership_mem` family (tags, alloc/free/realloc, refcounts, pools, pinning, GC hooks) with cross-owner boundary guards. | Cross-owner mismatch rejected; zero-size/large/aligned/OOM/leak/contention/teardown & dual-baseline `UCB95 <= 1.000` PASS. |
| **PRSB-W6** | **M3 (Host Effects)** | Parallel with W5 after W4 | SOSIX & Dual-Run Owners | Build separate-artifact `FsEffect` + `dual_runner.spl` harness; migrate `read_only_file_view` (`rt_file_view_*` C & Rust) then fs/mmap/stdio/clock/proc/net/thread leaves; close sentinel-vs-raise bug. | Independent OS probes pass for both C and Rust backings; descriptor pinning, no-follow, and silent-no-write negative control verified. |
| **PRSB-W7** | **M3 (Targets, Concurrency, Scripts)** | Parallel lanes post-W4 | Target + Concurrency + CI/Tooling + Census Sidecars | Qualify Windows x64/MSVC RC startup + Arm64/RV64/macOS/FreeBSD/baremetal; migrate TLS/parking/atomics/channels/dynload/JIT/panic/Spy, SIMD/crypto, and remaining build/CI/generator scripts. | High-capability review of all sidecar censuses; every supported matrix cell has a receipt; clean-room CI (forbidden interpreters removed from `PATH`) PASS. |
| **PRSB-W8** | **M4** | Depends on W5–W7 | Release + Packaging + Loader Owners | Cut over ABI to `v2-pure-simple` (`0` legacy `rt_*` definitions/lookups/fallbacks); rebuild official tools/libs/plugins/SPKs; update `bootstrap_protected_scripts.sdn`; delete retired legacy source. | Clean checkout & clean installed SDK pass symbol, provenance, process-tree, old-binary rejection, upgrade/rollback, and storage closure gates. |
| **PRSB-W9** | **M5** | Depends on W8 | Release Owner | Independent clean two-root unsigned payload rebuild, sign artifacts/manifests via `QualificationReceiptV2` + `promote_matrix_v2_cli.spl`, publish separate compiler and tool release identities. | Every Definition of Done item maps to an executable artifact/test; `check-versions`, `direct-env-runtime-guard.shs`, and all resource gates PASS. |

---

## Wave-2 (2026-12-11, synced post-`b68f6670075` / `#15980` / `#15985` / `#15986`)

- **Five Carbon Review Findings & Disjoint Lanes:**
  - **Lane 1 (Startup/CRT):** Zero-`rt_*` `crt_common.spl`, source coverage of `5/5` platform `crt_*.spl` (`linux`/`windows`/`macos`/`freebsd`/`baremetal`), `17/17` `start.spl`, and `generate_pure_simple_hosted_entry_ir_v2`. Source coverage is not platform qualification. macOS uses dyld for init/fini and libSystem `exit` for `__spl_exit`, with implementation and native verification tracked in [TODO #1150](../../08_tracking/todo/macos_crt_dyld_lifecycle_2026-12-11.md).
  - **Lane 2 (Owner & Verifier):** `llvm_native_link_runtime_owner.spl` quote-aware SDN + strict archive verifier, and `pure_simple_verifier_v2.spl` Mach-O/COFF/ELF & `UCB95` verification.
  - **Lane 3 (Supervisor & SHS):** `process_session_windows_job_v1.spl` (Windows Job Object native SOSIX supervision) + `prsb-verify-shs.shs`.
  - **Lane 4 (Cross-Host CI & Evidence):** 4-runner `.github/workflows/pure-simple-cross-host-qualification.yml` (`ubuntu-24.04`, `ubuntu-24.04-arm`, `windows-2025`, `macos-15`) with clean-room `PATH=C:\Windows\System32;C:\Windows` `phase1.bat`, PE/COFF & Mach-O negative controls, [qualification evidence](../../08_tracking/evidence/pure_simple_runtime_startup_bootstrap_qualification_2026-12-10.md), and Wave-2 plan docs.
- **WSL Diagnosis:** `Ubuntu-24.04` WSL distro missing `D:\dev\linux_image\Ubuntu-24.04\ext4.vhdx` (`docker-desktop` WSL2 + Git Bash `.shs` remain operational locally).
- **Cycle B Next RC Sequence:** `P4 release -> P3 -> P4 -> Tools`.
