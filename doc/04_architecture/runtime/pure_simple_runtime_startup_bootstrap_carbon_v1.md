# Carbon Architecture v1 — Pure Simple Runtime, Startup & Bootstrap

**Status:** Approved Carbon Architecture (`release/1.0.0`, 2026-12-10, synced `b3e6a1b885d`)  
**Source Decision Plan:** [pure_simple_runtime_startup_bootstrap_plan_2026-12-10.md](../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_plan_2026-12-10.md)  
**Carbon Replan:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md)  
**Carbon Detail Design:** [pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md](../../05_design/runtime/pure_simple_runtime_startup_bootstrap_carbon_design_2026-12-10.md)

---

## 1. System Topology (Four Layered Carbon Pillars)

```mermaid
flowchart TD
  subgraph P1["Pillar 1: Pure-Simple Runtime and Library Ownership"]
    LIB["Public src/lib Profiles (sync, async, nogc, gc, immut, noalloc)"] --> CORE["Low-Level Core (simple_common, simple_nogc_noalloc, simple_core)"]
    LIB --> ASYNC["Stateful Host Owners (simple_nogc_async_mut)"]
    CORE --> SOSIX["SOSIX and HAL Leaves (Typed Errors, Resource Cleanup)"]
    ASYNC --> SOSIX
    SOSIX --> EDGE["Platform Native ABI Imports or Embedded Assembly"]
    OP["Single Operation Identity Table (HIR / Interp / JIT / Loader)"] --> CORE
    OP --> EDGE
  end

  subgraph P2["Pillar 2: Target-Authoritative Startup Pipeline"]
    THIR["Authoritative TargetHIR + NativeEntryObjectV2"] --> ENTRY["Target @naked start.spl (Embedded asm)"]
    ENTRY --> CRT["Pure-Simple crt_common.spl (thread_init, init_array, args, main, fini_array, exit)"]
    CRT --> APP["Application main and Hosted / Baremetal / Module Contract"]
  end

  subgraph P3["Pillar 3: Genuine SHS Bootstrap and Script-Free Automation"]
    P1SH["phase1.sh / phase1.bat (External Trust Anchor) or phase1.shs"] --> SEED["Verified Local Seed Executable"]
    SEED --> BSHS["Single bootstrap.shs on HostedShell (src/app/shs)"]
    BSHS --> BMGR["Compiled Simple Bootstrap Manager (P2 to P7)"]
    BMGR --> SUP["SOSIX ProcessSessionSupervisorV1 (setsid/cgroup or Job Object)"]
    SUP --> SDK["Clean Offline SDK (Zero Foreign Interpreters Post-Phase-1)"]
  end

  subgraph P4["Pillar 4: Evidence and Qualification Gates"]
    PROV["HIR Inventory + Link Map + JIT Ledger (simple-runtime-provenance/v1)"] --> DUAL["Separate-Artifact Dual-Run + Independent OS Effect Check"]
    DUAL --> PERF["Dual-Baseline Paired Interleaved Gate (UCB95 <= 1.000, Bytes <= Base)"]
    PERF --> QUAL["QualificationReceiptV2 + Family Retirement Receipts"]
  end

  P1 --> P4
  P2 --> P4
  P3 --> P4
```

---

## 2. Carbon 16-Pack & Slim-Core Closure Boundary

All runtime, startup, and bootstrap migration work maps cleanly onto the live 16-pack acyclic DAG in `config/build/carbon_lib_packs.sdn` (`simple.carbon-lib-packs/v1`, waves `0..8`, `0` cycles) without creating a synthetic `llib` pack or expanding `src/app/cli/main.spl`'s closure (`CLI_MAIN_CLOSURE_CEILING = 1669`):

| Pack / Capsule | Role in Pure-Simple Migration | Permitted Dependencies | Prohibited Dependencies |
|---|---|---|---|
| `simple_common` (Wave 0) | Pure value layouts, byte spans, UTF-8, integer/hash primitives, `std.common.spec.dual_run` extensions. | None | Heap alloc, GC, scheduler, logging, OS I/O, `rt_*` fallbacks. |
| `simple_nogc_noalloc` (Wave 1) | Pre-allocator memory primitives, atomics, baremetal/freestanding startup helpers, HAL register intrinsics. | `simple_common` | Heap alloc, scheduler startup, GC, logging, foreign libc. |
| `simple_nogc_async_mut` (Wave 2) | Reusable stateful host operations (filesystem, `read_only_file_view` backing, sockets, clocks, `ProcessSessionSupervisorV1`, `sffi/transient`). | `simple_common`, `simple_nogc_async_immut` | Direct `rt_env_get`/`rt_process_run` outside owner leaves; sync-blocking outside permitted adapters. |
| `simple_nogc_sync_mut` / `simple_gc_*` (Waves 1–3) | Thin profile adapters preserving installed signatures, ownership, and error contracts; `dual_runner.spl` and `dual_fs`. | Own immut/common + `nogc_async_mut` leaves where permitted | Re-implementing independent host I/O algorithms or C-runtime fallbacks. |
| `compiler_mir` (Wave 6) | Authoritative `TargetHIR` assembly target guard (`mir_target_hir_asm_guard.spl`), freestanding lowering mode breaking primitive self-recursion. | `compiler_hir`, `compiler_front`, `simple_common` | Host-OS guessing or flag-only bypasses. |
| `compiler_codegen` & `compiler_interp` (Wave 7) | Family-granular `--runtime-owner` selector (`llvm_native_link_runtime_owner.spl`), `NativeEntryObjectV2`, `simple.dense.array_len` alignment, Cranelift `ClJitImportLedger`, `90.tools/sffi_audit/`. | `compiler_mir`, `compiler_hir`, `compiler_front`, `simple_common` | Sync-IO in compiler hot paths; unattributed `rt_*` emission. |
| `compiler_driver` (Wave 8) | `runtime_std_package_membership_v1.spl`, SMF/SPK ABI generation handshake, `library_unit_static_v1.spl` (`lib<unit>.a` static-unit compatibility), `FiberSchedV1` async pipeline. | Waves 0–7 | Adding audit/perf/bootstrap-manager files into `src/app/cli/main.spl` closure. |
| Standalone App Capsules | `src/app/shs/` (`HostedShell`), `src/app/bootstrap_manager/` (P2–P7 driver), release/perf gate runner. | Declared `simple_*` packs | Foreign script interpreters (`sh`, `bash`, `python`, `perl`, `pwsh`, `node`) post-Phase-1. |

---

## 3. Versioned ABI Generation Architecture (`v1-legacy-rt` → `v2-pure-simple`)

The migration explicitly transitions the C3 runtime ABI through a versioned cutover rather than preserving `rt_*` indefinitely:

1. **Generation `v1-legacy-rt` (Admitted Baseline & Transition):**
   - Existing `rt_*` signatures remain functional for admitted `v1` consumers.
   - Families migrate one at a time via `--runtime-owner=simple` (and family-granular policy `simple-runtime-owner-policy/v1`).
   - Where `v1` compatibility is required in an active release channel during transition, a temporary Simple-implemented compatibility export serves `v1` while consumers rebuild; every such export records its owner, consumers, and end-of-support condition.
2. **Generation `v2-pure-simple` (Target Release Cutover):**
   - Emits **zero** first-party `rt_*` definitions, aliases, imports, data exports, dynamic lookups, or private fallbacks across active code and distributable SDK artifacts.
   - Embeds `runtime_abi_gen: "v2-pure-simple"` in SDK manifests, plugin handshakes, SMF/SPK headers, JIT/object cache keys, static/shared library receipts, and loader diagnostics.
   - Loader and JIT verify ABI generation **before execution**; mismatched `v1` binaries or plugins fail closed with the required generation and explicit rebuild or previous-SDK instructions.
   - Rollback selects the previous signed `v1` release rather than bundling duplicate runtimes inside the `v2` SDK install.

---

## 4. Cross-Compilation & Target-Specialized Startup Architecture

Startup resolution strictly separates **build host identity** (which executes compiler/bootstrap tools) from **artifact target identity** (`target_triple`, `abi`, `object_format`, `pointer_width`, `endian`, `isa_features`, `exec_mode`):

1. **Single Authoritative Resolver:** Both `src/runtime/startup/CMakeLists.txt` (removing the `linux` and `CMAKE_SIZEOF_VOID_P` fallbacks) and `llvm_native_link_hosted_support.spl` consult `TargetHIR` (`mir_target_hir_asm_guard.spl`) and record `NativeEntryObjectV2` plus `(host_id, target_id)` in cache keys and receipts. Unknown targets or missing `@naked` implementations fail **before link**.
2. **Execution-Mode Contracts:**
   - **Linux and FreeBSD Executables:** `@naked` `start.spl` decodes ABI entry registers/stack and jumps to Simple `crt_common.spl` (`spl_thread_init` → forward ELF `init_array` → `spl_init_args` → `main` → reverse ELF `fini_array` → `__spl_exit`).
   - **macOS Executables:** dyld owns `__mod_init_func` / `__mod_term_func`; no ELF-style arrays are linked into the Simple common CRT. After thread/argument setup and `main`, `__spl_exit` calls libSystem `exit`, allowing dyld finalization to run on both x86_64 and Arm64. Do not invoke those section functions manually. Native verification is tracked in [TODO #1150](../../../08_tracking/todo/macos_crt_dyld_lifecycle_2026-12-11.md).
   - **Windows Executables:** The production provider calls `GetCommandLineW` and `CommandLineToArgvW`, converts each argument with `WideCharToMultiByte(CP_UTF8)`, releases wide ownership with `LocalFree`, and builds a target-width, null-terminated argv. The common post-thread-init path then calls `main` and `ExitProcess`. A fixture calling the same wide-argv helper and `__spl_exit(42)` covers only this provider interface, not `mainCRTStartup`.
   - **Bare Metal:** Board/HAL-verified reset state, stack pointer, `.data`/`.bss` initialization, vector table, linker-script addresses, and DMA/cache barriers.
   - **Shared Modules / WASI / Embedded Hosts:** Use their declared call-in or import contract; never link a process `_start` into a shared library or module.
3. **Interpreter Boundary:** The interpreter models specified startup effects or calls a qualified native leaf matching the **actual host**; it never executes foreign-target assembly.

---

## 5. Architectural Invariants

1. **One Owner Per Operation:** Every compiler-emitted or library operation has exactly one implementation owner in `v2-pure-simple` (typed Simple function, compiler intrinsic, or edge platform ABI import).
2. **Immediate Pure Fast Paths:** Low-level primitives (`core_array`, spans, atomics, layout access) never allocate, spawn futures, initialize schedulers, log, or cross dynamic provider boundaries.
3. **No Self-Referential Backend Lowering:** Freestanding lowering disables backend libcall synthesis inside primitive owners so Simple implementations of bulk copy, wide division, atomics, or array helpers never recurse into themselves.
4. **Separate-Artifact & Independent Effect Verification:** Equivalence checks build old and new providers in separate artifacts from the same snapshot and observe filesystem/process/device state through independent OS probes.
5. **Non-Compensating Release Gates:** Speed, memory, distribution/storage, and correctness are separate fail-closed gates (`UCB95 <= 1.000`, exact bytes `<=` both baselines, Spy disabled in shipping measurements).
6. **Clean-Room Post-Phase-1 Automation:** Only `phase1.sh` and `phase1.bat` may run outside Simple/SHS; every downstream CI and bootstrap step runs compiled Simple or genuine SHS under `HostedShell` with process-tree auditing.
7. **Evidence Matches the Exercised Interface:** Source and static checks establish ownership and call-shape only. Native macOS finalization, Windows argv/exit behavior, and full `mainCRTStartup` require separate execution receipts; the provider fixture is never promoted to full-loader evidence.
