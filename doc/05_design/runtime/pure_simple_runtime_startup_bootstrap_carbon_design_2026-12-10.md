# Carbon Detail Design v1 — Pure Simple Runtime, Startup & Bootstrap

**Date:** 2026-12-10 (synchronized 2026-12-11 KST)  
**Status:** Active Design (`release/1.0.0`, synced `b3e6a1b885d`)  
**Architecture:** [pure_simple_runtime_startup_bootstrap_carbon_v1.md](../../04_architecture/runtime/pure_simple_runtime_startup_bootstrap_carbon_v1.md)  
**Carbon Replan:** [pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md](../../03_plan/release/1.0.0/pure_simple_runtime_startup_bootstrap_carbon_review_replan_2026-12-10.md)

---

## 1. Family-Granular Runtime Owner Selector (`llvm_native_link_runtime_owner.spl`)

### 1.1 Data Model & SDN Policy Schema (`simple-runtime-owner-policy/v1`)

Replace the binary fail-closed `owner == "simple"` branch in `llvm_native_link_runtime_owner.spl:28-35` with a family-indexed owner policy driven by verified retirement receipts:

```simple
enum RuntimeOwnerKindV2:
    C
    Rust
    Simple
    Intrinsic
    PlatformAbi

struct RuntimeFamilyOwnerV1:
    family_id: text            # e.g. "pure_array", "ownership_mem", "file_view", "sosix_proc"
    owner: RuntimeOwnerKindV2
    abi_gen: text              # "v1-legacy-rt" | "v2-pure-simple"
    provider_archive: text     # e.g. "libsimple_common.a", "libsimple_core.a"
    receipt_sha256: text       # SHA-256 of simple-runtime-migration-receipt/v1 (empty only for legacy c/rust)
    ceded_symbols: [text]      # symbols ceded from C/Rust archives when owner == Simple
```

Canonical SDN policy record (`schema: "simple-runtime-owner-policy/v1"`):
```sdn
schema: "simple-runtime-owner-policy/v1"
abi_gen: "v1-legacy-rt"
default_owner: "c"

families |family_id, owner, abi_gen, provider_archive, receipt_sha256|
    pure_array, simple, v1-legacy-rt, libsimple_core_array.a, <sha256>
    ownership_mem, c, v1-legacy-rt, libsimple_native_all.a, ""
```

### 1.2 Resolution Algorithm & Ownership Disjointness

1. Parse `--runtime-owner=<c|rust|simple|hybrid>` (via `SIMPLE_RUNTIME_OWNER` or explicit link options) and optional `--runtime-family-policy=<path.sdn>`.
2. For each required family in the build closure:
   - If `--runtime-owner=simple` is requested globally without a family policy, **fail closed** for any family lacking a qualified `Simple`/`Intrinsic`/`PlatformAbi` receipt (`UNQUALIFIED_RUNTIME_FAMILY`).
   - If a family resolves to `Simple`, verify `receipt_sha256` against the pinned `simple-runtime-migration-receipt/v1` and instruct `coff_runtime_owner.spl` / `macho_runtime_owner.spl` / ELF archive ceding and `stage4_symbol_closure.spl` to cede `ceded_symbols` from `native_all` and `core-c`.
3. **Cross-Owner Boundary Guard:** Validate coherent ownership groups (`ownership_mem` alloc/free/realloc/refcount/pool/GC hooks must share one allocator identity). Reject any configuration where allocation resolves to `C`/`Rust` while deallocation or header inspection resolves to an incompatible `Simple` owner.
4. **Failure Modes:** Unknown family (`ERR_UNKNOWN_FAMILY`), missing or tampered receipt (`ERR_RECEIPT_DIGEST_MISMATCH`), duplicate strong symbol definitions (`ERR_DUPLICATE_RUNTIME_SYMBOL`), or unresolved cold fallback (`ERR_UNRESOLVED_OPERATION`).

---

## 2. Provenance, Disposition & Retirement Receipt Engine

### 2.1 Link-to-Source Provenance Schema (`simple-runtime-provenance/v1`)

Extend `src/compiler/90.tools/sffi_audit/hir_inventory.spl` and `src/compiler/70.backend/backend/cranelift_runtime_imports.spl` (`ClJitImportLedger`) to emit one unified provenance chain per build (AOT executable, static/shared library, SPK, Cranelift JIT module, interpreter dispatch table, and lazy plugin):

```sdn
schema: "simple-runtime-provenance/v1"
build_id: "<sha256>"
target_triple: "x86_64-unknown-linux-gnu"
abi_gen: "v2-pure-simple"
backend: "llvm"
profile: "nogc_async_mut"

entries |op_id, source_digest, object_member, reloc_or_import, final_section, calling_conv, owner, disposition|
    rt_array_len, <src_sha>, core_array.o, R_X86_64_PLT32, .text, sysv64, simple_common, SimpleImpl
```

Coverage requirements:
- Enumerate resolved HIR callers (aliases, macro/AOP output), backend-synthesized helpers (`simple.dense.*`, compiler-builtins `memcpy`/`memset`/wide-div/atomics/unwind), Cranelift JIT import tables, SMF/SPK loader string lookups, weak symbols, archive members, and data symbols.
- Retain pre-strip symbol/relocation maps outside the shipped SDK closure and cross-check installed-SDK loader bindings against build-tree provenance.

### 2.2 Operation Disposition & Retirement Receipts (`simple-runtime-migration-receipt/v1`)

Every operation (with or without `rt_` prefix, including the `65` non-`rt_` C candidates from `completion_c3_stage2_linked_symbols_2026-12-09.md`) receives exactly one disposition:

```simple
enum RuntimeOpDispositionV1:
    SimpleImpl          # Direct pure-Simple implementation
    CompilerIntrinsic   # Defined compiler intrinsic / freestanding lowering
    PlatformNativeAbi   # Documented external platform import under native ABI name
    ProvenObsolete      # Zero callers in HIR, backends, JIT, loader, or installed packages
    OpenBlocker         # Named blocker; prevents family closure
```

Invalid weak stubs, silent `nil` returns from unregistered externs, duplicate owners, unexplained imports, and third-party libraries masking first-party runtime bodies all **fail qualification**. `scripts/check/check-runtime-api-regression-push.shs` is superseded by a receipt-backed check: the old baseline count can drop **only** when accompanied by valid `simple-runtime-migration-receipt/v1` entries, clean-cache rebuild, and installed-consumer verification before deleting the legacy C/Rust/generator source.

---

## 3. M1 Vertical Pilot Designs

### 3.1 Pilot 1 — `rt_array_len` & Pure Values (`src/runtime/simple_core/core_array.spl`)

1. **Representation Reconciliation:** Align the three live paths before wiring the common Simple owner:
   - `simple.dense.array_len` in `src/compiler/70.backend/backend/_MirToLlvm/asm_constraints_helpers.spl:455-476`: checks `(raw & 7) == 1` and `raw >= 4096`, untags `raw & -8`, checks header `kind == 2`, loads `i64` length at byte offset `+8`, and calls `rt_array_len` cold otherwise.
   - `src/runtime/runtime_native.c:13225-13232`: `rt_core_array_ptr_hot(a)` -> `array ? array->len : 0`.
   - `src/lib/nogc_sync_mut/sffi/enum_wire.spl:26-46`: relies on invalid arrays returning `-1` or `0` (never matching multi-field arity `>= 2`).
   - `src/runtime/simple_core/core_array.spl:270-273`: `if array_is_valid(array) < 1: return 0; return array_len_value(array)`.
2. **Foreign Dependency Removal:** Replace `core_array.spl`'s declarations of `malloc`, `calloc`, `realloc`, `free`, `memcpy`, `spl_load_i64`/`spl_store_i64`, `spl_load_u8`/`spl_store_u8`, and `rt_string_*` with pure-Simple layout/span primitives in `simple_common` / `simple_nogc_noalloc` and `@strict`/freestanding compiler intrinsics.
3. **Self-Recursion Prevention:** Mark low-level copy/layout primitives with freestanding lowering so LLVM/Cranelift never lower a Simple loop inside `core_array` back into a `memcpy` or `rt_array_*` libcall.
4. **Fast Path & Verification:** Verify zero boxing, zero allocations, zero future creation, identical invalid-input behavior, exact emitted relocations, and parity across interpreter, Cranelift JIT, and LLVM native AOT.

### 3.2 Pilot 2 — Startup & Embedded Assembly (`start.spl` + `crt_common.spl`)

1. **Authoritative Target Selection:** Promote `mir_target_hir_asm_guard.spl` from flag-gated to authoritative across both hosted LLVM (`llvm_native_link_hosted_support.spl`) and CMake (`src/runtime/startup/CMakeLists.txt`). Remove CMake's `linux` OS default and `CMAKE_SIZEOF_VOID_P` pointer-size arch fallback; fail before link on unknown `(triple, abi, format, isa, exec_mode)`.
2. **Hosted Startup Sequence (Linux x86_64 & Windows x64/MSVC RC Gate):**
   - **Linux x86_64:** Use `src/runtime/startup/linux/x86_64/start.spl` (`@naked @global @section(".text") fn _start()`), decoding `argc`, `argv`, `envp`, 16-byte aligning `%rsp`, calling `__spl_start`, and trapping via `ud2` (never emitting a compiler prologue/epilogue or `ret`).
   - **Windows x64/MSVC (Required RC Target in `release/support.sdn`):** Production `__spl_start_win` initializes threading, then calls `spl_win_wide_argv_v1`. That helper uses target-width `GetCommandLineW`, `CommandLineToArgvW`, and `WideCharToMultiByte(CP_UTF8)` ABIs, allocates UTF-8 argv strings and pointer slots through the process heap, and releases `CommandLineToArgvW` with `LocalFree` on every path. Partial output is freed on failure and the startup entry exits 1; successful output remains live until `ExitProcess`. The provider fixture calls this exact helper and `__spl_exit(42)`, builds with `--runtime-owner hybrid` and a test-local C-only policy, and restores `SIMPLE_RUNTIME_OWNER_POLICY` exactly. Korean and Arabic require no ANSI/UTF-8 code-page opt-in. This does not establish PE entry RVA, subsystem, TLS, shadow space, SEH/unwind, DLL attach/detach, or full `mainCRTStartup` coverage.
   - **Common CRT Port (`crt_common.c` → `crt_common.spl`):** Linux and FreeBSD preserve `spl_thread_init` → forward `__init_array` → `spl_init_args` → `main(argc, argv)` → reverse `__fini_array` → `__spl_exit(status)`. macOS instead leaves `__mod_init_func` / `__mod_term_func` to dyld and routes `__spl_exit` through libSystem `exit` on x86_64 and Arm64, so finalization is not bypassed by a direct XNU syscall. Do not invoke those section functions manually; native verification remains in [TODO #1150](../../../08_tracking/todo/macos_crt_dyld_lifecycle_2026-12-11.md). Keep heap allocation, scheduler startup, and Spy instrumentation disabled until their init step has run.
3. **Per-Target Evidence & Negative Controls:** Record selected entry object digest, ELF/PE/Mach-O entry address, disassembly, relocations, stack/unwind metadata, `argv`/init/fini ordering output, exact exit code, cold start time, and closure bytes. On macOS, demonstrate dyld-owned initializer/terminator behavior through libSystem exit; on Windows, separate the wide argv/exit provider receipt from full `mainCRTStartup` evidence. Source/static checks verify interfaces and cleanup structure but are not execution qualification. Negative controls must fail: (a) synthetic `ret`/prologue (`check-naked-no-prologue.shs`), (b) missing target provider, (c) wrong-target cached object (e.g., Linux host building Windows Arm64 with poisoned host defaults).

### 3.3 Pilot 3 — Authority Tools, SOSIX Process Supervisor & Genuine SHS Bootstrap

1. **First Script Port Qualification:** Qualify `scripts/bootstrap/tool-code-authority.spl` and `scripts/bootstrap/hello-sanity-matrix.spl` on the earliest seed that will invoke them while keeping their legacy counterparts as temporary comparison oracles.
2. **SOSIX Process Session Supervisor (`ProcessSessionSupervisorV1`):**
   - **POSIX:** Spawn inside a dedicated `setsid()` session and process group (with cgroup v2 memory accounting where available), eliminating the Perl `ps` guard.
   - **Windows:** Spawn inside a named Windows Job Object (`JOB_OBJECT_LIMIT_KILL_ON_JOB_CLOSE`, breakaway disabled) with Job Object peak-memory accounting, eliminating `scripts/bootstrap/bootstrap-session-exec.c` and its compile-time MSYS `sh.exe` dependency.
   - **Shared Contract:** Enforce wall-clock deadline, output byte limits, clean SIGTERM/SIGKILL or Job termination reaping of runaway child **and grandchild** processes, exact exit-code propagation, and whole-tree memory reporting.
3. **Three Phase 1 Entry Points & One SHS Driver:**
   - `scripts/bootstrap/phase1.sh` (POSIX) and `scripts/bootstrap/phase1.bat` (Windows, no Git Bash/MSYS/WSL/Python/PowerShell) locate the offline seed bundle, verify its digest/signature against a **host trust anchor external to the seed**, and execute the seed directly on `scripts/bootstrap/phase1.shs` with original arguments (testing spaces, Unicode, quotes, empty args, exit status, stdout/stderr).
   - Hosts with an admitted SHS engine run `shs scripts/bootstrap/phase1.shs` or `shs scripts/bootstrap/bootstrap.shs --full --product=all` directly (`HostedShell` / `src/app/shs/main.spl`).
   - `bootstrap.shs` becomes genuine SHS (removing `#!/bin/sh`) and dispatches compiled Simple modules (`src/app/bootstrap_manager/`) for P2–P7 while preserving `--full`, `--from`/`--to`, `--with-p6`, `--with-p7`, `--product=<slim-compiler|all-libs|all-tools|all>`, `--build-mode=file|phased`, `--p4-link-mode=one-binary|dynload`, `--dry-run`, and `--path-check`.
   - Fixed-point check compares two clean build roots with the **same configuration** (never P3 debug vs P4 release), ignoring only declared signing envelopes and absolute paths.

---

## 4. Host Effects Pilot (`read_only_file_view`) & Separate-Artifact Dual-Run

1. **Separate-Artifact Harness:** Extend `std.common.spec.dual_run` (`FsEffect { returned, err, exists, size, digest, mode }`) and `src/lib/nogc_sync_mut/rt_hal/dual_runner.spl` so baseline (`c`/`rust`) and candidate (`simple`) providers compile into **two distinct test executables** from the identical source snapshot.
2. **Independent OS Observation:** Observe filesystem effects, child process trees, and device registers strictly through out-of-band OS probes (`stat`/`lstat`/`readlink`/raw kernel fd checks), never through the library profile under test. A negative-control mock returning `true` without creating a file must FAIL.
3. **`read_only_file_view` Pilot (`src/lib/nogc_sync_mut/io/read_only_file_view.spl`):** Migrate both C (`runtime_file_view.c`) and Rust (`file_view.rs`) `rt_file_view_*` backings into target-specific SOSIX leaves while preserving descriptor pinning, `O_NOFOLLOW` / non-reparse enforcement, `MAP_SHARED` lifetime, and rename/unlink/EINTR error propagation.
4. **Spec-Discrepancy Tracking:** Explicitly record and test `doc/08_tracking/bug/native_c_runtime_io_file_contract_sentinel_vs_raise_2026-12-09.md` so contract violations raise/return typed errors consistently across interpreter, JIT, and native code before qualifying downstream perf.

---

## 5. Repository-Wide Script Disposition & Clean-Room Process-Tree Audit

Track all repository scripts (`scripts/`: `2,963` `.shs` of which `2,938` use sh/bash shebangs, `126` `.py`, `71` `.ps1`, `51` `.pl`, `13` `.sh`, `4` `.bat`, `7` `.cmd`, `4` `.awk`; `.github/workflows/`: `86` YAML files; plus Make/CMake recipes and template hooks) in `simple-script-disposition/v1`:

```sdn
schema: "simple-script-disposition/v1"

scripts |path, classification, reader_or_runner, replacement_owner, parity_receipt, status|
    scripts/bootstrap/phase1.sh, phase1_native_allowed, posix_sh, none, <sha256>, kept_phase1
    scripts/bootstrap/phase1.bat, phase1_native_allowed, windows_cmd, none, <sha256>, kept_phase1
    scripts/bootstrap/bootstrap.shs, genuine_shs_target, src/app/shs/main.spl, src/app/bootstrap_manager, <sha256>, migrating
```

Clean-room CI enforcement:
- After Phase 1 handoff, configure workflow custom `shell:` to invoke the packaged Simple `shs` (or direct Simple executable).
- Run Linux and Windows CI verification with `sh`, `bash`, `python*`, `perl`, `pwsh`, `node`, and `cmd /c` / `sh -c` stripped from `PATH` and process-tree auditing active; any forbidden child interpreter launch fails the job immediately.
- Update `config/check/bootstrap_protected_scripts.sdn` and workflow callers in the exact same PR that retires each legacy script.

---

## 6. Paired Performance, Memory & Storage Qualification Harness

### 6.1 Dual-Baseline Receipt Schema (`simple-perf-gate-receipt/v1`)

```sdn
schema: "simple-perf-gate-receipt/v1"
tuple_id: "x86_64-unknown-linux-gnu:v2-pure-simple:llvm:nogc_async_mut:one-binary"
frozen_pre_migration_sha256: "<sha256>"
last_accepted_sha256: "<sha256>"
candidate_sha256: "<sha256>"
spy_enabled: false
hardware_pin: "host-spec-and-governor"

gates |gate, workload, metric, n_pairs, cand_vs_frozen_ucb95, cand_vs_last_ucb95, cand_p95, verdict|
    execution_speed, cli_version, wall_ns, 60, 0.964, 0.991, 20.8ms, PASS
    memory, build_tree_peak, job_or_cgroup_kib, 30, 0.972, 0.988, 57120, PASS
```

### 6.2 Statistical & Resource Rules

1. **Workloads & Instruments:** Cover all 4 resource tables (execution speed, build/tooling speed, whole-tree memory via cgroup/Job Object + private/retained RSS + alloc counts, and distribution/storage bytes + cold/edit persistent cache + post-cleanup residue) plus correctness/stress/cancellation. Disable Spy in both shipping cohorts; collect OS counters out-of-band.
2. **Paired Interleaved Execution:** Predeclare workloads, sample count `N`, cache warm/cold prep, multiple-comparison control, and resampling unit; interleave randomized `(baseline, candidate)` pairs on the same machine.
3. **Acceptance Bound:** Deterministic size/cost counters must satisfy `candidate <= frozen` and `candidate <= last_accepted`. Sampled costs must satisfy **simultaneous one-sided 95% `UCB95(candidate / baseline) <= 1.000`** (using `baseline / candidate` for throughput and signed delta for zero baseline) plus adequate-sample p95 tail check. No "equal" tolerance band; noisy ties remain `INCONCLUSIVE` and block promotion.
4. **Non-Compensation & Remediation:** Smaller executable size cannot offset larger shared libs; lower CPU cannot offset higher RSS; warm gain cannot offset cold regression. On failure, retain the accepted provider, run Spy diagnostic profiling, apply targeted fixes (inline layout access, zero-copy spans, tighter archive granularity, dead-stripping, persistent command runner), and re-qualify.
