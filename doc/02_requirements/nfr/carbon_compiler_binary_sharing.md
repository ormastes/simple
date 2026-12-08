# Non-Functional Requirements — Carbon Compiler & Tooling Binary Sharing

**Date:** 2026-12-08  
**Feature Slug:** `carbon_compiler_binary_sharing`  
**Selected Options:** `N1-B` (stat-witness CLI + 1x SHA-256 daemon pin), `N2-B` (full relocation hygiene / RELRO / RELR / chained fixups), `N3-B` (strict fail-closed admission & 4-OS gates)  
**Status:** Approved (`"accept all"`)  
**Research:** [Local Research](../../01_research/local/carbon_compiler_binary_sharing.md) · [Domain Research](../../01_research/domain/carbon_compiler_binary_sharing.md)  
**Architecture:** [carbon_compiler_binary_sharing.md](../../04_architecture/compiler/carbon_compiler_binary_sharing.md)  
**Detail Design:** [carbon_compiler_binary_sharing_design_v1.md](../../05_design/compiler/perf/carbon_compiler_binary_sharing_design_v1.md)  
**System Test Plan:** [carbon_compiler_binary_sharing.md](../../03_plan/sys_test/carbon_compiler_binary_sharing.md)

---

## Non-Functional Requirements (`N1-B` + `N2-B` + `N3-B`)

- **NFR-CBS-001 (Warm Startup Latency & Tiered Integrity Verification — `N1-B`):**  
  - **CLI fast path (`--version --json`, `--help`):** Loads only `libsimple_rt_core` (lazy-loading `libcompiler_*` only on compile/build commands) with **p50 <= 3.0 ms** and **p95 <= 4.5 ms** (`TGT-START-01`).
  - **Short-lived CLI compile startup:** Validates read-only `lib/simple/{triple}/pack_manifest.sdn` against kernel `(dev, ino, byte_len, mtime_ns)` stat witnesses with **p50 <= 5.0 ms** (`TGT-START-02`), falling back to full SHA-256 on stat miss, unstable-inode filesystems, or `SIMPLE_STRICT_DSO_VERIFY=1` (`<= 22 ms`).
  - **Resident daemons & pooled workers (`simple_mcp_server`, `simple_lsp_mcp_server`, `simple-orchestrator`, `buildrunner`):** Performs full transitive SHA-256 verification **once** at daemon startup or generation change and pins `pack_generation_id`, achieving **<= 0.1 ms** per-request verification overhead.  
  *Verification:* `cbs_verify_startup_latency_v1` over 30 warm iterations + `PhaseSpanTrackerV1` startup span (`CBS-SYS-03`).

- **NFR-CBS-002 (Copy-on-Write Relocation Hygiene & `Private_Dirty` Ceiling — `N2-B`):**  
  All `libcompiler_*` and `libsimple_rt_core` DSOs MUST be compiled and linked with:
  - `-fvisibility=hidden` and explicit pack export scripts (`--version-script` on ELF, `-exported_symbols_list` on Mach-O, `<pack>.def` + `--exclude-all-symbols` / `/DEF:` on PE), removing `-Wl,--export-dynamic` from standard executable consumers;
  - `-Wl,-Bsymbolic-functions` (ELF) and two-level namespace (Mach-O);
  - `.data.rel.ro` promotion (`smf_elf_parser.spl`, page-aligned `PT_GNU_RELRO` in `elf/elf_exec_writer.spl` + external linkers) with `-Wl,-z,relro -Wl,-z,now` (ELF) / `__DATA_CONST` (Mach-O) / `.rdata` (PE);
  - Packed relative relocations (`-Wl,--pack-dyn-relocs=relr` / `-Wl,-z,pack-relative-relocs` when capability-admitted on ELF, `LC_DYLD_CHAINED_FIXUPS` on Mach-O).
  - **Target:** Per-process `Private_Dirty` across mapped compiler + runtime DSOs **<= 2.5 MiB** (`TGT-MEM-01`).  
  *Verification:* `cbs_inspect_binary_deps_v1` (`readelf -d/-l/-r`, `otool -l`) + `/proc/<pid>/smaps_rollup` (`CBS-SYS-02`).

- **NFR-CBS-003 (Multi-Process Shared Page Ratio & 8–80 Process PSS Scaling — `N2-B`):**  
  Across 8–80 concurrent compiler and tooling processes (`simple`, file workers, `simple_mcp_server`, `simple_lsp_mcp_server`, `simple-orchestrator`, `buildrunner`):
  - **Shared Clean Ratio:** **>= 85%** of mapped DSO `.text` + `.rodata` footprint shared across concurrent processes (`TGT-MEM-02`).
  - **8-Worker Build PSS:** **<= 18 MiB PSS per worker** (`<= 144 MiB` total across 8 concurrent workers for shared compiler+runtime DSOs, `TGT-MEM-03`).
  - **80-Process Cluster Footprint:** **<= 450 MiB total RSS/PSS** for shared compiler+runtime pages across 80 concurrent processes (`TGT-MEM-04`).  
  *Verification:* `cbs_measure_cluster_pss_v1` aggregating `/proc/<pid>/smaps_rollup` (`Pss`, `Private_Dirty`, `Shared_Clean`) on Linux (`CBS-SYS-02`).

- **NFR-CBS-004 (Fail-Closed ABI, Digest & Tamper Admission — `N3-B`, `libver AC-8`):**  
  Explicit `shared` / `--p4-link-mode=dynload` requests MUST fail closed using `libver`'s typed `LibRefusal` enum (`AC-8`: zero `Any` and zero bare strings in `src/compiler/80.driver/libver/`) and `DynlibAdmissionErrorV1` with zero silent downgrade to `one-binary` when any pack sidecar is missing/malformed (`SidecarMissing`, `SidecarMalformed`), SHA-256 mismatches (`HashMismatch` / `DigestMismatch`), `abi_major` falls outside `abi_window: 1` (`AbiMajorMismatch`, `AbiOutOfWindow`), `abi_minor` exceeds consumer support (`AbiMinorTooNew`), or target/CRT flavor mismatches (`TripleMismatch`). `auto` mode (`host_components.*: auto`) resolves via `BuildModeCapabilityV1` and records both requested and effective linkage plus `fallback_reason` in build receipts. Atomic temp-stage + rename ensures mapped DSOs are never overwritten in place, and Phase 3 (`G-P3-HOST`) remains untouched (`one-binary` host-static `dev`).  
  *Verification:* `cbs_tamper_pack_artifact_v1` negative tests confirming non-zero exit and zero constructor execution (`CBS-SYS-06`).

- **NFR-CBS-005 (Cross-Platform Qualification Matrix — `N3-B`, `AC-13..AC-17`, `W8`):**  
  Independent Phase 4 (`G-P4-DEBUG`, `G-P4-RELEASE`) platform verification across all 4 host OS families (5 ABI lanes), reconciled with `cross_platform_dynload_remaining_plan_2026-07-10.md` (no Rust seed fallback as production evidence):
  - **Linux (`x86_64`, `aarch64`):** `smaps_rollup` PSS/Private_Dirty + `readelf` RELRO/DT_RELR + 8-worker + `mcp_stdio_integration_spec.spl`.
  - **FreeBSD (`x86_64`, `aarch64`, `riscv64`):** `procstat -v` + `readelf` + `fdlopen` + `scripts/check/check-freebsd-bootstrap-qemu.shs --smoke`.
  - **macOS (`aarch64`, `x86_64`):** `vmmap`/`footprint` + `otool -L` (`@rpath`, `LC_DYLD_CHAINED_FIXUPS`) + `codesign -dv`.
  - **Windows (`mingw` GNU & `msvc`):** `llvm-readobj --coff-imports` + `.dll.a`/`.lib` import libs + `WorkingSetPrivateSize` + CRT isolation check.
  Unreachable hosts in local runs MUST record `BLOCKED` with owner + resume command (never `PASS`, never silently skipped).  
  *Verification:* `CBS-SYS-07` 4-OS qualification SDN matrix.

- **NFR-CBS-006 (Slim-Core Closure & Runtime Audit Compliance):**  
  All new Simple code MUST pass `slim_core_closure_ratchet_spec.spl` (`default <= 26`, `cli_main <= 1669`), `sh scripts/audit/direct-env-runtime-guard.shs --working`, and `find doc/06_spec -name '*_spec.spl' | wc -l == 0`.  
  *Verification:* `CBS-SYS-01` + mandatory pre-merge CI/local audit gates.
