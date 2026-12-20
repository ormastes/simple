# Pure Simple Runtime, Startup & Bootstrap — Native Host & SPipe Qualification Receipt

**Date:** 2026-12-10 (synchronized 2026-12-11 KST)  
**Branch / Base:** `release/1.0.0` (Plan & Design PR `#15961` merged at `817eae2dae5`)  
**Host Environment:** `Linux thor 6.8.12-1021-tegra aarch64 GNU/Linux`  
**Producers Observed:**
- `src/compiler_rust/target/bootstrap/simple` (SHA-256 `7822808ad2d75b965c97dd664b3e09a27851706bbff5c831641322e1e57ebe8d`)
- `bin/release/aarch64-unknown-linux-gnu/shs` (`shs 0.2 (SimpleOS Hosted Shell)`, SHA-256 `e5dd166cda5bf68ae67b25fdae691b7a9409cc89b02cf516f8086e6970fa479f`)

---

## 1. Executed SPipe & Unit Test Verdicts

Executed via `src/compiler_rust/target/bootstrap/simple test`:

| Suite | Verdict | Counts |
|---|---|---|
| `test/01_unit/compiler/backend/runtime_owner_spec.spl` | `OK` | `11/11` passed |
| `test/03_system/runtime/pure_simple_runtime_owner_and_abi_spec.spl` | `OK` | `3/3` passed |
| `test/03_system/runtime/pure_simple_startup_and_crt_spec.spl` | `OK` | `2/2` passed |
| `test/03_system/app/bootstrap/genuine_shs_bootstrap_and_supervisor_spec.spl` | `OK` | `2/2` passed |
| `test/03_system/runtime/pure_simple_dual_effect_and_perf_gate_spec.spl` | `OK` | `2/2` passed |

---

## 2. SPipe Gate & Mirror Manual Scores (`scripts/check/sspec-score-seed-lane.shs`)

| Spec | GATE | SCAN | Mirror Status | Blockers | Source SHA-256 |
|---|---:|---:|---|---:|---|
| `pure_simple_runtime_owner_and_abi_spec.spl` | `100` | `100` | `current` | `0` | `0a692f803f06507354397bbaf24e33412e27b74b12414678b5e9ff06ffb3ed70` |
| `pure_simple_startup_and_crt_spec.spl` | `100` | `100` | `current` | `0` | `554d448a55da5bff628671440333a33ba02eb76e282b3e59eb7e53c6d9112469` |
| `genuine_shs_bootstrap_and_supervisor_spec.spl` | `100` | `100` | `current` | `0` | `82a6597a9a2e486f3c377c69e9284e46a40c524b89cb2abfa6da97c41715fc28` |
| `pure_simple_dual_effect_and_perf_gate_spec.spl` | `100` | `100` | `current` | `0` | `cac0db0bd8de241a36fa091aaf01c0983901e4eb5c4b8f9ca278899769d67e72` |

---

## 3. Native Linux `aarch64` Hardware Checks

1. **Linux ARM64 Startup (`src/runtime/startup/linux/arm64/start.S` vs `start.spl`):**
   - `/usr/bin/as` assembled `start.S` (`0x2c` bytes in `.text`, global `T _start`, undefined `__spl_start`).
   - `objdump -d` verified the exact 11-instruction `@naked` sequence (`mov x29,#0`, `mov x30,#0`, `ldr x0,[sp]`, `add x1,sp,#8`, `add x2,x0,#1`, `add x2,x1,x2,lsl #3`, `mov x3,sp`, `and x3,x3,#~0xF`, `mov sp,x3`, `bl __spl_start`, `brk #0x1`) with zero compiler prologue and zero trailing `ret`, matching `src/runtime/startup/linux/arm64/start.spl`.
2. **Genuine SHS Execution Without Foreign Shells (`PATH=/nonexistent`):**
   - `env -i PATH=/nonexistent bin/release/aarch64-unknown-linux-gnu/shs -c 'x=40; y=$(expr 40 + 2); echo shs_ok=$y'` printed `shs_ok=42` (`exit 0`).
   - `env -i PATH=/nonexistent bin/release/aarch64-unknown-linux-gnu/shs <tmp.shs> arg1` printed `shs_file_ok=arg1` and `shs_test_ok` (`exit 0`) with zero `/bin/sh`, `bash`, or `python3` reachable in `PATH`.

---

## 4. Carbon Pack & Repo Audit Status

- `sh scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: `PASS — 16 pack(s) verified (rebuild=16 relink_only=0, 0 cycles, versions valid)` (`simple_common 1.22.0`, `simple_nogc_async_mut 1.17.0`, `compiler_codegen 1.12.0`).
- `sh scripts/check/check-lib-unit-graph.shs`: `PASS — 9428 file(s), 25109 import line(s) checked; 0 new, 0 stale, 0 unmapped`.
- `sh scripts/check/check-compiler-app-unit-graph.shs`: `0` new back edges, `0` undeclared dependencies, and `0` unmapped files in changed/added modules (`2` pre-existing `release/1.0.0` findings in unrelated `native_mir_fork_v1.spl` / `suffix_registry.spl` left untouched).
- `sh scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS`.
- `find doc/06_spec -name '*_spec.spl' | wc -l`: `0`.

---

## 5. Honest Remaining Cross-Host & Cutover Gates (External to Local Host)

- **Integrated M2–M5 Parallel Cutover Evidence (2026-12-11, Linux `aarch64`):**
  - M3 pure-Simple runtime families (`core_values_pure_v1`, `core_string_utf8_pure_v1`, `core_memory_ownership_v1`, `core_concurrency_sync_v1`, `core_hash_crypto_pure_v1`) + `llvm_native_link_orchestrator.spl` policy/archive wiring -> [m3_runtime_families_aarch64_2026-12-11.sdn](../../../doc/08_tracking/evidence/m3_runtime_families_aarch64_2026-12-11.sdn) (`UCB95=0.792853 <= 1.000`, `text=3000<=3797`, `rt_nm_u=0`, `rt_reloc=0`).
  - M2–M3 repository script disposition (`4024` tracked files, `0` unclassified) + `bootstrap-session-exec.c` SOSIX parity + clean-room `shs 0.2` authority -> [prsb_script_disposition_registry_2026-12-11.sdn](../../../doc/03_plan/release/1.0.0/prsb_script_disposition_registry_2026-12-11.sdn), [m2_m3_script_ci_retirement_aarch64_2026-12-11.sdn](../../../doc/08_tracking/evidence/m2_m3_script_ci_retirement_aarch64_2026-12-11.sdn) (`7/7 PASS`).
  - M4–M5 `v2-pure-simple` ABI cutover ELF/reloc scanner + 3 negative controls, two-root identical-configuration payload reproducibility (`-ffile-prefix-map` + detached envelope strip + P3/P4 rejection), and cross-host qualification matrix -> [m4_v2_abi_cutover_aarch64_2026-12-11.sdn](../../../doc/08_tracking/evidence/m4_v2_abi_cutover_aarch64_2026-12-11.sdn), [m5_two_root_repro_aarch64_2026-12-11.sdn](../../../doc/08_tracking/evidence/m5_two_root_repro_aarch64_2026-12-11.sdn), [m5_cross_host_qualification_status_2026-12-11.sdn](../../../doc/08_tracking/evidence/m5_cross_host_qualification_status_2026-12-11.sdn).
- **Windows x64/MSVC RC Startup Qualification (`release/support.sdn`):** The wide argv/exit provider and its exact-helper fixture are implemented with source/static checks only. Live provider execution and live PE/COFF `mainCRTStartup` loader execution remain separate open receipts, alongside Windows Job Object kernel execution and `phase1.bat` execution (`PENDING_EXTERNAL_HOST_RUNNER`).
- **Linux x86_64 & macOS Native Hosts:** macOS x86_64/Arm64 now route `__spl_exit` through libSystem `exit`, leaving `__mod_init_func`/`__mod_term_func` to dyld; this interface has source/static checks only. Native dyld finalization receipts, paired interleaved `UCB95 <= 1.000` hardware benchmark campaigns, and native x86_64/Mach-O linking remain open for their respective target runners (`PENDING_EXTERNAL_HOST_RUNNER`).
- **Full `v2-pure-simple` ABI Cutover & Legacy C/Rust/Script Deletion (M4–M5):** Retiring the remaining `rt_*` C/Rust bodies, legacy `.S` files, and non-Phase-1 scripts waits on full per-family M3 migration receipts and clean offline SDK verification across all Tier-1 targets.

---

## 6. Wave-2 Carbon Review & Pure-Simple Remediation (2026-12-11)

Synchronized post-`b68f6670075` / `#15980` / `#15985` / `#15986` on branch `work/prsb-carbon-review-pure-simple-wave2-20261211`.

### 6.1 Host Environment & WSL2 Diagnosis

- **WSL `Ubuntu-24.04` Audit:** Invoking the registered `Ubuntu-24.04` WSL distro on the Windows host fails because `D:\dev\linux_image\Ubuntu-24.04\ext4.vhdx` is missing (`WSL_E_DISK_NOT_FOUND` / `ERROR_FILE_NOT_FOUND`).
- **Available Local Execution Lanes:** `docker-desktop` WSL2 and Git Bash `.shs` remain operational on the Windows host, while cross-host Linux/macOS/Windows qualification executes on the 4 hosted GitHub Actions runners (`ubuntu-24.04`, `ubuntu-24.04-arm`, `windows-2025`, `macos-15`).

### 6.2 Five Carbon Review Fixes

1. **Zero-`rt_*` Startup & Platform CRT Source Coverage:** Eliminated legacy `rt_*` symbols from `src/runtime/startup/common/crt_common.spl`, added source coverage for all `5/5` platform CRT modules (`crt_linux.spl`, `crt_windows.spl`, `crt_macos.spl`, `crt_freebsd.spl`, `crt_baremetal.spl`) alongside `17/17` `start.spl` entry stubs, and wired `generate_pure_simple_hosted_entry_ir_v2` for hosted pure-Simple entry generation. Source coverage is not platform qualification. macOS still requires dyld-owned init/fini and libSystem `exit` implementation plus native x86-64/Arm64 verification in [TODO #1150](../todo/macos_crt_dyld_lifecycle_2026-12-11.md).
2. **Runtime Owner Policy & Strict Archive Verification:** Hardened `src/compiler/70.backend/backend/llvm_native_link_runtime_owner.spl` with quote-aware SDN parsing and strict static archive symbol verification so mixed `rt_*` fallback leaks fail closed.
3. **Cross-Format Verifier & Statistical Gate:** Implemented `pure_simple_verifier_v2.spl` covering Mach-O, PE/COFF, and ELF symbol/relocation scanning paired with the interleaved `UCB95 <= 1.000` gate.
4. **Native Windows Job Object Supervision & Genuine SHS Harness:** Added `process_session_windows_job_v1.spl` (SOSIX Windows Job Object descendant reaping/accounting without MSYS `sh.exe`/Perl) and `prsb-verify-shs.shs` for genuine `shs` verification.
5. **Hosted 4-Runner Cross-Host CI & Clean-Room Windows `phase1.bat`:** Replaced `self-hosted` in [pure-simple-cross-host-qualification.yml](../../../.github/workflows/pure-simple-cross-host-qualification.yml) with GitHub-hosted `ubuntu-24.04`, `ubuntu-24.04-arm`, `windows-2025`, and `macos-15`, adding real `17/17` `start.spl` + `5/5` CRT + `crt_common.spl` zero-`rt_*` checks, `doc/06_spec` `0` `*_spec.spl` enforcement, Linux M4/M5 + RC SPK SPipe runs, macOS `arm64` Mach-O two-root unsigned reproducibility + `_rt_legacy_leak` `nm -u` negative control, Windows PE/COFF x64 symbol gate (`rt_legacy_leak` / `__imp_rt_env_get` negative controls), and stripped `PATH=C:\Windows\System32;C:\Windows` `cmd.exe /d /c scripts\bootstrap\phase1.bat` verification (`--dry-run`, `certutil` `--seed-bundle`/`--trust-anchor` PASS & `exit 64` mismatch rejection, empty `""`, quoted spaces, and Unicode args).

### 6.3 Linkage to Cycle B Next RC (`P4 release -> P3 -> P4 -> Tools`)

- Wave-2 remediation lands prior to the Cycle B RC promotion chain: **P4 release** (admitted Pure-Simple runtime/startup/owner fixes) -> **P3** (self-hosted compiler rebuild on the updated runtime/CRT owners) -> **P4** (full cross-host `v2-pure-simple` qualification across `ubuntu-24.04`, `ubuntu-24.04-arm`, `windows-2025`, `macos-15`) -> **Tools** (`simple_mcp_server`, `simple_lsp_mcp_server`, and `platform-wide-tools-rc` SPK publication).

---

## 7. CRT Follow-up Interfaces and Evidence Scope (2026-12-11)

- **macOS lifecycle decision:** `src/runtime/startup/macos/crt_macos.spl` calls libSystem `exit(status as i32)` on x86_64 and Arm64. dyld retains ownership of `__mod_init_func`/`__mod_term_func`; no ELF-style constructor/destructor arrays are introduced. A direct XNU exit would bypass dyld finalization and is no longer the selected interface.
- **macOS finalizer implementation and pending execution:** Internal Mach-O now accepts finalizer sections, places them in a distinct `kind == 10` layout pass, retains them during dead stripping, emits `__mod_term_func` with flag `0x0a`, and maps symbols to the section. The macOS-15 SPK lane builds a Simple object that calls production `__spl_exit(42)`, links C constructor/destructor objects through `internal:macho`, checks `__mod_init_func`, `__mod_term_func`, `exit`, and `__spl_exit`, and requires `init` → `main` → `fini` with status 42. This is implementation and CI wiring only; no local or hosted result is claimed here.
- **Windows argv/exit provider decision:** Production `__spl_start_win` calls `spl_win_wide_argv_v1` after thread initialization. The provider uses target-width `GetCommandLineW`, `CommandLineToArgvW`, and `WideCharToMultiByte(CP_UTF8)` declarations, releases the wide vector with `LocalFree`, cleans partial process-heap output on failure, and exits 1 from the startup caller on failure. `test/fixtures/runtime/windows_argv_exit_provider.spl` invokes the exact helper, validates quoted/empty/escaped/Korean/Arabic arguments, checks the null argv terminator, and calls `__spl_exit(42)`.
- **Provider harness scope:** `test/02_integration/runtime/pure_simple_windows_argv_exit_provider_spec.spl` uses `--runtime-owner hybrid` with `test/fixtures/runtime/windows_argv_exit_provider_policy.sdn` (C-only) and restores `SIMPLE_RUNTIME_OWNER_POLICY` after the build. This is argv/exit provider coverage only; it is not `mainCRTStartup` evidence and does not use a `WINDOWS_CRT_UTF8` opt-in.
- **Current verification level:** Only source/static and shell checks have been performed for these follow-up changes. No Simple compiler build, native executable run, dyld finalization trace, Windows provider run, or `mainCRTStartup` run is claimed by this receipt update. Those execution artifacts remain required before qualification.
