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
  - M3 pure-Simple runtime families (`core_values_pure_v1`, `core_string_utf8_pure_v1`, `core_memory_ownership_v1`, `core_concurrency_sync_v1`, `core_hash_crypto_pure_v1`) + `llvm_native_link_orchestrator.spl` policy/archive wiring -> [m3_runtime_families_aarch64_2026-12-11.sdn](file:///home/yoon/dev/simple/doc/08_tracking/evidence/m3_runtime_families_aarch64_2026-12-11.sdn) (`UCB95=0.792853 <= 1.000`, `text=3000<=3797`, `rt_nm_u=0`, `rt_reloc=0`).
  - M2–M3 repository script disposition (`4024` tracked files, `0` unclassified) + `bootstrap-session-exec.c` SOSIX parity + clean-room `shs 0.2` authority -> [prsb_script_disposition_registry_2026-12-11.sdn](file:///home/yoon/dev/simple/doc/03_plan/release/1.0.0/prsb_script_disposition_registry_2026-12-11.sdn), [m2_m3_script_ci_retirement_aarch64_2026-12-11.sdn](file:///home/yoon/dev/simple/doc/08_tracking/evidence/m2_m3_script_ci_retirement_aarch64_2026-12-11.sdn) (`7/7 PASS`).
  - M4–M5 `v2-pure-simple` ABI cutover ELF/reloc scanner + 3 negative controls, two-root identical-configuration payload reproducibility (`-ffile-prefix-map` + detached envelope strip + P3/P4 rejection), and cross-host qualification matrix -> [m4_v2_abi_cutover_aarch64_2026-12-11.sdn](file:///home/yoon/dev/simple/doc/08_tracking/evidence/m4_v2_abi_cutover_aarch64_2026-12-11.sdn), [m5_two_root_repro_aarch64_2026-12-11.sdn](file:///home/yoon/dev/simple/doc/08_tracking/evidence/m5_two_root_repro_aarch64_2026-12-11.sdn), [m5_cross_host_qualification_status_2026-12-11.sdn](file:///home/yoon/dev/simple/doc/08_tracking/evidence/m5_cross_host_qualification_status_2026-12-11.sdn).
- **Windows x64/MSVC RC Startup Qualification (`release/support.sdn`):** Live PE/COFF `mainCRTStartup` loader execution, Windows Job Object kernel execution, and `phase1.bat` execution remain open for native Windows runners (`PENDING_EXTERNAL_HOST_RUNNER`).
- **Linux x86_64 & macOS Native Hosts:** Paired interleaved `UCB95 <= 1.000` hardware benchmark campaigns and native x86_64/Mach-O linking remain open for their respective target runners (`PENDING_EXTERNAL_HOST_RUNNER`).
- **Full `v2-pure-simple` ABI Cutover & Legacy C/Rust/Script Deletion (M4–M5):** Retiring the remaining `rt_*` C/Rust bodies, legacy `.S` files, and non-Phase-1 scripts waits on full per-family M3 migration receipts and clean offline SDK verification across all Tier-1 targets.
