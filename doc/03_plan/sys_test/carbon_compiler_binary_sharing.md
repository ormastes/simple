# System Test Plan — Carbon Compiler & Tooling Binary Sharing

**Date:** 2026-12-08  
**Feature Slug:** `carbon_compiler_binary_sharing`  
**Architecture:** [carbon_compiler_binary_sharing.md](../../04_architecture/compiler/carbon_compiler_binary_sharing.md)  
**Feature Requirements:** [carbon_compiler_binary_sharing.md](../../02_requirements/feature/carbon_compiler_binary_sharing.md)  
**NFR Requirements:** [carbon_compiler_binary_sharing.md](../../02_requirements/nfr/carbon_compiler_binary_sharing.md)  
**Detail Design:** [carbon_compiler_binary_sharing_design_v1.md](../../05_design/compiler/perf/carbon_compiler_binary_sharing_design_v1.md)  
**Executable SPipe Target:** `test/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.spl`  
**Generated Manual Target:** `doc/06_spec/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.md` (Markdown & evidence assets ONLY; zero `*_spec.spl` files under `doc/06_spec`)

---

## 1. Reserved Setup, Checker & Manual `step(...)` Helper Contracts

Before parallel or sidecar spec authoring begins, the shared interface names below are frozen. Temporary unimplemented helpers MUST fail fast with `assert(false)` (or `fail("not implemented: <helper>")`)—never `pass_todo`, never `expect(true).to_equal(true)`, and never empty stub bodies.

### 1.1 Setup & Checker Helpers

| Helper Name | Purpose | Fail-Fast Placeholder Contract |
|---|---|---|
| `cbs_setup_pack_workspace_v1(tmp_root: text, mode: text) -> text` | Stage isolated fixture with `carbon_lib_packs.sdn`, `pack_manifest.sdn`, and sample multi-file Simple project; returns manifest path or fails fast. | `fail("cbs_setup_pack_workspace_v1 unimplemented")` / `assert(false)` |
| `cbs_build_shared_packs_v1(workspace: text, flags: [text]) -> text` | Invoke `build-carbon-libs.shs --shared` / `native-build --p4-link-mode=dynload` and return canonical SDN build receipt. | `assert(false)` until real pack builder exists |
| `cbs_inspect_binary_deps_v1(bin_path: text, host_os: text) -> text` | Run `readelf -d/-l` (ELF), `otool -L/-l` (Mach-O), or `llvm-readobj --coff-imports` (PE) and return normalized SDN dependency/RELRO/RELR report. | `assert(false)` until real binary inspector exists |
| `cbs_measure_cluster_pss_v1(bin_paths: [text], worker_count: i64) -> text` | Spawn `N` concurrent processes (`simple`, workers, `simple_mcp_server`, `simple_lsp_mcp_server`, `buildrunner`) and collect `/proc/<pid>/smaps_rollup` (`Pss`, `Private_Dirty`, `Shared_Clean`) or host equivalent in SDN. | `assert(false)` until real process harness exists |
| `cbs_tamper_pack_artifact_v1(pack_path: text, tamper_kind: text) -> text` | Mutate a pack byte, bump `abi_major` out of `abi_window`, or corrupt `.aspk` header in the isolated temp workspace; returns path. | `assert(false)` until real tamper helper exists |
| `cbs_verify_startup_latency_v1(bin_path: text, args: [text], runs: i64) -> i64` | Execute `runs` warm invocations and return p50 startup latency in microseconds. | `assert(false)` until real timing harness exists |
| `cbs_ratchet_default_count_v1() -> i64` | Run `slim_core_closure_ratchet_spec` walk on `default_composition.spl` and return exact `i64` module count. | `assert(false)` until wired |
| `cbs_ratchet_cli_main_count_v1() -> i64` | Run `slim_core_closure_ratchet_spec` walk on `src/app/cli/main.spl` and return exact `i64` module count. | `assert(false)` until wired |
| `cbs_has_diagnostic_token_v1(log_text: text, token: text) -> bool` | Return `true` iff `log_text` contains `token`; lets specs assert absence via `to_equal(false)` with built-in matchers only. | `assert(false)` until wired |

### 1.2 Manual-Facing `step("...")` Vocabulary

Every `it` block in `test/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.spl` uses explicit manual-facing `step("...")` calls so the generated `doc/06_spec/...` manual reads as a standalone operator runbook:

1. `step("Build the versioned 6 compiler packs and libsimple_rt_core in shared mode")`
2. `step("Verify pack_manifest.sdn, .lib.sdn sidecars, and ABI metadata")`
3. `step("Inspect ELF/Mach-O/PE headers for RELRO, visibility, DT_RELR, and import libraries")`
4. `step("Compare one-binary static mode against shared host_components mode")`
5. `step("Verify slim-core static closure ceilings remain within budget")`
6. `step("Build a dynload project and verify authenticated aspect-pack emission without warning")`
7. `step("Measure warm --version startup latency on shared libsimple_rt_core")`
8. `step("Measure 8-worker and multi-tool PSS, Private_Dirty, and Shared_Clean footprints")`
9. `step("Apply a body-only edit to compiler_codegen and verify single-pack relink only")`
10. `step("Inject tampered SHA-256, ABI major mismatch, and generation skew and verify fail-closed rejection")`
11. `step("Verify cross-platform loader gates across Linux, macOS, FreeBSD, and Windows")`

---

## 2. Built-In SPipe Matchers Only

All assertions in `carbon_compiler_binary_sharing_spec.spl` MUST use ONLY built-in SPipe matchers:
`to_equal`, `to_be`, `to_be_nil`, `to_contain`, `to_start_with`, `to_end_with`, `to_be_greater_than`, `to_be_less_than`.

No custom matchers, no `pass_todo`, and no `expect(true).to_equal(true)`.

---

## 3. System Scenario & Traceability Matrix

| Scenario ID | Requirement / Target | Steps & Real Assertions (Built-In Matchers) | Expected Evidence |
|---|---|---|---|
| `CBS-SYS-01` | 1:1 6-pack DSO + `libsimple_rt_core` packaging & orthogonality (`TGT-CLOS-01`) | Build shared packs + `one-binary` control; assert `expect(receipt).to_contain("status: ok")`, `expect(manifest).to_contain("compiler_driver")` and `to_contain("simple_rt_core")`, `expect(cbs_ratchet_default_count_v1()).to_be_less_than(27)`, and `expect(cbs_ratchet_cli_main_count_v1()).to_be_less_than(1670)`. | `pack_manifest.sdn` + ratchet integers |
| `CBS-SYS-02` | Relocation hygiene & `Private_Dirty` / PSS across 8–80 concurrent tools (`TGT-MEM-01..04`) | Run `cbs_inspect_binary_deps_v1`; assert ELF contains `"GNU_RELRO"`, `"BIND_NOW"`, `"RELR"` (`to_contain`) and omits `"EXPORT_DYNAMIC"` on standard consumers. Launch 8 workers + `simple_mcp_server` + `simple_lsp_mcp_server` + `buildrunner`; assert `private_dirty_kib` `to_be_less_than(2561)`, `shared_clean_pct` `to_be_greater_than(84)`, and `worker_pss_kib` `to_be_less_than(18433)`. | `smaps_rollup` SDN + `readelf` report |
| `CBS-SYS-03` | Warm startup latency (`TGT-START-01`, `TGT-START-02`) | Measure 30 warm `--version --json` runs via `cbs_verify_startup_latency_v1`; assert p50 `to_be_less_than(3001)` µs (`<= 3.0 ms`) and stdout `to_contain("\"mode\":\"native\"")`. Measure warm compile startup with stat-witness hit `to_be_less_than(5001)` µs (`<= 5.0 ms`). | Monotonic timing SDN |
| `CBS-SYS-04` | `REQ-CBS-003`, `TGT-LINK-01`, `W6`/`R07` | Edit a private function body in `70.backend`; run `build-carbon-libs.shs --plan --shared`; assert plan contains `"compiler_codegen: REBUILD_LIB"` and `"compiler_front: UP_TO_DATE"` (`to_contain`), `tool_relinks` `to_equal(0)`. Send prior `pack_generation_id` to warm `phase_cell_*_v1`/`ProviderPinLeaseV1`-pinned worker; assert response contains `"PACK_GENERATION_MISMATCH"` (`to_contain`). | `CarbonLibPackPlanV1` SDN + worker stderr |
| `CBS-SYS-05` | Authenticated `--mode dynload` aspect-pack emission | Compile fixture with `@aspect` under `--mode dynload`; assert `expect(cbs_has_diagnostic_token_v1(stderr, "W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED")).to_equal(false)`, `expect(aspk_exists).to_equal(true)`, and `expect(smf_validate_status).to_equal("ok")`. Compile zero-aspect fixture and assert `expect(receipt).to_contain("aspects_declared: 0")` and `expect(cbs_has_diagnostic_token_v1(stderr_zero, "W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED")).to_equal(false)`. | `<output>.aspk.lib.sdn` receipt |
| `CBS-SYS-06` | Fail-closed ABI, SHA-256, and aspect-pack tamper rejection | Tamper 1 byte in `libcompiler_hir.so`, set `abi_major` outside `abi_window: 1`, and corrupt `.aspk` header via `cbs_tamper_pack_artifact_v1`; assert exit codes `to_be_greater_than(0)`, error output `to_contain("HashMismatch")` / `to_contain("AbiMajorMismatch")` / `to_contain("SMFAPK1")`, and `0` constructors executed. | Negative admission transcript |
| `CBS-SYS-07` | `REQ-CBS-006..007`, `NFR-CBS-005`, `AC-13..AC-17`, `W8` | One `it` per host (`cross_platform_dynload_remaining_plan_2026-07-10.md`): Linux native (`smaps_rollup`), FreeBSD (`check-freebsd-bootstrap-qemu.shs --smoke`), macOS (`otool -L`/`codesign`), Windows (`mingw` `.dll.a` + `msvc` `.lib` + `LoadLibraryExW`). Unreachable hosts record explicit `BLOCKED` status with owner + resume command (never `PASS`, never skipped, never Rust seed fallback). | 4-OS qualification SDN matrix |

---

## 4. Verification Commands

```bash
# Unit specs covering resolver, libver DSO naming, and slim-core ratchet
bin/simple test test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl

# Integration check for MCP server & LSP query parity
SIMPLE_LIB=src bin/simple test test/02_integration/app/mcp_stdio_integration_spec.spl --mode=interpreter

# System SPipe spec & generated manual verification (once implemented)
bin/simple test test/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.spl
find doc/06_spec -name '*_spec.spl' | wc -l   # Must be 0
```
