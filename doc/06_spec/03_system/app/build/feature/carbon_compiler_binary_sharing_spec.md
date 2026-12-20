# System Acceptance Manual — Carbon Compiler & Tooling Binary Sharing

**Requirements:** `REQ-CBS-001`..`REQ-CBS-007`  
**Targets:** `TGT-START-01`, `TGT-START-02`, `TGT-MEM-01`..`TGT-MEM-04`, `TGT-LINK-01`, `TGT-CLOS-01`  
**Executable SSpec:** [carbon_compiler_binary_sharing_spec.spl](../../../../../../test/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.spl)  
**Helpers:** [carbon_compiler_binary_sharing_helpers.spl](../../../../../../test/03_system/app/build/feature/carbon_compiler_binary_sharing_helpers.spl)  
**Execution Status (2026-12-08):** **PASS** (`10 total, 10 passed, 0 failed` in `480.2 s` on `x86_64-unknown-linux-gnu` via the pinned Phase-1 seed test runner with isolated `SIMPLE_CACHE`/`XDG_CACHE_HOME`; `CBS-SYS-07` cross-OS live hosts for FreeBSD/macOS/Windows recorded honestly as `BLOCKED` with owner & resume command while planning/naming/flag gates `PASS`).

### Standalone Operator Execution

```bash
# Preferred on a deployed self-hosted runtime:
SIMPLE_LIB=src bin/simple test test/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.spl

# Or using an explicit pinned compiler/runner binary with isolated /tmp cache:
_tmp=$(mktemp -d /tmp/cbs-run-XXXXXX)
SIMPLE_LIB="$PWD/src" SIMPLE_CACHE="$_tmp/cache" XDG_CACHE_HOME="$_tmp/xdg" \
  "$SIMPLE_RUNNER_BIN" test --no-session-daemon test/03_system/app/build/feature/carbon_compiler_binary_sharing_spec.spl
rm -rf "$_tmp"
```

---

## Operator Runbook & Frozen `step(...)` Sequence

### Scenario `CBS-SYS-01` — 1:1 6-Pack DSO + `libsimple_rt_core`, `one-binary` Orthogonality & Slim-Core Closure Ceilings

1. **Build the versioned 6 compiler packs and libsimple_rt_core in shared mode** (`cbs_setup_pack_workspace_v1`, `cbs_build_shared_packs_v1`):
   - Stage an isolated workspace containing `config/build/carbon_lib_packs.sdn` (`simple_common`, `simple_nogc_sync_mut`, `compiler_front`, `compiler_hir`, `compiler_mir`, `compiler_codegen`, `compiler_interp`, `compiler_driver`) and compile the real hardened `libsimple_rt_core-1.0.0-<triple>-generic.so` DSO via `runtime_build_rt_core_shared_v1`.
   - Run `scripts/build/build-carbon-libs.shs --build --shared` with `SIMPLE_CARBON_ALLOW_SYNTHETIC_ARCHIVE=1` (emitting synthetic placeholder `.so` fixtures for the 6 `libcompiler_*` packs alongside the real compiled `libsimple_rt_core.so`), SONAME symlinks, `.lib.sdn` sidecars, and `pack_manifest.sdn`.
2. **Verify pack_manifest.sdn, .lib.sdn sidecars, and ABI metadata**:
   - Confirm `pack_manifest.sdn` carries `schema: "simple.carbon-pack-manifest/v1"`, `simple_rt_core`, and all 6 compiler packs (`libver_parse_pack_manifest_v1` returns `Ok` with 6 packs).
   - Confirm `.lib.sdn` sidecars exist for both `libsimple_rt_core` and `libcompiler_driver`.
3. **Compare one-binary static mode against shared host_components mode**:
   - Resolve `--profile=release --p4-link-mode=one-binary` via `build_mode_resolve_with_cap_from_args_v1` and assert `host_frontend == "static"` and `host_runtime == "static"`.
   - Resolve `--profile=release --p4-link-mode=dynload --host-components=shared` and assert `host_frontend == "shared"`, `host_backend == "shared"`, `host_linker == "shared"`, `host_runtime == "shared"`, and `build_mode_explain_sdn_v1` reports `p4_link_mode: dynload`.
4. **Verify slim-core static closure ceilings remain within budget**:
   - Run `cbs_ratchet_default_count_v1()` (exact `driver_entry_closure_core` BFS matching `slim_core_closure_ratchet_spec.spl`: `26 < 27`, `0` unresolved, within `DEFAULT_COMPOSITION_CLOSURE_CEILING = 26`) and `cbs_ratchet_cli_main_count_v1()` (cached layer-mapped BFS using `source_root_std_family_order_v1`: `1422 < 1670`, within `CLI_MAIN_CLOSURE_CEILING = 1669`).

---

### Scenario `CBS-SYS-02` — ELF Relocation Hygiene & Multi-Process `Private_Dirty` / `Shared_Clean` / PSS Footprint

5. **Inspect ELF/Mach-O/PE headers for RELRO, visibility, DT_RELR, and import libraries** (`cbs_inspect_binary_deps_v1`):
   - Run `readelf -d -lW` and `elf_parse_shared_named` on `libsimple_rt_core-1.0.0-x86_64-unknown-linux-gnu-generic.so`.
   - Assert `GNU_RELRO`, `BIND_NOW`, `RELR`, and `relro_page_aligned: true`.
   - Compile real ELF consumers (`cbs_worker`, `cbs_mcp`, `cbs_lsp`, `cbs_buildrunner`) linked against `libsimple_rt_core.so` and a static `one-binary` control (`cbs_one_binary_static`). Assert consumer executables carry `GNU_RELRO` + `BIND_NOW` and zero `EXPORT_DYNAMIC` (`--export-dynamic` omitted; non-static `cbs_consumer_internal_marker` absent from `.dynsym`), while a `-Wl,--export-dynamic` control binary (`cbs_export_dyn_ctrl`) triggers `EXPORT_DYNAMIC == true` to prove the check is non-vacuous.
6. **Measure 8-worker and multi-tool PSS, Private_Dirty, and Shared_Clean footprints** (`cbs_measure_cluster_pss_v1`):
   - Launch 11 concurrent processes (`8` workers + `cbs_mcp` + `cbs_lsp` + `cbs_buildrunner`) and sample live `/proc/<pid>/smaps_rollup` (`Pss`, `Private_Dirty`, `Shared_Clean`), then repeat at `N=80` concurrent processes (failing if any worker exits before sampling).
   - Assert `live_workers == 11` (shared and static), `live80_workers == 80` (shared and static), `private_dirty_kib < 2561` (`<= 2.5 MiB`), `shared_clean_pct > 84` (`>= 85%`), `worker_pss_kib < 18433` (`<= 18 MiB`), and `N=80` `total_pss_kib < 460801` (`<= 450 MiB`).

---

### Scenario `CBS-SYS-03` — Warm Startup Latency (`TGT-START-01`, `TGT-START-02`)

7. **Measure warm --version startup latency on shared libsimple_rt_core** (`cbs_verify_startup_latency_p95_v1`, `cbs_verify_startup_latency_v1`):
   - Run 30 warm `--version --json` invocations (after 2 warmups) via a `CLOCK_MONOTONIC` native harness on the `libsimple_rt_core.so`-linked probe binary; assert stdout contains `"mode":"native"` and p50 `< 3001` us (`<= 3.0 ms`; measured `1618` us p50 / `2204` us p95).
   - Measure 30 warm `--stat-manifest <pack_manifest.sdn>` invocations that parse `pack_manifest.sdn` (`simple.carbon-pack-manifest/v1`) and verify `(byte_len, dev, ino, mtime_ns)` via `stat()` across all 7 packs (`manifest_stat_ok packs=7`); assert p50 `< 5001` us (`<= 5.0 ms`; measured `1650` us p50 / `2432` us p95) and verify `libver_admit_pack_manifest_v1` stat-witness hit returns `ok == true`.

---

### Scenario `CBS-SYS-04` — Incremental Body-Only Rebuild & Worker Generation Pinning (`TGT-LINK-01`)

8. **Apply a body-only edit to compiler_codegen and verify single-pack relink only**:
   - Edit only the private `_private_cg_weight` body in `src/compiler/70.backend/cg.spl` (keeping public `codegen_id()` unchanged).
   - Run `build-carbon-libs.shs --plan --shared`; assert `compiler_codegen: REBUILD_LIB`, `compiler_front: UP_TO_DATE`, and `tool_relinks == 0`.
   - Verify `carbon_lib_plan_compute_shared_dso` marks downstream executable consumers `UP_TO_DATE` (`relink_only: 0`).
   - Rebuild with `--build --shared`; assert `rebuilt: 1`, `reused: 6`, and rotated `generation_id` (`gen2 != gen1`).
   - Pin a worker to `gen1` via `pack_generation_pin_from_manifest_text_v1` (`phase_cell_*_v1` + `ProviderPinLeaseV1`), present `gen2`, and assert fail-closed `PACK_GENERATION_MISMATCH` before retiring the cell.

---

### Scenario `CBS-SYS-05` — Authenticated `--mode dynload` Aspect-Pack Emission

9. **Build a dynload project and verify authenticated aspect-pack emission without warning**:
   - Emit `SMFAPK1` container (`aspect_pack_emit_for_output_v1`) for declared `@aspect` entries under `dynload` mode.
   - Assert `.aspk` and `.aspk.lib.sdn` exist, `cli_native_build_dynload_pack_notice` omits `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED`, `smf_validate_optional_aspect_pack_with_digest` returns `ok`, and `startup_load_aspect_packs` returns `exit_code == 0` with `packs_loaded == 1`.
   - Emit a zero-aspect `dynload` receipt (`[]`), confirm `aspects_declared: 0`, and confirm `W-NATIVE-BUILD-DYNLOAD-ASPECT-PACK-NOT-PRODUCED` is absent.

---

### Scenario `CBS-SYS-06` — Fail-Closed Tamper Rejection (`HashMismatch`, `AbiMajorMismatch`, `SMFAPK1`)

10. **Inject tampered SHA-256, ABI major mismatch, and generation skew and verify fail-closed rejection** (`cbs_tamper_pack_artifact_v1`):
    - Compile a real ELF `.so` containing an `__attribute__((constructor))` sentinel trap, tamper 1 byte, and pass it to `dynlib_admit_exact_v1`; assert admission fails and the sentinel marker file is absent (`0` constructors executed).
    - Tamper 1 byte in `libcompiler_hir-*.so`; assert `libver_admit_pack_manifest_v1` returns non-zero exit status and `HashMismatch`.
    - Mutate `abi_major` to `99` (outside `abi_window: 1`) in `pack_manifest.sdn`; assert non-zero exit status and `AbiMajorMismatch`.
    - Tamper `generation_id` in `pack_manifest.sdn` via `cbs_tamper_pack_artifact_v1(..., "generation")`; assert `libver_admit_pack_manifest_v1` fails closed with `PackGenerationMismatch`.
    - Corrupt the `SMFAPK1` magic bytes in `.aspk`; assert `apk_open_pack_v1` fails with `"SMFAPK1"` and `startup_load_aspect_packs` rejects with `exit_code > 0` (`SHA-256 mismatch`).

---

### Scenario `CBS-SYS-07` — Cross-Platform Loader Gates (Linux, FreeBSD, macOS, Windows)

11. **Verify cross-platform loader gates across Linux, macOS, FreeBSD, and Windows**:
    - **Linux (`PASS`):** Compile and execute `src/runtime/test/rt_dynload_exact_selfcheck.c` + `src/runtime/runtime_dynload.c`; assert `rt_dynload_exact_selfcheck: PASS (23 checks, 0 failures)`.
    - **FreeBSD (`PASS` flag/naming plan; `BLOCKED` live QEMU guest):** Verify `-Wl,-z,origin`, `-Wl,-z,relro`, `-Wl,-z,now` flags via `cbs_inspect_binary_deps_v1("", "freebsd")` and probe QEMU/FreeBSD image availability (`BLOCKED` — **Owner:** FreeBSD/QEMU Host Maintainer (`L6-SYSTEST-VERIFY`); **Resume:** `sh scripts/check/check-freebsd-bootstrap-qemu.shs --smoke`).
    - **macOS (`PASS` flag/naming plan; `BLOCKED` live Darwin host):** Verify `@rpath/libcompiler_codegen.1.dylib`, `-Wl,-fixup_chains`, `-Wl,-exported_symbols_list`, and absence of `dynamic_lookup` (`BLOCKED` — **Owner:** macOS Darwin Runner Maintainer (`L6-SYSTEST-VERIFY`); **Resume:** run `otool -L` / `codesign --verify` on Apple Silicon host).
    - **Windows (`PASS` naming/implib plan; `BLOCKED` live Windows host):** Verify `compiler_codegen-v1.dll`, MinGW `libcompiler_codegen-1.2.0-x86_64-pc-windows-gnu-generic.dll.a`, and MSVC `compiler_codegen-1.2.0-x86_64-pc-windows-msvc-generic.lib` (`BLOCKED` — **Owner:** Windows CI Host Maintainer (`L6-SYSTEST-VERIFY`); **Resume:** run Windows host `LoadLibraryExW` + CRT isolation check).
