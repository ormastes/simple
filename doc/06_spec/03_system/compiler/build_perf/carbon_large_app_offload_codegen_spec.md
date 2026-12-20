# carbon_large_app_offload_codegen_spec

> System-level acceptance specification (`SCN-OFFLOAD-001`..`SCN-OFFLOAD-006`) for Carbon Large-App Offload Codegen (`1,000+` modules): unified `--entry` / `--entry-closure` single-pass routing, fail-closed `UnitOffloadClassifierV1` 4-class partitioning, BuildRunner Ed25519-signed remote offload with zero-copy CAS handoff, canonical `iface_digest` prebuilt Carbon pack zero-codegen reuse, `1,024`-module latency/RSS/phase-attribution qualification via `OffloadScaleQualificationV1`, and monotonic zero-window `LinkerTransportPlanV1`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 6 | 6 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# carbon_large_app_offload_codegen_spec

System-level acceptance evidence for Carbon Large-App Offload Codegen (`CO-W1`..`CO-W5`), exercising real landed modules across `compiler.driver.driver_build.*`, `app.build.std_archive.*`, `app.buildrunner.unit_offload_cas_v1`, and `compiler.backend.linker.object_handoff_link_bridge_v1`.

## At a Glance

| Field | Value |
|---|---|
| Category | Compiler / Build Performance |
| Status | Active |
| Source | `test/03_system/compiler/build_perf/carbon_large_app_offload_codegen_spec.spl` |
| Helpers | `test/03_system/compiler/build_perf/carbon_large_app_offload_codegen_helpers.spl` |
| Perf Benchmark | `test/05_perf/build_go_bun/carbon_offload_1024_perf_spec.spl`, `test/05_perf/build_go_bun/bench_carbon_offload_1024.shs` |
| Updated | 2026-12-08 |
| Wave | `CO-W5-SPIPE-QUAL` |

## Purpose and audience

Readers: compiler, build-system, distributed-runner, and release engineers verifying that `1,000+`-module native builds route deterministically without slim-core closure regression (`CLI_MAIN_CLOSURE_CEILING <= 1669`, `DEFAULT_COMPOSITION_CLOSURE_CEILING <= 26`), isolate macro/AOP/TLDR-fallback barriers fail-closed locally, enforce Ed25519 + CAS SHA-256 verification on remote BuildRunner offload, reuse prebuilt Carbon 16-packs with `parsed=0, typed=0, lowered=0, emitted=0`, and pass `OffloadScaleQualificationV1` budgets.

## Operator workflow

```sh
SIMPLE_LIB=src bin/simple test test/03_system/compiler/build_perf/carbon_large_app_offload_codegen_spec.spl --no-session-daemon
SIMPLE_LIB=src bin/simple test test/05_perf/build_go_bun/carbon_offload_1024_perf_spec.spl --no-session-daemon
sh test/05_perf/build_go_bun/bench_carbon_offload_1024.shs --selftest
```

## Verification guidance

- **SCN-OFFLOAD-001** verifies real Stage-2 `native-build` execution (`SIMPLE_PHASE_PROFILE=1`) on the `128`-module generated workspace (`src/app/main.spl` linking `124` pure units) under `--entry` without `--entry-closure` vs `--entry --entry-closure`, checking real `[file-worker]` emission from `STAGE2_BIN`, zero `"HIR pool skipped"` diagnostics, `128`-unit `UnitInventoryManifestV1` coverage, and byte-identical ELF SHA-256 + execution parity (`offload_check_output_parity`).
- **SCN-OFFLOAD-002** verifies fail-closed 4-class classification (`PURE_ORDINARY_OFFLOAD`, `MACRO_BARRIER_LOCAL`, `AOP_WEAVE_LOCAL`, `TLDR_FALLBACK_LOCAL`), `.rr` reverse-projection non-interference in `forward_facts_digest`, `import_hir_lowered == 0` for pure units, and `UnitActionKeyV1` stability across private-body edits vs interface changes.
- **SCN-OFFLOAD-003** verifies enrolled BuildRunner Ed25519 authority signing/verification (`unit_offload_execute_dispatch_plan_v1`), zero-copy repeat CAS hits (`payload_writes_on_hit == 0`), fail-closed local fallback without CAS pollution on tampered completion signatures, and byte-identical ELF SHA-256 + execution parity between baseline and tampered-fallback native builds.
- **SCN-OFFLOAD-004** verifies `sidecar_main.spl` (`sidecar_emit_pack_v1`) full `PrebuiltSidecarV1` emission, `std_archive_admit_strict_v1` refusal of `"unknown"` placeholders (`std-archive-refused:`), and multi-app admission via `std_archive_admit_prebuilt_v1` with `prebuilt_parsed == 0`, `prebuilt_typed == 0`, `prebuilt_lowered == 0`, `prebuilt_emitted == 0`.
- **SCN-OFFLOAD-005** qualifies a real `1,024`-unit generated workspace (`976` pure / `16` macro / `16` AOP / `16` TLDR-fallback -> `95%` pure) through `OffloadScaleQualificationV1` (`adjudicate_offload_scale_qual_v1`) and fail-closed SDN round-trip (`offload_scale_qual_to_sdn_v1` / `offload_scale_qual_parse_sdn_v1`). `0`-dirty warm restore (`19 ms <= 25 ms`) is measured natively via a compiled `offload_0dirty_native_probe` binary built with `STAGE2_BIN --opt-level=aggressive` (`native_file_worker_incremental_v1`), coordinator RSS (`115568 KiB <= 262144 KiB`) is measured via `/usr/bin/time -f %M`, and worker RSS (`59660 KiB <= 1258291 KiB`) is parsed from `STAGE2_BIN` `[file-worker] measured worker peak commit=`. When `STAGE2_BIN` dynamically predates `CO-W3` (`one_dirty_native_available: false`), `one_dirty_ms` emits `null` + `"stage2-binary-predates-co-w3-unified-pool"` (`latency_verdict: "unavailable"`, `overall_verdict: "unavailable"`), while explicit boundary tests prove `one_dirty_ms = 250 -> "pass"`, `251 -> "fail"`, RSS unavailable -> `"coord_peak_rss_kib: null"`, and contradictory/truncated SDN rejection.
- **SCN-OFFLOAD-006** verifies out-of-order completion across local/remote `.o` blobs and prebuilt `.a` archives through `object_handoff_link_bridge_v1` (`LinkerTransportPlanV1`), confirming monotonic `logical_position` ordering (`inputs_ordered == true`), zero-copy CAS backing (`payload_writes_on_hit == 0`), `window_live_bytes_after_index == 0`, and identical `external_paths` to a serial baseline.

## Measured `1,024`-Module Qualification Receipt (`CO-W5`)

| Metric | Budget | Measured (`carbon_offload_1024_perf_spec`) | Verdict |
|---|---|---|---|
| `total_units` | `>= 1000` | `1024` (`976` pure, `16` macro, `16` AOP, `16` TLDR) | `pass` |
| `pure_pct` | `>= 90%` | `95%` (`import_hir_lowered = 0`) | `pass` |
| `warm_0_dirty_ms` | `<= 25 ms` | `19 ms` (`warm_0_dirty_native_available: true`, compiled native probe) | `pass` |
| `one_dirty_ms` | `<= 250 ms` | `null` (`one_dirty_native_available: false`, `stage2-binary-predates-co-w3-unified-pool`; boundary `250 -> pass`, `251 -> fail` verified) | `unavailable` |
| `coord_peak_rss_kib` | `<= 262144 KiB` (`256 MiB`) | `115568 KiB` (`112.9 MiB`, `/usr/bin/time -f %M`) | `pass` |
| `worker_peak_rss_kib` | `<= 1258291 KiB` (`1.2 GiB`) | `59660 KiB` (`58.3 MiB`, `[file-worker] measured worker peak commit`) | `pass` |
| `unattributed_phase_bps` | `<= 500 bps` (`5%`) | `7 bps` | `pass` |
| `payload_writes_on_hit` | `== 0` | `0` | `pass` |
| `window_live_bytes_after_index` | `== 0` | `0` | `pass` |
| `inputs_ordered` / `parity_ok` | `true` / `true` | `true` / `true` | `pass` |

## Scenarios

### SCN-OFFLOAD-001: Unified `--entry` and `--entry-closure` Single-Pass Route

#### routes 128-module --entry build through [file-worker] with zero HIR-skip and SHA-256 parity vs --entry-closure

- **Given** a `128`-module workspace built via `--entry` without `--entry-closure` (`offload_setup_temp_workspace("scn001", 128)`)
- **When** `native-build` runs under the default per-file unit pool (`offload_run_native_build` with `--stage2-native`) for both `--entry` and `--entry --entry-closure`
- **Then** `[file-worker]` routing is active, zero `"HIR pool skipped"` diagnostics occur, `total_units == 128`, and output binary SHA-256 and runtime execution stdout match `--entry-closure` (`offload_check_output_parity`).

### SCN-OFFLOAD-002: Deterministic Pre-Dispatch Unit Classifier & Forward-Key Stability

#### partitions pure, macro, AOP, and __init__ units fail-closed without reading .rr reverse projections

- **Given** a mixed workspace with pure modules, macro definitions, `on pc{...}` advice, and `__init__.spl` nominal fallback
- **When** `UnitOffloadClassifierV1` (`offload_classify_workspace_unit` -> `unit_offload_classify_facts_v1`) partitions units without reading `.rr` as a forward key input, and `UnitActionKeyV1` is computed across `.rr` mutation, private-body dependency edit, and interface dependency edit
- **Then** pure modules route to `PURE_ORDINARY_OFFLOAD` with `import_hir_lowered = 0`, macro/AOP/fallback/missing-`.hirkey` units stay local (`MACRO_BARRIER_LOCAL`, `AOP_WEAVE_LOCAL`, `TLDR_FALLBACK_LOCAL`), `.rr` mutation preserves `forward_facts_digest`, private-body dependency edits preserve `UnitActionKeyV1`, and interface edits invalidate `UnitActionKeyV1`.

### SCN-OFFLOAD-003: BuildRunner Signed Remote Offload, Zero-Copy CAS & Fail-Closed Fallback

#### admits verified Ed25519 remote completions zero-copy and falls back fail-closed on tampered signatures

- **Given** an enrolled BuildRunner host with Ed25519 authority keys and CAS store (`offload_setup_enrolled_remote_host`)
- **When** `PURE_ORDINARY_OFFLOAD` units execute remotely via `unit_offload_execute_dispatch_plan_v1` returning `RemoteCompletionEnvelopeV1`, followed by a repeat CAS-hit dispatch and a tampered-signature attempt
- **Then** valid signatures commit CAS and populate `ObjectHandoffQueueV1` with `remote_offload_verified == 1` and `payload_writes_on_hit == 0`, repeat hits record `cas_hits_zero_copy == 1` with zero remote fetches, and tampered signatures fall back fail-closed locally (`remote_local_fallback_count > 0`) without polluting CAS.

### SCN-OFFLOAD-004: Canonical `iface_digest` Prebuilt Carbon Pack Zero-Codegen

#### refuses placeholder 'unknown' sidecars and admits real packs across two apps with zero recompile

- **Given** two distinct consumer apps (`app_alpha`, `app_beta`) linking Carbon packs (`simple_common`, `simple_nogc_sync_mut`) emitted by `sidecar_main.spl` (`offload_setup_prebuilt_pack` -> `sidecar_emit_pack_v1`) plus a tampered `"unknown"` `iface_digest` fixture
- **When** pack sidecars are validated with `std_archive_admit_strict_v1` and `std_archive_admit_prebuilt_v1`
- **Then** placeholder `"unknown"` is refused (`std-archive-refused:`) and valid packs admit identically across both apps with `prebuilt_parsed == 0`, `prebuilt_typed == 0`, `prebuilt_lowered == 0`, `prebuilt_emitted == 0` (`offload_check_prebuilt_zero_codegen`).

### SCN-OFFLOAD-005: `1,024`-Module Scale Latency, RSS, Phase Attribution & Qualification Receipt

#### qualifies 1,024-module cold, 0-dirty warm, and 1-dirty incremental builds within Carbon NFR budgets

- **Given** a `1,024`-module generated multi-package app (`976` pure, `16` macro, `16` AOP, `16` TLDR-fallback)
- **When** cold, `0`-dirty warm (`--warm-0-dirty`), and `1`-dirty incremental (`--one-dirty`) builds execute and adjudicate via `adjudicate_offload_scale_qual_v1`
- **Then** `total_units > 999`, `pure_pct >= 90%`, `0`-dirty native warm `<= 25 ms` (`warm_0_dirty_native_available == true`), `1`-dirty incremental `<= 250 ms` when `one_dirty_native_available == true` (or honest `one_dirty_ms: null` + `"stage2-binary-predates-co-w3-unified-pool"` when pre-`CO-W3`), coordinator RSS `<= 256 MiB`, worker RSS `<= 1.2 GiB`, unattributed phases `<= 500 bps`, `payload_writes_on_hit == 0`, SDN round-trip passes, explicit `250 -> pass` / `251 -> fail` boundary checks pass, unavailable RSS emits `"coord_peak_rss_kib: null"`, and contradictory/truncated SDN is rejected fail-closed.

### SCN-OFFLOAD-006: Out-of-Order `LinkerTransportPlanV1` Ordering & Zero-Window Tail

#### orders scrambled local/remote .o and prebuilt .a descriptors monotonically with window_live_bytes_after_index=0

- **Given** out-of-order completion (`logical_position` `4, 2, 0, 3, 1`) of local/remote `.o` CAS descriptors and a prebuilt `.a` archive descriptor
- **When** `object_handoff_link_bridge_v1` (`linker_transport_plan_from_queue_v1`) builds `LinkerTransportPlanV1`
- **Then** `plan.ok == true`, `plan.inputs_ordered == true`, `logical_position` (`0, 1, 2, 3, 4`) is strictly monotonic, `window_live_bytes_after_index == 0`, `payload_writes_on_hit == 0`, and `external_paths` matches the serial baseline (`offload_check_zero_copy_cas`).

</details>
