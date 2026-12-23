# Feature Expert: Carbon Versioned Library Packs & Host-Signed CI Check Attestation

## 1. Carbon Versioned Library Packs (`simple.carbon-lib-packs/v1`)

- **Registry:** `config/build/carbon_lib_packs.sdn` (`lib_packs` SDN table) + `config/build/lib_versioning.sdn` (`lib_pack_naming`, `lib_pack_config`).
- **16 Packs:**
  - `common` (1): `simple_common` (`src/lib/common`)
  - `nogc` (5): `simple_nogc_sync_immut`, `simple_nogc_async_immut`, `simple_nogc_sync_mut`, `simple_nogc_async_mut`, `simple_nogc_noalloc`
  - `gc` (4): `simple_gc_sync_immut`, `simple_gc_async_immut`, `simple_gc_sync_mut`, `simple_gc_async_mut`
  - `compiler` (6): `compiler_front`, `compiler_hir`, `compiler_mir`, `compiler_codegen`, `compiler_interp`, `compiler_driver`
- **DOD Planner:** `src/compiler/80.driver/libver/pack_plan.spl` (`CarbonLibPackPlanV1`), naming helpers `name_lib_pack` / `parse_lib_pack_name` in `src/compiler/80.driver/libver/naming.spl`.
- **Multi-Lib Ordered Link:** `DEPENDENCY_MANIFEST_SCHEMA_V2` in `src/app/build/targets/artifact_receipt.spl`, `src/app/build/targets/target_executor.spl`, `src/app/build/targets/target_plan_executor.spl`, `src/app/io/_CliCompile/native_dependency_inputs.spl` (emits consumers before providers in reverse topological order).
- **Tooling & Tests:** `scripts/build/build-carbon-libs.shs` (`--explain`, `--plan`, `--check-versions`, `--build`, `--selftest`), `test/01_unit/scripts/build_carbon_libs_test.shs`, `test/01_unit/compiler/driver/libver/pack_plan_spec.spl`.
- **Gate verdicts:** only `PASS — <n> pack(s) verified` with `n > 0` counts. A failed digest or an incomplete plan is `ERROR`, rc 2; HUP/INT/TERM is `ERROR`, rc 129/130/143 (`carbon_version_gate_pass_after_interrupt_2026-12-23`).

## 2. Host-Signed CI Check Attestation v2 (`simple.ci-host-attest/v2`)

- **Trusted hosts:** `config/check/ci_trusted_hosts.sdn` (read strictly from BASE branch).
- **Allowlisted commands:** `config/check/ci_attest_checks.sdn` (every command pinned by `cmd_sha256`).
- **Key + salt provisioning:** `scripts/setup/setup-ci-host-key.shs` (`~/.simple/ci-attest/<host_id>.{ed25519,salt}`, mode `0600`, outside repository).
- **Closed signer:** `scripts/check/ci-host-attest.shs` (no `--results`, `--skip-run`, `--force-pass`, `--status`, or `--mock`; executes real checks, hashes `stdout+stderr` into `transcript_sha256`, binds `salted_binding`, refuses dirty trees).
- **Verifier & CI:** `scripts/check/verify-ci-host-attest.shs` + `.github/workflows/ci-host-attest-verify.yml` (`pull_request_target`, refuses self-modifying policy/trust/workflow PRs, verifies `CI_HOST_SALT_<HOST_ID_UPPER>` when `require_ci_salt: true`).
- **Tests:** `test/01_unit/scripts/ci_host_attest_test.shs`.
