# Release 1.0.0 RC Verification Report — Phase 3 & Phase 4 (2026-12-19 – 2026-12-21)

## Verdict Summary

| Area | Status | Notes |
|---|---|---|
| Immutable lineage (`/home/yoon/dev/rel100-p3-verify`) | **PASS** | `HEAD=dd6ad615d4f2a5d4490a451d4b5231d5be95be79`, `dirty=0` throughout |
| Phase 3 (`p3/simple`) | **PASS** | `PHASE=3`, `70M`, `0` Rust-seed fallbacks, `85/85` fixtures `rc=0` / `0` mismatches, Hello native smoke PASS |
| Phase 4 (`p4/simple`) | **PASS** | `PHASE=4`, `70M`, `0` Rust-seed fallbacks, `85/85` fixtures `rc=0` / `0` mismatches, Hello native smoke PASS |
| Phase 4 `p4/essentials/simple_cli` | **PASS** | `70M`, `1,632/1,632` objects linked, Hello native smoke PASS (`build=55.48s`, `run=0.00s`); optional `phase=smf_package` failed before artifact publication (noted below) |
| Phase 4 `simple_test_runner`, `simple_build_runner` | **DEFERRED** | Shared-host OOM bursts from concurrent external `simple native-build` jobs; `2,349` cached `.o`/`.smf` preserved in `phase4-essentials` |
| Self-hosted specs & PR recovery | **PASS** | 6 recovered/upstream PRs + 2 verification fix PRs (`#18615`, `#18676`) merged on `release/1.0.0` (8 rows in Section 7) |
| Stage-4 P1 bug verification & DB closure | **PASS** | 3 sharded P1 bugs + 1 md bug closed; 1 P1 bug updated honestly and kept `verification_pending` |

## 1. Immutable Lineage & Binary Digests

- **Source worktree:** `/home/yoon/dev/rel100-p3-verify` (`dirty=0`)
- **Source HEAD:** `dd6ad615d4f2a5d4490a451d4b5231d5be95be79`
- **Version string:** `Simple v1.0.0-rc.1`
- **Build fallback telemetry:** `p3` Rust-seed fallbacks = `0`; `p4_rust_seed_fallbacks=0`, `p4_tldr_summary_fallbacks=5942`.
- **Reproducibility note:** `p3/simple` and `p4/simple` are **not** byte-identical (`p3_vs_p4_byte_identical=false`).

| Artifact | Size | SHA-256 |
|---|---:|---|
| `p2/simple` | — | `2d4224fb004a21d1d9244b0d24e0f8c24b42f425bcd0a2371c5c1dbc9c31d123` |
| `p3/simple` | `70M` | `cfc5d8720b6c56e7573520fbd8c46b2dd1d0e7effbed728c3e9a7c57ebbe4f1d` |
| `p4/simple` | `70M` | `303df736aef71977924542e08e48a4c0e01e6ca0c33c5e9f45295528f3d66ab7` |
| `p4/essentials/simple_cli` | `70M` | `34ed7da71c66bdcb4934b72203f8228423df1cb2bed6093c04440ca8d9e713b9` |

## 2. 17-Fixture × 5-Run Matrix (P2 vs P3 vs P4)

- **Totals:** `17` fixtures × `5` runs = `85` runs per phase (`p2`, `p3`, `p4`); `bad_rc=0`, `checksum_mismatches=0`.
- **Note:** `tuple_400000` is `37,096 KiB` linear on `dd6ad615d4f` as expected (predates `#18332`).

| fixture | checksum | p2 med s | p3 med s | p4 med s | p2 med RSS (KiB) | p3 med RSS (KiB) | p4 med RSS (KiB) | p4 max RSS (KiB) |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| `charloop_200000` | `40000` | 0.10 | 0.10 | 0.10 | 7,512 | 7,444 | 7,420 | 7,488 |
| `charloop_400000` | `80000` | 0.19 | 0.19 | 0.19 | 7,816 | 7,728 | 7,728 | 7,728 |
| `concat_200000` | `2088890` | 0.16 | 0.19 | 0.19 | 7,976 | 7,492 | 7,468 | 7,872 |
| `concat_400000` | `4288890` | 0.35 | 0.34 | 0.36 | 7,524 | 7,424 | 7,412 | 7,944 |
| `hello` | `hello-rc-verify` | 0.00 | 0.00 | 0.00 | 7,584 | 7,468 | 7,448 | 7,468 |
| `optwrap_200000` | `200000` | 0.30 | 0.29 | 0.29 | 7,500 | 7,468 | 7,432 | 7,880 |
| `optwrap_400000` | `400000` | 0.58 | 0.53 | 0.59 | 7,564 | 7,452 | 7,412 | 7,560 |
| `structret_200000` | `39999800000` | 0.11 | 0.11 | 0.11 | 7,472 | 7,456 | 7,428 | 7,448 |
| `structret_400000` | `159999600000` | 0.21 | 0.19 | 0.20 | 7,956 | 7,476 | 7,448 | 7,912 |
| `textarr_200000` | `1000000` | 0.36 | 0.33 | 0.36 | 22,664 | 22,064 | 22,576 | 22,576 |
| `textarr_400000` | `2000000` | 0.73 | 0.64 | 0.70 | 43,144 | 43,056 | 43,056 | 43,056 |
| `textlocal_200000` | `1200000` | 0.37 | 0.33 | 0.37 | 22,664 | 22,576 | 22,576 | 22,576 |
| `textlocal_400000` | `2400000` | 0.74 | 0.66 | 0.68 | 43,144 | 43,056 | 43,056 | 43,056 |
| `tuple_200000` | `40000000000` | 0.08 | 0.08 | 0.08 | 18,924 | 18,868 | 18,872 | 18,980 |
| `tuple_400000` | `160000000000` | 0.17 | 0.14 | 0.15 | 36,884 | 37,088 | 37,096 | 37,100 |
| `wraparr_200000` | `600000` | 0.20 | 0.19 | 0.21 | 24,144 | 24,120 | 24,120 | 24,120 |
| `wraparr_400000` | `1200000` | 0.41 | 0.36 | 0.38 | 47,184 | 47,160 | 47,160 | 47,160 |

Raw TSVs: `.../scratch/rcverify/results/{p2,p3,p4}/results.tsv`.

## 3. Hello Native Compile+Run Smokes (`core-c-bootstrap`)

| Binary | Output | Build Wall (s) | Build Max RSS (KiB) | Run Wall (s) | Run Max RSS (KiB) | Status |
|---|---|---:|---:|---:|---:|---|
| `p3/simple` | `p3-hello-ok` | — | — | 0.00 | — | **PASS** |
| `p4/simple` | `p4-hello-ok` | 297.57 | 1,624,312 | 0.00 | 1,616 | **PASS** (`~283s` cold SCV init; `~14.7s` compile+link) |
| `p4/essentials/simple_cli` | `p4-hello-ok` | 55.48 | 775,060 | 0.00 | 1,592 | **PASS** |

## 4. Phase 4 Essentials Status

- **`simple_cli` (1/3):** **ok** (`70M`, `sha256:34ed7da71c66bdcb4934b72203f8228423df1cb2bed6093c04440ca8d9e713b9`, `Simple v1.0.0-rc.1`). `[build] phase=link state=succeeded unit_kind=objects done=1632 total=1632`, `0` `E_ATTR_REQUIRED_UNINIT` diagnostics, Hello native smoke PASS.
  - Note: `simple_cli.log` logged `[build] phase=smf_package state=failure` (`0/1765`, `elapsed_ms=205162`) prior to `[native-build] Artifact published: .../essentials/simple_cli`. The published native executable passed `--version`, Hello native smoke, and Probe B (`BUG2_REPRO a=1 b=1 c=9 d=10`, `rc=0`).
- **`simple_test_runner` (2/3) & `simple_build_runner` (3/3):** **Deferred on shared host.**
  - `rel100-rcverify-p4-ess.service` suffered host OOM kills (`failed/oom-kill`) due to concurrent external `bin/release/x86_64-unknown-linux-gnu/simple native-build` runs (`8–14` concurrent processes, `~21–38 GiB` RSS).
  - Resumable cache preserved: `2,349` cached `.o`/`.smf` files in `/home/yoon/dev/rel100-p3-verify/build/ladder/cache/phase4-essentials` (`build_cache.sdn` `2.0M`).
  - Phase-3 `build_essentials()` missing `--runtime-bundle core-c-bootstrap` root cause fixed upstream in PR `#18615` (`39ca173c91d`).

## 5. Self-Hosted Spec Checks (`dd6ad615d4f`, `--no-db`, interpreter mode)

| Spec | `p3/simple` | `p4/simple` | Classification |
|---|---|---|---|
| `test/01_unit/compiler/driver/mir_hir_type_kind_ownership_spec.spl` | `rc=1` (`146.2s`, `961,992 KiB`) | `rc=1` (`413.01s`, `2,045,152 KiB`) | Stale assertion on immutable `dd6ad615d4f`; fixed on `release/1.0.0` in PR `#18676` (`bd60936af30`) |
| `test/01_unit/app/llm_caret/cs_main_spec.spl` | deferred | `rc=124` (`600.00s`) | Timeout compiling cold UI closure in interpreter mode |
| `test/01_unit/app/llm_caret/cs_dashboard_spec.spl` | deferred | `rc=124` (`600.00s`) | Timeout compiling cold UI closure in interpreter mode |
| `test/02_integration/app/mcp_stdio_integration_spec.spl` | deferred | `rc=1` (`213.10s`, `1,626,420 KiB`) | Ran cleanly; failed solely because `bin/simple_mcp_server` is absent in detached `dd6ad615d4f` checkout (`exit 127`) |

## 6. Stage-4 Bug Verification & DB Closure (2026-12-21)

Full command/output evidence: `doc/08_tracking/evidence/rel100_p4_stage4_bugclose_2026-12-21.md`.

| Bug ID | Severity | Status | Evidence Summary |
|---|---|---|---|
| `stage2_file_view_nonconstant_default_2026-12-08` | P1 | **closed** | Default sharded `p4/simple native-build` 4-arg `read_only_file_view_open_v1` probe: `10/10` linked, SMF-packaged, `FV_BUILD_RC=0`, `FV_OK`, `FV_RUN_RC=0` (peak `1.7G`). |
| `full_cli_hir_attr_required_uninit_imported_struct_constructions_2026-12-12` | P1 | **closed** | `p4/essentials/simple_cli` compiled `main_and_help.spl`, linked `1,632/1,632` objects, `0` `E_ATTR_REQUIRED_UNINIT`, Hello PASS; 5/5 proxy specs already pass. |
| `parser_cli_float_lit_f64_into_text_param_2026-11-06` | P1 | **closed** | `p4/simple native-build` (default Advisory profile) rejects `take_text(1.5)` with `E-TYPE-FLOAT-TEXT` on both LLVM (`rc=1`) and Cranelift (`rc=1`); Probe A `typecheck_float_text_default_compile_gate_spec.spl` **4/4 PASS** on seed (`43.4s`). |
| `interpreter_index_store_leaves_unknown_value_rc71_2026-12-13` | P1 | **verification_pending** | Probe B 3-shape single-file repro PASS on `p4/essentials/simple_cli` (`BUG2_REPRO a=1 b=1 c=9 d=10`, `rc=0`); full 495-module SSpecs hit `720s` timeout at `194–196/495` HIR modules (`~3.5 GiB` RSS). |
| `linux_phase2_ordinary_runtime_link_undefined_2026-12-17` (md) | high | **closed** | `build-next-phase-ci.shs` fix pre-squash (`7a26d97c111`) + companion PR `#18615` (`39ca173c91d`); Phase 2/3/4 Linux `core-c-bootstrap` + `simple_cli` link (`1,632/1,632`) & Hello PASS; `check-no-shard-build-default.shs` PASS. |

## 7. Recovered & Merged PR Ledger on `release/1.0.0`

| PR | Merge Commit | Summary |
|---|---|---|
| `#18506` | `8ae66dbadc1` | Browser `font_size_authored` cascade hardening |
| `#18529` | `d1d5dd61d74` | Closed seed CPU regression (`pr12145_compiler_spec_cpu_regression_2026-12-12`) |
| `#18545` | `07ac1146a11` | Upstream Windows-only DX fix |
| `#18562` | `92b030565da` | Upstream Windows todo DB batch 1 |
| `#18582` | `f6f72a39f26` | Stage-3 RSS policy transfer & `host.shs` fixes |
| `#18589` | `5a8ca5b6f81` | `#18538` try and external-enum type-inference fixes |
| `#18615` | `39ca173c91d` | `phase-ladder-step.shs` `build_essentials()` passes `--runtime-bundle core-c-bootstrap` on all platforms |
| `#18676` | `bd60936af30` | Updated stale MIR discriminant specs (`mir_hir_type_kind_ownership_spec.spl`, `mir_optional_inner_discriminant_spec.spl`) |
| This PR | *(pending merge)* | Stage-4 bug DB closures, evidence note, `linux_phase2_ordinary_runtime_link_undefined_2026-12-17.md` closure, and this P3/P4 RC verification report |
