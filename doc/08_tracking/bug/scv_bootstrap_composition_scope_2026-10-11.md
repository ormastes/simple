# BUG-SCV-BOOTSTRAP-COMPOSITION-SCOPE-20261011

Status: OPEN — source repair and regression specifications authored; rebuilt-producer
qualification pending. No native success is claimed.

GitHub: https://github.com/ormastes/simple/issues/3094

The canonical Stage2 attempt at source `070c82333c95893d294ea1128538c1d123d4bae0`
exited 1 before HIR with `SCV-E-ADMISSION: source-inventory-scope-unsupported`.
Its admitted producer SHA256 was
`e6447d0d10f2c8ae552b67da8420a7e581a22bb55f79e4d4e4d30b981f095811`, built
from source `a51194b96b5`. That source's `source_authority.spl` is byte-identical
to the failing request's source revision.

Evidence in `/home/yoon/dev/simple-release-phase3-20261011`:

- `build/bootstrap-parent-reuse-070c/logs/aarch64-unknown-linux-gnu/stage2-native-build.log`
- `build/bootstrap-parent-reuse-070c/stage3/aarch64-unknown-linux-gnu/stage2-command.transcript`

The absolute K1 composition path belongs to `src` and is supported. The generated
`build/bootstrap-parent-reuse-070c/compositions/cuda-<manifest SHA>-<template SHA>`
path does not belong to the inventory's `src`/`test` event families. Allowing the
path prefix alone would still omit its ignored generated file from canonical
inventory selection; weakening admission would be incorrect.

The bootstrap constructor now retains generated CUDA bytes and identity evidence,
checks equality with the selected committed composition, and passes that canonical
root in all seven source-vector sites. A committed static composition mirrors the
existing default static template, with byte equality enforced before compilation.
Dynamic/disabled selection and K1 precedence remain manifest-driven.
Selected manifest/template/canonical hashes must also match the exact captured
source-before records used by existing bootstrap drift gates, including resumed
phase cache contexts; earlier live-file checks alone are not sufficient.

The pure-Simple alias adapter separately accepts a generated selector only after
validating its manifest/template SHA identities, mode, canonical bytes, generated
bytes, directory ownership and exact three-level membership. Snapshot selection
uses real canonical source rows plus the manifest; inherited workers revalidate
against frozen records and resolve inside the frozen composition namespace.
Arbitrary build trees, traversal, symlinks, changed bytes and additional generated
members are rejected. No generated inventory rows or live-source worker fallback
are introduced. Runtime/tool lineage remains the existing bootstrap authority's
responsibility and is not fabricated by this source-selector adapter.

Validation: focused shell constructor fixture controls and source inspections;
pure-Simple unit/integration specifications remain AUTHORED_UNEXECUTED until a
new admitted producer exists. Full compiler/lib/MCP checks and native bootstrap
qualification remain pending under the task's source-only execution restriction.

**Revalidated 2026-11-02: still plausible because OPEN — source repair and regression specifications authored; rebuilt-producer; no merged fix commit with a passing regression is cited in this doc.**

## Status 2026-11-03: fix-implemented-verification-pending

Constructor/alias source repair is in tree (see b2d2555f65b composition-selector pin). Remaining: rebuilt
producer qualification - run Stage2 on a source containing the repair and confirm no
`SCV-E-ADMISSION: source-inventory-scope-unsupported` for the generated CUDA selector.

## 2026-12-17 ARM64 Qualification & Closure (`carbon-p1f`, `CODE_SHA=5fccdb4258a12e5ee443726c4e3aa376f9683984`)

- **Status:** `closed` (`fixed`) on `linux_aarch64` (`configuration_specific`, `toolchain.scv`, `stage=stage2`).
- **Test repair (`CODE_SHA`):** Updated stale `awk` extractors in `test/01_unit/scripts/scv_bootstrap_composition_scope_contract_test.shs` and `test/01_unit/scripts/bootstrap_composition_source_scope_test.shs` to match current `bootstrap_composition` and `${k1_composition_source_args}` lines in `scripts/bootstrap/bootstrap-from-scratch.sh`.
- **Stage-2 (`9320c88e`) live qualification on `linux_aarch64`:**
  - Admitted generated static CUDA selector `build/_tmp_p1f_cuda_probe/compositions/cuda-<manifest_sha>-<template_sha>` matching `src/compiler/simple.sdn` (`cuda.enabled=true`, `placement=static`), compiled `examples/01_getting_started/hello_native.spl` with `--backend llvm --runtime-bundle core-c-bootstrap --entry-closure`, linked and executed cleanly (`Hello World`, `STAGE2_CUDA_GEN_SCV_ADMISSION=PASS`, zero `SCV-E-ADMISSION: source-inventory-scope-unsupported`), and rejected mismatched `cuda_disabled` template fail-closed (`SCV-E-ADMISSION: derived-composition-identity-mismatch`).
  - Built and executed 79-module `source_authority` / `cuda_composition_selector` native probes on both Stage-2 ARM64 LLVM (`130.24 s`, `exit 0`) and Cranelift (`111.58 s`, `exit 0`), printing `BUG2_PROBE_PASS mode=static selectors=3 rejected=derived-composition-content-mismatch`.
- **Seed specs & shell contract checks (`simple-seed-tip` 706bbc9d):**
  - `test/01_unit/scripts/scv_bootstrap_composition_scope_contract_test.shs`: `PASS`
  - `test/01_unit/scripts/bootstrap_composition_source_scope_test.shs`: `PASS`
  - `scripts/bootstrap/tests/managed-cuda-selection-test.shs`: `PASS`
  - `cuda_composition_selector_spec.spl` (`3/3`), `managed_cuda_selection_test_spec.spl` (`1/1`), `derived_composition_spec.spl` (`4/4`), `source_authority_spec.spl` (`5/5`), `bootstrap_plugin_scope_spec.spl` (`3/3`), `source_authority_selector_payload_spec.spl` (`1/1`), `scv_entry_admission_spec.spl` (`4/4`): all `PASS`.
- **Schema hygiene:** Replaced invalid `toolchain=rust_seed` dimension in `bug_scope_selectors` with supported `host_os`, `host_arch`, `execution`, `backend`, and `stage` selectors.
