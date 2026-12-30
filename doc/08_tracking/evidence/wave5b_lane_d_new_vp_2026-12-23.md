# Wave 5b Lane D — Newly Surfaced Windows `verification_pending` Bugs (2026-12-23)

Host: Windows x86_64 (`C:\dev\wt\w5b-lane-d-new-vp`, branch `work/w5b-lane-d-new-vp-20261223`, base `origin/release/1.0.0` at `52511d7e419559419088d4ec471f6642e2a3e2bc`).

SEED binary: `C:\dev\simple\src\compiler_rust\target\bootstrap\simple.exe`
SEED SHA-256: `f9e2a738355ca9ee96f1258f79bc14e3dd7f00a6b8c2a263c7e11f3269fe6273`

Scope: lightweight verification only (zero heavy LLVM `native-build` compiles).

---

## 1. `stage2_phase_verification_cannot_bind_target_c_inputs_windows_msvc_2026-12-22` (`P1`): **CLOSED (`fixed`)**

### Root-cause chain (verified against CI failure bundles and source)

1. In failing `windows-build.yml` run `50740435267` (`b3d5cb62cd2e137b7d7f928fb05ea9bb06a657f0`, artifact `windows-bootstrap-failure-msvc-b3d5cb62cd2e137b7d7f928fb05ea9bb06a657f0`):
   - `windows-build.yml` exported `SIMPLE_PROJECT_ROOT: ${{ github.workspace }}` (`/d/a/simple/simple`).
   - `bootstrap-from-scratch.sh:6574` called `bootstrap-phase-verification.shs --phase=stage2 --source-root="${repo_root}"` directly (not via `admit-built-stage2-compiler-tests.shs`), where `repo_root` was `/d/a/simple/simple/build/bootstrap/pinned-src/pinned-b3d5cb62cd2e`.
   - `summary.env` completed `compiler_version` (`PASS`) and wrote `hosted_runtime_sha256=...`, then aborted in `prepare_phase_c_tool_binding+8` (`[ "$(CDPATH= cd -- "$SIMPLE_PROJECT_ROOT" && pwd -P)" = "$source_root" ]`), printing only `bootstrap-phase-verification: cannot bind target C source/profile/tool inputs` (`verification_status=2`) with no `target-c-inputs.env` written.
2. Commit `626a848f7b6` removed `SIMPLE_PROJECT_ROOT: ${{ github.workspace }}` from the strict bootstrap step in `.github/workflows/windows-build.yml` and exported `SIMPLE_PROJECT_ROOT="$pinned"` after pinning and entering `$pinned`.
3. Commits `fb19ea2efad` (PR #19514), `06e44ff433e`, and `5f139a5ae1c` labelled every refusal guard in `prepare_phase_c_tool_binding` via `_pctb_why` and added traced `set -x` replay + `replay exit=$?` for guard `+45` (`snapshot_target_c_inputs`).

### CI artifact verification (`windows-build.yml` run `51071828109`)

- Inspected downloaded failure bundle `windows-bootstrap-failure-msvc-102f1f6faa6c72cdfbb42dd14a8800f469317d87` (`102f1f6faa6c72cdfbb42dd14a8800f469317d87`):
  - `verification/target-c-inputs.env` was written (`target_runtime_profile=core-c-bootstrap`, `target_runtime_abi_policy=v1`, `target_runtime_backend=llvm`, `target_runtime_platform=x86_64-pc-windows-msvc`, `target_c_tool_path=/d/a/simple/simple/.toolchains/llvm-23.1.1/bin/clang-cl.exe`, valid SHA-256 digests).
  - `verification/summary.env` contains all `target_*`, `target_runtime_identity_sha256`, `tool_input_identity_sha256`, `managed_native_tool_authority_*`, and `managed_runtime_*` rows.
  - `stage2-compiler-tests` proceeded past binding for 23,979 observer checks before stopping later on the unrelated RSS cap (`exit 88`, `cap_kib=9667869`, `peak_kib=9673228`).
- `git diff 102f1f6faa6..52511d7e419 -- scripts/bootstrap/bootstrap-phase-verification.shs .github/workflows/windows-build.yml` shows zero workflow changes and only diagnostic `set -x` replay + `replay exit=$?` inside the failure branch of guard `+45`.
- Note: latest `release/1.0.0` `windows-build.yml` run `51334656942` is currently `queued` (earlier push runs cancelled by subsequent pushes).

### Local Windows SEED interpreter specs (`52511d7e419`)

Added and executed focused specs extracting `_pctb_why` and `prepare_phase_c_tool_binding` from `scripts/bootstrap/bootstrap-phase-verification.shs` under Windows Git Bash (`C:/dev/tool/Git/bin/sh.exe`):

| Spec | Result | Verified behavior |
|---|---|---|
| `test/01_unit/scripts/stage2_target_c_binding_guard_repro_spec.spl` | 1/1 PASS (exit 0) | `SIMPLE_PROJECT_ROOT` outside `source_root` exits `1` and names `prepare_phase_c_tool_binding+8`, `SIMPLE_PROJECT_ROOT`, `source_root` |
| `test/01_unit/scripts/stage2_target_c_binding_guards_prevention_spec.spl` | 4/4 PASS (exit 0) | Zero bare `return 1` guards remain; Windows MSVC `SIMPLE_LINKER_FLAVOR=gnu` names `+27`; `snapshot_target_c_inputs` exit `7` replays traced with `replay exit=7` and names `+45`; `windows-build.yml` exports `SIMPLE_PROJECT_ROOT="$pinned"` |

Note: the repro/prevention specs run `set -u` (matching `bootstrap-phase-verification.shs:8`). When a caller runs with `set -e`, `replay exit=$?` inside the failure branch of guard `+45` is skipped because the subshell exits non-zero before `echo`.

---

## 2. `spm_windows_sdk_install_path_msvc_abi_gaps_2026-12-21` (`P3`): **HELD (`verification_pending`)**

### Lightweight Windows SEED interpreter specs (`52511d7e419`)

All 4 related unit specs pass on Windows x86_64:

| Spec | Result |
|---|---|
| `test/01_unit/app/pkg/spm_sdk_install_spec.spl` | 8/8 PASS (exit 0) |
| `test/01_unit/app/pkg/tools_gh_spec.spl` | 12/12 PASS (exit 0) |
| `test/01_unit/app/pkg/spm_sdk_fetch_all_spec.spl` | 6/6 PASS (exit 0) |
| `test/01_unit/app/pkg/sdk_platform_plan_spec.spl` | 3/3 PASS (exit 0) |

### Why held (no receipt fabricated, shard left `verification_pending`)

Checked all published GitHub releases (`gh release list --repo ormastes/simple --limit 30`): only `rc-1.0.0-rc.78` through `rc-1.0.0-rc.82` exist. None publishes a Windows SDK asset (`simple-sdk-*-windows-*.spk`) or a `simple-spm-*.msi` installer:

- `rc-1.0.0-rc.78`: Linux x86_64/aarch64 bootstrap only
- `rc-1.0.0-rc.79`: Darwin arm64 + FreeBSD x86_64 bootstrap only
- `rc-1.0.0-rc.80`: Darwin arm64 + `simple-bootstrap-1.0.0-rc.80-windows-x86_64.spk` (GNU bootstrap compiler, not `sdk` and not `msvc`)
- `rc-1.0.0-rc.81`: Linux x86_64 bootstrap + `simple-libs-noarch` only
- `rc-1.0.0-rc.82`: FreeBSD/Linux bootstrap only

Remaining requirement to close: on Windows x86_64, once a Windows MSVC SDK asset (and `spm` MSI) is published, run `spm simple install --profile=sdk` from a Visual Studio developer prompt, verify it selects `windows-x86_64-msvc`, prints the PowerShell PATH hint, and the installed `simple` runs.
