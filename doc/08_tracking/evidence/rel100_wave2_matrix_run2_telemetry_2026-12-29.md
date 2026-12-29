# Wave 2 Stage-2 Matrix Run 2 Telemetry (2026-12-29)

- **Status:** All 5 matrix P1 bugs **HELD `verification_pending`** (no `pass` receipts added; Run 2 sealed 8 shards uncontended before hitting a deterministic `error[SPL-PAT-001]` in the pinned source snapshot that is already fixed on `origin/release/1.0.0`).
- **Source Snapshot:** `/home/yoon/dev/release-100-ci/build/bootstrap/pinned-src/pinned-f0fb3fd587a7` (`f0fb3fd587a7395fe95957529d625f05a9e801a5`)
- **Stage-2 Binary:** `/home/yoon/.cache/rel100-close-s2/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple` (`sha256=78be8750d44b917635d9920ec934350bc67959b6a22c00011dc2bdc6e2a508ee`, LLVM backend, `aarch64-unknown-linux-gnu`)
- **Target `summary.env` Snapshot:** `tool_input_identity_sha256=15be8e1fcc6a6ab6e401b3b6710c84c74cf3ca128eabc5c0c9ed6b2322c32c68`

## 1. Run 2 Invocation

Uncontended (`0` host bootstrap/native-build peers):

```sh
SIMPLE_PHASE_RSS=1 \
BOOTSTRAP_VERIFY_BUILD_THREADS=2 \
BOOTSTRAP_VERIFY_NATIVE_INTERNAL_TIMEOUT=7200 \
BOOTSTRAP_VERIFY_TIMEOUT_SECONDS=10800 \
BOOTSTRAP_VERIFY_CAMPAIGN_TIMEOUT_SECONDS=21600 \
sh scripts/bootstrap/admit-built-stage2-compiler-tests.shs \
  --source-root=/home/yoon/dev/release-100-ci/build/bootstrap/pinned-src/pinned-f0fb3fd587a7 \
  --output=/home/yoon/.cache/rel100-close-s2 \
  --platform=aarch64-unknown-linux-gnu \
  --backend=llvm --strategy=normal
```

## 2. Verbatim Key Results

- `compiler_version`: `PASS`, `status=0`, `elapsed_seconds=0`, `max_rss_kib=73776` (`verification/summary.env`).
- Process-tree RSS watchdog (`verification/campaign.p4C40t/process.env`):
  - `status=interrupted`, `exit_status=143` (stopped cleanly after deterministic `SPL-PAT-001` failure below).
  - `peak_rss_kib=38557152` (`36.77 GiB`), `rss_cap_mode=enforce`, `rss_cap_enforced=1`, `rss_limit_kib=63500000`, `independent_oom_kills=0`.
- Warm cache progress under `verification/logs/compiler_cli_build.log` and `cache/`:
  - `8` sealed MIR shards (`m0..m3` across both owners: `7 x 64 + 65 = 513` modules, all `sealed_failed=0`, `borrow_failed=false`):
    - `owner=0/2@0+fork-m0 claimed=64 passed=64 sealed_failed=0 borrow_failed=false`
    - `owner=0/2@0+fork-m1 claimed=64 passed=64 sealed_failed=0 borrow_failed=false`
    - `owner=0/2@0+fork-m2 claimed=64 passed=64 sealed_failed=0 borrow_failed=false`
    - `owner=0/2@0+fork-m3 claimed=64 passed=64 sealed_failed=0 borrow_failed=false`
    - `owner=1/2@0+fork-m0 claimed=64 passed=64 sealed_failed=0 borrow_failed=false`
    - `owner=1/2@0+fork-m1 claimed=64 passed=64 sealed_failed=0 borrow_failed=false`
    - `owner=1/2@0+fork-m2 claimed=65 passed=65 sealed_failed=0 borrow_failed=false`
    - `owner=1/2@0+fork-m3 claimed=64 passed=64 sealed_failed=0 borrow_failed=false`
  - Cached outputs in `/home/yoon/.cache/rel100-close-s2/stage2-compiler-tests/aarch64-unknown-linux-gnu/cache`: `908` `.o` files and `2548` `.hir` files (`0` OOM kills).

## 3. Deterministic Pinned-Source Failure (Already Fixed on `origin/release/1.0.0`)

At `owner=1/2@0+fork-m4`, phase 3 hit `error[SPL-PAT-001]` in the pinned snapshot (`6` error lines in `compiler_cli_build.log`):

```text
[typecheck] compiler.mir._MirLowering.returned_struct_free_structs_v1: 664:69: error[SPL-PAT-001]: `if val x = e` / `while val x = e` expects Option<T>, found 'HirFunction' in function 'prescan_literal_lend_closure_v1': the value is never nil, so the test is always true; bind it directly (`val x = e`), or make the value `T?` if absence is intended
[typecheck] compiler.mir._MirLowering.returned_struct_free_structs_v1: 906:52: error[SPL-PAT-001]: `if val x = e` / `while val x = e` expects Option<T>, found 'HirFunction' in function 'compute_fresh_struct_returns_v1': the value is never nil, so the test is always true; bind it directly (`val x = e`), or make the value `T?` if absence is intended
```

- **Pinned snapshot (`pinned-f0fb3fd587a7`):** `for xother_opt in fn_vals: if val xother = xother_opt:` (line 664) and `for other_opt in fn_values: if val other = other_opt:` (line 906).
- **Current `origin/release/1.0.0` (`3bb4f23e849d`):** already fixed to `for xother in fn_vals:` and `for other in fn_values:` (alongside PRs `#22202`, `#22245`, `#22296`, and `#22317`).

## 4. Why a Fresh Stage-2 Bootstrap Is Required

`admit-built-stage2-compiler-tests.shs` binds `--source-root` to the pinned snapshot recorded in `deferred.env` for Stage-2 binary `78be8750d44b917635d9920ec934350bc67959b6a22c00011dc2bdc6e2a508ee`. Therefore, re-running against the existing `deferred.env` cannot pick up the upstream fix in `returned_struct_free_structs_v1.spl` or the fixes in PRs `#22202`, `#22245`, `#22296`, and `#22317`.

Closing the 5 matrix P1 bugs requires a fresh Stage-2 bootstrap plus a cold compiler-tests matrix run from current `origin/release/1.0.0`. All 5 matrix P1 bugs remain honestly `verification_pending` with no `pass` receipts added.
