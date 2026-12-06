# Release Promotion Matrix v2 CLI End-to-End & Dependency/License Inventory

> Verifies the runnable `promote_matrix_v2_cli.spl` promotion gate CLI end-to-end as a live subprocess against isolated temporary receipt directories, alongside the authoritative Simple 1.0 dependency and license inventory SDN manifest: 1. A complete 5-triple CI-stable `hosted_sdk` receipt directory exits `0`, writes an `ADMITTED` Markdown release support matrix, and writes a `simple-promotion-verdict/2` SDN verdict with `admitted: true`. 2. A receipt directory missing a required target (`x86_64-pc-windows-msvc`) exits `1`, writes a `BLOCKED` Markdown support matrix, and writes an `admitted: false` SDN verdict naming the missing target. 3. A receipt directory containing a malformed `.sdn` receipt fails closed with exit `1`, recording the parse failure in the `BLOCKED` Markdown matrix and `admitted: false` SDN verdict. 4. `release/dependency_license_inventory_v1.sdn` exists and records the `Apache-2.0` primary license, owned-code vs third-party/vendored boundaries, and build-only host toolchains (LLVM/Clang, mold, and the Phase 1 Rust seed).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 4 | 4 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Release Promotion Matrix v2 CLI End-to-End & Dependency/License Inventory

Verifies the runnable `promote_matrix_v2_cli.spl` promotion gate CLI end-to-end as a live subprocess against isolated temporary receipt directories, alongside the authoritative Simple 1.0 dependency and license inventory SDN manifest: 1. A complete 5-triple CI-stable `hosted_sdk` receipt directory exits `0`, writes an `ADMITTED` Markdown release support matrix, and writes a `simple-promotion-verdict/2` SDN verdict with `admitted: true`. 2. A receipt directory missing a required target (`x86_64-pc-windows-msvc`) exits `1`, writes a `BLOCKED` Markdown support matrix, and writes an `admitted: false` SDN verdict naming the missing target. 3. A receipt directory containing a malformed `.sdn` receipt fails closed with exit `1`, recording the parse failure in the `BLOCKED` Markdown matrix and `admitted: false` SDN verdict. 4. `release/dependency_license_inventory_v1.sdn` exists and records the `Apache-2.0` primary license, owned-code vs third-party/vendored boundaries, and build-only host toolchains (LLVM/Clang, mold, and the Phase 1 Rust seed).

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-002 |
| Category | Release Engineering & Compliance Verification |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/app/release/feature/promote_matrix_cli_e2e_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies the runnable `promote_matrix_v2_cli.spl` promotion gate CLI end-to-end
as a live subprocess against isolated temporary receipt directories, alongside
the authoritative Simple 1.0 dependency and license inventory SDN manifest:
1. A complete 5-triple CI-stable `hosted_sdk` receipt directory exits `0`,
   writes an `ADMITTED` Markdown release support matrix, and writes a
   `simple-promotion-verdict/2` SDN verdict with `admitted: true`.
2. A receipt directory missing a required target (`x86_64-pc-windows-msvc`)
   exits `1`, writes a `BLOCKED` Markdown support matrix, and writes an
   `admitted: false` SDN verdict naming the missing target.
3. A receipt directory containing a malformed `.sdn` receipt fails closed with
   exit `1`, recording the parse failure in the `BLOCKED` Markdown matrix and
   `admitted: false` SDN verdict.
4. `release/dependency_license_inventory_v1.sdn` exists and records the
   `Apache-2.0` primary license, owned-code vs third-party/vendored boundaries,
   and build-only host toolchains (LLVM/Clang, mold, and the Phase 1 Rust seed).

## Syntax
```simple
use std.nogc_sync_mut.io.process_ops.{process_run}
use app.io.mod.{env_get}
use app.release.qualification_receipt_v2.{
    QUALIFICATION_RECEIPT_SCHEMA_V2,
    QualificationReceiptV2,
    format_qualification_receipt_v2_sdn
}
```

## Operator workflow
```bash
SIMPLE_LIB=src SIMPLE_BINARY=bin/local/simple bin/local/simple run \
  src/app/release/promote_matrix_v2_cli.spl \
  --source-commit c6c5d45db599 \
  --role hosted_sdk \
  --targets five-stable \
  --receipts-dir /path/to/receipts \
  --out-md /path/to/support_matrix.md \
  --out-sdn /path/to/promotion_verdict.sdn
```

## Compatibility and limitations
Runs live CLI subprocess invocations against isolated temporary directories
under `/tmp` and cleans up all temporary files on completion.

## Scenarios

### Release promotion matrix v2 CLI and dependency/license inventory

#### complete 5-triple CI-stable receipt directory

<details>
<summary>Advanced: exits 0 and emits ADMITTED Markdown matrix and admitted: true SDN verdict</summary>

#### exits 0 and emits ADMITTED Markdown matrix and admitted: true SDN verdict

- Stage temporary directory with all 5 qualified hosted_sdk receipt SDN files
- Invoke promote_matrix_v2_cli.spl as a live subprocess with --targets five-stable
- Verify exit code 0 and ADMITTED Markdown support matrix output
   - Expected: rc equals `0`
   - Expected: file_exists(out_md) is true
- Verify simple-promotion-verdict/2 SDN verdict reports admitted: true with zero missing targets
   - Expected: file_exists(out_sdn) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 39 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Stage temporary directory with all 5 qualified hosted_sdk receipt SDN files")
val pid = getpid()
val work_dir = "/tmp/simple_promote_cli_admit_{pid}"
val receipts_dir = "{work_dir}/receipts"
val out_md = "{work_dir}/out/support_matrix.md"
val out_sdn = "{work_dir}/out/promotion_verdict.sdn"
val commit = "c6c5d45db599"

dir_create(receipts_dir, true)
_write_receipt_file(receipts_dir, "01_linux_x64.sdn", _make_sdk_receipt("x86_64-unknown-linux-gnu", commit, "linux-x64"))
_write_receipt_file(receipts_dir, "02_linux_arm64.sdn", _make_sdk_receipt("aarch64-unknown-linux-gnu", commit, "linux-arm64"))
_write_receipt_file(receipts_dir, "03_darwin_arm64.sdn", _make_sdk_receipt("aarch64-apple-darwin", commit, "darwin-arm64"))
_write_receipt_file(receipts_dir, "04_win_gnu.sdn", _make_sdk_receipt("x86_64-pc-windows-gnu", commit, "win-gnu"))
_write_receipt_file(receipts_dir, "05_win_msvc.sdn", _make_sdk_receipt("x86_64-pc-windows-msvc", commit, "win-msvc"))

step("Invoke promote_matrix_v2_cli.spl as a live subprocess with --targets five-stable")
val (out, err, rc) = _run_promote_cli(commit, "hosted_sdk", "five-stable", receipts_dir, out_md, out_sdn)

step("Verify exit code 0 and ADMITTED Markdown support matrix output")
expect(rc).to_equal(0)
expect(file_exists(out_md)).to_equal(true)
val md = file_read(out_md)
expect(md).to_contain("**Promotion Verdict:** `ADMITTED`")
expect(md).to_contain("**Qualified Targets:** 5/5")
expect(md).to_contain("| `x86_64-unknown-linux-gnu` | `hosted_sdk` | `llvm` | `nogc_sync_mut` | `sha256:producer-linux-x64` | `sha256:sut-linux-x64` | 12/12/12 | QUALIFIED |")
expect(md).to_contain("| `x86_64-pc-windows-msvc` | `hosted_sdk` | `llvm` | `nogc_sync_mut` | `sha256:producer-win-msvc` | `sha256:sut-win-msvc` | 12/12/12 | QUALIFIED |")

step("Verify simple-promotion-verdict/2 SDN verdict reports admitted: true with zero missing targets")
expect(file_exists(out_sdn)).to_equal(true)
val verdict = file_read(out_sdn)
expect(verdict).to_contain("schema: simple-promotion-verdict/2")
expect(verdict).to_contain("source_commit: \"c6c5d45db599\"")
expect(verdict).to_contain("required_role: \"hosted_sdk\"")
expect(verdict).to_contain("admitted: true")
expect(verdict).to_contain("missing_targets: []")
expect(verdict).to_contain("reasons: []")
expect(verdict).to_contain("\"x86_64-pc-windows-msvc\"")

dir_remove(work_dir, true)
```

</details>


</details>

#### missing required target receipt

<details>
<summary>Advanced: exits 1 and emits BLOCKED Markdown matrix and admitted: false SDN verdict naming missing target</summary>

#### exits 1 and emits BLOCKED Markdown matrix and admitted: false SDN verdict naming missing target

- Stage temporary directory with only 4 of 5 receipts (omitting x86_64-pc-windows-msvc)
- Invoke promote_matrix_v2_cli.spl and expect fail-closed exit code 1
   - Expected: rc equals `1`
- Verify BLOCKED Markdown support matrix marks x86_64-pc-windows-msvc MISSING
   - Expected: file_exists(out_md) is true
- Verify SDN verdict reports admitted: false and names missing target x86_64-pc-windows-msvc
   - Expected: file_exists(out_sdn) is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 36 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Stage temporary directory with only 4 of 5 receipts (omitting x86_64-pc-windows-msvc)")
val pid = getpid()
val work_dir = "/tmp/simple_promote_cli_missing_{pid}"
val receipts_dir = "{work_dir}/receipts"
val out_md = "{work_dir}/support_matrix.md"
val out_sdn = "{work_dir}/promotion_verdict.sdn"
val commit = "c6c5d45db599"

dir_create(receipts_dir, true)
_write_receipt_file(receipts_dir, "01_linux_x64.sdn", _make_sdk_receipt("x86_64-unknown-linux-gnu", commit, "linux-x64"))
_write_receipt_file(receipts_dir, "02_linux_arm64.sdn", _make_sdk_receipt("aarch64-unknown-linux-gnu", commit, "linux-arm64"))
_write_receipt_file(receipts_dir, "03_darwin_arm64.sdn", _make_sdk_receipt("aarch64-apple-darwin", commit, "darwin-arm64"))
_write_receipt_file(receipts_dir, "04_win_gnu.sdn", _make_sdk_receipt("x86_64-pc-windows-gnu", commit, "win-gnu"))

step("Invoke promote_matrix_v2_cli.spl and expect fail-closed exit code 1")
val (out, err, rc) = _run_promote_cli(commit, "hosted_sdk", "five-stable", receipts_dir, out_md, out_sdn)
expect(rc).to_equal(1)

step("Verify BLOCKED Markdown support matrix marks x86_64-pc-windows-msvc MISSING")
expect(file_exists(out_md)).to_equal(true)
val md = file_read(out_md)
expect(md).to_contain("**Promotion Verdict:** `BLOCKED`")
expect(md).to_contain("**Qualified Targets:** 4/5")
expect(md).to_contain("| `x86_64-pc-windows-msvc` | `hosted_sdk` | - | - | - | - | - | MISSING |")
expect(md).to_contain("## Blocking Reasons")

step("Verify SDN verdict reports admitted: false and names missing target x86_64-pc-windows-msvc")
expect(file_exists(out_sdn)).to_equal(true)
val verdict = file_read(out_sdn)
expect(verdict).to_contain("schema: simple-promotion-verdict/2")
expect(verdict).to_contain("admitted: false")
expect(verdict).to_contain("missing_targets:")
expect(verdict).to_contain("\"x86_64-pc-windows-msvc\"")
expect(verdict).to_contain("missing qualified receipt for required target: x86_64-pc-windows-msvc")

dir_remove(work_dir, true)
```

</details>


</details>

#### malformed SDN receipt file in directory

#### fails closed with exit 1 even when all 5 valid receipts are also present

- Stage temporary directory with 5 valid receipts plus 1 malformed SDN file
- Invoke promote_matrix_v2_cli.spl and expect fail-closed exit code 1
   - Expected: rc equals `1`
- Verify BLOCKED Markdown matrix and admitted: false SDN verdict record the malformed file reason


<details>
<summary>Executable SSpec</summary>

Runnable source: 31 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Stage temporary directory with 5 valid receipts plus 1 malformed SDN file")
val pid = getpid()
val work_dir = "/tmp/simple_promote_cli_malformed_{pid}"
val receipts_dir = "{work_dir}/receipts"
val out_md = "{work_dir}/support_matrix.md"
val out_sdn = "{work_dir}/promotion_verdict.sdn"
val commit = "c6c5d45db599"

dir_create(receipts_dir, true)
_write_receipt_file(receipts_dir, "01_linux_x64.sdn", _make_sdk_receipt("x86_64-unknown-linux-gnu", commit, "linux-x64"))
_write_receipt_file(receipts_dir, "02_linux_arm64.sdn", _make_sdk_receipt("aarch64-unknown-linux-gnu", commit, "linux-arm64"))
_write_receipt_file(receipts_dir, "03_darwin_arm64.sdn", _make_sdk_receipt("aarch64-apple-darwin", commit, "darwin-arm64"))
_write_receipt_file(receipts_dir, "04_win_gnu.sdn", _make_sdk_receipt("x86_64-pc-windows-gnu", commit, "win-gnu"))
_write_receipt_file(receipts_dir, "05_win_msvc.sdn", _make_sdk_receipt("x86_64-pc-windows-msvc", commit, "win-msvc"))
file_write("{receipts_dir}/99_corrupt.sdn", "receipt:\n  schema: simple-qualification-receipt/2\n  producer_phase: not_an_int\n")

step("Invoke promote_matrix_v2_cli.spl and expect fail-closed exit code 1")
val (out, err, rc) = _run_promote_cli(commit, "hosted_sdk", "five-stable", receipts_dir, out_md, out_sdn)
expect(rc).to_equal(1)

step("Verify BLOCKED Markdown matrix and admitted: false SDN verdict record the malformed file reason")
val md = file_read(out_md)
expect(md).to_contain("**Promotion Verdict:** `BLOCKED`")
expect(md).to_contain("99_corrupt.sdn")

val verdict = file_read(out_sdn)
expect(verdict).to_contain("schema: simple-promotion-verdict/2")
expect(verdict).to_contain("admitted: false")
expect(verdict).to_contain("99_corrupt.sdn")

dir_remove(work_dir, true)
```

</details>

#### authoritative Simple 1.0 dependency and license inventory SDN

#### documents Apache-2.0 owned code, third-party runtime headers, vendored trees, and build-only toolchains

- Verify release/dependency_license_inventory_v1.sdn exists on disk
   - Expected: file_exists(LICENSE_INVENTORY_SDN) is true
- Read inventory SDN and verify primary Apache-2.0 license and owned-code boundaries
- Verify shipped third-party headers and vendored runtime and Rust seed boundaries
- Verify build-only host toolchains (LLVM/Clang, mold, Rust seed) are excluded from hosted SDK


<details>
<summary>Executable SSpec</summary>

Runnable source: 26 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Verify release/dependency_license_inventory_v1.sdn exists on disk")
expect(file_exists(LICENSE_INVENTORY_SDN)).to_equal(true)

step("Read inventory SDN and verify primary Apache-2.0 license and owned-code boundaries")
val inv = file_read(LICENSE_INVENTORY_SDN)
expect(inv).to_contain("schema: simple-dependency-license-inventory/1")
expect(inv).to_contain("primary_license: \"Apache-2.0\"")
expect(inv).to_contain("owned_code:")
expect(inv).to_contain("excluded_external_paths:")

step("Verify shipped third-party headers and vendored runtime and Rust seed boundaries")
expect(inv).to_contain("src/runtime/stb_image.h")
expect(inv).to_contain("MIT/Public-Domain")
expect(inv).to_contain("src/runtime/stb_truetype.h")
expect(inv).to_contain("src/runtime/miniaudio.h")
expect(inv).to_contain("MIT-0/Public-Domain")
expect(inv).to_contain("src/runtime/vendor/**")
expect(inv).to_contain("src/compiler_rust/vendor/**")

step("Verify build-only host toolchains (LLVM/Clang, mold, Rust seed) are excluded from hosted SDK")
expect(inv).to_contain("build_only_host_toolchains:")
expect(inv).to_contain("llvm-clang")
expect(inv).to_contain("Apache-2.0 WITH LLVM-exception")
expect(inv).to_contain("mold")
expect(inv).to_contain("rust-seed")
expect(inv).to_contain("shipped_in_hosted_sdk: false")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 4 |
| Active scenarios | 4 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
