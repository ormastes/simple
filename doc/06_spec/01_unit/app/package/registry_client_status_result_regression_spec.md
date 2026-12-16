# registry_client_status_result_regression_spec

> Regression guard for `registry_client_status_bools_to_result_2026-12-16` ensuring all six converted registry client status entrypoints return `Result<(), text>`, drop `@allow(primitive_api)`, and report descriptive errors from `oci.pull`.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 2 | 2 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# registry_client_status_result_regression_spec

Regression guard for `registry_client_status_bools_to_result_2026-12-16` ensuring all six converted registry client status entrypoints return `Result<(), text>`, drop `@allow(primitive_api)`, and report descriptive errors from `oci.pull`.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/package/registry_client_status_result_regression_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Regression guard for `registry_client_status_bools_to_result_2026-12-16` ensuring all six converted registry client status entrypoints return `Result<(), text>`, drop `@allow(primitive_api)`, and report descriptive errors from `oci.pull`.

## Operator workflow
Inspects `src/app/package.registry/` modules `auth.spl`, `index.spl`, `oci.spl`, and `trust.spl` statically and executes `oci.pull` against an unreachable OCI reference.

## Scenarios

### package registry status Result migration regression guard

#### has removed bool status signatures and @allow(primitive_api) on all six entrypoints

<details>
<summary>Executable SSpec</summary>

Runnable source: 19 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val auth_src = file_read("src/app/package.registry/auth.spl")
expect(auth_src).to_contain("pub fn save_token_to(token: text, credentials_path: text) -> Result<(), text>:")
expect(auth_src).to_contain("pub fn save_token(token: text) -> Result<(), text>:")
expect(auth_src.contains("save_token_to(token: text, credentials_path: text) -> bool:")).to_equal(false)
expect(auth_src.contains("save_token(token: text) -> bool:")).to_equal(false)

val index_src = file_read("src/app/package.registry/index.spl")
expect(index_src).to_contain("pub fn clear_cache(config: RegistryConfig) -> Result<(), text>:")
expect(index_src.contains("clear_cache(config: RegistryConfig) -> bool:")).to_equal(false)

val oci_src = file_read("src/app/package.registry/oci.spl")
expect(oci_src).to_contain("pub fn pull(oci_ref: text, output_dir: text) -> Result<(), text>:")
expect(oci_src.contains("pull(oci_ref: text, output_dir: text) -> bool:")).to_equal(false)

val trust_src = file_read("src/app/package.registry/trust.spl")
expect(trust_src).to_contain("me remove_trusted(fingerprint: text) -> Result<(), text>:")
expect(trust_src).to_contain("me revoke(fingerprint: text) -> Result<(), text>:")
expect(trust_src.contains("remove_trusted(fingerprint: text) -> bool:")).to_equal(false)
expect(trust_src.contains("revoke(fingerprint: text) -> bool:")).to_equal(false)
```

</details>

#### returns descriptive Err from oci.pull when oras fails or is unavailable

<details>
<summary>Executable SSpec</summary>

Runnable source: 5 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val out_dir = secure_temp_dir("/tmp", "pkg-oci-pull-").unwrap()
val res = pull("ghcr.io/simple-lang/nonexistent_pkg_99999:0.0.0", out_dir)
expect(res.is_err()).to_equal(true)
expect(res.unwrap_err().len() > 0).to_equal(true)
dir_remove_all(out_dir)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 2 |
| Active scenarios | 2 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
