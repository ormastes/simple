# registry_client_status_result_spec

> Verifies `app.package.registry` status operations (`save_token_to`, `clear_cache`, `TrustStore.remove_trusted`, `TrustStore.revoke`) return explicit `Result<(), text>` diagnostics on failure instead of opaque `bool` values.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# registry_client_status_result_spec

Verifies `app.package.registry` status operations (`save_token_to`, `clear_cache`, `TrustStore.remove_trusted`, `TrustStore.revoke`) return explicit `Result<(), text>` diagnostics on failure instead of opaque `bool` values.

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/01_unit/app/package/registry_client_status_result_spec.spl` |
| Updated | 2026-12-16 |
| Generator | `simple spipe-docgen` (Simple) |

## Purpose and audience
Verifies `app.package.registry` status operations (`save_token_to`, `clear_cache`, `TrustStore.remove_trusted`, `TrustStore.revoke`) return explicit `Result<(), text>` diagnostics on failure instead of opaque `bool` values.

## Operator workflow
Exercises invalid credential tokens, unexpandable `~user` home paths, valid cache cleanup, and trust revocation states in isolated temporary directories.

## Scenarios

### package registry status Result<(), text> API

#### returns descriptive Err reasons for invalid save_token_to inputs

<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val empty_res = save_token_to("", "/tmp/unused_cred.sdn")
expect(empty_res.is_err()).to_equal(true)
expect(empty_res.unwrap_err()).to_contain("invalid registry token")

val path_res = save_token_to("tok_valid_123", "~nonexistent_user/.simple/creds.sdn")
expect(path_res.is_err()).to_equal(true)
expect(path_res.unwrap_err()).to_contain("unexpandable credentials path")
```

</details>

#### returns Ok(()) and Err(reason) on clear_cache

<details>
<summary>Executable SSpec</summary>

Runnable source: 23 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val parent = secure_temp_dir("/tmp", "pkg-cache-res-").unwrap()
val cache_dir = parent + "/regcache"
val _mk = dir_create_all(cache_dir)
val _wr = file_write(cache_dir + "/entry.sdn", "cached: true\n")
val cfg = RegistryConfig(
    registry_url: "ghcr.io/simple-lang",
    index_url: "https://example.invalid",
    cache_dir: cache_dir,
    credentials_path: parent + "/creds.sdn"
)
val ok_res = clear_cache(cfg)
expect(ok_res.is_ok()).to_equal(true)

val bad_cfg = RegistryConfig(
    registry_url: "ghcr.io/simple-lang",
    index_url: "https://example.invalid",
    cache_dir: "~nobody/cache",
    credentials_path: parent + "/creds.sdn"
)
val err_res = clear_cache(bad_cfg)
expect(err_res.is_err()).to_equal(true)
expect(err_res.unwrap_err()).to_contain("unexpandable registry cache directory")
dir_remove_all(parent)
```

</details>

#### returns Result<(), text> on TrustStore remove_trusted and revoke

<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
val parent = secure_temp_dir("/tmp", "pkg-trust-res-").unwrap()
var store = TrustStore.load(parent + "/trusted_signers.sdn").unwrap()
val miss = store.remove_trusted("fp_missing")
expect(miss.is_err()).to_equal(true)
expect(miss.unwrap_err()).to_contain("trusted signer not found")

expect(store.add_trusted("fp_alice", "Alice", TrustLevel.UserTrusted, 30).is_ok()).to_equal(true)
expect(store.remove_trusted("fp_alice").is_ok()).to_equal(true)
expect(store.revoke("fp_alice").is_ok()).to_equal(true)

val dup = store.revoke("fp_alice")
expect(dup.is_err()).to_equal(true)
expect(dup.unwrap_err()).to_contain("signer already revoked")
dir_remove_all(parent)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>
