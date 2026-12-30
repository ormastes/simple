# Lane W5-SSOD-SECURITY-P1 Evidence — `ssod` Hardcoded/Public Signing Keys (`release/1.0.0`)

- **Date:** 2026-12-27
- **Lane:** `W5-SSOD-SECURITY-P1` (`work/rel100-w5-ssod-security-p1-20261227`)
- **Host:** `linux_x86_64`
- **Base Commit:** `d4982aa01d8127fa309fe29600fc3e1ee5a6329c` (`origin/release/1.0.0`)
- **Tracked Bug ID:** `ssod_serve_signs_with_public_keys_2026-12-23` (`P1`, security)
- **Canonical Shard:** `doc/08_tracking/bug/db/ssod_serve_signs_with_public_keys_2026-12-23.sdn` (currently `blocked`)
- **Linked Report:** `doc/08_tracking/bug/ssod_serve_signs_with_public_keys_2026-12-23.md`
- **Frozen-Source Check:** `src/app/ssod/**` and `src/lib/nogc_sync_mut/security/ssod/**` are **NOT** in `config/check/frozen_migrated_sources.sdn` and **NOT** in `doc/03_plan/infra/ecosystem_presentation/repository_ownership.md` — 100% in-tree owned `simple` source.
- **Recommended Shard Disposition:** **`CLOSE`** (single-writer coordinator updates shard & `bug_db.sdn`; neither was edited in this lane).

---

## 1. Root Cause & Why the Shard Was `blocked`

1. **Original P1 Vulnerability (`rc.71`, `rc.74`–`rc.82`):** `src/app/ssod/main.spl` derived all four Ed25519 private signing keys (OIDC token signing key, SSH user CA, SSH host CA, trust bundle signing key) from a deterministic source formula (`_deterministic_seed`), published public halves on any bind address without warning, and lacked authentication on `POST /ssod/v1/sessions/revoke`.
2. **Why `blocked` on 2026-12-26 (`2ef8c72fda`):** On base `c8f7427439b`, `17b2758951` had disabled `ssod serve` (exit 1), but `_deterministic_seed` still existed in `src/app/ssod/main.spl` for `status`/`discovery`/`jwks`. Blocker `blk_ssod_keyfile_server` was recorded pending a full HTTP/TLS server wired to `src/lib/nogc_sync_mut/security/ssod/ssod_keystore_v1.spl`.
3. **Blocker Satisfied on `release/1.0.0` (2026-12-27):**
   - `980577fa55` (`feat(ssod): replace demo main with ServicePump + program.spl CLI and config`): removed `_deterministic_seed` entirely and replaced `src/app/ssod/main.spl` with a keystore-backed (`SsodKeystoreV1.create` / `SsodKeystoreV1.open`) `ServicePump` + `PasswordPool` server enforcing 4 independent 32-byte OS CSPRNG Ed25519 seeds (`ssod_random_bytes_v1`), Argon2id (`m=65536 KiB, t=3, p=4`) + ChaCha20-Poly1305 sealed `keystore.sdn` (mode `0600`), state directory mode `0700` and owner check, root real/effective UID refusal (exit 3), loopback-only default bind, and `ssod.admin`-scoped bearer auth on `POST /ssod/v1/sessions/revoke` / `/ssod/v1/enrollments/approve` / `/ssod/v1/clients`.
   - `1669462ebf`: trusted front peer resolution and real-peer audit.
   - `d6073caab3`: secret wiping on error paths and `SSOD_MAX_CLIENTS_V1` load cap.
   - `59b87ff837`: bounded config load (`file_is_regular_no_follow` + `SSOD_MAX_CONFIG_BYTES`) and password pool caps.
   - `482b1567a8`: native TLS termination over `std.nogc_async_mut.net_service.tls` (`TlsEngine`, ALPN `["http/1.1"]`, fail-closed TLS slot policy, cert/key pairing validation).
   - `83ac177d2c`: Wave 31C review hardening (`Retry-After: 300` on all 429 paths, periodic `secret_file_is_owner_only_v1` re-check on accounts file, bracketed IPv6 issuer host parsing).
4. **Live Regression Caught & Fixed in This Lane (`5696959ed0eb24cbc6c20d27b63be436982512ef`):**
   - Running `test/03_system/app/ssod/ssod_serve_refused_spec.spl` on `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple --mode=interpreter --no-db` failed (`1/2 PASS`, `expected 1 to equal 3`) because `src/app/ssod/main.spl:527` used an inline `print if good: "..." else: "..."` expression that failed to parse under the Rust seed (`Unexpected token: expected Else, found Colon at line 527, column 38`), causing `ssod` to crash with parse exit `1` instead of executing its startup policy refusal (exit `3`).
   - Also updated stale CLI refusal wording at `src/app/ssod/main.spl:151` from `"TLS is not available yet; plain HTTP needs --insecure-loopback"` to `"plain HTTP needs --insecure-loopback (or use --config FILE with TLS)"` to match landed native TLS support.
   - Expanded `test/03_system/app/ssod/ssod_serve_refused_spec.spl` from 2 to 4 end-to-end + source checks:
     1. `serve` without `--insecure-loopback` or `--config` exits `3` (not listening).
     2. `serve` with `--insecure-loopback --listen 0.0.0.0:8443` exits `3` (non-loopback refused even with `--insecure-loopback`).
     3. `jwks` without an initialized sealed keystore exits `1` and emits no `"keys"` JSON.
     4. `src/app/ssod/main.spl` contains zero `_deterministic_seed` references and wires `SsodKeystoreV1.open`, `SsodKeystoreV1.create`, `password_worker_if_asked`, and `ServicePump`.

---

## 2. Source Audit Summary

- `grep -rnE "deterministic|demo|hardcod" src/app/ssod/ src/lib/nogc_sync_mut/security/ssod/`: **0 matches** for deterministic/hardcoded signing keys.
- Key generation & custody (`src/lib/nogc_sync_mut/security/ssod/ssod_keystore_v1.spl` + `ssod_secrets_v1.spl`): 4 distinct 32-byte Ed25519 seeds from OS CSPRNG (`random_hex` with no fallback), sealed via `VaultStoreV1` (`Argon2KdfPolicyV1.rfc9106_floor()`, ChaCha20-Poly1305), staged in private `0700` dir, published `0600` non-replacing with `file_fsync` + `directory_fsync`, canonical strict SDN spelling check before KDF, refuses weak KDF / open permissions / any flipped byte / short or wrong passphrase.
- Privileged endpoints (`src/lib/nogc_sync_mut/security/ssod/ssod_server_v1.spl`): `POST /ssod/v1/sessions/revoke`, `/ssod/v1/enrollments/approve`, `/ssod/v1/clients` all require valid signed bearer token for `SSOD_ADMIN_CLIENT_V1`, exact `ssod.admin` scope, and active membership in `admin_principals`.
- Note: `doc/07_guide/app/ssod/ssod_operations.md` preserves its honest `"ssod serve is NOT ready for production"` independent-review notice; closing `ssod_serve_signs_with_public_keys_2026-12-23` closes the hardcoded-key/unguarded-publish vulnerability specifically.

---

## 3. Fix Commits

- Prior landed commits on `release/1.0.0`: `17b2758951`, `980577fa55`, `1669462ebf`, `d6073caab3`, `59b87ff837`, `482b1567a8`, `83ac177d2c`.
- This lane (`W5-SSOD-SECURITY-P1`): `5696959ed0eb24cbc6c20d27b63be436982512ef` (`fix(ssod): fix seed parse error in main.spl and expand serve/jwks refusal spec`).

---

## 4. Verification Receipts (12 Distinct Existing `_spec.spl` Suites — 59/59 PASS)

Runtime: `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple test --mode=interpreter --no-db` on `linux_x86_64`.

| # | Spec Path | Result | Counts |
|---|---|---|---|
| 1 | `test/03_system/app/ssod/ssod_serve_refused_spec.spl` | PASS | `4/4` (was `1/2` FAIL before `5696959ed0`) |
| 2 | `test/01_unit/lib/security/ssod_hardening/ssod_keystore_spec.spl` | PASS | `7/7` |
| 3 | `test/01_unit/lib/security/ssod_hardening/ssod_admin_scope_spec.spl` | PASS | `13/13` |
| 4 | `test/01_unit/app/ssod/ssod_config_spec.spl` | PASS | `7/7` |
| 5 | `test/01_unit/app/ssod/ssod_tls_spec.spl` | PASS | `4/4` |
| 6 | `test/01_unit/app/ssod/ssod_config_hardening_spec.spl` | PASS | `3/3` |
| 7 | `test/01_unit/app/ssod/ssod_review_hardening_spec.spl` | PASS | `3/3` |
| 8 | `test/01_unit/app/ssod/ssod_hardening_pr2_spec.spl` | PASS | `4/4` |
| 9 | `test/01_unit/app/ssod/ssod_device_approve_spec.spl` | PASS | `3/3` |
| 10 | `test/01_unit/app/ssod/ssod_http_front_spec.spl` | PASS | `3/3` |
| 11 | `test/01_unit/app/ssod/ssod_password_pool_spec.spl` | PASS | `3/3` |
| 12 | `test/01_unit/app/ssod/ssod_trusted_front_spec.spl` | PASS | `5/5` |

**Total:** `59 passed, 0 failed` across `12` distinct existing `_spec.spl` files.

```text
close_evidence reproducer=test/03_system/app/ssod/ssod_serve_refused_spec.spl prevention=test/01_unit/lib/security/ssod_hardening/ssod_keystore_spec.spl
```

---

## 5. Single-Writer Shard Closure Checklist (`CLOSE`)

When the single-writer coordinator closes `doc/08_tracking/bug/db/ssod_serve_signs_with_public_keys_2026-12-23.sdn` (and syncs `doc/08_tracking/bug/bug_db.sdn`):

1. Transition `bugs.status` from `blocked` -> `closed` (and record `bug_closure` = `fixed`).
2. **Fix non-canonical `component_id`:** update `bug_classification.component_id` from `app` -> `apps` (required by `scripts/check/check-bug-close-evidence.shs`, which enforces the 18-family canonical taxonomy).
3. Append `close_evidence reproducer=test/03_system/app/ssod/ssod_serve_refused_spec.spl prevention=test/01_unit/lib/security/ssod_hardening/ssod_keystore_spec.spl` in `bug_investigation_logs`.
4. Add passing acceptance receipt referencing `5696959ed0eb24cbc6c20d27b63be436982512ef` and `doc/08_tracking/evidence/w5_ssod_security_p1_2026-12-27.md`, and remove resolved blocker `blk_ssod_keyfile_server`.
5. Reseal the shard via `sh scripts/check/reseal-sdn-crc32.shs` (deleting the superseded `.xxh3_*.csm` sidecar).
