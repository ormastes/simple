# Lane W4-PORTAL-CREDS-BCRYPT-P2 Evidence Receipt (2026-12-27)

- **Lane:** `W4-PORTAL-CREDS-BCRYPT-P2`
- **Branch:** `work/rel100-w4-creds-bcrypt-p2-20261227` (base: `release/1.0.0`)
- **Host:** Linux `x86_64`
- **Binaries used:**
  - Interpreter seed: `/home/yoon/dev/wt-rel100-bootstrap/build/rust-target/bootstrap/simple` (`test --mode=interpreter --no-db`)
  - Native Stage-2/p4a compiler: `/home/yoon/dev/wt-rel100-bootstrap/build/p4a-seed-eecfd67a/simple-debug` (`compile --format=native --backend=llvm`, `SIMPLE_MIR_FN_SCOPE_CHECKPOINT_INTERVAL=0`)
- **Frozen migrated source check:** Verified against `config/check/frozen_migrated_sources.sdn` before editing; zero frozen paths were modified (`src/lib/nogc_async_mut/payment` -> `simple-payment`, `src/app/llm_caret` -> `simple-caret-suite` left untouched).
- **Single-writer tracker rule:** Neither `doc/08_tracking/bug/bug_db.sdn` nor `doc/08_tracking/bug/db/*.sdn` was edited by this lane.

---

## Bug 1: `credentials_from_clock_or_source_text_2026-12-23`

- **Canonical shard:** `doc/08_tracking/bug/db/credentials_from_clock_or_source_text_2026-12-23.sdn`
- **Primary file:** `src/app/portal/services/auth_service.spl`
- **Recommended disposition:** **`CLOSE`** (with external split-repo handoff notes for the 2 frozen paths and separate design tracking for multi-user `std.common.account` portal login)

### Audit Findings

1. **Prior fixes verified present on `release/1.0.0`:**
   - `src/app/portal/services/auth_service.spl`: `generate_token()` uses OS CSPRNG (`random_hex(32)`) and fails closed (`Err`); `api_token_hash()` uses `"portal-token-v2"` so pre-fix clock tokens are rejected; `verify_api_token()` enforces `api_token_expired()`.
   - `src/app/portal/server.spl` & `src/app/portal/services/login_session.spl`: zero hardcoded credentials or secrets; `portal_auth_config_error()` requires `PORTAL_AUTH_USER`, `PORTAL_AUTH_PASSWORD`, and `PORTAL_AUTH_SECRET` (>= 32 bytes); random per-login session cookies (`random_hex(32)`), 12-hour TTL (`PORTAL_SESSION_MAX_SECONDS = 43200`), logout/restart invalidation, and per-peer brute-force throttling (5 failures / 60s per IPv4 or IPv6 /64).
   - `src/app/simple_portal/main.spl` & `server.spl`: no default run token; empty token rejects all runs; defaults listen host to `127.0.0.1`.
   - `src/app/debug_broker/owner_loop.spl:353`, `src/app/debug_broker/worker_ipc.spl:202`, and `src/app/bootstrap_builder/transport.spl:727`: all use `random_hex(...)` and fail closed on empty output.
   - `src/lib/common/jwt/sign.spl` (commit `95b4ed0eb2`): `sign_hs256`, `jwt_sign_hs256_bytes`, `jwt_sign_hs256`, and `jwt_verify_signature_hs256` all reject empty keys and compare signatures with `constant_time_compare`.
   - `src/lib/nogc_sync_mut/web_framework/auth_middleware.spl:217`: rejects empty `config.secret`, returns `""` from `compute_jwt_signature` on empty secret, and compares signatures with `constant_time_compare`.
   - `src/lib/nogc_sync_mut/web_framework/password_reset.spl`: rejects empty `secret_key` on both mint and verify, compares signatures with `constant_time_compare`.
   - `src/lib/nogc_async_mut/http_server/csrf.spl`: default `secret_key` is `""` and fails closed on empty key.

2. **Remaining non-frozen fail-closed gaps found and fixed in this PR:**
   - `src/app/portal/services/login_session.spl` (`PortalLogins.password_matches`): previously checked only `self.user != ""`, allowing direct callers with empty `self.password` or empty/short `self.secret` (< 32 bytes) to match. Hardened to require `self.password != "" and self.secret.byte_len() >= PORTAL_SECRET_MIN_BYTES`.
   - `src/lib/nogc_sync_mut/web_framework/csrf_integration.spl` (`csrf_token_for_session`): previously minted a 64-char HMAC token under an empty `secret` (unlike `compute_jwt_signature` and `http_server/csrf.spl`). Hardened to return `""` when `secret == ""`.
   - `src/lib/nogc_sync_mut/web_framework/session.spl` (`compute_signature`): previously minted a 64-char HMAC signature under an empty `secret`. Hardened to return `""` when `secret == ""` (aligning with `SignedCookieSession.decode`, which already fails closed on `secret == ""`).

3. **Items explicitly out-of-scope for this repository / bug:**
   - `src/lib/nogc_async_mut/payment/src/vault` — **frozen** in `config/check/frozen_migrated_sources.sdn` (`simple-payment`, `phase1_frozen`, destination `https://github.com/ormastes/simple-payment`). Must be fixed/deleted in `simple-payment`.
   - `src/app/llm_caret/cs_gui.spl:450` — **frozen** in `config/check/frozen_migrated_sources.sdn` (`simple-caret-llm-caret`, `phase1_frozen`, destination `https://github.com/ormastes/simple-caret-suite`). Must be fixed in `simple-caret-suite`.
   - Multi-user portal account integration (`std.common.account` replacing single-user env login in `src/app/portal/server.spl`) — separate design/feature enhancement (as already noted in `bug_investigation_logs` line 0); no guessable or hardcoded credential remains.

### Passing Verification Specs (`>= 2` distinct existing `_spec.spl` paths)

- `test/01_unit/app/portal/portal_credentials_spec.spl`: `outcome=OK executed=10 passed=10 failed=0` (added fail-closed tests for `PortalLogins.password_matches` with empty/short secret and empty password/user)
- `test/01_unit/app/portal/portal_login_session_spec.spl`: `outcome=OK executed=17 passed=17 failed=0`
- `test/02_integration/app/portal/portal_auth_gate_spec.spl`: `outcome=OK executed=9 passed=9 failed=0`
- `test/01_unit/lib/nogc_sync_mut/web_framework/session_csrf_signing_spec.spl`: `outcome=OK executed=12 passed=12 failed=0` (added fail-closed empty-secret tests for `compute_signature` and `csrf_token_for_session`)
- `test/01_unit/lib/nogc_sync_mut/web_framework/session_store_sqlite_spec.spl`: `outcome=OK executed=3 passed=3 failed=0`
- `test/01_unit/app/debug_broker/broker_tokens_random_spec.spl`: `outcome=OK executed=2 passed=2 failed=0`
- `test/01_unit/lib/common/jwt_alg_enforcement_spec.spl`: `outcome=OK executed=3 passed=3 failed=0`
- `test/01_unit/lib/nogc_sync_mut/web_framework/auth_token_strict_base64url_spec.spl`: `outcome=OK executed=19 passed=19 failed=0`

---

## Bug 2: `credential_kdf_multi_derivation_spec_aborts_runner_2026-08-08`

- **Canonical shard:** `doc/08_tracking/bug/db/credential_kdf_multi_derivation_spec_aborts_runner_2026-08-08.sdn`
- **Linked doc:** `doc/08_tracking/bug/credential_kdf_multi_derivation_spec_aborts_runner_2026-08-08.md`
- **Primary file:** `src/lib/common/bcrypt/key_derivation.spl`
- **Recommended disposition:** **`MOVE TO VP`** (`verification_pending`)

### Audit Findings

1. **Timeline of root cause and landed fix:**
   - On `2026-12-25`, `vpclean-r3c` reopened this bug after measuring `test/fixtures/repro/vpclean_r3c/kdf_retention.spl` compiled from pre-fix commit `52511d7e419` (2026-12-23): `N = 1` cost-4 derivation peaked at `2,319,864 KiB` (~2.3 GiB) and `N = 4` peaked at `9,274,492 KiB` (~9.3 GiB) in `58.7s`.
   - On `2026-12-26`, commits `d4ee087ab6` (`fix(bcrypt): eliminate per-round and per-block heap copies in Eksblowfish`) and `37817e96bf` (`fix(bcrypt): address Carbon review on key_derivation`) landed on `release/1.0.0`, refactoring `src/lib/common/bcrypt/key_derivation.spl` so `eksblowfish_setup` and `_blowfish_expand_core` operate in-place on detached P-array and S-box locals with zero per-round/per-block wrapper array copies.
   - Prior harness and `.length()` fixes also remain intact: PR #16494 (`c450784c17c`, silent rc=255 verdict emission) and commit `84f16714bd` (`.len()` migration across `std.bcrypt` and `terminal.credential`).

2. **Fresh native compiled ELF measurements on `release/1.0.0` (2026-12-27, LLVM backend via `p4a-seed-eecfd67a/simple-debug`):**
   - `test/fixtures/repro/vpclean_r3c/kdf_retention.spl` (`N = 4` cost-4 derivations):
     - Output: `derivations=4 width=32`
     - Max RSS: **`1,884 KiB`** (down from **`9,274,492 KiB`** on `52511d7e419` — a **4,923×** reduction)
     - Elapsed / User time: **`0.04s`** (down from **`58.7s`** — a **1,467×** speedup)
     - Exit status: `0`
   - Extended `N = 100` cost-4 derivations + distinct-passphrase probe (scratch ELF, LLVM backend):
     - Output: `derivations=100 width=32 same=true diff=true b0=87 b31=103`
     - Max RSS: **`4,984 KiB`** (~32 KiB per derivation vs ~2.3 GiB per derivation pre-fix — a **~72,000×** reduction in per-derivation retained memory)
     - Elapsed / User time: **`1.33s`**, Exit status: `0`
   - Interpreter oracle check (`credential_derive_key("pw1", [0..15], 4)` on Rust seed interpreter):
     - Output: `interp width=32 b0=87 b31=103` (exact match with native compiled ELF)

3. **Why `MOVE TO VP` (not `CLOSE` yet):**
   - The 2.3 GiB/derivation native memory leak that caused `vpclean-r3c` to reopen this bug is **completely fixed and verified natively**.
   - However, acceptance criterion `native_runner_multi_kdf` (`primary` route: `stage4` native `simple test` running `test/01_unit/lib/terminal/credential_kdf_multi_derivation_spec.spl` to a `SPEC FILE VERDICT` line) cannot be executed on the slim-core `p4a-seed-eecfd67a/simple-debug` binary because it exits with `CORE-E-OPTIONAL-TOOL: optional command 'test' is not installed in this slim-core binary`.
   - Resume condition for final `CLOSE`: run `credential_kdf_multi_derivation_spec.spl` under the full Stage-4 native `simple_test_runner` once the active P3b/Stage-4 bootstrap completes and confirm `outcome=OK executed=3 passed=3`.

### Passing Verification Specs (`>= 2` distinct existing `_spec.spl` paths)

- `test/01_unit/lib/terminal/credential_kdf_multi_derivation_spec.spl`: `outcome=OK executed=3 passed=3 failed=0` (seed interpreter, `SIMPLE_CREDENTIAL_KDF_COST=4`, 6 cost-4 derivations)
- `test/01_unit/app/test_runner_new/bounded_run_classification_spec.spl`: `outcome=OK executed=8 passed=8 failed=0` (seed interpreter)
- `test/01_unit/lib/terminal/credential_key_full_width_spec.spl`: `outcome=OK executed=1 passed=1 failed=0` (seed interpreter)
- `test/01_unit/lib/crypto/bcrypt_credential_len_regression_spec.spl`: `outcome=OK executed=3 passed=3 failed=0` (seed interpreter, `SIMPLE_CREDENTIAL_KDF_COST=4`)
