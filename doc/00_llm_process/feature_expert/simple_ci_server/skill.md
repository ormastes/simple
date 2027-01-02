# Feature Expert — Simple CI Server (20-slot controller, 4-set cache & tag receiver)

## Role

Own knowledge for the pure-Simple CI server implementation, the 20-slot GitHub
Actions / LAN `ci.home.arpa` policy, the 4-set Cache Gateway, Windows MSVC
worker orchestration, and the `ormastes/simply` release-tag CI status receiver.

## Canonical owners

- **Pure-Simple CI server (`release/1.0.0`, PR #22869, `03bb68b706b5`):**
  - `src/app/ci/slot_ledger_v1.spl` — 20 named slots (`pr_linux_1..6`, `pr_windows_1..2`, `pr_mac_1..2`, `main_linux_1..2`, `main_windows_1`, `main_mac_1`, `release_linux_1..2`, `release_windows_1`, `release_mac_1`, `shared_spare_1..2`), caps `20/5/1`, priority `pr_required > release_tag > main_rr`, generation-fenced acquire/release, strict SDN encode/decode, and `validate_simple_ci_policy_sdn_v1`.
  - `src/app/ci/check_plan_v1.spl` — `CheckPlanV1` extending `std.common.contracts.orchestration.ci_v1.{PipelineV1, JobV1, expand_pipeline}` by digest, required checks (`Code Idiom & Structural Ratchet Gates`, `SPipe Self Review Admission`), 600s budget (`45/75/420/60`), single-diff routing, `sha256_text` dedup key, numeric SemVer release-tag selector.
  - `src/app/ci/execution_receipt_v1.spl` — `ExecutionReceiptV1` wrapping `RunReceiptV1`/`JobReceiptV1`, `validate_signing_state_v1` (`unsigned` only; a caller cannot claim `advisory-1a`), fail-closed KMS/SCI request check (digest only: `verify-receipt` prints `status: digest-consistent`, `signature: none`), `SimplyTagEventV1` matching `ormastes/simply#51`.
  - `src/app/ci/server_v1.spl` and `src/app/ci/main.spl` — CLI (`validate-policy`, `plan-pr`, `slot-status`, `slot-acquire`, `slot-release`, `select-tag`, `verify-receipt`, `emit-simply-event`, `run-pipeline`).
  - `test/01_unit/app/ci/ci_server_v1_spec.spl` — 14/14 PASS on `rc-1.0.0-rc.86` (`windows-x86_64`).
- **Signed CI result records (format only; nothing in this repository signs them yet):**
  - `src/lib/common/contracts/ci/record_v1.spl` — one strict canonical SDN mapping per record: exact fields, no unknown field, bytes equal their re-encoding, 64 KiB limit.
  - `src/lib/common/contracts/ci/result_v1.spl` — `CIResultV1` (pass or fail, mode `central` only), its signed envelope, and the DSSE pre-authentication bytes that are signed.
  - `src/lib/common/contracts/ci/trust_bundle_v1.spl` — `CiTrustBundleV1`: installed public keys with one purpose each, status, generation and validity.
  - `src/lib/common/ci/verify_v1.spl` — pure offline verifier `ci_verify_result_v1`. It refuses a bundle that is not authentic for the expected project, job, attempt, nonce and revision; reports a revoked, retired, expired or stale one as `Ineligible`; and keeps an authentic fail a fail. The caller supplies the time, the installed trust bundle and the expectation. Its specs carry `# @jit_spec_entry`: the full field and signature-byte matrix takes seconds under JIT and minutes interpreted.
  - `test/fixtures/ci/signed_result_fixture_v1.spl` — golden bytes made outside Simple with the published RFC 8032 keys. Test only.
- **4-set Cache Gateway (PR #22861, `c30f4eb5c35c`):**
  - `src/app/cache_gateway/{gateway,sets,publish,request,main}.spl` — retained sets `main_1`/`main_2`/`release_1`/`release_2`, atomic swap, rollback, active-reader lease protection, fail-closed GC, branch TTL pruning, Mode A publish.
  - `scripts/ci/cache-{preflight,publish-main,promote}.shs`.
- **Policy, provisioning & SHS controllers:**
  - `config/ci/simple_ci_policy.sdn`, `config/ci/round_robin.sdn`, `config/ci/ci_home_arpa.sdn`.
  - `scripts/ci/simple-ci-plan.shs`, `scripts/ci/emit-simply-tag-event.shs`, `scripts/ci/windows-msvc-worker.shs`, `scripts/ci/setup-ci-server.shs`, `scripts/ci/setup-windows-msvc-worker.shs`, `scripts/ci/check-gh-ci-readiness.shs`.
  - `scripts/ci/tests/{simple-ci-plan-selftest,windows-msvc-worker-selftest,ci-server-setup-selftest}.shs`.
- **Workflows (synced 45/45 CI files to `main` via PR #22870, `c56cf9079f98`):**
  - `.github/workflows/{simple-ci-controller,windows-build,rr-remote-build,platform-wide-rc,cache-main-writer,cache-branch-ci}.yml`.
- **Simply receiver (`ormastes/simply#51`, `f1800e9c5e98`, `main`):**
  - `.github/workflows/ci-tag-status.yml`, `scripts/ingest_release_tag_ci.sh`, `test/ci_tag_status_test.sh` (82/82 PASS; hosted dry-run `53095526410` PASS).

## Wire contracts & guardrails

1. **No second scheduler or Job/Pipeline type.** Always extend `ci_v1.spl` and delegate execution to `pipeline_runner.spl`.
2. **`repository_dispatch` 10-property limit.** GitHub caps `client_payload` at 10 top-level properties; `emit-simply-tag-event.shs` and `SimplyTagEventV1` wrap the 16-key event object under `client_payload.payload`.
3. **Strict Windows MSVC host setup.** Always route Windows MSVC jobs to `windows-2025` through `scripts/ci/windows-msvc-worker.shs` (`preflight` verifies x64 PE `0x8664` + clean `env -i` smoke; `run-task` uses Windows Job Object kill-on-close deadline).
4. **No raw host constructs in SHS.** Non-bootstrap scripts under `scripts/` must use `scripts/lib/host.shs` and pass `scripts/check/check-shs-host-constructs.shs`.
5. **Do not claim unprovisioned live credentials.** Live writes remain gated on 6 GitHub secrets (`CACHE_GATEWAY_URL`, `CACHE_GATEWAY_TOKEN_ID`, `CACHE_GATEWAY_SECRET`, `CACHE_GATEWAY_ROOT`, `PROMOTION_SIGNING_KEY`, `SIMPLY_DISPATCH_TOKEN`), 2 repo variables (`SCHEDULED_RC_PUBLISH`, `CACHE_APPROVED_WORKFLOW_DIGEST`), physical `ci.home.arpa`, and central KMS/Authenticode signer deployment.

## Verification commands

```sh
sh scripts/ci/tests/simple-ci-plan-selftest.shs
sh scripts/ci/tests/windows-msvc-worker-selftest.shs
sh scripts/ci/tests/ci-server-setup-selftest.shs
sh scripts/ci/check-gh-ci-readiness.shs
simple run src/app/ci/main.spl validate-policy
simple run test/01_unit/app/ci/ci_server_v1_spec.spl
```
