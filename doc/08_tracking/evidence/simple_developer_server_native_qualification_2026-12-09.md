# Simple Developer Server — Stage-2 Native Diagnostic Qualification Receipt

**Date:** 2026-12-09 (KST)
**Synchronized Base:** `release/1.0.0` at `065804c17d0`
**Producer:** Admitted Stage-2 compiler `/home/yoon/dev/simple-completion-m0-build-attempt6/phase2-runtime-capsules/11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464/simple` (`SHA-256: 11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`)
**Honest Scope Label:** Diagnostic Stage-2 native binary & loopback HTTP execution qualification (`core-c-bootstrap` runtime bundle, isolated `/tmp/sds-native-check2` output). Does **not** assert full Stage-4 SDK installation or distributed multi-host 1.2M / 1,000-participant hardware load campaigns.

## 1. Compiled Native Artifacts

| Entry Point | Modules / Objects | Binary SHA-256 | Build Log SHA-256 | Exit |
|---|---|---|---|---|
| `src/app/dev_server/main.spl` (`simple_dev_server`) | `111` modules / `98` objects | `622f851923d3c2f9032eba9d0da3142ff2f6c74c25d694766c0d9362b5c62ccd` | `8bb7595bd283644d8fd24845b0f12dec91d0c02fae8f3cb81300e2fa99fa7747` | `0` |
| `test/fixtures/dev_server/native_qual_probe/main.spl` (`sds_native_qual_probe`) | `120` modules / `108` objects | `b76779d1e5abfd962931237b17b6e1b9e6f7ce6cc675f6062256c378f366aee2` | `8bb7595bd283644d8fd24845b0f12dec91d0c02fae8f3cb81300e2fa99fa7747` | `0` |

## 2. Executed Native CLI, Probe & Live Loopback HTTP Results

1. **Native Milestones 1–8 Probe (`sds_native_qual_probe`):**
   - Positive run: exit `0`, output `PASS native_qual_probe owners=13 scv_writes=1 ops=9 nodes=38`
   - Deliberate negative control (`--deliberate-red`): exit `1`, output `FAIL: deliberate negative-control trigger`
2. **Native `simple_dev_server` CLI Subcommands & `.swa` File Inspection:**
   - `swa-inspect /tmp/sds-native-check2/sample.swa`: exit `0` -> `swa=PASS app_id=devhub version=1.0.0 mount=/app/devhub source=canonical_descriptor_sdn sha256=f44ce39037d2d60efc8eed3e94433c2db9a57ab7b4feab573d79cc9a74547c93`
   - `swa-inspect /tmp/sds-native-check2/missing.swa`: exit `2` -> `swa=FAIL error=FILE_READ_FAILED:...`
   - `policy-check`: exit `0` -> `policy=PASS schema=simple.developer-server-policy/v1 profiles=4 shapes=4 kinds=6 stages=6 owners=13`
   - `doctor --profile local_dev`: exit `0` -> `{dependenciesAvailable: true, detail: "policy_verified:kind=stateless", generation: 1, migrationsComplete: true, processAlive: true, profile: local_dev, readyForTraffic: true, schema: simple.dev-server-health/v1, serviceId: simple_dev_server, writerLeaseHeld: true}`
   - `capabilities --json`: exit `0` -> `"operationCount":9` with full `"operations":[...]` catalog
   - `service deploy comp1`: exit `0` -> `service_op=deploy component=comp1 generation=2`
   - `service invoke tracker.issue_edit`: exit `0` -> `ok:rev=1:tx_owner=tracker:outbox=evt-1`
3. **Live Loopback HTTP Server (`simple_dev_server --serve 127.0.0.1:35637 --max-requests 8`):**
   - `GET /health` -> `HTTP/1.1 200 OK` (`readyForTraffic: true`, `serviceId: tracker.issue_edit`)
   - `GET /v1/capabilities` -> `HTTP/1.1 200 OK` (`"operationCount":9`, `"operations":[...]`)
   - `GET /app/devhub/index.html` -> `HTTP/1.1 200 OK` (`<html><body>Simple DevHub SWA</body></html>`)
   - `GET /app/devhub/META-SWA/descriptor.sdn` -> `HTTP/1.1 403 Forbidden` (`META-SWA metadata is private`)
   - `POST /v1/invoke` without `X-Caller-Principal` -> `HTTP/1.1 403 Forbidden` (`CALLER_NOT_PERMITTED`)
   - `POST /v1/invoke` with `X-Caller-Principal: alice` and body `edit` -> `HTTP/1.1 200 OK` (`ok:rev=1:tx_owner=tracker:outbox=evt-1`)
   - `POST /app/devhub/issues` with `X-Session-Id: s1` and missing `X-Csrf-Token` -> `HTTP/1.1 403 Forbidden` (`invalid CSRF token`)
   - `POST /v1/invoke` with `Content-Length: 999999` -> `HTTP/1.1 413 Payload Too Large` (`BODY_LIMIT_EXCEEDED`)
   - Server exited cleanly (`exit 0`) after serving 8 requests.

## 3. SSpec Scoring & Carbon Hygiene

- `scripts/check/sspec-score-seed-lane.shs`: `GATE 100 / SCAN 100`, `0` blockers, `mirror=current` across all 7 specs (`5` new `dev_server` + `2` updated `spm` specs).
- `scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: `PASS — 16 pack(s) verified (rebuild=0 relink_only=0, 0 cycles, versions valid)`.
- `scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS`.
- `find doc/06_spec -name '*_spec.spl' | wc -l`: `0`.
