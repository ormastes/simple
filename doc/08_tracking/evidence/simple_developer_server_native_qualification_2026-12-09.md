# Simple Developer Server — Stage-2 Native Diagnostic Qualification Receipt

**Date:** 2026-12-09 (KST)
**Synchronized Base:** `release/1.0.0` at `6d1cb606891` (Wave 2)
**Producer:** Admitted Stage-2 compiler `/home/yoon/dev/simple-completion-m0-build-attempt6/phase2-runtime-capsules/11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464/simple` (`SHA-256: 11634635f66634cc8f8f56a6a5667d63ddc17f98282b99c747e570e225c53464`)
**Honest Scope Label:** Diagnostic Stage-2 native binary & two-process loopback HTTP execution qualification (`core-c-bootstrap` runtime bundle, isolated `/tmp/sds-wave2-native` output). Does **not** assert full Stage-4 SDK installation or distributed multi-host 1.2M / 1,000-participant hardware load campaigns.

## 1. Compiled Native Artifacts

| Entry Point | Modules / Objects | Binary SHA-256 | Build Log SHA-256 | Exit |
|---|---|---|---|---|
| `src/app/dev_server/main.spl` (`simple_dev_server`) | `127` modules / `114` objects | `89f4259e09df7308f922b5b5bee0a4f40e07ce042092c3626f4016a9a4b44420` | `559b50e4c486fc4f50d7a1cdaff64a2ecdc0ef29e83d2e314c7f1f67bccc4687` | `0` |
| `test/fixtures/dev_server/native_qual_probe/main.spl` (`sds_native_qual_probe`) | `127` modules / `114` objects | `a4a0fa65b843863689d523055c85bfd8aeeffa771cee74334bd6d0f581adb6a5` | `b1ee668aff714c962ef2424876787c5e8433aa71ff19c54370d4e838ed796324` | `0` |

## 2. Executed Native CLI, Probe & Two-Process Live Loopback HTTP Results

1. **Native Milestones 1–8 Probe (`sds_native_qual_probe`):**
   - Positive run: exit `0`, output `PASS native_qual_probe owners=13 scv_writes=1 ops=9 nodes=38`
   - Deliberate negative control (`--deliberate-red`): exit `1`, output `FAIL: deliberate negative-control trigger`
2. **Native `simple_dev_server` CLI Subcommands & `.swa`/`.spk` Inspection:**
   - `spk-inspect /tmp/sds-wave2-native/service.spk`: exit `0` -> `spk=PASS service_id=trk-svc shape=service generation=2 descriptor=META-SPK/service_manifest.sdn sha256=ce5c870e5fc52b32194707de06fffa7bddafe64781eeabccb14a87a8741ddeb0`
   - `spk-inspect /tmp/sds-wave2-native/missing.spk`: exit `2` -> `spk=FAIL error=FILE_READ_FAILED:...`
   - Prior Wave 1 baseline checks (`swa-inspect`, `policy-check`, `doctor`, `capabilities --json`, `service deploy/invoke`) also passed exit `0`/`2`.
3. **Two-Process Live Loopback HTTP Server (`--serve 127.0.0.1:44211 --max-requests 15`) + Native `client`:**
   - `GET /health?probe=1` -> `HTTP/1.1 200 OK` (`readyForTraffic: true`, query string stripped)
   - `client capabilities` -> `200` (`"operationCount":9`)
   - `client issue-create --principal=alice --project=simple --body="TwoProc Bug"` -> `200` (`"issueId":"ISSUE-2"`)
   - `client issue-view --principal=alice --project=simple --arg=ISSUE-2` -> `200` (`"title":"TwoProc Bug"`)
   - `client wiki-edit --principal=alice --project=simple --arg=Runbook --rev=0` -> `200` (`"pageId":"WIKI-2","revision":1`)
   - `client wiki-edit --principal=alice --project=simple --arg=Guides/Build --rev=0` -> `200` (`"pageId":"WIKI-3","path":"simple/Guides/Build","revision":1`)
   - `client trace-view --principal=alice --project=simple --arg=REQ-SDS-008` -> `200` (`"aggregateState":"incomplete_planned"`)
   - `client chat-send --principal=alice --arg=room-1` -> `200` (`"seq":1`)
   - `client meeting-join --principal=alice --arg=mtg-1` -> `200` (`"publishAllowed":true`)
   - `client plan-create --principal=alice --project=simple` -> `200` (`"planSha256"`)
   - `client issue-create --principal=mallory` -> `403` (`CALLER_NOT_PERMITTED`, client exit `2`)
   - `GET /app/devhub/index.html` -> `200`; `GET /app/devhub/META-SWA/descriptor.sdn` -> `403`; `POST /app/devhub/issues` (missing CSRF) -> `403`; `POST /v1/invoke` (`Content-Length: 999999`) -> `413` (`BODY_LIMIT_EXCEEDED`).
   - Server exited cleanly (`exit 0`) after serving 15 requests.

## 3. SSpec Scoring & Carbon Hygiene

- `scripts/check/sspec-score-seed-lane.shs`: `GATE 100 / SCAN 100`, `0` blockers, `mirror=current` across all 7 `dev_server` specs (`policy_and_swa_host_spec`, `managed_service_and_journal_spec`, `collaboration_and_restore_spec`, `api_router_and_spk_package_spec`, `devhub_scv_orch_files_mail_integration_spec`, `bidirectional_client_server_parity_spec`, `simple_developer_server_e2e_spec`) plus the 2 updated `spm` specs.
- `scripts/build/build-carbon-libs.shs --check-versions --base origin/release/1.0.0`: `PASS — 16 pack(s) verified (rebuild=0 relink_only=0, 0 cycles, versions valid)`.
- `scripts/audit/direct-env-runtime-guard.shs --working`: `STATUS: PASS`.
- `find doc/06_spec -name '*_spec.spl' | wc -l`: `0`.
