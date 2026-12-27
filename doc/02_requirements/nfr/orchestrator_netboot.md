# Non-Functional Requirements — `orchestrator_netboot`

| ID | Requirement | Verification |
|---|---|---|
| NFR-ORCH-NETBOOT-001 | **Zero frozen-source edits:** No modifications under `src/app/orchestrator/` or other `config/check/frozen_migrated_sources.sdn` prefixes. | `sh scripts/check/check-frozen-migrated-sources.shs --working` |
| NFR-ORCH-NETBOOT-002 | **Runtime facade compliance:** Zero raw `rt_env_get`, `rt_process_run`, `rt_mkdir`, or `rt_file_write_text` externs; use stdlib facades only. | `sh scripts/audit/direct-env-runtime-guard.shs --working` and `--staged` |
| NFR-ORCH-NETBOOT-003 | **Fail-closed security:** Reject TFTP `WRQ`, path traversal (`..`, `/`, `\`, control chars), HTTP `200` on range requests, cmdline secrets/injection, unstable disk paths, and un-fenced concurrent volume writers. | Unit + integration specs |
| NFR-ORCH-NETBOOT-004 | **Bounded execution:** UDP servers accept `--max-requests` and `--timeout-ms`; packet decoders enforce max packet/option bounds; tests bind `127.0.0.1:0` without root privileges. | `netboot_udp_and_store_spec.spl` |
| NFR-ORCH-NETBOOT-005 | **Pure Simple & SDN default:** Canonical SDN encoding (`sdn_encode_canonical`) for store records and CLI output; every source file <= 800 lines. | Source inspection + unit/system specs |
| NFR-ORCH-NETBOOT-006 | **Honest qualification:** Distinguish local loopback/store proofs from physical bare-metal PXE, Redfish BMC, WinPE, FreeBSD VM, and SimpleOS hardware gates. | SPipe manual & final report |
