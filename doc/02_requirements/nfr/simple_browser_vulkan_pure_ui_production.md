# Non-Functional Requirements — Simple Browser Vulkan Production & Pure-Simple UI

**Feature ID:** `SBVP`

| NFR ID | Target | Verification Mechanism |
|---|---|---|
| `NFR-SBVP-001` | **CLI Closure Ceiling:** `src/app/cli/main.spl` transitive import closure must remain `<= 1669` source files after adding `run-steps`. | `test/01_unit/compiler/driver/slim_core_closure_ratchet_spec.spl` |
| `NFR-SBVP-002` | **No Plain-Param Mutation or Primitive Public Regressions:** Zero new `plain-param-mutation` sites in touched modules and zero bare primitive public APIs added to `simple_common` / `simple_nogc_sync_mut`. | `scripts/check/check-plain-param-mutation-ratchet.shs`, `scripts/check/check-primitive-api-added.shs` |
| `NFR-SBVP-003` | **SDN-First & Redaction:** Configuration, pilot manifests, and `run-steps` output default to SDN (`--format=json` explicit); password/cookie/Bearer/token secrets never appear in receipts. | `browser_agent_steps_and_history_restore_spec.spl`, `browser_vulkan_live_qual_gate_spec.spl` |
| `NFR-SBVP-004` | **Zero-Copy `.ttc` & UTF-8 Search Efficiency:** `.ttc` unpacking slices collection headers in-place without cloning full multi-megabyte font blobs, and BMH search skips multi-byte UTF-8 mismatches cleanly. | `test/01_unit/common/encoding/sfnt_ttc_and_bmh_search_spec.spl` |
| `NFR-SBVP-005` | **SPipe Documentation & Guard Hygiene:** `GATE >= 95`, `SCAN >= 95`, `0` executable `.spl` files under `doc/06_spec`, `0` numbered artifacts in `--staged`, `0` direct `rt_env_`/`rt_process_` bypasses. | `scripts/check/sspec-score-seed-lane.shs`, `scripts/audit/numbered-artifact-guard.shs`, `scripts/audit/direct-env-runtime-guard.shs` |
