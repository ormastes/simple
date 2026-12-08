# Simple completion evidence delta — December 9, 2026

Continuation of the [completion plan](simple_completion_plan_2026-12-08.md) and [previous evidence ledger](simple_completion_evidence_ledger_2026-12-09.md). Observation pin: `c89a090720991c789d87e5b0e59db6e34cfb5cf3` on release/1.0.0. This supplement records six subsequently merged, scoped changes rather than replacing the original acceptance criteria. GitHub returned MERGED for all six, and the merge commits are ancestors of the pin. Later unrelated merges are not attributed to this completion work.

| Plan key | Merged scoped change and observation | Still open |
|---|---|---|
| A5 | [#15621](https://github.com/ormastes/simple/pull/15621), `1b5ac83a8a1b`: canonical lexical evidence-path closure gate; 21 native checks. | Filesystem/snapshot identity, actual BugDB lifecycle and offline alias settlement; index rebuild parity. |
| A6 | [#15623](https://github.com/ormastes/simple/pull/15623), `73a834f165b1`: exact SHA-256 of message body for confirmation, structural receipt identity/actor/policy; ASCII and Korean native controls. | Authenticated grant and provider dispatch remain separate; durable room/history/outbox and two-client delivery/reconnect. |
| A7 | [#15622](https://github.com/ormastes/simple/pull/15622), `e3090e396513`: per-recipient [delivery phase state](../../../05_design/app/mail_server/delivery_state_v1.md) distinguishes envelope vs final DATA replies, lease and uncertain delivery; direct native PASS. | Atomic durable admission and transition history, SMTP/IMAP listener and clients, relay authorization, restart/backup. No network mail test yet. |
| A8 | [#15630](https://github.com/ormastes/simple/pull/15630), `2c5092101ca0`: TestDB pending planned sibling withholds stale passing evidence; [native persisted-state receipt](../../../08_tracking/evidence/completion_a8_planned_case_evidence_2026-12-09.md) build/run/cleanup 0/0/0. | Installed SSpec/web Caret and exact failure drill-down. The [separate native enum equality diagnostic](../../../08_tracking/bug/native_testdb_enum_payload_equality_2026-12-09.md) reproduces build/run 0/3. |
| S4/C3 | [#15625](https://github.com/ormastes/simple/pull/15625), `eeb112ed2e96`: atomic existing C provider status/out receive; [Linux C selfcheck](../../../08_tracking/evidence/completion_s4_channel_checked_receive_provider_2026-12-09.md) distinguishes present zero from empty/closed, including waiter behavior. | Safe generic facade, ownership and unsupported provider qualification, dictionary and installed conformance tests; transitional C provider is not a pure-Simple replacement. |
| C1 | [#15626](https://github.com/ormastes/simple/pull/15626), `94f57351d690`: canonical lock codec separated while preserving file/journal facade. [Native fixture receipt](../../../08_tracking/evidence/completion_c1_lock_codec_native_2026-12-09.md) records pure codec build/run 0/0 and facade build/run/isolation 0/0/0. | Cold/cache/frozen offline installs, unavailable target/corruption/interruption and package/native installer routes; not an installed SDK proof. |

## Release-critical blockers retained

The previous ledger's six-attempt full bootstrap limit remains exhausted; the admitted Stage2 compiler is a diagnostic producer, not the installed compiler/SDK. Full CLI/Stage3 closure did not qualify, and no milestone M0–M5 can be marked complete. No new full bootstrap attempt is authorized by the diagnostic work.

The C1/A8 diagnostics exposed a native artifact receipt issue: [source-only postbuild key collision](../../../08_tracking/bug/native_postbuild_receipt_entry_collision_2026-12-09.md). Successful local execution of different entries does not imply both received durable artifact admission. The fix must bind source generation to an actual validated action and exact artifact, preserving old immutable receipts. A separate [unsafe call-site enforcement defect](../../../08_tracking/bug/unsafe_fn_attribute_not_enforced_at_call_sites_2026-12-01.md) remains open; a native raw channel bridge must not become the portable safe facade merely because positive payload tests pass.

The compiler-sync-I/O audit observed twelve inherited violations during the A8 pre-push pass. The audited compiler, CLI, IO and audit-script trees had identical Git tree IDs between the A8 branch and its base; the A8 change did not introduce those violations. Do not reinterpret this as a clean repository-wide architecture audit. Archive the exact run and repair the owning layers separately.

## Next evidence gates

- A7: durable all-recipient message admission, including process restart and corrupt-record refusal; then serialize and durably fence delivery events before using SMTP.
- C6: validate exact-action receipt writer/reader, private-linker-output witness and cold/warm promotion/restore; then execute the installed producer before claiming a full release fix.
- S4/A2: address compiler equality and unsafe call-site gaps without bypassing the full-bootstrap stop or widening an unqualified bridge.
- A3–A11 and C/P workstreams: the original deployment, conformance, runtime, and presentation gates remain unchanged. Simply stays a source-only draft until actual package/capture acceptance and publication authorization.

No release tag, artifact promotion, external test-repository mutation or site publication is authorized by this evidence supplement.
