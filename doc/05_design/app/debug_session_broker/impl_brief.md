# Debug Session Broker — Implementation Brief (Milestone 2)

Design: `design.md` (same dir). Specs already exist under `test/01_unit/app/debug_broker/`, tagged
`@tag:in-development`. Each item below is ONE PR against `release/1.0.0`, executable by a Sonnet lane.
Rules for every item: pure Simple, no inheritance, `<>` generics, lockless (immutable values; the only
"lock" is `std.daemon_sdk`'s PID lock plus temp+rename publish), no `== nil` on Option slots, no new
`rt_*` call sites outside the allowlist, `bin/simple lint <file>` clean, `bin/simple test <spec>` green.
**Done-when** always includes: remove `# @tag:in-development` from the spec(s) the item turns green and
run them; do not weaken an assertion to pass. Items A–C are pure and have no ordering between them.
Items D–F depend on A+B. G/H depend on A–F (can start on stubs behind the trait).

| id | title | depends on | spec(s) turned green |
|---|---|---|---|
| A | ids + state | — | `ids_spec`, `state_spec` |
| B | protocol_v1 + dedup | A (types only) | `protocol_v1_spec`, `dedup_spec` |
| C | selection + mode + cursor + help | B (`BrokerStatusV1`) | `selection_spec`, `cursor_spec`, `help_spec` |
| D | daemon registry (`simple daemon list|use`) | A | new `registry_spec` (shell; temp dir) |
| E | transport + owner health | B | new `transport_spec` (fake spool dir) |
| F | owner loop skeleton + backend trait | A, B, E | new `owner_spec` (NullBackend) |
| G | `simple debug` wiring | C, D, E | new `cli_debug/debug_bg_cli_spec` |
| H | `simple t32` + top-level `simple daemon` wiring | C, D, E | new `t32_cli/t32_daemon_flags_spec` |

## A — `src/app/debug_broker/ids.spl`, `state.spl`, `__init__.spl`
- `DaemonName`, `QualifiedSessionId`, `qualified_id_parse/format/grammar_ok/with_incarnation`, `next_sid(prefix, counter) -> SidMint{sid, counter}`; grammar from design §3 (hand-written char checks, no regex).
- `TargetStateV1`, `SessionStateV1`, `SessionRecordV1`, `record_new/on_stop/on_resume/on_exit/on_owner_restart/close`, `record_encode -> {text: text}`, `record_decode -> Result`.
- `__init__.spl` re-exports both. Done-when: both specs green; `pub` on everything the specs import.

## B — `protocol_v1.spl`, `dedup.spl`
- `BrokerRequestV1` (fields: `request_id, op, daemon, sid, incarnation, core, expected_stop_gen, after_cursor, timeout_ms, wire: DebugWireV1`), `broker_request_v1(...)` positional ctor in that order.
- `request_encode -> DaemonRequest` (keys per design §6 table; wire fields as `wire_version`, `wire_request_id`, …), `request_decode`, `validate_request(DaemonRequest) -> Result<BrokerRequestV1, BrokerStatusV1>` (major mismatch → `VersionUnsupported`; `op in {resume, step, close}` with `expected_stop_gen < 0` → `Error`; incarnation 0 only legal for `ping|list|launch`).
- `BrokerReplyV1`, `broker_reply_v1(request_id, status, reason, record: Option<SessionRecordV1>, cursor, observed_at, next_hint)`, `reply_encode/decode` over `DaemonResponse` (status i64 mapping: Ok 0, Error 1, OutcomeUnknown 2, StaleStop 3, OwnerLost 4, VersionUnsupported 5), `reply_from_spool_timeout(req) -> OutcomeUnknown`, `payload_digest` (sha256 over the canonical field list in design §6; use `std.common.crypto.sha256`).
- `dedup.spl`: `RequestLedgerV1 {entries: [LedgerEntryV1], capacity}`, `ledger_new(capacity)`, `ledger_admit -> AdmitV1 (Fresh | Replay(reply) | Conflict(reason))`, `ledger_record -> new ledger` (evict oldest at capacity), `stale_stop_check(record, expected) -> Option<BrokerReplyV1>`.
- Done-when: both specs green; `DebugWireV1` is reused, no second wire struct.

## C — `selection.spl`, `cursor.spl`, `help.spl`
- `selection.spl` per design §5: `SelectionInputV1`, `SelectionV1 {daemon, session}`, `select_session`, `ModeInputV1`, `DebugModeV1`, `select_mode` (`env_ci` truthy = `"true"|"1"` case-insensitive; `"false"|"0"|""` false), `ResourceKindV1`, `classify_inspect_resource`.
- `cursor.spl`: `wait_after_check(after, current, earliest) -> Result<i64, text>` (`after > current` → Err; `after + 1 < earliest` → Err containing `earliest=<n>`), `wait_timeout_reply(qid, cursor, observed_at) -> BrokerReplyV1` (hint `simple debug wait <qid> --after <cursor> --timeout 5s`), `observation_is_stop(prev_gen, gen, line) -> bool` (gen advance only; text never counts).
- `help.spl`: `help_topics(cli) -> [text]` = `["bg", "daemon"]` for `debug` and `t32`; `help_topic(cli, topic) -> Result<text, text>`; each topic text ≤ 30 lines, qualified examples, exactly one `Next:` line. Keep the existing `print_usage` in both CLIs untouched here (wiring is G/H).
- Done-when: three specs green.

## D — `registry.spl` + `simple daemon list|use`
- `.simple/debug/daemons/<name>.sdn` (`name, endpoint_dir, pid, incarnation, started_at`), `current` file. `registry_list(root) -> [DaemonRecordV1]`, `registry_use(root, name) -> Result` (temp file + `rename` publish; refuse unknown name), `registry_current(root) -> text`, `registry_publish(root, record)`.
- `src/app/daemon/main.spl` (new, tiny `fn main`) dispatching `list|use`; **do not** wire into `main_and_help.spl` here (H does). Root resolution: `SIMPLE_DEBUG_ROOT` env else `.simple/debug` under the workspace root.
- Spec `test/01_unit/app/debug_broker/registry_spec.spl` using a scratch dir: list empty, publish+list, use unknown → Err, use known → `current`.

## E — `transport.spl` (client) + owner health
- `broker_config(root, daemon) -> DaemonConfig` (`lock`, `req/`, `res/` under `.simple/debug/<daemon>/`), `broker_call(cfg, req, timeout_ms) -> BrokerReplyV1` over `daemon_submit_and_wait`; `DaemonResponse.status == -1` on a mutation → `reply_from_spool_timeout`; the client **never** mints a new request id for a retry.
- `OwnerHealthV1 (Live | Unresponsive | Absent)`, `broker_owner_health(cfg, pings) -> OwnerHealthV1`: no lock owner → Absent; otherwise `pings` `ping` requests spaced `poll_interval_ms`, read `incarnation` file and count `sessions/*.sdn`. Never calls `daemon_ensure_responsive`, never kills a pid.
- Spec: fake spool dir with a pre-written response file → `Ok`; no response → `OutcomeUnknown` with same id; no lock → `Absent`.

## F — `owner.spl` + `backend.spl`
- `backend.spl`: `SessionObservationV1`, `trait BrokerBackendV1` exactly as design §8 (five ops). Add `NullBackendV1` (returns `Unknown`/`Err("no backend")`) for tests only.
- `owner.spl`: `BrokerOwnerV1 {runner: DaemonRunner, ledger, records: Dict<text, SessionRecordV1>, incarnation, next_sid}`, `owner_start(root, daemon, backend)` (bump+persist `incarnation`, mark every existing record Lost, publish), `owner_step(owner) -> owner` processes one spool batch in the order design §7 fixes, `wait` = repeated `observe` until gen/cursor advance or deadline. Persist `next_sid` before publishing a new record.
- Spec: NullBackend owner; `launch` mints `d1` then `d2`; restart marks `d1` Lost and a stale-incarnation `resume` answers `OwnerLost`; replayed id answers the recorded reply.

## G — `simple debug` wiring (`src/app/cli_debug/main.spl`)
- Parse `--bg|--background`, `--interactive`, `--ci`, `--daemon NAME`, `--output session|file|both`, `--session`; call `select_mode` / `select_session`. `Background` → `launch` via `transport`, print `RUNNING <qid>`, `Output:` path, one `Next:`; `--json` → one object with `argv` + `actions`.
- `wait <qid> --after N [--timeout D]`, `help bg|daemon`, `inspect <res>` through `classify_inspect_resource` (existing bundle path untouched for `BundlePath`). `help/doctor/inspect <bundle>` must not touch the registry (startup-light; assert in spec by running with `SIMPLE_DEBUG_ROOT` pointing at a nonexistent dir).
- Spec `test/01_unit/app/cli_debug/debug_bg_cli_spec.spl` on the pure arg parser you add (`parse_debug_bg_args -> Result<DebugBgArgsV1, text>`), not on process spawning.

## H — `simple t32` flags + top-level `simple daemon`
- `src/app/t32_cli/mod.spl`: `--daemon NAME`, `--session <qid>` (+ `--core N` binding kept atomic per command), `help bg|daemon` via `help.spl`; existing direct (process-state) path stays the default when no daemon/session is selected.
- `src/app/cli/_CliMain/main_and_help.spl`: add `daemon` → `cli_run_file("src/app/daemon/main.spl", …)` next to `:841`, and to the registry list at `:946`.
- Spec `test/01_unit/app/t32_cli/t32_daemon_flags_spec.spl` on the pure flag extraction.

## Open questions (carry into PR review)
1. Owner survival on Windows when the launching tool subprocess is cleaned up — the plan requires a runner-scoped owner; detachment API is M3's call but D/F should not block on it.
2. `simple daemon` as `src/app/daemon/main.spl` (chosen here) vs a subcommand inside `cli_debug` — owner decision; H is the only item affected.
3. `.simple/debug/<daemon>/<sid>/` layout vs the CI lane's per-run artifact dir — the CI lane owns `status.json`/`error.md`; the broker only reserves `output.jsonl`.
