# Implementation brief — Debug CI failure contract + output journal

Companion to `design.md`. Each work item is independent, one PR each, against
`release/1.0.0`, executable by a Sonnet lane with an Opus/Fable review. Every
item names the red `it` blocks it turns green; when all `it`s of a spec file
pass, remove its `# @tag:in-development` line in the same PR.

Ground rules (from CLAUDE.md / .claude/rules): pure Simple, no inheritance
(composition + trait), lockless, no new lock; `<>` generics; no `nil` compare
outside unsafe (use `Option`); LF line endings; never add `-lsqlite3` or any
external dep; keep existing `evidence_write_v1.spl` unchanged.

Specs:
- J = `test/01_unit/app/cli_debug/output_journal_v1_spec.spl`
- C = `test/02_integration/app/cli_debug_ci_failure_contract_spec.spl`

Verify each item with `bin/simple test <spec>` (if the host binary rejects
`@representation_boundary`, that is a stale-binary blocker; run with a current
`bin/release/<triple>/simple`, never fall back to the seed).

---

## WI-A — Journal core: `src/app/cli_debug/output_journal_v1.spl`

Create module per design §2.1 (`OutputJournalV1` is a `class`; `append`/`configure_sink` are `me fn` — handles are value copies, see debug_profile skill.md "The one hazard"): `JournalStreamV1`, `JournalSinkModeV1`,
`JournalEntryV1`, `JournalReadV1`, `OutputJournalV1`, `output_journal_new_v1`.
Session ring: keep `[JournalEntryV1]` plus `session_bytes`; evict from the
front when over `session_cap_bytes`, adding evicted bytes to `dropped_bytes`
and bumping `earliest_available`. Entry cap: slice `bytes` to
`entry_cap_bytes`, set `truncated`, add the cut to `dropped_bytes`.
`valid_utf8`: use an existing validator (`std.common.text`/`string_core`
utf8 check — grep `utf8_valid`; do not write a new decoder unless none exists,
then a minimal one in this file). `tail_text`: decode lossy, last `max_bytes`.
Sink: start in `Session` mode, `log_path == ""`. `configure_sink` in this item
only accepts `Session` and returns `Err` for an unopenable file path.
Export everything the spec imports.

Turns green (J): "assigns monotonic seq...", "--after is exclusive...",
"bounds a read by max_entries...", "reports earliest_available...",
"cuts a huge single write...", "keeps invalid UTF-8 bytes...",
"default sink is session only...", "an unopenable file sink is reported...",
"tail_text returns at most...", "a line containing 'assertion failed'...".

## WI-B — Journal file sink (`File` / `Both`)

Depends on WI-A merged. In `configure_sink`, for `File`/`Both`: create parent
dir if missing (`dir_create_all`), open-check by writing an empty header line
or truncating via `std.io_runtime.file_write`; on failure return `Err` and keep
the previous mode. On `append`, append one JSON line
`{"seq":n,"stream":"stdout","truncated":false,"valid_utf8":true,"text":"..."}`
using `std.common.json.serializer.json_escape_string`; use an append helper
from `std.io_runtime` (grep `file_append`). `read_after` reports `log_path`.
`Both` keeps the session ring; `File` still keeps a ring for `tail_text`.

Turns green (J): "configure --output both writes a jsonl file...".

## WI-C — Contract types, exit map, latch: `src/app/cli_debug/ci_failure_contract_v1.spl`

Create module with `CI_STATUS_SCHEMA_V1`, `CiRunIdentityV1`, `CiOutcomeV1`,
`CiRawExitV1`, `CiFailureRecordV1`, `CiFailureLatchV1` (a `class`; `me fn latch`; field
`first_record: Option<CiFailureRecordV1>`; `latch` returns `true` only when it
was `None`), `ci_exit_code_v1` (Pass 0 / AssertAbort 134 / Timeout 124 /
LaunchFailed 125), `CiDumpStatusV1`, trait `CiArtifactSinkV1`, struct
`CiFileSinkV1` implementing it over
`std.nogc_sync_mut.io.file_bytes.file_atomic_write_raw`, `CiStatusV1`,
`CiFinishResultV1`. Sink parameters are generic `<S: CiArtifactSinkV1>` (trait-bound generic, not a bare trait type). Bytes come from `std.common.base_encoding.text_to_bytes` in the specs. Stub `ci_write_starting_status_v1`, `ci_finish_v1`,
`ci_console_lines_v1` as `Err("not implemented")`/empty so the file compiles;
WI-D/E/F fill them. Export per the spec's import list.

Turns green (C): "maps pass/abort/timeout/launch-failure...",
"a second failure never replaces the first".

## WI-D — status.json writer (starting + final)

Depends on WI-C. Implement `ci_status_json_v1(status)` by hand-concatenating a
pretty JSON object (2-space indent, `"key": value` with ONE space — the specs
match `"phase": "final"` literally) using `json_escape_string` for every text.
Field list = design §2.2 `CiStatusV1`; nested `identity` (includes
`"worker"`), `raw`, `dump`. `ci_write_starting_status_v1` builds a
`phase: "starting"` status (outcome `"pending"`, exit code `-1`) and calls
`sink.write_atomic(dir + "/status.json", json)`; returns `Ok(path)` or
`Err`. Outcome text: `pass|assert_abort|timeout|launch_failed`.

Turns green (C): "writes a starting status immediately...",
"two workers of the same run never share an artifact dir".

## WI-E — error.md + console lines

Depends on WI-C. `ci_error_md_v1`: sections in this order — `# FAILED
<location> — <reason>` line with `failure=<id>`, `Source: <site>`, `Actual:` /
`Expected:`, `Thread:`, `## Trace` (bounded, max 50 lines), `## Output tail`
(fenced), `## Missing evidence` (each `- <item>: <reason>`; literally `none`
when empty), `## Open offline` — `simple debug inspect <bundle_root>` only if
`dump.status == "written"`, else `Dump: <status> (<reason>)`.
`ci_console_lines_v1`: exactly `FAILED <test> [<signal-or-outcome>]
<location> failure=<id>`, `Status: <status_path>`, `Error: <error_path>`,
`Dump: <status> (<reason>)` or `Dump: <bundle_root>`, and `Next: simple debug
inspect <bundle_root>` only when written (one line, never two).

Turns green (C): "console lines carry the failure ID and omit Next:...",
"console emits exactly one Next: inspect hint...".

## WI-F — `ci_finish_v1` sequence

Depends on WI-A, WI-D, WI-E. Implement design §3 exactly, in order:
1. `first = latch.first()`; `outcome = Pass` if `None`.
2. `exit_code = ci_exit_code_v1(outcome)` — before any I/O; never reassigned.
3. Drain is the caller's job in this slice; here compute `capture`:
   `"truncated"` if `journal.dropped_bytes() > 0`, `"incomplete"` if
   `now_ns > drain_deadline_ns`, else `"complete"`.
4. If failure: `error = ci_error_md_v1(first, [], journal.tail_text(4096), [], dump)`;
   `error_written = sink.write_atomic(dir + "/error.md", error)`; on false push
   `"error.md: write failed"` to `reporter_errors`.
5. Build final `CiStatusV1` (`phase: "final"`, `reporter_errors` so far,
   `artifacts` = paths that were written) and `status_written =
   sink.write_atomic(dir + "/status.json", json)`; on false push
   `"status.json: write failed"`.
6. Return `CiFinishResultV1(exit_code, status_written, error_written, reporter_errors)`.
Never change `exit_code` after step 2; a reporter failure only adds to
`reporter_errors`. Do not create the dir (caller owns it) and do not call
`write_debug_evidence_bundle_v1` here — the bundle is produced by the caller
and arrives as `dump`.

Turns green (C): "pass: final status, exit 0, no error.md",
"status.json and error.md share the failure ID and the exit is 134",
"timeout finishes with 124...", "launch failure finishes with 125",
"an unwritable sink keeps exit 134...",
"an unwritable sink on a pass still returns 0...". Then drop
`@tag:in-development` from C.

## WI-G — `simple run --on-assert=debug` hook (interpreted lane)

Independent of A–F for parsing; needs WI-C for the record type. Add
`src/lib/common/debug/assert_record_v1.spl` (`AssertRecordV1`,
`assert_record_to_failure_v1`). In `src/app/cli/standalone_run.spl`
(`run_ordinary_standalone`) parse `--on-assert=abort|debug|continue`
(default `abort`, remove the flag from the args handed to the program; unknown
value = usage error, exit 2). Expose the mode through an existing
process-wide setting mechanism (grep how `gc_log` flows; do not add a global
mutable without precedent). In
`src/compiler/10.frontend/core/interpreter/eval_builtins.spl:300-310`, when
mode is `debug`, build `AssertRecordV1` from the already-evaluated
`as_msg_val`, the current call site/location, and hand it to a registered
callback BEFORE `eval_set_error`. Write a new spec
`test/01_unit/app/cli/standalone_run_on_assert_spec.spl` first (flag parse +
record built once). Native lane is **out of scope** (design §7 Q1).

## WI-H — Supervisor glue (after broker lane lands)

Blocked on `doc/05_design/app/debug_session_broker/` implementation. Wires:
unique artifact dir creation, `ci_write_starting_status_v1` before launch,
broker drain → `OutputJournalV1.append`, timeout/launch-failure records into
the latch, bundle via `write_debug_evidence_bundle_v1(dir + "/bundle",
build_id, [error.md, output.jsonl])` when build id is `sha256:`-exact,
`ci_finish_v1`, release, `exit(code)`. Spec: a real `simple run` child under
CI=true with `--on-assert=debug` and dump disabled (plan §9 scenario). Not
Sonnet-ready until the broker API is published.

---

## Open questions for the owner (carry into each PR body)

1. Native assert hook (MIR `terminate_abort`) — runtime shim or interpreted-only for M3?
2. `failure_id` scheme — broker-qualified or local hash prefix?
3. Windows `raw.signal` empty / `exception` SEH code; exit code stays 134 — confirm.
