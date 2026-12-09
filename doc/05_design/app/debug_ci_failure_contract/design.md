# Debug CI Failure Contract + Output Journal — Design (v1)

Status: design + red specs, 2026-12-08. Slice §5/§6 of the auto-debug decision
record (`simple run --on-assert=debug`, output journal, CI status/error
contract). The session broker (daemon, IDs, leases) is designed in parallel at
`doc/05_design/app/debug_session_broker/`; this document owns only the
data-side interfaces the broker calls into.

## 1. What exists and is reused

| Existing | Path | Reused for |
|---|---|---|
| Evidence bundle writer | `src/app/cli_debug/evidence_write_v1.spl` — `write_debug_evidence_bundle_v1(root, build_id, artifact_paths)` | the failure bundle (`Dump:` / `Next: simple debug inspect <bundle>`) |
| Bundle inspector | `src/app/cli_debug/evidence_inspect_v1.spl` — `inspect_debug_evidence_bundle_v1` | offline open command named in `error.md` |
| Debug service receipts | `std.common.debug.service_v1` (opened inside the writer) | unchanged; the contract never bypasses it |
| Signal names | `src/lib/nogc_sync_mut/test_runner/test_runner_fork.spl:62` (`signo 6 -> "SIGABRT"`) | `raw.signal` text in status.json; no second table |
| CRASHED classification | `src/lib/nogc_sync_mut/test_runner/test_executor_parsing.spl:1046` | consumer side only; contract does not re-parse output |
| Atomic file publish | `std.nogc_sync_mut.io.file_bytes.file_atomic_write_raw` | status.json / error.md commit |
| JSON escaping | `std.common.json.serializer.json_escape_string` | status.json; no new encoder |
| `simple run` entry | `src/app/cli/standalone_run.spl` — `run_ordinary_standalone(args, gc_off, gc_log) -> i64` | `--on-assert=debug` flag parse point |
| Interpreter assert site | `src/compiler/10.frontend/core/interpreter/eval_builtins.spl:306-308` (`eval_set_error("assertion failed")`) | hook attach point (interpreted lane) |
| MIR assert lowering | `src/compiler/50.mir/_MirLoweringExpr/switch_operators_calls.spl:3070-3092` (`terminate_abort`) | native lane attach point — **open question §7** |

Nothing in this slice owns a process, socket or lease. Those are broker
concerns.

## 2. New modules (exact names; specs import these)

### 2.1 `src/app/cli_debug/output_journal_v1.spl`

Data-only, bytes-in / bytes-out. The broker's drain loop calls `append`; CLI
`wait`/`output` call `read_after`.

```
pub enum JournalStreamV1: Stdout | Stderr
pub enum JournalSinkModeV1: Session | File | Both          # Both = agent default

pub struct JournalEntryV1:
    seq: i64            # monotonic per journal, never reused
    stream: JournalStreamV1
    bytes: [u8]         # raw; never re-encoded
    valid_utf8: bool    # computed at append; invalid bytes are kept, flagged
    truncated: bool     # true when this entry was cut by the per-entry cap

pub struct JournalReadV1:
    entries: [JournalEntryV1]
    next_cursor: i64            # pass back as --after
    earliest_available: i64     # > requested cursor+1 => older data evicted
    dropped_bytes: i64          # total evicted/cut bytes so far
    log_path: text              # "" unless sink mode writes a file

pub class OutputJournalV1:            # class, mutating methods `me fn` (handles are copies)
    me fn append(stream: JournalStreamV1, bytes: [u8]) -> i64   # returns seq
    fn read_after(cursor: i64, max_entries: i64) -> JournalReadV1  # cursor EXCLUSIVE
    me fn configure_sink(mode: JournalSinkModeV1, file_path: text) -> Result<(), text>
    fn tail_text(max_bytes: i64) -> text   # lossy, for error.md only
    fn dropped_bytes() -> i64

pub fn output_journal_new_v1(session_cap_bytes: i64, entry_cap_bytes: i64) -> OutputJournalV1
```

Rules: per-stream order is append order; `seq` is global and monotonic;
`read_after(c)` returns entries with `seq > c`; when the session ring evicted
entries the result still succeeds and reports `earliest_available` + `log_path`
(plan §5: "missing old data -> earliest cursor + log path"). A `File`/`Both`
sink that fails to open returns `Err` and keeps the previous mode (sink change
"reported", never silent). No locks: single writer (broker drain), readers get
an immutable snapshot of the entry list.

Explicitly out of scope: a journal line containing `assertion failed` is
output, not a stop. Stop state comes only from backend confirmation (§3 latch).

### 2.2 `src/app/cli_debug/ci_failure_contract_v1.spl`

```
pub val CI_STATUS_SCHEMA_V1: text = "debug-ci-status-v1"

pub struct CiRunIdentityV1:
    run_id: text; attempt: i64; worker: text; session_id: text
    artifact_dir: text    # unique per run/attempt/worker/session, created by caller

pub enum CiOutcomeV1: Pass | AssertAbort | Timeout | LaunchFailed

pub fn ci_exit_code_v1(outcome: CiOutcomeV1) -> i64
    # Pass 0, AssertAbort 134 (assert record only), Timeout 124, LaunchFailed 125,
    # Crash (ci_exit_code_for_record_v1): SEH/NTSTATUS exception (negative or unsigned >= 0x80000000) -> 134, code in raw.exception;
    # POSIX signal death (raw 129..191, incl. SIGABRT 134 with no record) -> 128+N; any other non-zero exit -> unchanged, clamped 1..255.
    # Never a blanket 1.
    # the Windows crash has no SIGABRT; the signal goes in `raw`, the code here.

pub struct CiRawExitV1: exit_code: i64; signal: text; exception: text

pub struct CiFailureRecordV1:
    failure_id: text        # one ID shared by status.json, error.md, console
    outcome: CiOutcomeV1
    reason: text            # recorded separately from the exit code
    site: text; location: text   # file:line
    actual: text; expected: text # operands evaluated once at the assert site
    thread: text
    raw: CiRawExitV1

pub class CiFailureLatchV1:           # set-once, lockless; class so `me fn latch` mutates the handle
    me fn latch(record: CiFailureRecordV1) -> bool   # true only for the FIRST
    fn first() -> Option<CiFailureRecordV1>

pub trait CiArtifactSinkV1:           # injectable so reporter failure is testable
    me fn write_atomic(path: text, content: text) -> bool   # `me`: a test sink counts attempts
pub struct CiFileSinkV1               # file_atomic_write_raw

pub struct CiDumpStatusV1: status: text ("written"|"unavailable"|"disabled"); reason: text; bundle_root: text

pub struct CiStatusV1:
    schema: text; phase: text ("starting"|"final")
    identity: CiRunIdentityV1; failure_id: text
    backend: text; incarnation: i64
    started_at_ns: i64; finished_at_ns: i64; duration_ns: i64
    test: text; build_id: text
    target_state: text; session_state: text
    outcome: text; reason: text; raw: CiRawExitV1; ci_exit_code: i64
    capture: text ("complete"|"truncated"|"incomplete"); dropped_bytes: i64
    artifacts: [text]; dump: CiDumpStatusV1
    cleanup: text; reporter_errors: [text]

pub fn ci_status_json_v1(status: CiStatusV1) -> text
pub fn ci_error_md_v1(record: CiFailureRecordV1, trace: [text], output_tail: text,
                      missing_evidence: [text], dump: CiDumpStatusV1) -> text
pub fn ci_console_lines_v1(test: text, record: CiFailureRecordV1, status_path: text,
                           error_path: text, dump: CiDumpStatusV1) -> [text]
    # "FAILED <test> [SIGABRT] file:line failure=ID", "Status: ...", "Error: ...",
    # "Dump: unavailable (<reason>)" ; "Next: simple debug inspect <root>" ONLY if dump.status == "written"

pub fn ci_write_starting_status_v1<S: CiArtifactSinkV1>(sink: S, identity, backend, incarnation, test, build_id, now_ns) -> Result<text, text>
pub struct CiFinishResultV1: exit_code: i64; status_written: bool; error_written: bool; reporter_errors: [text]
pub fn ci_finish_v1<S: CiArtifactSinkV1>(sink: S, identity, latch, journal, dump: CiDumpStatusV1,
                    drain_deadline_ns: i64, now_ns: i64) -> CiFinishResultV1
```

### 2.3 `src/lib/common/debug/assert_record_v1.spl` (hook contract for `--on-assert=debug`)

```
pub struct AssertRecordV1: site, location, actual, expected, thread, captured_at_ns
pub fn assert_record_to_failure_v1(r: AssertRecordV1, failure_id: text, raw: CiRawExitV1) -> CiFailureRecordV1
```
`run_ordinary_standalone` parses `--on-assert=debug|abort|continue` (default
`abort`, unchanged behaviour). With `debug`, the interpreter assert site at
`eval_builtins.spl:306-308` builds an `AssertRecordV1` **before** unwinding
(operands are already evaluated there — reuse `as_msg_val`, do not re-evaluate)
and hands it to the latch; STOPPED is published only after the backend
confirms (broker contract), dump-only → EXITED + bundle hint.

## 3. Failure sequence (ordering is the contract)

1. `ci_write_starting_status_v1` — `phase: starting`, written **immediately**
   after the unique artifact dir exists, before launch.
2. Failure arrives (assert hook, timeout, launch error) → `latch.latch(record)`.
   Only the first wins; later records are ignored.
3. `exit_code = ci_exit_code_v1(first.outcome)` — computed **before any write**
   and never recomputed.
4. Snapshot, drain journal until `drain_deadline_ns`; `capture` = complete /
   truncated (`dropped_bytes > 0`) / incomplete (deadline hit).
5. Dump: caller passes `CiDumpStatusV1`. A bundle is produced via
   `write_debug_evidence_bundle_v1(artifact_dir + "/bundle", build_id, [error.md, output.jsonl, ...])`
   only when a `sha256:` build id and ≥1 artifact exist; otherwise
   `unavailable` with reason, no `Next:` line.
6. `error.md` (failure ID, one-line failure+source, actual/expected, thread,
   bounded trace, output tail, missing evidence with reason, offline open
   command).
7. `status.json` `phase: final` — temp + rename. **This is the commit marker.**
8. Return `CiFinishResultV1`; caller releases worker/board and `exit(exit_code)`.

**Reporter failure never turns failure green.** Any `write_atomic` false is
appended to `reporter_errors` and (if the final status still writes) recorded
there; the exit code from step 3 is unchanged. Consumer invariant: *no
`phase: final` record in the artifact dir = failure*, regardless of exit code.

## 4. Artifact layout

```
<artifact_dir>/                      # .simple/debug/ci/<run>/<attempt>/<worker>/<sid>/
  status.json                        # starting, then final (atomic replace)
  error.md                           # only on failure
  output.jsonl                       # journal File/Both sink
  bundle/                            # evidence bundle v1, only if writable
```

## 5. Acceptance specs (red, `@tag:in-development`)

- `test/02_integration/app/cli_debug_ci_failure_contract_spec.spl`
- `test/01_unit/app/cli_debug/output_journal_v1_spec.spl`

Scenario → `it` mapping is in `impl_brief.md`.

## 6. Non-goals

Daemon/broker identity, leases, request IDs, T32 worker, DAP — other lanes.
This slice never spawns a process.

## 7. Open questions

1. Native-lane assert hook: MIR lowers `assert` to `terminate_abort`
   (`switch_operators_calls.spl:3092`); the hook needs a runtime call before
   abort. Owner decision: add a `rt_assert_record` runtime shim or restrict
   `--on-assert=debug` to interpreted/JIT runs for M3.
2. `failure_id` generation: reuse the broker's incarnation-qualified ID scheme
   (`<daemon>/<sid>#<stopgen>`) or a local `sha256(run_id|attempt|worker|site)`
   prefix. Spec only asserts it is non-empty and identical across artifacts.
3. Windows: `raw.signal` is `""` and `raw.exception` carries the SEH code;
   exit code stays 134 for AssertAbort. Confirm with the win32 crash-no-modal
   scenario owner.
