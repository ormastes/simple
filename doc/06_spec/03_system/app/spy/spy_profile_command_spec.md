# spy_profile_command_spec

> `simple spy profile` Command Specification

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 7 | 7 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# spy_profile_command_spec

`simple spy profile` Command Specification

## At a Glance

| Field | Value |
|-------|-------|
| Category | Application |
| Status | Active |
| Source | `test/03_system/app/spy/spy_profile_command_spec.spl` |
| Updated | 2026-11-29 |
| Generator | `simple spipe-docgen` (Simple) |

`simple spy profile` Command Specification

`simple spy profile <trace file>` reads a recorded raw-edge stream and prints
its profile: one row per function with completed calls, inclusive time,
exclusive (self) time and the deepest nesting seen, then a loss line and a
status line. Times are producer clock ticks; the file carries no tick rate.

A trace file is the canonical record stream: concatenated 96-byte
`TraceEventV1` records as produced by `trace_event_encode_v1`, the same
records the native channel delivers to the spy. The scenarios write such
files with the encoder, so no binary fixture is checked in.

The command never drops anything silently. The loss line always carries:

- `lost_events`: the sum of the producer's Loss records;
- `rejected_records`: 96-byte records that failed to decode;
- `trailing_bytes`: bytes left over that do not fill a whole record;
- `unmatched_exits` / `open_entries`: exits with no entry, entries that never
  exited.

`status: complete` appears only when all five are zero.

Exit codes: 0 after printing a profile, 1 when the trace file does not exist,
2 for a usage error. The last scenario runs the command as a separate
process through `simple run src/app/spy/main.spl`, using the binary that
is running the spec.

Run: `bin/simple test test/03_system/app/spy/spy_profile_command_spec.spl`.

## Scenarios

### simple spy profile

#### prints one row per function with calls, inclusive, exclusive and depth

- fold a recording where main calls work once
   - Expected: lines[0] equals `spy profile: 4 event(s), 2 function(s) (time in producer ticks)`
   - Expected: lines[2] equals `1  1  100  70  1`
   - Expected: lines[3] equals `2  1  30  30  2`
- nothing was lost, so the status is complete
   - Expected: lines[4] equals `loss: lost_events=0 rejected_records=0 trailing_bytes=0 unmatched_exits=0 ope... (full value in folded executable source)`
   - Expected: lines[5] equals `status: complete`


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("fold a recording where main calls work once")
val lines = spy_profile_lines_v1(spy_profile_report_v1(encode(nested())))
expect(lines[0]).to_equal("spy profile: 4 event(s), 2 function(s) (time in producer ticks)")
# oracle: main spans 100..200 with 30 ticks in work; work is 120..150 at depth 2
expect(lines[2]).to_equal("1  1  100  70  1")
expect(lines[3]).to_equal("2  1  30  30  2")
step("nothing was lost, so the status is complete")
expect(lines[4]).to_equal("loss: lost_events=0 rejected_records=0 trailing_bytes=0 unmatched_exits=0 open_entries=0")
expect(lines[5]).to_equal("status: complete")
```

</details>

#### profiles an empty recording as zero events, complete

<details>
<summary>Executable SSpec</summary>

Runnable source: 4 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
val lines = spy_profile_lines_v1(spy_profile_report_v1([]))
expect(lines[0]).to_start_with("spy profile: 0 event(s), 0 function(s)")
expect(lines[lines.len() - 1]).to_equal("status: complete")
```

</details>

#### reports producer-disclosed loss

- a crafted Loss record near u64::MAX saturates the reported loss
   - Expected: decoded.lost_events equals `18446744073709551615u64`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
var events = nested()
events.push(loss(5, 3))
events.push(loss(6, 4))
val lines = spy_profile_lines_v1(spy_profile_report_v1(encode(events)))
# oracle: Loss payloads 3 + 4
expect(lines[lines.len() - 2]).to_contain("lost_events=7")
expect(lines[lines.len() - 1]).to_equal("status: incomplete (counts are lower bounds)")
step("a crafted Loss record near u64::MAX saturates the reported loss")
var crafted = nested()
crafted.push(loss(5, 18446744073709551614u64))
crafted.push(loss(6, 5))
val decoded = spy_decode_trace_v1(encode(crafted))
# oracle: (2^64 - 2) + 5 clamps to u64::MAX rather than wrapping to 3
expect(decoded.lost_events).to_equal(18446744073709551615u64)
```

</details>

#### reports undecodable records and a truncated tail instead of skipping them

- corrupt the version byte of the second record and cut the last record short
   - Expected: decode.events.len() equals `2`
   - Expected: decode.rejected_records equals `1u64`
   - Expected: decode.trailing_bytes equals `86u64`
- a tail cut short with every whole record intact is still incomplete


<details>
<summary>Executable SSpec</summary>

Runnable source: 20 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("corrupt the version byte of the second record and cut the last record short")
var bytes = encode(nested())
bytes[96] = 9u8
var cut: [u8] = []
for index in 0..(bytes.len() - 10):
    cut.push(bytes[index])
val decode = spy_decode_trace_v1(cut)
# oracle: 4 records = 384 bytes; minus 10 leaves 3 whole records (one corrupt) and 86 bytes
expect(decode.events.len()).to_equal(2)
expect(decode.rejected_records).to_equal(1u64)
expect(decode.trailing_bytes).to_equal(86u64)
val lines = spy_profile_lines_v1(spy_profile_report_v1(cut))
expect(lines[lines.len() - 2]).to_contain("rejected_records=1 trailing_bytes=86")
step("a tail cut short with every whole record intact is still incomplete")
var short_tail = encode(nested())
short_tail.push(0u8)
val tail_lines = spy_profile_lines_v1(spy_profile_report_v1(short_tail))
expect(tail_lines[tail_lines.len() - 2]).to_contain("rejected_records=0 trailing_bytes=1")
expect(tail_lines[tail_lines.len() - 1]).to_start_with("status: incomplete")
```

</details>

#### reports exits with no entry and entries left open

- an entry still open on its own also makes the profile incomplete


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
val events = [edge(TraceEventKindV1.Exit, 3, 1, 50), edge(TraceEventKindV1.Entry, 1, 2, 100)]
val lines = spy_profile_lines_v1(spy_profile_report_v1(encode(events)))
expect(lines[lines.len() - 2]).to_contain("unmatched_exits=1 open_entries=1")
expect(lines[lines.len() - 1]).to_start_with("status: incomplete")
step("an entry still open on its own also makes the profile incomplete")
val open_lines = spy_profile_lines_v1(spy_profile_report_v1(encode([edge(TraceEventKindV1.Entry, 1, 1, 100)])))
expect(open_lines[open_lines.len() - 2]).to_contain("unmatched_exits=0 open_entries=1")
expect(open_lines[open_lines.len() - 1]).to_start_with("status: incomplete")
```

</details>

#### exits 0 for a trace file, 1 for a missing file and 2 for bad usage

- usage errors: no subcommand, an unknown subcommand, a missing path
   - Expected: run_spy_cli_v1([]) equals `2`
   - Expected: run_spy_cli_v1(["log", path]) equals `2`
   - Expected: run_spy_cli_v1(["profile"]) equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
val dir = work_dir()
val path = dir + "/run.trace"
file_write_bytes(path, encode(nested()))
expect(run_spy_cli_v1(["profile", path])).to_equal(0)
expect(run_spy_cli_v1(["profile", dir + "/missing.trace"])).to_equal(1)
step("usage errors: no subcommand, an unknown subcommand, a missing path")
expect(run_spy_cli_v1([])).to_equal(2)
expect(run_spy_cli_v1(["log", path])).to_equal(2)
expect(run_spy_cli_v1(["profile"])).to_equal(2)
dir_remove_all(dir)
```

</details>

#### runs as a separate process and prints the profile on stdout

- write a recording, then run the command in a child process
   - Expected: code equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-SYSTEM
step("write a recording, then run the command in a child process")
val dir = work_dir()
val path = dir + "/run.trace"
file_write_bytes(path, encode(nested()))
val (out, _err, code) = _cli_process_run(cli_kernel_executable_path(), ["run", "src/app/spy/main.spl", "profile", path])
expect(code).to_equal(0)
expect(out).to_contain("spy profile: 4 event(s), 2 function(s)")
expect(out).to_contain("1  1  100  70  1")
expect(out).to_contain("status: complete")
dir_remove_all(dir)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 7 |
| Active scenarios | 7 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-SYSTEM`
<!-- sspec-maintain:traceability:end -->

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `ee1a2b8c7f95b6e713bf13a2e7632f8eb4bf4648ea52a934dba403694a4c291a`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `ee1a2b8c7f95b6e713bf13a2e7632f8eb4bf4648ea52a934dba403694a4c291a`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `ee1a2b8c7f95b6e713bf13a2e7632f8eb4bf4648ea52a934dba403694a4c291a`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **85/100**; effective score: **85/100**; blockers: **0**.

SSpec documentization score: 85/100
source: 03_system/app/spy/spy_profile_command_spec.spl
mirror: doc/06_spec/03_system/app/spy/spy_profile_command_spec.md (current)
findings: 7 blockers: 0
  narrative=100 structure=90 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
03_system/app/spy/spy_profile_command_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 7 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
03_system/app/spy/spy_profile_command_spec.spl:79:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'prints one row per function with calls, inclusive, exclusive and depth' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/spy/spy_profile_command_spec.spl:91:1: warning SSDOC-BEH-001 [structure] (-10): scenario 'profiles an empty recording as zero events, complete' has no visible step flow
  why: Ordered visible actions make the manual operable.
  improve: Add ordered step("...") calls for meaningful actions.
03_system/app/spy/spy_profile_command_spec.spl:101:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'reports producer-disclosed loss' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
03_system/app/spy/spy_profile_command_spec.spl:118:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'reports undecodable records and a truncated tail instead of skipping them' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
doc/06_spec/03_system/app/spy/spy_profile_command_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/03_system/app/spy/spy_profile_command_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: purpose, audience, scope, assumptions/preconditions, primary workflow, evidence, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
<!-- sspec-maintain:scorecard:end -->
