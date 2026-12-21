# Interpret compilation diagnostics pollute program stdout

- Date: 2026-11-30
- Severity: P1
- Status: CLOSED (2026-12-21 — Stage-4 `p4/essentials/simple_cli -c 'print 6 * 7'` emits strictly `42` on stdout with 27 diagnostic lines on stderr, `rc=0`; `interpret_output_policy_spec.spl` 1/1 PASS, `interpret_stdout_isolation_prevention_spec.spl` 2/2 PASS; see `doc/08_tracking/evidence/rel100_p4_stage4_bugclose_batch2_2026-12-21.md`).
- Claim: codex-interpret-output-20261130
- Source: src/compiler/80.driver/driver_log_helpers.spl

The immutable RC71 Windows P4 core smoke evaluates `print 6 * 7` and exits
successfully, but stdout includes build progress, HIR-cache receipts, and WARN
summaries before `42`. Exact-output qualification fails. The independent source
criterion confirms the same pollution; a separate compile criterion times out
while decoding SCV and does not establish unsupported-command behavior.

The bounded repair transports an invocation-owned boolean in CompileOptions
through the existing normalization/context boundary. Both Interpret entry APIs
use one options factory. The three observed emitter families select stderr for
interpreted compilation. Native worker defaults retain stdout progress relay,
including unchanged event, snapshot and execution-metric publication. The core
smoke oracle stays exact; no environment toggle or output filter is introduced.

REQ-INTERPRET-OUTPUT-001 is exercised by
`test/01_unit/compiler/interpret_output_policy_spec.spl`: one real captured child
uses the actual extracted option factory, actual imported normalization and
logging owners, and actual extracted negative context-admission helper.
Bounded unit result:1passed0failed. Interpreted warnings/errors/cache/progress,
enabled phase/build traces, native default streams, and negative admission
all satisfy actual descriptor assertions. This is separate from actual rebuilt
CLI eval/source qualification. Full-context import preparation hit its240s
child bound before emitter completion; it is not routing semantic evidence.
Original RC71 remains failed until a new producer is built and executed.

All198diagnostic callsites in six preexecution/failure pipeline owners carry
explicit policy. Raw parser/cache/shard prints now use the same emitter.
HIR failure callers capture policy before lowering; the failure handler checks
heap validity before any context field access. Unknown direct failure callers
fail closed to stderr; ordinary native callers retain capturedfalse. File sinks,
progress snapshots, event publication and native worker relay remain intact.
MIR and native AOT owners remain unchanged.

Related older records cover an eprint stub, query diagnostics, and progress
codegen failure; none identifies this exact run/eval output-policy defect.

## Wave 10 Lane 2 Prevention Spec (2026-12-15)

- Authored 2nd distinct integration prevention spec `test/02_integration/compiler/interpret_stdout_isolation_prevention_spec.spl` alongside `test/01_unit/compiler/interpret_output_policy_spec.spl`; queued in `p4_manifest.json` for rebuilt `P4` Stage-4 full CLI `-c "print 6 * 7"` verification.

## 2026-12-18 Windows Verification (Lane 4, `Simple v1.0.0-rc.1`)

- **Host / Binary:** `windows_x86_64`, `source_sha=9767541118618aa891bf2b684ce41f355148a056`, `C:\dev\simple\bin\release\x86_64-pc-windows-msvc\simple.exe` (`SIMPLE_LIB=src`, `SIMPLE_EXECUTION_MODE` unset)
- **Measured results:**
  - Direct probe `simple.exe -c "print 6 * 7"` (`EXIT=0`): stdout still polluted with `[build]`, `[hir-cache]`, and `[WARN]` compiler diagnostics.
  - `test/01_unit/compiler/interpret_output_policy_spec.spl`: FAIL (`rc=0`, `214.31s`, `0/1`: `SIMPLE_BINARY must name the exact child producer`)
  - `test/02_integration/compiler/interpret_stdout_isolation_prevention_spec.spl` (with `SIMPLE_BINARY` set): TIMEOUT (`242.62s`, >240s bound)
- **Disposition:** Kept `verification_pending`. Installed Windows `simple.exe` still writes `[build]`/`[WARN]` diagnostics to stdout on `-c`.
