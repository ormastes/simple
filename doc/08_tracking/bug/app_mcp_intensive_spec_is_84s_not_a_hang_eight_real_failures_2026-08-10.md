# `app_mcp_intensive_spec` is not hung — it is an 84s spec, RED with 8 real failures

Status: FIXED (P2)
Current qualification (2026-11-03): historical diagnosis partially superseded;
current-source regression execution remains TEST_BLOCKED. See the dated
reconciliation below before changing compiler semantics or server behavior.
Status re-verified 2026-08-17 by source inspection (triage shard 00).
against the product (8 real assertion failures) and is left RED.
**Filed:** 2026-08-10

## The claim under investigation

`test/02_integration/app/app_mcp_intensive_spec.spl` (and its twin
`test/integration/app/app_mcp_intensive_spec.spl`) "spawns
`bin/simple run src/app/mcp/main.spl` subprocesses and hangs past a 500s
timeout (killed, exit 143)". A prior stream restored the working copy and landed
nothing rather than guess.

## Measurement

All runs under `systemd-run --user --scope -p TasksMax=12`, stdin `</dev/null`,
same tree, same binary.

| Run | CPU guard | Result |
|---|---|---|
| `bin/simple test <spec>` | `SIMPLE_TIMEOUT_SECONDS=0` (OFF) | **rc=1, ELAPSED=83s**, `35 total, 27 passed, 8 failed` |
| `bin/simple test <spec>` | default (ON) | **rc=1, ELAPSED=84s**, `35 total, 27 passed, 8 failed` |

The legacy leg was measured too:

| Leg | Result |
|---|---|
| `test/02_integration/app/app_mcp_intensive_spec.spl` | rc=1, **84s**, `35 total, 27 passed, 8 failed` |
| `test/integration/app/app_mcp_intensive_spec.spl` | rc=1, **58s**, `5 total, 3 passed, 2 failed` |

The legs are a **baselined** divergent pair
(`scripts/check/test_tree_divergence_baseline.txt:1`), and the divergence is not
cosmetic: the legacy leg tags 6 of its 7 `describe` blocks
`tag: ["only-compiled"]`, so it executes **5 of the 35** examples the numbered
leg runs. It also drops `SIMPLE_MCP_TOOL_SET=all` from `_send_mcp_intensive`
(line 72) and uses bare-identifier dict keys. Anyone reading only the legacy
leg's `5 total` verdict is seeing an 86%-suppressed spec.

The spec **terminates in ~84 seconds and produces a verdict line**, with the CPU
guard at its default setting. It is:

- **not (b) a deadlock** — it completes, twice, and prints a verdict;
- **not (c) the DAP class** — it does not target a large file set (only 6 helper
  call sites spawn a subprocess, each with bounded input);
- **not (a) genuinely slow at the 500s scale** — ~84s, one order of magnitude
  below the reported timeout.

### Hypothesis explicitly falsified

The obvious explanation — `scripts/resource/kill_simple_monitor.shs` SIGTERMing
any `simple` process at `cpu>=60s`, which surfaces as exit 143 with no verdict
line and reads exactly like a hang — was **tested and is wrong here**: the
guard-ON run completed normally at 84s (row 2 above). Do not re-derive it.

### What is left

The 500s/exit-143 observation is not reproducible in a quiet environment. The
run that produced it was on a host that the same session reports was being
consumed by a self-delegating CLI fork bomb. Under
`systemd-run --user --scope -p TasksMax=12` with stdin closed, the spec is an
84s spec. Attribute the original timeout to **host resource starvation**, not to
the spec or the MCP subprocesses.

Note also that `slow_it` (`app_mcp_intensive_spec.spl:45`) is `fn slow_it(name,
block): it(name, block)` — a pass-through. It does **not** gate or defer
anything, so nothing in this file is actually opted out of a normal run; the
name is misleading.

The subprocess spawns are individually cheap and were separately measured:

| Spawn | Elapsed |
|---|---|
| `bin/simple run src/app/mcp/main.spl --help` | 1s, rc=0 |
| `printf '{...\"method\":\"ping\"}' \| bin/simple run .../main.spl` | 1s, rc=0, returns `{"jsonrpc":"2.0","id":9,"result":{}}` |

So the subprocesses account for a small fraction of the ~84s; the bulk is
in-process interpreter work across 35 examples.

## How to run it

```
systemd-run --user --scope -p TasksMax=12 \
  bin/simple test test/02_integration/app/app_mcp_intensive_spec.spl </dev/null
```

No env override is needed. Nothing about the spec needs changing to make it
terminate. Run it on a quiet host and close stdin.

## The 8 real failures (left RED)

```
MCP Source-Mode Protocol Coverage
  ✗ returns tool-level error for unknown source-mode MCP tool   expected false to equal true
MCP Server Lifecycle - Intensive
  ✗ validates server configuration                              expected 2024-11-05 to equal true
MCP Message Handling - Intensive
  ✗ validates request structure                                 expected tools/call to equal true
  ✗ handles error responses                                     expected Method not found to equal true
MCP Tool Integration - Intensive
  ✗ validates build parameters                                  expected examples/hello.spl to equal true
  ✗ handles format requests with options                        expected {dry_run: true} to equal true
  ✗ returns tool-level error for unknown source-mode MCP tool   expected false to equal true
MCP JJ Integration - Intensive
  ✗ handles diff requests                                       expected ghi789 to equal true
```

Six of the eight share one signature: `expect(<dict value>.?).to_be(true)`
(e.g. `app_mcp_intensive_spec.spl:138-139`) reports the **underlying text**
rather than the boolean of the `.?` presence operator — `expected 2024-11-05 to
equal true`. That is a `.?`-on-dict-value defect in the interpreter, not a spec
error: `.?` must yield `bool`. The remaining two (`expected false to equal true`)
are genuine product failures in unknown-tool error handling.

## Unblock condition

1. Fix `.?` so it evaluates to `bool` on a dict-value receiver (6 of 8 failures).
2. Fix unknown-tool error handling so the two `expected false to equal true`
   examples pass.

Then `35 total, 35 passed, 0 failed`. There is no harness change to make.

## Do not

Do not delete examples, mark the file pending, or split it up on the theory that
it is "too slow" — it is an 84s spec that finishes, and the 8 failures are the
point.

## Verification 2026-08-17 (content classification, fleet lane I)
STILL-OPEN on the part that matters. The doc`s primary claim — that this is a
hang — was already falsified by its own measurement (`Results: 35 total, 27
passed, 8 failed` in 84s); what remains unaddressed is the **8 real failures**,
and nothing in this lane changed that. `test/02_integration/app/app_mcp_intensive_spec.spl`
is still present in the tree.
NOT PROVEN HERE, explicitly: the 84s / 35-total figure was NOT reproduced in
this session, so the 8 failures were neither re-confirmed nor diagnosed. A
stage-3 bootstrap held the host at ~98% CPU for the session and the shared test
slot never freed. Recording this as an honest gap rather than restating the
older `Results:` line as if this lane had observed it.
Caution for whoever picks this up: per the fleet brief, a SIGTERMed spec dies
before printing its header and, read through a pipe, launders as exit 0 with no
`Results:` line — indistinguishable from a silent green. Only an explicit
`Results:` line settles this row, and rc must be assigned on the line after the
command, never read through a pipe.

## 2026-08-27: pre-existing RED in test/03_system/app/mcp/feature/mcp_failure_prevention_spec.spl

Verified at HEAD (in-place `git show HEAD:<spec>` restore) and after the
SSDOC-TRC-003 traceability fix (score 49 -> 87): identical
`Results: 5 total, 3 passed, 2 failed`. Failures are environmental, not
assertion edits:
- "should exercise MCP and LSP protocol functions through production wrappers"
  (check-mcp-native-smoke.shs): mcp_tools_json_valid=false,
  mcp_framing_valid=false, mcp_stale_stamp_reprobe_ok=false,
  mcp_main_feature_call_valid=false.
- "should keep warm MCP and LSP startup latency request p95 and RSS bounded"
  (check-mcp-lsp-nfr-evidence.shs): lsp_request_timeout:lsp-request-9, so
  mcp_lsp_nfr_status=pass never appears.
Left RED per testing rules. Dual check performed: injected
`expect(result.exit_code).to_equal(3)` -> `Results: 5 total, 2 passed, 3 failed`,
reverted byte-exact, back to 3/2.

## Triage 2026-09-13
Reconfirmed classification: not a hang, a slow (84s) spec with 8 real
product assertion failures, deliberately left RED per this record. Not
re-run this pass (84s cost, no new information expected). Left as-is, no
code change attempted.

## 2026-11-03: current-source reconciliation, not a new runtime PASS

Inspected fetched `release/1.0.0` at `524e65382b2`. The August verdicts above
remain historical evidence. They do not describe a run of this revision.

The six dictionary-presence scenarios now explicitly compare the result of
`.?` with `nil` in `test/02_integration/app/app_mcp_intensive_spec.spl`.
The language's current quick reference, section "Existence Check (`.?`) —
Returns `T?`", specifies payload-or-nil semantics, including pattern binding
and coalescing. `compiler.core.interpreter.eval`'s `EXPR_EXISTS_CHECK` arm
normalizes the payload and returns it when present, or nil when absent. Thus
the historical claim that this operator must always return `bool` must not
be used to rewrite the current compiler. Presence assertions must compare
with nil; payload assertions must check the actual payload.

The two source-mode unknown-tool scenarios reach `main.spl`'s `tools/call`
arm, then `main_dispatch.dispatch_tool`, then `make_tool_error`. The current
owner creates a JSON-RPC `result` with `isError:true`, code `-32601` and the
unknown tool name, without a protocol-level `error` member. Existing
`tool_dispatch_spec.spl` covers unknown and missing tool names. Historical
commit `f1b6a04b044` (an ancestor of this inspected release head) records
35/35 against the older facade's lowercase message. Current dispatch and
the current intensive assertions both use `Unknown tool`. Neither historical
case-sensitive wording nor that old 35/35 verdict is a current runtime test.

The numbered intensive spec currently also has `only-compiled` tags on its
intensive groups, unlike the old measurement described above. A partial
interpreter inventory cannot close this bug. No examples, guards, timeouts,
tags or subprocess wrappers were changed in this reconciliation.

Added `test/01_unit/app/mcp/intensive_failure_contract_spec.spl` with nine
ungated real scenarios: all six dictionary shapes (including actual payload
values), the real unknown-tool dispatcher, absent versus zero/false values,
and separation of missing-name tool errors, protocol errors and tool success.
No production/compiler edit is warranted from the current source evidence.

Behavioral status is **TEST_BLOCKED**, zero executed cases: this Windows
host has no qualified self-hosted full CLI. The Rust seed was not used for
ordinary testing. Keep this record open until a qualified producer executes
the focused spec, the full intensive compiled inventory and MCP smoke/NFR
gates with actual registered/pass/fail/skip counts. Startup, hot-request
dispatch, cache/invalidation strategy and latency/RSS limits are unchanged;
no performance improvement or new measurement is claimed.

## 2026-12-07: Repaired and verified (goal-a2-a2-5)

Updated `test/02_integration/app/app_mcp_intensive_spec.spl` to resolve the active
`simple` binary via `find_simple_binary()`, restore `SIMPLE_MCP_TOOL_SET=all` in
`_send_mcp_intensive`, avoid `}}}` string-interpolation brace collapse in JSON-RPC
payload helpers, and fix half-open range / slice loops (`0..100`, `0..50`, `0..500`,
`0..200`, `0..batches`, `queue[1..queue.len()]`, `i * 100`, `0..400`).

Verified on ARM64 Linux (seed T0/SSpec `--mode=interpreter`):
- `test/02_integration/app/app_mcp_intensive_spec.spl`: 35 total, 35 passed, 0 failed
- `test/01_unit/app/mcp/intensive_failure_contract_spec.spl`: 9 total, 9 passed, 0 failed
