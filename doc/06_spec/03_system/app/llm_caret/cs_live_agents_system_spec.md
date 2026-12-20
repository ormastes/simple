# Caret Suite live provider panes

[Executable system spec](../../../../../test/03_system/app/llm_caret/cs_live_agents_system_spec.spl) · FR-2 · CARET-01/02

The five scenarios below describe expected behavior. A live receipt requires
four provider replies and the unknown-harness rejection. A blocked case leaves
the matrix incomplete.

## Purpose and audience
As an operator running the `cs` caret-suite dashboard I launch real coding
agents including Claude Code, Codex, Kimi and agy, each in its own terminal pane, type to the
selected one from the dashboard's input line, and watch it answer in the
right-hand half of the same window while the roster stays on the left.
This spec starts the REAL agent CLIs. It is for the maintainers of the
dashboard (`src/app/llm_caret/cs_dashboard.spl`), the pane backend
(`src/app/llm_caret/pane_backend.spl`) and smux (`src/os/apps/smux/`).
## Operator workflow
Run the following command on a host with signed-in CLIs on absolute PATH entries.
```sh
CS_PANE_BACKEND=smux bin/simple test test/03_system/app/llm_caret/cs_live_agents_system_spec.spl --no-session-daemon
```
The dashboard launches each provider in a fresh private directory, types one
arithmetic question, reads the right-hand pane and closes it with `/kill a1`.
The agy session uses `--no-server --sandbox` to keep its interactive process
independent of the shared server. Each live example can consume provider quota.
## Compatibility and limitations
A missing CLI, inaccessible temporary workspace or exhausted provider quota
yields a BLOCKED row. An explicit agy login prompt also blocks qualification.
A missing or incorrect reply fails. Run these cases serially because the pane
inherits the test process working directory. The checks cover local panes only.
## Verification guidance and troubleshooting
The question asks for 4711 times 3. Only a reply can supply 14133. If the
question sits in the agent's input box unanswered, Enter was not delivered as
its own keystroke; if the screen shows stale dialog text, the pane screen
model (`os.apps.smux.vt_screen`) missed an erase sequence.

## Scenarios

### REQ-CS-LIVE-001 · Claude Code answers a dashboard question in the right-hand pane


<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-CS-LIVE-001
step("Launch claude from the dashboard and type the question")
val attempt = _isolated_run("claude")
if attempt.is_err():
    pending("BLOCKED: " + attempt.unwrap_err())
    return
val run = attempt.unwrap()
if _provider_limited(run, "claude"):
    return
if _trust_dialog_stuck(run):
    return
# @capture(tui): split frame with Claude's answer on the right
step("The pane was created for the agent")
expect(run.launched).to_contain("launched a1 in pane")
step("Claude computed the answer, and it shows in the agent half of the frame")
expect(run.answered).to_equal(true)
expect(right_half(run.frame)).to_contain(ANSWER)
step("Killing the agent closes its pane")
expect(run.killed).to_contain("killed pane")
```

</details>

### REQ-CS-LIVE-002 · Codex answers a dashboard question in the right-hand pane


<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-CS-LIVE-002
step("Launch codex from the dashboard and type the question")
val attempt = _isolated_run("codex")
if attempt.is_err():
    pending("BLOCKED: " + attempt.unwrap_err())
    return
val run = attempt.unwrap()
if _provider_limited(run, "codex"):
    return
if _self_updating(run, "codex"):
    return
# @capture(tui): split frame with Codex's answer on the right
step("The pane was created for the agent")
expect(run.launched).to_contain("launched a1 in pane")
step("Codex computed the answer, and it shows in the agent half of the frame")
expect(run.answered).to_equal(true)
expect(right_half(run.frame)).to_contain(ANSWER)
step("Killing the agent closes its pane")
expect(run.killed).to_contain("killed pane")
```

</details>

### REQ-CS-LIVE-003 · Kimi answers a dashboard question in the right-hand pane


<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-CS-LIVE-003
step("Launch kimi from the dashboard and type the question")
val attempt = _isolated_run("kimi")
if attempt.is_err():
    pending("BLOCKED: " + attempt.unwrap_err())
    return
val run = attempt.unwrap()
if _provider_limited(run, "kimi"):
    return
# @capture(tui): split frame with Kimi's answer on the right
step("The pane was created for the agent")
expect(run.launched).to_contain("launched a1 in pane")
step("The question reached Kimi's input line")
expect(if run.delivered: "delivered" else: "question not delivered").to_equal("delivered")
step("Kimi computed the answer, and it shows in the agent half of the frame")
expect(run.answered).to_equal(true)
expect(right_half(run.frame)).to_contain(ANSWER)
step("Killing the agent closes its pane")
expect(run.killed).to_contain("killed pane")
```

</details>

### REQ-CS-LIVE-005 · agy answers a dashboard question in the right-hand pane


<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-CS-LIVE-005
step("Launch agy in a private workspace and type the question")
val attempt = _isolated_run("agy")
if attempt.is_err():
    pending("BLOCKED: " + attempt.unwrap_err())
    return
val run = attempt.unwrap()
step("Verify the agy pane opened and closed")
expect(run.launched).to_contain("launched a1 in pane")
expect(run.killed).to_contain("killed pane")
if _provider_limited(run, "agy"):
    return
if not run.answered and _agy_login_required(run.screen):
    pending("BLOCKED: agy requires an authenticated account")
    return
# @capture(tui): split frame with the agy answer on the right
step("Check the computed answer in the agent half of the frame")
expect(run.delivered).to_equal(true)
expect(run.answered).to_equal(true)
expect(right_half(run.frame)).to_contain(ANSWER)
```

</details>

### REQ-CS-LIVE-004 · rejects launching an unknown agent instead of opening a dead pane


<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-CS-LIVE-004
step("Launch a harness name the dashboard does not know")
val d = cs_refresh(cs_dashboard_new("cs-live-missing"))
val (_after, outcome) = _cmd(d, "/launch no-such-agent-cli-9f2")
# @capture(text): launch refusal text
step("The dashboard names the harnesses it can launch and opens no pane")
expect(outcome).to_contain("unknown harness")
expect(outcome).to_contain("claude, codex, kimi")
expect(outcome).to_contain("agy")
expect(outcome.contains("launched")).to_equal(false)
```

</details>
