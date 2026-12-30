# activation_hook_spec

> Purpose: Prove that extension activation hooks (L6b).

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 17 | 17 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# activation_hook_spec

Purpose: Prove that extension activation hooks (L6b).

## At a Glance

| Field | Value |
|-------|-------|
| Category | Standard Library |
| Status | Active |
| Source | `test/01_unit/lib/editor/extensions/activation_hook_spec.spl` |
| Updated | 2026-12-20 |
| Maintenance | Manual synchronization from SSpec |

## Purpose and audience
Purpose: Prove that extension activation hooks (L6b).
Audience: compiler and tooling engineers who maintain this spec.

## Scenarios

### extension activation hooks (L6b)

#### does not run the hook before activation, then runs it exactly once

**Manual warnings:**
- invalid manual visibility metadata: # @manual scenario evidence (expected show, folded, detail, or skip)


- does not run the hook before activation, then runs it exactly once
- Verify: does not run the hook before activation, then runs it exactly once
   - Expected: _hook_calls equals `0`
   - Expected: host.activation_hook_ran("hook-demo") is false
   - Expected: activated is true
   - Expected: _hook_calls equals `1`
   - Expected: host.activation_hook_ran("hook-demo") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("does not run the hook before activation, then runs it exactly once")
step("Verify: does not run the hook before activation, then runs it exactly once")
# @req: REQ-LIB-EDITOR-001
_hook_calls = 0
val host = ExtensionHost.new()
host.register_manifest(hook_demo_manifest(), "<test>")
host.register_activation_hook("hook-demo", _counting_hook)
expect(_hook_calls).to_equal(0)  # oracle: 0 — named expected value from the requirement
expect(host.activation_hook_ran("hook-demo")).to_equal(false)

val activated = host.activate("hook-demo")
expect(activated).to_equal(true)
expect(_hook_calls).to_equal(1)  # oracle: 1 — named expected value from the requirement
expect(host.activation_hook_ran("hook-demo")).to_equal(true)
```

</details>

#### re-runs the hook across a deactivate/activate cycle on a fresh generation

- re-runs the hook across a deactivate/activate cycle on a fresh generation
- Verify: re-runs the hook across a deactivate/activate cycle on a fresh generation
   - Expected: _hook_calls equals `1`
   - Expected: host.deactivate("hook-demo") is true
   - Expected: host.activate("hook-demo") is true
   - Expected: _hook_calls equals `2`


<details>
<summary>Executable SSpec</summary>

Runnable source: 12 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("re-runs the hook across a deactivate/activate cycle on a fresh generation")
step("Verify: re-runs the hook across a deactivate/activate cycle on a fresh generation")
_hook_calls = 0
val host = ExtensionHost.new()
host.register_manifest(hook_demo_manifest(), "<test>")
host.register_activation_hook("hook-demo", _counting_hook)
host.activate("hook-demo")
expect(_hook_calls).to_equal(1)  # oracle: 1 — named expected value from the requirement
expect(host.deactivate("hook-demo")).to_equal(true)
expect(host.activate("hook-demo")).to_equal(true)
expect(_hook_calls).to_equal(2)  # oracle: 2 — named expected value from the requirement
```

</details>

#### keeps unrelated hooks dormant across profile activation with a thousand manifests

Index 1,000 manifests with 998 unique command selectors and one selector
each for Studio and Office. Give each manifest a unique command. Check that
indexing activates zero entries, runs zero hooks and leaves the Studio command
unpublished. A near-match Studio selector activates zero entries. Then activate
Studio twice and Office once. Verify the exact command owner after each
activation, and check that unrelated commands stay unpublished. The host has
exactly two active entries and only their two hooks run, in that order.

#### orders indexed exact and wildcard activations and replaces old selectors

Index exact and wildcard selectors and replace one dormant manifest. Verify
activation retains registration order, ignores duplicates, and no longer
routes the replaced selector.

<details>
<summary>Executable SSpec</summary>

```simple
step("index exact, wildcard and duplicate selectors")
var host = ExtensionHost.new()
_activation_order = []
var first = hook_demo_manifest()
first.name = "hook-first"
first.activation_events = ["*"]
host.register_manifest(first, "<first>")
host.register_activation_hook(first.name, _record_activation)
var second = hook_demo_manifest()
second.name = "hook-second"
second.activation_events = ["old-event"]
host.register_manifest(second, "<second>")
host.register_activation_hook(second.name, _record_activation)
var third = hook_demo_manifest()
third.name = "hook-third"
third.activation_events = ["target-event", "target-event", "*"]
host.register_manifest(third, "<third>")
host.register_activation_hook(third.name, _record_activation)

step("replace the second selector without changing owner order")
second.activation_events = ["target-event"]
host.register_manifest(second, "<replacement>")
expect(host.activate_event("target-event")).to_equal(3)
expect(_activation_order).to_equal(["hook-first", "hook-second", "hook-third"])
expect(host.deactivate(second.name)).to_equal(true)
expect(host.activate_event("old-event")).to_equal(0)
expect(host.activate_event("target-event")).to_equal(1)
expect(_activation_order).to_equal(["hook-first", "hook-second", "hook-third", "hook-second"])
```

</details>

#### counts exact and wildcard context subscriptions once across owner changes

Verify exact and wildcard context counts without duplicates. Replace one
owner's selectors after the other deactivates and confirm only the new
topic retains a subscriber.

<details>
<summary>Executable SSpec</summary>

```simple
step("subscribe exact and wildcard contexts to the same topic")
var host = ExtensionHost.new()
var exact = hook_demo_manifest()
exact.name = "context-exact"
exact.activation_events = ["doc.saved", "doc.saved"]
var wildcard = hook_demo_manifest()
wildcard.name = "context-wild"
wildcard.activation_events = ["*", "doc.saved"]
host.register_manifest(exact, "<exact>")
host.register_manifest(wildcard, "<wild>")
expect(host.activate(exact.name)).to_equal(true)
expect(host.activate(wildcard.name)).to_equal(true)
expect(host.emit_event("doc.saved", "payload")).to_equal(2)
expect(host.emit_event("doc.changed", "payload")).to_equal(1)

step("promote a context to wildcard, deactivate one owner and replace the other")
expect(host.subscribe(exact.name, "*")).to_equal(true)
expect(host.subscribe(exact.name, "*")).to_equal(true)
expect(host.emit_event("doc.saved", "payload")).to_equal(2)
expect(host.emit_event("*", "payload")).to_equal(2)
expect(host.deactivate(wildcard.name)).to_equal(true)
expect(host.emit_event("doc.changed", "payload")).to_equal(1)
exact.activation_events = ["doc.changed"]
host.register_manifest(exact, "<replacement>")
expect(host.emit_event("doc.saved", "payload")).to_equal(0)
expect(host.emit_event("doc.changed", "payload")).to_equal(1)
```

</details>

#### discards success after a hook replaces itself during activation

- Replace the running hook and request nested activation.
- Activate the replacement once after the original callback returns.

<details>
<summary>Executable SSpec</summary>

```simple
step("Replace the running hook and request nested activation")
var host = ExtensionHost.new()
_hook_calls = 0
host.register_manifest(hook_demo_manifest(), "<original>")
fn replace_hook(name: text) -> Result<text, text>:
    host.register_activation_hook(name, _counting_hook)
    expect(host.activate(name)).to_equal(false)
    Ok(name)
host.register_activation_hook("hook-demo", replace_hook)
expect(host.activate("hook-demo")).to_equal(false)
expect(host.is_active("hook-demo")).to_equal(false)
expect(host.activation_hook_ran("hook-demo")).to_equal(false)
expect(_hook_calls).to_equal(0)

step("Activate the replacement once after the original callback returns")
expect(host.activate("hook-demo")).to_equal(true)
expect(_hook_calls).to_equal(1)
```

</details>

#### leaves the new manifest unpublished when the original hook succeeds

- Replace the manifest during successful preparation.
- Prepare the replacement independently before exposing its command.

<details>
<summary>Executable SSpec</summary>

```simple
step("Replace the manifest during successful preparation")
var host = ExtensionHost.new()
_hook_calls = 0
host.register_manifest(failing_demo_manifest(), "<original>")
fn swap_manifest(name: text) -> Result<text, text>:
    _hook_calls = _hook_calls + 1
    if _hook_calls == 1:
        host.register_manifest(failing_demo_manifest(), "<replacement>")
    Ok(name)
host.register_activation_hook("hook-fail-demo", swap_manifest)
expect(host.activate_command("failure.run")).to_equal(0)
expect(host.find_extension("hook-fail-demo").path).to_equal("<replacement>")
expect(host.activation_diagnostic_count()).to_equal(0)
expect(host.find_command("failure.run").command.id).to_equal("")

step("Prepare the replacement independently before exposing its command")
expect(host.activate_command("failure.run")).to_equal(1)
expect(_hook_calls).to_equal(2)
expect(host.find_command("failure.run").extension_name).to_equal("hook-fail-demo")
```

</details>

#### discards a stale failure when a callback replaces its manifest

- Replace only the manifest and reject the original generation.
- Prepare the replacement independently before exposing its command.

<details>
<summary>Executable SSpec</summary>

```simple
step("Replace only the manifest and reject the original generation")
var host = ExtensionHost.new()
_hook_calls = 0
host.register_manifest(failing_demo_manifest(), "<original>")
fn replace_manifest(name: text) -> Result<text, text>:
    _hook_calls = _hook_calls + 1
    if _hook_calls == 1:
        host.register_manifest(failing_demo_manifest(), "<replacement>")
        return Err("obsolete")
    Ok(name)
host.register_activation_hook("hook-fail-demo", replace_manifest)
expect(host.activate_command("failure.run")).to_equal(0)
expect(host.find_extension("hook-fail-demo").path).to_equal("<replacement>")
expect(host.activation_diagnostic_count()).to_equal(0)
expect(host.find_command("failure.run").command.id).to_equal("")

step("Prepare the replacement independently before exposing its command")
expect(host.activate_command("failure.run")).to_equal(1)
expect(_hook_calls).to_equal(2)
expect(host.find_command("failure.run").extension_name).to_equal("hook-fail-demo")
```

</details>

#### keeps failed activation unpublished and permits retry after hook replacement

- Register a command handler and a hook that refuses preparation. Invoke the command through lazy activation.
- Verify the command remains unlisted, the typed handler cannot run, the external queue reports a missing route, and the host emits one diagnostic.
- Replace the hook with a successful one. Verify the command becomes available, returns the handler's result, and prepares only once.

<details>
<summary>Executable SSpec</summary>

```simple
# @req REQ-SSPEC-LIB
step("Register a lazy command whose activation hook refuses preparation")
val host = ExtensionHost.new()
host.register_manifest(failing_demo_manifest(), "<test>")
host.register_activation_hook("hook-fail-demo", _failing_hook)
host.register_command_handler("hook-fail-demo", "failure.run", "Failure", sibling_handler)
val before_diag = host.activation_diagnostic_count()
val before_registrations = host.extension_leftover_count("hook-fail-demo")

step("Verify the refused command stays unpublished and cannot dispatch")
expect(host.activate_command("failure.run")).to_equal(0)
expect(host.activate("hook-fail-demo")).to_equal(false)
expect(host.is_active("hook-fail-demo")).to_equal(false)
expect(host.find_command("failure.run").command.id).to_equal("")
expect(host.extension_leftover_count("hook-fail-demo")).to_equal(before_registrations)
expect(host.dispatch_external_command("failure.run", "").status).to_equal("missing")
match host.dispatch_command("failure.run", "hi"):
    case Err(reason):
        expect(reason).to_equal("extension not active: hook-fail-demo")
    case Ok(_):
        fail("refused extension ran its command")
expect(host.activation_diagnostic_count()).to_equal(before_diag + 1)
expect(host.last_activation_diagnostic().contains("boom:hook-fail-demo")).to_equal(true)

step("Replace the hook and verify lazy activation publishes the command")
_hook_calls = 0
host.register_activation_hook("hook-fail-demo", _counting_hook)
expect(host.activate_command("failure.run")).to_equal(1)
expect(host.is_active("hook-fail-demo")).to_equal(true)
expect(host.find_command("failure.run").extension_name).to_equal("hook-fail-demo")
match host.dispatch_command("failure.run", "hi"):
    case Ok(out):
        expect(out).to_equal("pong:hi")
    case Err(reason):
        fail(reason)
expect(_hook_calls).to_equal(1)
```

</details>

#### refused replacement keeps its live manifest routes and pending invocation

Reject three candidate hooks and verify the original manifest, workspace
context, typed command and pending invocation survive. A later successful
preparation publishes the new contribution, cancels the old invocation,
and retires only the handler for the removed command.

<details>
<summary>Executable SSpec</summary>

```simple
step("publish the first manifest and admit one external invocation")
_hook_calls = 0
var host = ExtensionHost.new()
var live = sibling_demo_manifest()
val kept_command = ExtensionCommand(id: "sibling.keep", title: "Keep", category: "Demo")
live.contributes_commands = live.contributes_commands.push(kept_command)
host.register_manifest(live, "<live>")
host.register_activation_hook("hook-sibling-demo", _counting_hook)
host.register_command_handler("hook-sibling-demo", "sibling.ping", "Sibling Ping", sibling_handler)
host.register_command_handler("hook-sibling-demo", "sibling.keep", "Keep", sibling_handler)
host.register_command_handler("hook-sibling-demo", "sibling.internal", "Internal", sibling_handler)
expect(host.activate("hook-sibling-demo")).to_equal(true)
expect(host.set_workspace_state("hook-sibling-demo", "kept", "yes")).to_equal(true)
val pending = host.dispatch_external_command("sibling.ping", "queued")
expect(pending.status).to_equal("pending-runtime")
var replacement = sibling_demo_manifest()
replacement.contributes_commands = [kept_command, ExtensionCommand(id: "sibling.next", title: "Next", category: "Demo")]

step("reject candidate hooks without changing the live owner")
var attempt = 0
while attempt < 3:
    host.register_activation_hook("hook-sibling-demo", _failing_hook)
    host.register_manifest(replacement, "<replacement>")
    attempt = attempt + 1
host.register_manifest(replacement, "<replacement>")
expect(host.activation_diagnostic_count()).to_equal(3)
expect(host.find_extension("hook-sibling-demo").path).to_equal("<live>")
expect(host.get_workspace_state("hook-sibling-demo", "kept")).to_equal("yes")
expect(host.command_registered("sibling.ping")).to_equal(true)
expect(host.command_registered("sibling.next")).to_equal(false)
expect(host.pending_invocation_count()).to_equal(1)
match host.dispatch_command("sibling.ping", "live"):
    case Ok(out): expect(out).to_equal("pong:live")
    case Err(reason): fail(reason)

step("publish a prepared replacement and cancel the earlier invocation")
host.register_activation_hook("hook-sibling-demo", _counting_hook)
host.register_manifest(replacement, "<replacement>")
expect(host.find_extension("hook-sibling-demo").path).to_equal("<replacement>")
expect(host.command_registered("sibling.next")).to_equal(true)
expect(host.command_handler_registered("sibling.ping")).to_equal(false)
expect(host.command_handler_registered("sibling.keep")).to_equal(true)
expect(host.command_handler_registered("sibling.internal")).to_equal(true)
expect(host.lifetime_disposable_count("hook-sibling-demo")).to_equal(2)
match host.dispatch_command("sibling.ping", "removed"):
    case Ok(_): fail("removed contribution can still dispatch")
    case Err(reason): expect(reason).to_equal("no handler registered for command 'sibling.ping'")
match host.dispatch_command("sibling.keep", "kept"):
    case Ok(out): expect(out).to_equal("pong:kept")
    case Err(reason): fail(reason)
match host.dispatch_command("sibling.internal", "internal"):
    case Ok(out): expect(out).to_equal("pong:internal")
    case Err(reason): fail(reason)
expect(host.pending_invocation_count()).to_equal(0)
expect(host.last_runtime_dispatch().invocation_id).to_equal(pending.id)
expect(host.last_runtime_dispatch().status).to_equal("cancelled-runtime")
expect(_hook_calls).to_equal(2)
```

</details>

#### host stays functional after a failing hook: an unrelated extension still activates and dispatches

- host stays functional after a failing hook: an unrelated extension still activates and dispatches
- Verify: host stays functional after a failing hook: an unrelated extension still activates and dispatches
   - Expected: out equals `pong:hi`
   - Expected: "sibling dispatch" equals `should have succeeded`


<details>
<summary>Executable SSpec</summary>

Runnable source: 15 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("host stays functional after a failing hook: an unrelated extension still activates and dispatches")
step("Verify: host stays functional after a failing hook: an unrelated extension still activates and dispatches")
val host = ExtensionHost.new()
host.register_manifest(failing_demo_manifest(), "<test>")
host.register_activation_hook("hook-fail-demo", _failing_hook)
host.activate("hook-fail-demo")

host.register_manifest(sibling_demo_manifest(), "<test>")
host.register_command_handler("hook-sibling-demo", "sibling.ping", "Sibling Ping", sibling_handler)
match host.dispatch_command("sibling.ping", "hi"):
    case Ok(out):
        expect(out).to_equal("pong:hi")
    case Err(_):
        expect("sibling dispatch").to_equal("should have succeeded")
```

</details>

#### an extension with no registered hook activates normally (no-op)

- an extension with no registered hook activates normally (no-op)
- Verify: an extension with no registered hook activates normally (no-op)
   - Expected: host.activate("hook-sibling-demo") is true
   - Expected: host.activation_hook_ran("hook-sibling-demo") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("an extension with no registered hook activates normally (no-op)")
step("Verify: an extension with no registered hook activates normally (no-op)")
val host = ExtensionHost.new()
host.register_manifest(sibling_demo_manifest(), "<test>")
expect(host.activate("hook-sibling-demo")).to_equal(true)
expect(host.activation_hook_ran("hook-sibling-demo")).to_equal(false)
```

</details>

#### sheets DOUBLE is reachable via the function registry after activating the builtin through its own onCommand event

- sheets DOUBLE is reachable via the function registry after activating the builtin through its own onCommand event
- Verify: sheets DOUBLE is reachable via the function registry after activating the builtin through its own onCommand event
   - Expected: sheet_function_registry_has("DOUBLE") is false
   - Expected: host.is_active("sheets-function-registry-demo") is false
   - Expected: host.activate_command("sheets.function.double") equals `1`
   - Expected: host.is_active("sheets-function-registry-demo") is true
   - Expected: sheet_function_registry_has("DOUBLE") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("sheets DOUBLE is reachable via the function registry after activating the builtin through its own onCommand event")
step("Verify: sheets DOUBLE is reachable via the function registry after activating the builtin through its own onCommand event")
sheet_function_registry_reset()
expect(sheet_function_registry_has("DOUBLE")).to_equal(false)
val host = extension_host_with_builtins()
expect(host.is_active("sheets-function-registry-demo")).to_equal(false)
expect(host.activate_command("sheets.function.double")).to_equal(1)
expect(host.is_active("sheets-function-registry-demo")).to_equal(true)
expect(sheet_function_registry_has("DOUBLE")).to_equal(true)
```

</details>

#### slides title_diagram is reachable via the layout registry after activating the builtin through its own onCommand event

- slides title_diagram is reachable via the layout registry after activating the builtin through its own onCommand event
- Verify: slides title_diagram is reachable via the layout registry after activating the builtin through its own onCommand event
   - Expected: slide_layout_registry_has("title_diagram") is false
   - Expected: host.is_active("slides-layout-registry-demo") is false
   - Expected: host.activate_command("slides.layout.titleDiagram") equals `1`
   - Expected: host.is_active("slides-layout-registry-demo") is true
   - Expected: slide_layout_registry_has("title_diagram") is true


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("slides title_diagram is reachable via the layout registry after activating the builtin through its own onCommand event")
step("Verify: slides title_diagram is reachable via the layout registry after activating the builtin through its own onCommand event")
slide_layout_registry_reset()
expect(slide_layout_registry_has("title_diagram")).to_equal(false)
val host = extension_host_with_builtins()
expect(host.is_active("slides-layout-registry-demo")).to_equal(false)
expect(host.activate_command("slides.layout.titleDiagram")).to_equal(1)
expect(host.is_active("slides-layout-registry-demo")).to_equal(true)
expect(slide_layout_registry_has("title_diagram")).to_equal(true)
```

</details>

### the sheets/slides registry builtins are lazily reachable through their own onCommand event (fixed 2026-07-31)

#### the indexed builtin host runs no activation hook: DOUBLE and title_diagram stay unregistered

- the indexed builtin host runs no activation hook: DOUBLE and title_diagram stay unregistered
- Verify: the indexed builtin host runs no activation hook: DOUBLE and title_diagram stay unregistered
   - Expected: host.active_count() equals `0`
   - Expected: host.activation_hook_ran("sheets-function-registry-demo") is false
   - Expected: host.activation_hook_ran("slides-layout-registry-demo") is false
   - Expected: sheet_function_registry_has("DOUBLE") is false
   - Expected: slide_layout_registry_has("title_diagram") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 11 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("the indexed builtin host runs no activation hook: DOUBLE and title_diagram stay unregistered")
step("Verify: the indexed builtin host runs no activation hook: DOUBLE and title_diagram stay unregistered")
sheet_function_registry_reset()
slide_layout_registry_reset()
val host = extension_host_with_builtins_indexed()
expect(host.active_count()).to_equal(0)  # oracle: 0 — named expected value from the requirement
expect(host.activation_hook_ran("sheets-function-registry-demo")).to_equal(false)
expect(host.activation_hook_ran("slides-layout-registry-demo")).to_equal(false)
expect(sheet_function_registry_has("DOUBLE")).to_equal(false)
expect(slide_layout_registry_has("title_diagram")).to_equal(false)
```

</details>

#### activate_command reaches the sheets/slides registry builtins through their own declared command id

- activate_command reaches the sheets/slides registry builtins through their own declared command id
- Verify: activate_command reaches the sheets/slides registry builtins through their own declared command id
   - Expected: host.activate_command("sheets.function.double") equals `1`
   - Expected: host.activate_command("slides.layout.titleDiagram") equals `1`
   - Expected: host.is_active("sheets-function-registry-demo") is true
   - Expected: host.is_active("slides-layout-registry-demo") is true
   - Expected: sheet_function_registry_has("DOUBLE") is true
   - Expected: slide_layout_registry_has("title_diagram") is true
   - Expected: host.activate_command("sheets.function.double") equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 14 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("activate_command reaches the sheets/slides registry builtins through their own declared command id")
step("Verify: activate_command reaches the sheets/slides registry builtins through their own declared command id")
sheet_function_registry_reset()
slide_layout_registry_reset()
val host = extension_host_with_builtins_indexed()
expect(host.activate_command("sheets.function.double")).to_equal(1)
expect(host.activate_command("slides.layout.titleDiagram")).to_equal(1)
expect(host.is_active("sheets-function-registry-demo")).to_equal(true)
expect(host.is_active("slides-layout-registry-demo")).to_equal(true)
expect(sheet_function_registry_has("DOUBLE")).to_equal(true)
expect(slide_layout_registry_has("title_diagram")).to_equal(true)
# Idempotent: nothing left to activate the second time.
expect(host.activate_command("sheets.function.double")).to_equal(0)
```

</details>

#### every builtin with an activation hook runs it when one of its own contributed commands activates

- Check that each builtin hook starts idle and runs on its owner’s first contributed command.

<details>
<summary>Executable SSpec</summary>

```simple
val host = extension_host_with_builtins()
for entry in builtin_activation_hooks():
    expect(host.activation_hook_ran(entry.name)).to_equal(false)
    var cmd_id = ""
    for m in builtin_manifest_providers():
        if m.name == entry.name and m.contributes_commands.len() > 0:
            cmd_id = m.contributes_commands[0].id
    expect(cmd_id == "").to_equal(false)
    expect(host.activate_command(cmd_id)).to_equal(1)
    expect(host.activation_hook_ran(entry.name)).to_equal(true)
```

</details>

#### a lazily-reachable builtin runs its hook only once its own event fires

- a lazily-reachable builtin runs its hook only once its own event fires
- Verify: a lazily-reachable builtin runs its hook only once its own event fires
   - Expected: host.activate_language("markdown") equals `1`
   - Expected: host.is_active("sheets-function-registry-demo") is false
   - Expected: sheet_function_registry_has("DOUBLE") is false


<details>
<summary>Executable SSpec</summary>

Runnable source: 9 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
# @req REQ-SSPEC-LIB
step("a lazily-reachable builtin runs its hook only once its own event fires")
step("Verify: a lazily-reachable builtin runs its hook only once its own event fires")
sheet_function_registry_reset()
val host = extension_host_with_builtins_indexed()
# Activating an unrelated language must not wake the sheets builtin.
expect(host.activate_language("markdown")).to_equal(1)
expect(host.is_active("sheets-function-registry-demo")).to_equal(false)
expect(sheet_function_registry_has("DOUBLE")).to_equal(false)
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 17 |
| Active scenarios | 17 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


</details>

<!-- sspec-maintain:traceability:start -->
## Traceability

Requirements covered by the scenarios in this manual:

- `REQ-SSPEC-LIB`
- `REQ-LIB-EDITOR-001`
<!-- sspec-maintain:traceability:end -->

## Manual maintenance

The activation cases were synchronized by hand. Earlier generation and scoring records apply only to their recorded source revision.

Source SHA-256: `d8eb5792c9d906a9cb2cee8fe372a402ef4fa3f8290b74e2b3409dde093300b7`.

<details>
<summary>Historical generation evidence</summary>

<!-- sspec-maintain:provenance:start -->
## Generation history

- Canonical SPipe generation for source `85bd1c4b2795f28782939ec34ec55ec695fe7d5abfef0eeca4b6a37d62006395`; maintenance tool `1`, rules `ssdoc-rules/1`.

Source SHA-256: `85bd1c4b2795f28782939ec34ec55ec695fe7d5abfef0eeca4b6a37d62006395`.
<!-- sspec-maintain:provenance:end -->

<!-- sspec-maintain:scorecard:start -->
## SSpec documentization scorecard

Source SHA-256: `85bd1c4b2795f28782939ec34ec55ec695fe7d5abfef0eeca4b6a37d62006395`  
Analyzer: `1`; rules: `ssdoc-rules/1`  
Raw score: **86/100**; effective score: **86/100**; blockers: **0**.

SSpec documentization score: 86/100
source: test/01_unit/lib/editor/extensions/activation_hook_spec.spl
mirror: doc/06_spec/01_unit/lib/editor/extensions/activation_hook_spec.md (historical)
findings: 6 blockers: 0
  narrative=100 structure=100 oracle=70
  traceability=100 evidence=70 coverage=100 maintainability=70
  cache=not-used suppressed=0
  lint-owned related rules=SPIPE001,SPIPE002,SPIPE003,SPIPE004,SPIPE005,SPIPE006,SPIPE007
doc/06_spec/01_unit/lib/editor/extensions/activation_hook_spec.md:1:1: advice SSDOC-MNT-005 [maintainability] (-10): generated manual lacks verification or troubleshooting guidance
  why: Operators need recovery and evidence interpretation guidance.
  improve: Author verification and recovery facts in SSpec and regenerate.
doc/06_spec/01_unit/lib/editor/extensions/activation_hook_spec.md:1:1: warning SSDOC-MNT-008 [maintainability] (-20): manual is missing: scope, assumptions/preconditions, primary workflow, unsupported/limitations, recovery/troubleshooting
  why: A test dump is not a complete professional specification manual.
  improve: Author the missing facts in SSpec and regenerate through canonical SPipe docgen.
test/01_unit/lib/editor/extensions/activation_hook_spec.spl:1:1: advice SSDOC-ORA-003 [oracle] (-30): 6 unexplained numeric expected value(s)
  why: Reviewers need to know why a magic expected value is authoritative.
  improve: Name the authoritative expected value or add a '# oracle:' explanation.
test/01_unit/lib/editor/extensions/activation_hook_spec.spl:75:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'does not run the hook before activation, then runs it exactly once' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/lib/editor/extensions/activation_hook_spec.spl:92:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'does not re-run the hook across a deactivate/activate cycle (guard against re-activation)' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
test/01_unit/lib/editor/extensions/activation_hook_spec.spl:106:1: warning SSDOC-EVD-001 [evidence] (-10): visible scenario 'an Err hook becomes a diagnostic and does not crash the host; the extension still activates' has no retained capture or evidence
  why: Professional manuals need retained observable evidence.
  improve: Capture typed user/operator-facing evidence or explain why the oracle is complete.
<!-- sspec-maintain:scorecard:end -->

</details>
