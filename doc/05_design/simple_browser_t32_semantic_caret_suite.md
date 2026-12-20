# Simple Browser, TRACE32 semantic access, and Caret Suite
**Architecture, detailed design, implementation plan, and release gates**  
2026-12-07 · Target: `ormastes/simple`, `release/1.0.0` · Proposed design

## 1. Product decision

Ship one browser service with two interchangeable workspaces. In **Caret-first** mode, a local or external agent uses the browser through a compact semantic interface while the user works in a terminal or Caret. In **browser-first** mode, the live page takes the main window and the same Caret task appears beside it. **Show in Browser** and **Continue in Caret** attach presentations to an existing task and tab. They preserve the live document, unsaved forms, JavaScript heap, navigation history, transcript, and pending approvals during ordinary view switches.

The first asymmetric decision is deliberate: the browser owns the authenticated page; Caret owns the agent task. Either can outlive its visible panel. A person can browse with no agent. An external MCP client can use a granted page without starting a second Caret agent. GUI presentation loads on demand. The engine still runs the layout and script work required to understand a page.

Deliver the pure-Simple engine and a maintained compatibility engine behind explicit provider contracts. Qualify each engine, platform, and entry point independently. For an early general-web desktop release, prefer a maintained Chromium-based provider if it passes the gates below. Keep pure Simple first-class for controlled sites and promote its public-web scope as evidence accrues. Choose the engine at context creation; switching workspace never switches engines. This is a proposed release strategy, not a measured comparison.

## 2. Research and repository baseline

| Precedent | Feature worth adopting | Simple design consequence |
|---|---|---|
| [Ego Spaces](https://lite.ego.app/document/en/docs/space) and [snapshots](https://www.egolite.app/document/en/docs/product-introduce) | Task-scoped pages, existing login, compact references, user takeover | Offer a separate task tab by default and explicit sharing of the current live tab. A background-only service with a lazy visual presenter is a Simple design choice. |
| [Aside product](https://docs.aside.com/help/how-aside-works) and [developer interface](https://aside.com/developers) | Embedded agent, live previews, steering, sub-profiles, CLI/MCP, resumable tasks | Embed Caret's existing composer and activity feed. Preserve task identity across both workspaces; support isolated accounts. |
| [Playwright MCP](https://github.com/microsoft/playwright-mcp) and [ARIA snapshots](https://playwright.dev/docs/aria-snapshots) | Semantic observations and actions; persistent, isolated, or existing browser contexts | Use visible roles, accessible names, and state. Keep login reuse and tab attachment distinct. |
| [Chrome DevTools MCP](https://developer.chrome.com/docs/devtools/agents/get-started/configuration) | User-approved attachment to an existing session | Put the picker and consent in trusted browser UI. Reserve full debugger access for dedicated development profiles. |
| [Stagehand](https://github.com/browserbase/stagehand), [computer use](https://developers.openai.com/api/docs/guides/tools-computer-use), [WebDriver BiDi](https://www.w3.org/TR/webdriver-bidi/) | Separate observation from actions; visual control where semantics are insufficient; automation interoperability | Make screenshots and structured extraction optional. Keep test-driver interoperability separate from authenticated end-user permissions. |

**Existing Simple integration points.** The following links refer to the release branch; the inspection was source-level. Capture the implementation commit and actual binary digest in each qualification run.

| Area | Repository evidence | Design implication |
|---|---|---|
| Browser engine and shell | [Browser guide](https://github.com/ormastes/simple/blob/release/1.0.0/doc/07_guide/app/browser.md), [engine guide](https://github.com/ormastes/simple/blob/release/1.0.0/doc/07_guide/ui/browser_engine_implementation.md), [CLI](https://github.com/ormastes/simple/blob/release/1.0.0/src/app/cli/browser.spl) | Different entry points serve different roles. One documented GUI path is single-frame and limited to 64×36, with a caller-sensitive interpreter fallback. Benchmark each shipped executable and route. The documented 104 WPT cases and 132 pixel fixtures are selected corpora. |
| Session and rendering ownership | [Existing daemon](https://github.com/ormastes/simple/blob/release/1.0.0/tools/electron-shell/pure_simple_browser_daemon.spl), [hardening plan](https://github.com/ormastes/simple/blob/release/1.0.0/doc/03_plan/agent_tasks/simple_web_browser_engine_production_hardening.md), [surface ownership](https://github.com/ormastes/simple/blob/release/1.0.0/doc/04_architecture/browser_renderer_gpu_surface_owner.md) | Extend the existing BrowserSession, renderer-process, and compositor owners. The daemon is a starting point. Claims about a production service require testing the actual transport and lifecycle. |
| T32 access | [CLI dispatcher](https://github.com/ormastes/simple/blob/release/1.0.0/examples/10_tooling/trace32_tools/t32_cli/mod.spl), [renderer](https://github.com/ormastes/simple/blob/release/1.0.0/examples/10_tooling/trace32_tools/t32_cli/render.spl), [snapshot store](https://github.com/ormastes/simple/blob/release/1.0.0/examples/10_tooling/trace32_tools/t32_mcp/snapshot_store.spl) | T32 already renders through common code, adds a debugger footer, and has row/table/text diffs. Its captures can be text windows with a root; semantic depth depends on the source. |
| Shared UI | [Access facade](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/common/ui/access.spl), [window snapshot](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/common/ui/win_text_access.spl), [grammar](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/common/ui/access_cli_grammar.spl), [live gate status](https://github.com/ormastes/simple/blob/release/1.0.0/.spipe/ui_cli_llm_access/state.md) | UiAccessSnapshot, WinTextSnapshot, queries, rendering, and access envelopes exist. Preserve the v1 contract. The recorded full live/T32 gate remains pending. |
| Caret and smux | [Actual Caret extension](https://github.com/ormastes/simple/blob/release/1.0.0/src/lib/editor/extensions/builtin/caret_workbench_ext.spl), [suite plan](https://github.com/ormastes/simple/blob/release/1.0.0/doc/03_plan/app/llm_caret/caret_suite_final_ui_extension_traceability_plan.md), [smux protocol](https://github.com/ormastes/simple/blob/release/1.0.0/doc/05_design/smux_interactive_protocol.md) | The extension already declares commands, tree/terminal/composer views, provider IDs and activation events. smux addresses session/window/pane separately from clients. Its protocol document marks native execution qualification pending. |

## 3. Runtime architecture and identities

```mermaid
flowchart TD
    T[Caret terminal or smux] --> C[Caret task host]
    W[Browser sidebar] --> C
    C --> B[Browser service and permission checks]
    A[External CLI or MCP client] --> B
    V[Lazy visual presenter] --> B
    B --> E[Engine adapter and isolated renderer]
    B --> S[Common semantic access]
    D[TRACE32 adapter] --> S
```

The arrows show requests and observations. T32 and the browser share a library, never account or debugger authority. The sidebar and the webpage occupy separate trust domains. Use OS-authenticated, per-user local IPC for production. On POSIX use a private socket directory and peer identity where supported; on Windows use a named pipe with a restrictive ACL. Bind each connection to a principal and its grant. Do not infer authorization from knowing an ID.

| Identity | Owner | Changes when |
|---|---|---|
| Profile / storage partition | Browser service or selected engine | User selects another profile, account compartment, or private context |
| Browser session / tab | Browser service | Actual context or live tab is created or destroyed |
| Frame / document generation | Engine adapter | Frame is replaced or document navigates; an in-page rerender may separately invalidate individual nodes |
| Node reference / observation revision | Semantic adapter | Target is replaced, becomes invalid, or relevant state changes |
| Task / agent run | Caret task host or explicitly bound external client | User starts a new task or run |
| View attachment | Each presenter | A terminal, Caret pane, or window attaches/detaches |
| Input lease / request ID | Browser service | Control changes or a new logical action starts |

**Attach and deduplicate.** Resolve the authorized (session, tab) atomically. Give each caller a distinct attachment. One agent-visible target can have several observers. smux IDs locate panes; a binding maps each pane to its browser target. Opening the same target simultaneously in two panes must never create another tab. If two tabs already exist, retain both and offer an explicit choice of which to continue. Equal URLs, titles, or profile IDs cannot prove equivalence. Moving between profiles creates a separate context and requires a new grant.

**View and service lifetimes.** A task reference can keep its tab alive with zero visible windows. A user-owned tab survives the task ending; a temporary task tab follows its declared retention policy. Closing a view detaches it. Closing the tab revokes grants, rejects queued input, invalidates node references, and informs all views. If a presenter fails to load, keep the original view, page, and task usable. Report the engine and presenter actually loaded. On a browser-process crash, rotate the service generation; any restorable history is distinct from the lost live heap.

**Rendering ownership.** A visual controller chooses the canonical CSS viewport. Mirrors scale or crop; terminal wrapping applies only to the text view. Capture semantic state lazily on demand and invalidate from committed accessibility/document changes. Use bounded subscriptions, coalesce repetitive events, and send a fresh snapshot on missed revisions. Avoid framebuffer readbacks and screenshot encoding on the semantic-only path. Use the compositor's surface ownership and cleanup hooks for visible views.

## 4. One T32/browser GUI-to-text contract

Implement through `common.ui.access`. Keep T32 collection and browser collection close to their live sources. A producer returns a filtered snapshot; the shared code performs traversal, queries, bounded rendering, and change reporting. Marketing terms such as “semantic browser” must correspond to working actions and values on the actual engine.

| Operation | TRACE32 today / retained behavior | Browser adapter proposal |
|---|---|---|
| List | `simple t32 windows --json` | List authorized live tabs once each, with capability flags and attachment count |
| Snapshot or show | `simple t32 window show <key> --json` captures content | Default to a bounded semantic tree; select viewport, frame, or subtree |
| Describe | `simple t32 window describe <key>` describes actions and fields | Return role, accessible name, state, current value if permitted, and supported actions |
| Find | Query captured text through applicable access helpers | Match role, name, state, and scope. Return all bounded matches; ask for refinement on ambiguity |
| Act | Catalog actions, including `simple t32 action do <key>` | Validate grant, input lease, frame, generation, target state and expected revision; dispatch once and report observed outcome |
| History / diff | Correlated history and debugger-specific capture diffs | Bounded request history and semantic insert/remove/update/move events, with full-refresh fallback |

**Refactor narrowly.** Keep `UiAccessNode`, `UiAccessSnapshot`, `WinTextSource`, `WinTextSnapshot`, and existing JSON/human output. Add a browser source constructor and a compact, version-negotiated rendering option. If the node model lacks parent/order/frame information, add optional data or a new version with readers for v1; first verify the current representation. Extract only pure, reusable diff routines from T32 after parity fixtures exist. Keep register formatting, catalog commands, CPU/PRACTICE footer, live remote access, cache TTLs and debugger authorization in the T32 adapter. The browser owns accessibility computation, frame policy, navigation freshness, hit testing, and live dispatch. Common code must have no dependency on either engine or a T32 connection.

**Alternative observations.** Semantic output comes first. An allowed screenshot can help with canvas or ambiguous geometry; bind any visual action to its tab, frame, viewport, and capture generation. DOM inspection is an explicitly enabled diagnostic capability. An unsupported semantic node remains visible as unsupported. A failed semantic mutation must never trigger an implicit coordinate retry. Passwords and restricted frames are filtered before serialization, delta generation, persistence, or MCP emission. Partition observation caches by effective grant and model destination.

**Illustrative usage (proposed browser commands, not shipped syntax):**

```sh
simple browser tabs --json
simple browser tab show T12 --format semantic --depth 3
simple browser find --tab T12 --role textbox --name Comment --json
simple browser node describe REF --json
simple browser history --tab T12 --request REQ --json
```

References are opaque to clients. The backend re-resolves them against the live document. The same operation descriptor drives CLI, MCP, TUI, and sidebar results. A dispatched request with an uncertain outcome returns its request ID. Reconnection looks up its status and verifies a postcondition before any user-authorized retry. A server receipt proves the observed outcome; queue acceptance proves only acceptance.

## 5. Caret Suite and plugin decision

Use a first-party browser extension in the **existing** `simple.ide.extension/2` host. The checked `caret.workbench` built-in already contributes `caret.agent_roster`, `caret.attention_inbox`, `caret.terminal`, and `caret.composer`. Reuse those providers for agent state in browser chrome. Keep the normal Caret layout and add an optional browser tree and preview. Place a compact task switcher, composer, approvals and activity in the browser sidebar. Both subscribe to one task host.

| Proposed contribution | Implementation |
|---|---|
| Commands | `browser.show`, `caret.continue`, `browser.use_tab`, `browser.take_control`, `browser.return_control`, `browser.detach_view`. Every entry uses the typed command router and service owner checks. |
| Views | Browser targets tree grouped by task; selected subtree; optional visual preview; existing Caret transcript/composer/attention providers. The web page cannot register trusted views. |
| Activation | Index manifest metadata at startup. Register browser commands on demand. Load the heavy visual provider only for a visible preview/window. Agent-only sessions load the access adapter without desktop libraries. |
| Services | Pass versioned, scoped handles to browser attachment, observations, control, and activity. The provider never receives an unrestricted profile handle. Deactivation unregisters contributions and subscriptions; task termination is a separate command. |
| Updates | Drain in-flight commands before replacing a presenter. Disconnect old subscriptions, rebind to the existing task and tab, and preserve the previous compatible presenter if activation fails. |

**Plugin upgrade decision gate.** First prove a minimal extension using existing command activation and tree/panel providers, then test embedding the existing composer in a second trusted host. Extend the current kernel only for a demonstrated missing capability: (1) a host-neutral scoped view attachment if providers are tied to one window, (2) a lazy visual-surface provider with explicit disposal if existing views cannot host the page, or (3) negotiated service versions and revocation if existing scoped services cannot express them. Add separate optional extension points with capability discovery and old-host fallback to semantic view. Keep the current manifest version where changes are additive and decodable. A breaking change requires a versioned reader, compatibility fixtures, and a staged migration.

Logical extension activation and dynamic-library loading are separate. Measure actual mapped modules before and after `browser.show`. A statically linked GUI with a delayed callback fails the backend-only footprint requirement. Keep the IDE plugin kernel design and its implementation receipts distinct: the repository reports an activation regression test run under a Windows seed interpreter, with native qualification pending. [Kernel architecture](https://github.com/ormastes/simple/blob/release/1.0.0/doc/04_architecture/ide_plugin_architecture_tldr.md) · [Activation record](https://github.com/ormastes/simple/blob/release/1.0.0/doc/08_tracking/bug/activation_hook_builtin_registry_unreachable_2026-11-15.md)

## 6. Real sessions, handoff and isolation

1. Offer explicit modes: fresh isolated context, task tab in a selected signed-in profile, or the exact live tab chosen by the user. Only the last shares unsaved page state. Separate profile partitions support two accounts on one site.
2. The trusted picker shows the profile, origin, intended task, agent and model destination. Grants are short-lived and scoped by principal, tab, permitted origins, observation modes and allowed operations. Treat cross-origin frames, redirects, popups, and downloads explicitly. Show which content will leave the machine when using a remote model.
3. Permit several observers and one writer. Takeover advances the control epoch and invalidates queued input. Pause observations, screenshots and recordings during private login, MFA, passkey and credential-manager interaction. Resume after explicit handback. An action already sent cannot be recalled; show its outcome or uncertainty.
4. Credentials stay with the browser and OS credential manager. The ordinary agent interface provides no cookie export, profile copy, raw debugger, arbitrary script execution, or host shell. Enforce sensitive-action approvals in trusted UI and bind them to origin, recipient, action and relevant values. Recheck at dispatch. Unknown consequential workflows can be completed manually. Page text and screenshots carry no permission to widen the grant.
5. Use isolated renderer processes, origin checks, profile partitioning, sandboxed network/file boundaries, and restricted privileged IPC. A normal website cannot invoke Caret commands or read its conversation. Restrict clipboard, uploads, downloads, and file pickers to explicit user grants. Keep minimal audit metadata by default and expire retained data. Closing a view cannot revoke an unrelated tab; revoking a grant invalidates its streams and cached observations immediately.

## 7. General browser production bar

| Area | Qualification required for advertised scope |
|---|---|
| Browser shell | Address bar with trustworthy origin, tabs, history/back/forward, private profiles, find, downloads, permission prompts, keyboard navigation, accessibility and Korean IME. Verify with the actual shipped GUI. |
| Web compatibility | Track pinned [WPT](https://web-platform-tests.org/) suites with pass/fail/skip/timeout denominators. Cover HTML/CSS, forms and focus, Fetch/CORS, cookies, storage, workers, event loop, DOM/JS/Wasm and accessibility. Run representative app journeys with independent expected results. |
| Authenticated browsing | Controlled HTTPS fixtures plus allowed live interoperability tests for SSO, MFA, WebAuthn, account switching and logout. Isolate unsupported combinations. Never weaken site policy to make an automated flow pass. |
| Security | Test isolation from every public launch route; fail closed on an unsupported sandbox posture. Record provider version, support window, dependency inventory, review owner and emergency update procedure. Use signed updates, staged rollout and rollback to a patched build. [Chromium isolation reference](https://chromium.googlesource.com/chromium/src/+/main/docs/process_model_and_site_isolation.md) |
| Reliability | Renderer termination, service restart, full disk, hung tab, stale frames, disconnected clients, private-mode cleanup, storage migrations, crash-loop handling and leak checks. Document recoverable state honestly. |
| Performance | Record cold service start, first semantic result, first window attach, input-to-visible update, peak/steady RSS, module list and engine fallback counts. Compare identical pages, engine version, viewport and hardware. Measure semantic-only, one viewer, two mirrors and repeated attach/detach separately. |
| Platform admission | Begin with one desktop OS and one engine. Qualify Windows, Linux and macOS individually, including real IME, graphics, accessibility and sandbox tests. Label SimpleOS or other targets by supported browsing scope until evidence warrants expansion. |

Set baselines before numerical promises. Proposed initial CI budgets on a pinned reference host: p95 warm semantic subtree response ≤100 ms for 200 returned nodes, p95 warm view switch ≤500 ms, zero duplicate tabs/actions in 1,000 concurrent attach/reconnect trials, zero retained view subscriptions after 1,000 attach/detach cycles. Track startup and whole-browser RSS separately from incremental presenter costs. Budgets are targets for review, not existing measurements.

## 8. Delivery sequence and release criteria

| Phase | Work and dependency | Evidence required to exit |
|---|---|---|
| 0 · Baseline | Pin branch SHA, compiler, engine, supported OS and test fixtures. Trace each browser entry route, T32/CLI dispatch, Caret activation and sandbox posture. | Reproducible route matrix; captured v1 golden outputs; startup/module/RSS baselines; named gaps. |
| 1 · Shared semantics | Add browser source and bounded subtree rendering to existing common access; keep T32 and Simple UI clients working. | T32 and browser fixture parity, version compatibility, unsupported-state and privacy tests. Run live T32 gate on configured hardware or label runtime pending. |
| 2 · Live service | Wire existing session owner, isolated renderer, grant broker, observation stream and atomic attach. Implement trusted login/handoff and bounded lifetimes. | Two clients attach to one tab. Distinct profiles stay isolated. Renderer and transport failure tests pass. |
| 3 · Caret integration | Implement the first-party extension, smux bindings and two-way presentation. Add only extension points demonstrated necessary by the spike. | Actual module-load trace, two-way live switch, keyboard takeover, no duplicated agent, tab or submission. |
| 4 · Desktop browser qualification | Qualify ordinary browsing, authentication, patch delivery, recovery and conformance on the first public-web provider. | Release artifact, feature/OS matrix, sandbox receipts, performance report, update drill and unresolved issues reviewed. |
| 5 · Native promotion | Grow pure-Simple conformance, engine isolation, full-size interaction and sustained performance. Run the same suites against both engines. | Promote capability-by-capability; publish separate results for native and compatibility engines. |

**Rollout and rollback.** Release the semantic adapter first, opt in the Caret extension next, then enable real-profile grants for qualified engine/OS rows. A feature switch can disable new agent grants while keeping manual browsing available. Disabling a presenter detaches its views without altering profile storage. Test downgrade and profile compatibility on copies before release. Assign ownership separately for semantic contracts, browser runtime/security, Caret extension, smux, and release operations.

## 9. Acceptance scenarios and evidence

Use existing SPipe/SSpec traceability. Allocate requirement IDs through the project registry during implementation. The labels below identify proposed scenarios, not issued IDs. Attach code revision, binaries, provider versions, surface IDs/generations, sanitized request IDs and test verdicts to each receipt.

| Scenario | Observable result |
|---|---|
| Round trip from Caret and from browser | On a controlled HTTPS app, create an unsaved draft, selection, scroll position and JS counter. Switch views twice. Page-local values, transcript and pending approvals survive. Count one agent, one tab, and one backend submission. |
| Same-ID smux race | Concurrently open the same task/tab in two panes; attach a browser presenter. Count three distinct attachments and one target. Resize the smallest terminal; the page viewport stays fixed. Close views in both orders. |
| Distinct same-URL tabs | Give two tabs different drafts at the same URL. Listing returns two targets. Selection preserves each draft. |
| T32 compatibility | Compare old/new text and JSON on window list, capture, describe, catalog action and history. Retain debugger footer. Captured plain text remains plain text. Verify live outcomes separately from fixtures. |
| Semantic fidelity | Buttons with duplicate names, disabled controls, nested frames, inaccessible canvas, DOM replacement and navigation. Ambiguous/stale refs fail predictably; unsupported visual capabilities are reported. |
| Account separation and private takeover | Run two accounts at one origin. Verify grants, cache keys, diffs, tool output and subscriptions remain separate. Revoke during queued input; no later dispatch. Private-login content never appears in exposed outputs. |
| Action outcome on disconnect | Drop connection after a test submission reaches the site. Reconnect by request ID. Verify exactly one submission at the fixture and truthful uncertain-outcome handling if the backend cannot verify completion. |
| Plugin lifecycle | Measure command-only, first visual activation, second attach, deactivation and reactivation. Reject incompatible providers. A failed load returns to semantic view without destroying the task. |
| Product and renderer failure | Kill a presenter and then a renderer in separate runs. The first preserves the live tab. The second reports document loss and invalidates old references. Test restart, cleanup and signed-update rollback. |

**Final release decision.** Qualify the product through its installed browser and Caret entry points using real processes and real renderers. Fixtures establish deterministic behavior; live tests establish integration. The first release claim should name the exact engine, OS, supported browsing features and agent capabilities that passed.
