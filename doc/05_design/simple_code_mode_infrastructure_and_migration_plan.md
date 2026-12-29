# Simple Code Mode infrastructure and migration plan

29 December 2026 KST · Implementation design

Build Code Mode as an opt-in way to call existing tools from Simple source. One authorized tool catalog supplies the CLI, the MCP code entry point, generated Simple interfaces, and editor completion. Existing direct commands, MCP tool names, plugin manifests, and handlers remain available through their current entry points. The first release should run a small read-only workflow through all three adapters without starting a child interpreter for each tool call. The server-side MCP deliverable runs that workflow inside the Simple service. A local client can launch it over stdio, and a remote client can connect to its authenticated Streamable HTTP endpoint.

## 1. What Simple can reuse

The audit used `ormastes/simple` `release/1.0.0` at [`cc2c5d38520034e0fee7d4f773ace4c02a3cf185`][release] and the saved Simple plans linked below. The current packaged SDK and client matrix still need fresh execution tests. The tool counts and timings below are historical records in the inspected source.

| Surface | Verified starting point | Code Mode work |
|---|---|---|
| Simple MCP | `McpServer` facade, stdio transport, static tool table and lazy dispatch. The guide records 19 core and 192 full tools in September. The shipped wrappers documented there select full. | Project eligible entries from the existing table. Bind each to its current handler and add an opt-in MCP projection. Inventory the installed profiles before assigning migration coverage. [MCP guide][mcp-guide] · [Server entry][mcp-main] · [Tool table][mcp-table] |
| Simple CLI | The root command registry already drives routing, help and shell completion. MCP CLI passthrough builds bounded argv. `simple code` already owns source editing and AST operations. | Add `simple code-mode`. Reuse the registry for command discovery and add typed adapters only for selected subcommands. Keep the existing argv path during transition. [CLI registry][cli] · [Existing code entry][code-entry] · [MCP CLI passthrough][cli-passthrough] |
| Plugins | The SDK `ExtensionHost` indexes SDN manifests and activates contributions on demand. The CLI composition registry is an in-process contract proof. Existing SFFI, IDE, Caret and compiler extension points have their own hosts. | Index a versioned tool contribution beside existing metadata. Invoke through the current owner, with native process or UI placement decided by that owner. Qualify callable handles for each placement. [Extension host][ext-host] · [CLI provider registry][provider-registry] · [Plugin inventory][plugin-plan] |
| Simple LSP | The ordinary completion handler checks an in-process DSL provider before the usual query-command route. LSP-MCP already reuses the CLI query core for several semantic operations. | Add a Code Mode provider through the existing language-service seam. Bind it to the unsaved buffer and a catalog snapshot. Port the ordinary file completion route separately after equivalence tests. [Completion handler][lsp-handler] · [DSL service][lsp-dsl] · [LSP-MCP query adapter][lsp-inproc] |
| Interpreter and loader | There is a narrow frozen interpreter pipeline and an import session cache. The inspected SMF entry path admits metadata but returns an error before native entry when it cannot prove a callable `main`. | Reuse the small hosted interpreter route, add admission for the Code Mode profile, and measure actual interpreter reuse first. Native promotion depends on a verified disk-to-callable path. [Interpreter pipeline][interp-pipeline] · [SMF entry path][smf] · [Interpreter and JIT cache plan][cache-plan] |
| Caret and CS | Caret exposes permission-gated tools. The CS plan assigns user, workspace and approval policy to CS and inference to Slang. | Build a shared SDK consumer in Caret. CS can pass identity and approval context. A standalone CLI run uses the same SDK directly. [Caret tool entry][caret] · [CS Server plan][cs-plan] |

### Cloudflare implementation review

The production API MCP repository and the reusable Agents SDK have separate implementations. The review covered the source and fixtures linked below. Cloudflare's published token figures are comparison points for its API catalog. Measure Simple's bootstrap and end-to-end token costs separately. [Cloudflare API MCP launch][cf-blog] · [Anthropic engineering][anthropic]

| Cloudflare implementation | Observed behavior | Decision for Simple |
|---|---|---|
| Production API MCP at `616f5db` | The core tools are `search` and `execute`, with auxiliary tools also registered. The server uses mode-specific instructions, offers explicit direct-tool mode, and tests both modern `server/discover` and legacy `initialize`. | Ship a fixed three-tool discovery and execution surface under a separate Code Mode profile. Reuse it over stdio and HTTP. Include short Simple usage instructions in both MCP discovery paths. [Registration][cf-server] · [MCP mode handling][cf-modes] · [Protocol fixtures][cf-modern] |
| Production search | Model-written JavaScript runs in a fresh Worker against a pinned OpenAPI document with outbound network blocked. The source records CPU savings after moving the large spec out of the generated script. | Serve bounded search and exact signatures from a prebuilt, authorized catalog. Search and describe need zero interpreter starts, provider launches or origin requests. [Search worker][cf-search] |
| Production execution | A fresh Worker runs JavaScript. The host-side proxy checks the configured API destination, applies policy and injects credentials outside the isolate. Results are structurally capped and approval retries are limited to replay-safe cases. | Evaluate Simple in a fresh isolated worker. Expose typed, server-owned operation bindings. Keep credentials and per-operation grants in the broker. Cap responses, and return an explicit unknown-outcome state for effects whose completion cannot be verified. [Execution proxy][cf-execute] · [Worker launch][cf-launch] · [Result limits][cf-truncate] · [Replay policy][cf-replay] |
| Reusable Agents SDK at `1e22659` | `codeMcpServer()` wraps an existing MCP server in memory and generates typed declarations for a single `code` tool. `openApiMcpServer()` separates search from execution and routes requests through a host callback. The documented helpers currently use the legacy serving adapter. The executor uses a one-shot loader and closes the dispatch gate when the run ends. | Generate Simple interfaces from existing tool definitions, reuse the original handlers, and close the broker scope on completion, cancellation or timeout. Implement the modern and legacy MCP wire paths in the Simple transport layer. [SDK adapter][cf-sdk-bridge] · [OpenAPI adapter][cf-sdk-openapi] · [Executor][cf-sdk-executor] · [Cloudflare Agents guide][cloudflare] |

## 2. Shared catalog and entry points

```mermaid
flowchart TD
    C["MCP tables, CLI metadata, plugin manifests"] --> I["Tool catalog snapshot"]
    I --> D["Search, describe, generated Simple interfaces"]
    D --> E["IDE, LSP, CLI, agents"]
    E --> W["Isolated Simple interpreter"]
    W --> B["Tool broker"]
    I --> B
    B --> H["Existing handlers"]
```

Keep the versioned descriptors, schema projector and interfaces in the Simple SDK. The CLI and MCP adapter own presentation and transport. The compiler/interpreter owns syntax, validation and execution. Caret, IDE and plugin hosts own their existing integration and activation. Keep the graph one-way by injecting the broker interface into the evaluator at composition time. A local session can run without a daemon. The hosted broker can replenish a bounded pool of prestarted single-use workers. Catalog snapshots and admitted interpreter artifacts can be shared where their authorization and trust scope allow it.

| Proposed contract | Required behavior |
|---|---|
| `ToolDescriptorV1` | Stable provider-instance ID and exact operation ID, Simple namespace alias, human summary, input and output schemas, effect, approval class, placement, required grants, timeout, result limits and binding reference. Retain upstream protocol metadata alongside local policy. |
| `ToolCatalogSnapshotV1` | Immutable authorized view with schema generation, provider generation, policy epoch and stable ordering. Search by namespace, name, summary and tags. Describe returns selected signatures and examples. Assign aliases deterministically and preserve mappings across refreshes. Detect collisions and report breaking schema changes. |
| `ToolInvokeRequestV1` | Tool ID, validated arguments, correlation ID, workspace or app scope, deadline, cancellation and catalog generation. The host supplies authority from the caller context. An argument cannot supply or expand a grant. |
| `ToolResultV1` | Preserve structured JSON, ordered content items, resource or artifact references and error class. Make absent output, protocol failure, tool failure, validation failure, approval required, cancellation and unknown completion distinguishable. Apply explicit byte limits and use scoped references for large results. |

Use an optional SDN contribution for typed CLI subcommands and plugins that have no equivalent metadata today. Existing first-party MCP tables and third-party MCP schemas feed the same normalizer. Publish an index at package/build time for bundled tools. Back refreshes with staged validation, atomic replacement and a generation change. One bad provider leaves other catalog entries usable. Private provider views and cached declarations stay scoped to their authorization context. Keep user and workspace tokens, live handles, and returned tool data outside shared artifacts.

Project required fields, optional fields, nullability, lists, records and unambiguous tagged unions to Simple types. Preserve missing versus explicit null and numeric precision across the wire. Use a JSON type with runtime validation and a clear signature note when a schema feature cannot be represented faithfully. Keep a valid output schema authoritative even when the Simple projection is broad. Bound schema size, nesting and composition work, resolve references from approved bundles, and reject unresolved external references. Generate declaration metadata as the source of truth for binding, display and completion. [MCP schemas and references][mcp-schema]

| Entry point | Proposed first release |
|---|---|
| CLI | `simple code-mode search "<query>"`, `describe <tool-id>`, `check <file>`, `complete <file> --line <n> --column <n>`, `run <file>` or `run --stdin`. Provide `--json` for automation and distinguish validation, policy, tool and infrastructure failures. Accept `--source-stdin` for an unsaved completion or check buffer, using the file argument as its logical path. Document CLI cursor positions as one-based UTF-8 byte positions. |
| MCP | One server-side Code Mode profile with `code_search`, `code_describe` and `code_run`. Proposed launch command `simple code-mode serve --stdio` for local integrations and an authenticated `/mcp` Streamable HTTP deployment for hosted access. The existing direct MCP profile stays independently selectable. Both Code Mode transports use the same broker and execution contracts. |
| IDE, REPL and agent | One semantic request API for the existing LSP, CLI completion and Caret input. Pin the same visible declarations for search, check and run. Surface stale bindings before provider dispatch and allow the user to refresh. |

Example workflow using a proposed read-only report adapter. The binding uses ordinary Simple syntax. The adapter API and declaration below are illustrative until the first implementation tests them against the pinned compiler.

```simple
use tools.core.{ToolError}
use tools.reports.{list_checks}

fn main() -> Result<i64, ToolError>:
    val summary = list_checks("current_workspace")?
    Ok(summary.failed)
```

The validator resolves `list_checks` to the catalog entry. The broker forwards one typed request to the report owner and the caller receives the failure count. The user can use completion on `summary.` or ask for the exact tool signature without running it.

## 3. Interpreter and invocation design

**Reuse the Simple language frontend.** Start with functions, lexical `val` and `var`, explicit imports from approved modules, typed records, collections, conditionals, bounded loops and typed errors. Reuse the existing parser and callable representation where supported. The Code Mode profile admits a small set of pure library operations plus generated tool declarations. Verify resolved calls and the reachable import closure before running. Only admit macros, native imports, dynamic dispatch or other features after their expanded form and runtime boundary are qualified. Start with sequential calls. Add bounded concurrency for independent reads after cancellation and ordering tests pass.

**Run generated source in an isolated interpreter process.** Give each run a fresh evaluator state. Start the worker with a scrubbed environment and bounded CPU, memory, instructions, recursion, wall time, source size, call count and output. Expose host effects only as broker calls over a bounded channel. Apply platform isolation to filesystem, network, processes and inherited handles. Linux x86-64 is the initial qualification lane. Require equivalent worker isolation and teardown evidence before shipping Windows or macOS code execution. CLI, IDE and MCP use the same admission path. Native tool implementations run under their existing trusted or isolated host, outside the generated code worker.

**Check grants where effects happen.** Revalidate authority, provider generation and selected target immediately before dispatch. A catalog entry and upstream hints are descriptive metadata. The host selects the effective policy. The existing MCP guide describes core/full selection as discovery filtering with dispatch still available. Code Mode must enforce the allowed operations at its broker. First release runs only explicitly approved read operations. Later writes require semantically precise effect metadata, an approved operation plus arguments and target, a short-lived single-use grant, and a receipt. Show a provider's dry-run or a faithful preview when available. Record completed, failed, cancelled and outcome-unknown calls individually. A timed-out or disconnected write can have taken effect. Reconcile it before retrying, or use a provider-supported idempotency key. Cancellation stops later calls and propagates to the in-flight adapter. Large outputs may be held as authorized artifacts. Include operation names, timings, outcomes and redacted metadata in traces. [Existing MCP tool-set behavior][mcp-profile]

**Treat MCP versions at the transport edge.** The inspected deployment documentation uses legacy initialization and tool-list change notifications. The 2026-07-28 specification uses per-request metadata and discovery, removes protocol-level HTTP sessions, and defines caching for list results. Support the installed legacy client lane and the modern lane with separate fixtures, including `2025-11-25` where the client supports it. For inbound MCP profiles, keep direct names, resource and prompt behavior and response framing on the existing path. For imported providers, follow pagination, invalidation and auth-scoped freshness for the selected revision. Preserve multimodal result content and distinguish MCP tool errors from JSON-RPC errors. The modern protocol accepts any JSON value as structured content, while the 2025-11-25 lane specifies objects. The new Code Mode envelope can wrap either without changing the existing direct wire contract. Bind run records to an application identity that survives transport reconnects. Use the MCP conformance harness for supported client and server transports. [MCP changes][mcp-changes] · [Versioning][mcp-versions] · [2025-11-25 tools][mcp-old-tools] · [2026-07-28 tools][mcp-tools] · [Conformance harness][mcp-conf]

### Server-side MCP contract

```mermaid
flowchart TD
    A["Claude, Kimi, Codex, Antigravity"] --> M["Simple MCP stdio or HTTPS /mcp"]
    M --> C["Authorized catalog search and describe"]
    M --> R["Request-scoped run admission"]
    R --> W["Single-use Simple worker"]
    W --> B["Scoped broker"]
    B --> T["Existing tool, CLI and plugin handlers"]
    W --> O["Bounded result"]
    O --> M
```

Keep all three tool definitions and short usage instructions available at first discovery. Expanding an inner catalog adds no outer tools. The caller can discover a capability, fetch its Simple signature, and submit ordinary `.spl` source in any MCP client. The interpreter starts on the server when `code_run` is accepted.

| MCP tool | Inputs | Result and execution boundary |
|---|---|---|
| `code_search` | Bounded query, optional namespace, approved workspace handle, cursor and page size | Ranked summaries and a catalog revision. Only the authorized index is consulted. Cursors are bound to the filter, workspace and revision. |
| `code_describe` | One or more stable tool IDs, workspace handle and optional catalog revision | Generated Simple signatures, schemas, effects and short examples for the requested tools only. If pinned, resolve against that revision or report that the caller must refresh. |
| `code_run` | Inline Simple source, arguments, approved workspace handle and catalog revision. Optional caller limits may lower service ceilings. | Run ID, status and a bounded structured result with optional scoped artifact references and truncation notice. Intermediate data remains available to the program, with bounded and redacted server traces. |

The server can choose the configured default workspace when it has exactly one eligible workspace. Otherwise require a stable opaque workspace handle on each tool call. Resolve it against the authenticated principal and its server-side workspace assignment. A path in a client configuration does not grant filesystem access on the host. Select the catalog revision before launching a worker and check live grants again during each inner dispatch. A stale revision returns a structured refresh request before effects. Record the run ID, revisions, execution engine, worker placement, validated operations and whether each operation completed. Preserve full source and provider payloads only under an explicit debugging policy.

Keep typed response envelopes small and support legacy text content where client compatibility requires it. Return scoped artifact references only if the profile and client can retrieve them with the same authority. Otherwise return a bounded summary and explicit truncation status. Apply separate limits to source, intermediate bytes, calls, wall time, queue size and output. Reject excess work at admission and close dispatch as soon as a run is cancelled. Propagate cancellation to the adapter and retain the receipt for effects already in flight.

### Hosted transport and service wiring

| Work item | Implementation and release evidence |
|---|---|
| Make the MCP dispatcher request-scoped | The inspected SDK uses a blocking stdio/buffer transport, a sequential serve loop, shared handler state and a fixed legacy protocol string. Extract a dispatcher that receives an immutable outer registry and a request context. That context carries the principal, workspace, resolved protocol, deadline, cancellation and trace ID. Have the legacy wrapper adapt to it without changing shipped behavior. Test two simultaneous requests across distinct workspaces. [Current transport][simple-mcp-transport] · [Current registry state][simple-mcp-state] · [Current dispatch loop][simple-mcp-dispatch] |
| Serve local and hosted modes | Add a real HTTP handler with TLS at the service edge, allowed-origin validation, bounded payloads and request-scoped streams under `/mcp`. Verify modern request metadata, headers, discovery and caching fields. Keep a legacy Streamable HTTP compatibility adapter for installed clients. Give stdio its own framing and process lifecycle. Test cancellation by closing a modern response stream as specified, and test the legacy cancellation path separately. [Streamable HTTP][mcp-http] · [MCP versioning][mcp-versions] |
| Bind identity on every hosted request | Use MCP HTTP authorization with a configured issuer and resource audience. Keep principal, workspace membership, inner grants and credentials in the broker. Resolve origin/provider credentials through the server's configured bindings. Apply per-principal and per-workspace limits and use a read-only profile first. An invalid or expired credential, foreign handle or withdrawn grant must stop the request before untrusted code can invoke a handler. [MCP authorization][mcp-auth] |
| Isolate and place execution | Start with a Linux x86-64 single-host service and single-use workers. Load approved cached interface data outside the request path and pass only its scoped snapshot into the worker. Give it bounded IPC to the broker and deny ambient outbound access, inherited credentials and access to other workspaces. Extend to configured Caret/CS remote placement after the same execution receipt and teardown tests pass there. |
| Qualify failures and rollout | Test client cancellation, queue pressure, provider timeout, stale revision, permission changes mid-run and worker death. Separate stop-dispatch, adapter cancellation and confirmed provider outcome in the receipt. Prevent automatic resend of writes after an unknown outcome. Gate the hosted endpoint independently so disabling it leaves the stdio and direct tool profiles available. |

### Client interoperability gates

| Client | Local and hosted registration | Qualification detail |
|---|---|---|
| Claude Code | `claude mcp add --transport stdio` for local use and `--transport http` for HTTPS. [Claude Code MCP][claude-client] | Run the fixture through standard MCP. Record negotiation on a current Claude Code release and exercise the legacy handshake in the protocol test lane. |
| Kimi Code CLI | `/mcp-config` or `mcp.json` with `command` and `args` locally or `url` for HTTP. [Kimi Code CLI MCP][kimi-client] | Verify tool discovery with the configured model and loading settings. Test a clean trusted workspace and document the tested client version. |
| Codex CLI | `codex mcp add` with a command locally or `--url` for HTTPS. [Codex MCP][codex-client] | Check that server instructions guide a normal tool-discovery run. Confirm the program executes on the Simple host with the server-side receipt. |
| Google Antigravity CLI (`agy`) | `agy mcp add` with a command locally or `--type http` for HTTPS. [Antigravity MCP][agy-client] | Confirm the connected server and actual invocation from the client. Test workspace approval and restart separately. |

For each client run a clean registration, discovery, exact signature lookup and the same read-only Simple program. The program should derive a result from two ordered tool calls to existing adapters. The test checks the derived result, two broker call receipts under one server run ID, zero worker starts during discovery, and no raw intermediate payload in the returned result. Record exact client version, negotiated revision, transport, server revision, fixture, and outcome. Repeat through the hosted endpoint with an authorized identity. Test denied scope and stale catalog from each supported client. Use protocol and server fixtures for cancellation and failure cases that the client UI cannot trigger deterministically. These are planned acceptance tests. Vendor documentation establishes transport availability.

## 4. LSP and autocomplete

Serve editor and agent requests from the same source-aware language service. Extend the existing Simple session and overlay path with generated tool modules mounted as virtual read-only documents. Provide an explicit Code Mode project/profile for real `.spl` files and virtual documents for Caret scratch inputs. Convert from the negotiated LSP position encoding to compiler offsets and use cursor-local error recovery for half-written input.

| At the cursor | Behavior |
|---|---|
| Empty expression or partial identifier | Suggest visible locals, parameters, explicit imports and scope-valid functions. Rank matching local bindings ahead of imported functions. Exclude inaccessible catalog entries. |
| `tools.` or an import | Suggest authorized namespaces and operations from the catalog index. Allow bounded search for unloaded namespaces without activating providers. |
| `list_checks(` | Show parameters, default or optional fields and return type. Use expected type to suggest appropriate variables and enum values. |
| `summary.` | Resolve members from the inferred result type. For fallback JSON, expose the JSON API and a diagnostic about field typing. |
| Hover, go to definition and diagnostics | Show docs and types on demand, navigate to local declarations or generated tool interfaces, and report bad calls, revoked or stale bindings, and disallowed imports. Use versioned requests for CLI or agent clients that lack LSP. |

Pin buffer revision, import closure identity, catalog generation and access scope per query. Invalidate dependent results when a file, workspace membership, provider schema or grant changes. Drop superseded results and check that negative lookups are invalidated when a matching declaration appears. Use completion-item resolution for documentation and detail payloads. Reuse current full document sync initially and qualify incremental ranges with Unicode, CRLF and concurrent edits before advertising incremental sync. Browsing a signature or typing an identifier should trigger zero tool executions, plugin activations and origin server requests. [Simple DSL session][lsp-dsl] · [LSP specification][lsp-spec]

## 5. Interpreter and tool startup performance

Separate product startup from code execution costs. The June Linux MCP guide recorded roughly 1.36 s for a main MCP native handshake and 50 ms for LSP-MCP on that deployment. Its phase breakdown found large tool-list serialization was the main hotspot in the tested main server before follow-up changes. The checked-in September Windows config records 3.6 s interpreted initialization and 4.5–4.7 s through the first tool call. These are different hosts and paths. Establish new baselines for the exact candidate binaries, wrappers and execution modes. [MCP startup guide][mcp-start] · [Windows config notes][mcp-win]

| Order | Implementation | Evidence |
|---|---|---|
| 1 | Extend existing startup checks. Time wrapper and direct binary separately. Measure fresh install, empty code cache, new process with cache hit and resident worker. Split process entry, MCP readiness, catalog mapping/serialization, provider discovery, worker startup, parse, bind, execute, tool wait and output encoding. | CI produces per-phase distributions with command, binary/revision, target, CPU, cache state and engine identity. Record process count, imports, RSS, allocations and bytes read. Use the shipped entry points and keep package manager/network bootstrap as a separately reported scenario. |
| 2 | Serve bundled search/index and MCP listings from compact build-generated metadata. Use deterministic streaming encoding for dynamic catalogs, lazy-load tool bodies, remove redundant wrapper probes and keep the CLI/MCP import closure on the thin hosted path. Defer provider discovery to explicit configuration or catalog refresh. | Measure with 20, 200 and 2,000 catalog entries. MCP readiness and IDE typing run with zero provider startup. Repeat list/discovery calls avoid rebuilding unchanged projections. |
| 3 | Use the narrow interpreter pipeline and load only needed declarations and interpreter units. Reuse source identity, dependency checks and artifact store from the existing cache plan. Cache immutable parsed/lowered units by source, language profile, compiler/runtime build, dependency closure and visible interface digest when binding requires it. | A fresh process proves a real hit and skips the claimed stages. Changed source, imports or schema invalidate only affected units. Concurrent writers publish atomically. Fresh evaluator state and live policy checks still apply. |
| 4 | Profile real call chains. Move selected CLI-backed handlers to in-process typed calls when parity holds. Expose batch reads through a provider's existing capability where possible, and keep intermediate data local. Optimize evaluator dispatch, locals, import lookup or JSON copying only where flame graphs identify the cost. | Compare interpreter, direct handlers and adapter calls on small scripts and multi-tool recipes. Track provider queue time, bytes copied, throughput and 16-run contention. |
| 5 | Add a quota-bound worker pool after cold-start work. Share immutable runtime metadata, and retire each hosted worker after one run. Reuse an existing interpreted execution tier for proven operations if it earns a measurable gain. Hold persistent JIT until admission proves actual execution and the isolated worker profile can support it. | Show a lower repeat-run p95, bounded idle RSS and no cross-run leakage. Record actual engine and fallback reason. No successful source fallback counts as a native cache hit. |

The initial targets below apply to a fixed Linux x86-64 CI runner and local fixtures. Record p50 and p95 over at least 50 samples per latency case and peak RSS for each process role. Check larger recipes and other platform lanes separately. Production targets for each platform depend on its measured baseline.

| Metric | Proposed p95 release target |
|---|---:|
| Packaged CLI launch, parse and run a 100-line pure program, no persistent code cache | ≤250 ms |
| Same program, new process with verified interpreter cache | ≤120 ms |
| Same program, resident worker | ≤30 ms |
| MCP discovery plus first Code Mode tool list through shipped wrapper, bundled catalog only | ≤200 ms |
| Catalog search or IDE completion, warm indexes with up to 2,000 descriptors | ≤50 ms |
| First IDE completion after opening a 500-line Code Mode file, local catalog | ≤150 ms |
| Incremental broker overhead relative to direct invocation, same in-process mock with small input/output | ≤5 ms per call |
| End-to-end 10-call mock workflow, resident worker, 1 KiB or less per response | ≤100 ms |
| Idle broker plus one warm worker, aggregate RSS | ≤96 MiB |

Also benchmark one 1,000-iteration local processing fixture and one 100-call dry/read fixture. Compare direct tool use, Code Mode, and agent multi-tool orchestration for identical output, model/tool tokens, provider calls, wall time and peak RSS. Investigate any change beyond the baseline noise floor. Fail the direct CLI, MCP and LSP regression gate when a p95 slowdown exceeds 5% and persists across repeated runs on the same runner. Report provider latency separately and in end-to-end totals. CI regression gates must catch repeated startup, lost cache hits and hidden engine fallback. [Existing runtime measurement checks][interp-bench] · [Simple cache plan][cache-plan]

For the hosted lane, repeat fixtures over HTTPS on a controlled link. Split authentication, catalog lookup, queue wait, worker setup, parse and validation, broker IPC, provider time, serialization and transport time. Keep the existing local budgets as separate gates. In the hosted fixture, hold outer discovery to fixed schemas and instructions at 20, 200 and 2,000 inner tools. Require zero child starts on metadata calls and one worker per accepted run. Compare sent bytes, model input tokens, provider calls and p95 latency for direct MCP versus the same server-side program. Run cold service start, warm queue, empty worker pool, and concurrent multi-workspace cases independently.

## 6. Migration and rollout

| Wave | Owner and work | Demonstration required |
|---|---|---|
| P0 · Inventory and baseline | Simple SDK and tool owners. Enumerate shipped MCP profiles, external servers configured for the pilot, CLI subcommands and installed plugin contribution types. Record exact ID, owner, schema, required capabilities, runtime location, effect class, priority and test evidence. Tag each as direct-only, adaptable, or ready. Record existing CLI, MCP and LSP baselines. | Query the installed packages to verify actual inventory. Publish a versioned migration matrix and an initial performance trace on Linux. |
| P1 · Local vertical slice | SDK and interpreter. Add descriptors, catalog, broker and worker. Enable one read-only Simple semantic query, one selected machine-readable CLI operation through typed args, one dormant plugin contribution and one mock upstream MCP tool. Add `search`, `describe`, `check`, `complete` and `run`. | Run a recipe composing at least three adapters. Verify a plugin starts only on invocation. Validate isolation, cancellation, launch and repeat-run budgets. Existing direct paths pass equivalence fixtures. |
| P2A · Server-side stdio, LSP and Caret | Simple MCP and LSP owners with Caret/IDE. Add the shared request-scoped dispatcher, stdio Code Mode profile, one qualified external MCP provider, snapshot completion, generated declarations and a Caret/IDE run action. | Claude Code, Kimi Code CLI, Codex CLI and Antigravity each discover and execute the shared read-only fixture over stdio. Modern and legacy protocol fixtures pass. CLI completion works with a dirty overlay and visible locals. |
| P2B · Hosted server-side MCP | Simple MCP and runtime owners. Add the authenticated Streamable HTTP endpoint, workspace binding, single-use worker lifecycle, tenant quotas, streamed cancellation and server-side receipts. | Repeat the four-client matrix over HTTPS. Pass HTTP conformance for both supported protocol paths, and concurrent tenant isolation, cancellation, teardown and performance checks. |
| P3 · Expand existing tools | Tool owners. Port read-only diagnostic, documentation, dependency/search, SPipe preview and static CMM/TRACE32 language tools. Add existing MCP resources/prompts as explicit catalog capabilities only where useful to code, preserving their native methods. Expand host/platform coverage and roll out an approved-write pilot with a disposable mock or fixture first. | Per-tool parity, capability, startup and failure evidence. Canary the new path per provider. Exercise schema evolution, revocation, provider restart and rollback. |
| P4 · Broader plugin and CLI coverage | Owners classify remaining commands by effect and placement, including interactive commands and privileged device or native extension surfaces. Qualify conditional cases before opt-in. Keep direct-only entries listed with the reason in the migration matrix. | Versioned coverage report by eligible and migrated operations, with required tests and evidence links. No product claims based only on generated manifests. |

For first-party MCP tools, derive descriptors from the current table and route code and direct calls to the same handler. For external MCP, connect through the host's approved client adapter and import the advertised schemas. For Simple CLI, reuse a typed implementation plus parser metadata when available. For external CLI, use an explicit executable and argv template with typed slots, documented machine output, controlled environment and bounded process lifecycle. Interactive or free-form command paths require a provider adapter with an independently qualified contract. IDE and Caret plugins register tool contributions through existing manifests; the product host activates them and preserves current lifecycle and dispatch placement. Compiler backends, OS drivers and native plugins remain under their own host contracts, with a tool facade only for qualified operations.

### Porting candidates and their current entry points

| Candidate | Existing entry point | First migration check |
|---|---|---|
| Source read and search | MCP `simple_read` and `simple_search` already dispatch to native or in-process query handlers. [Read][mcp-read] · [Search][mcp-search] | Use a disposable source tree, with path access scoped to the selected workspace and parity checked on output and errors. |
| Symbols and diagnostics | MCP `simple_symbols` routes to `query symbols`. `simple_diagnostics` routes to `query check --format json`. LSP-MCP already calls query helpers in-process. [Tool routes][mcp-query] · [Query adapter][lsp-inproc] | Choose `query symbols` for the first typed CLI adapter. Compare its output and exit behavior with the shipped command before bypassing the child process for Code Mode. |
| IDE plugin | The manifest decoder handles command contributions and permission declarations, and the IDE capability adapter projects existing capabilities into `builtin:` plugin records. [Manifest decoder][manifest] · [IDE adapter][ide-adapter] | Select one read-only command with a structured result during P0 and let the same extension handle it in either mode. An indexed but dormant test contribution proves activation. |
| SPipe and Caret integrations | SPipe MCP exposes buffer inspection and patch preview handlers. Caret messaging packages existing hook and MCP descriptors and has a separate tool dispatch owner. [SPipe handlers][spipe] · [Caret integration][caret-integration] | Migrate SPipe preview before any apply action. Extend a Caret host package to advertise the opt-in Code Mode route after parity, using existing hooks and session ownership. |

## 7. Acceptance and rollback

- Run the same typed input through direct MCP, CLI or plugin routes and Code Mode. Compare canonical results, exit status, errors, content ordering, cancellation and progress. Compare exact wire or CLI bytes where existing callers depend on them. Exercise malformed values, schema drift, closed connections and provider restarts.
- Exercise functions, locals, parameters, lexical shadowing, imported tool signatures, member completion on inferred records, incomplete syntax, stale snapshots and same-named tools from different providers. Define a checked fixture for each platform's position encoding behavior.
- Prove worker budget enforcement, denied ambient I/O, provider placement checks, authorization isolation across users/workspaces and cleanup after timeout. Use disposable fixtures for approval, revocation and unknown write outcome tests. Do dry-run and live dispatch as distinct actions, and never mirror a write to compare behavior.
- Require JSON-RPC conformance, version-specific cache and pagination behavior, clean stdio framing, and backward-compatible startup for existing MCP and CLI clients. Test no daemon, worker crash, bad cache and corrupted SDK metadata. Keep the direct fallback callable. Record per-client stdio and HTTPS execution evidence before marking a client supported.
- Roll out per profile and operation. On disable, reject new Code Mode runs, cancel or drain existing workers under the normal host policy and retire their catalog generations. Keep existing direct paths available. The following lane advances only when the preceding acceptance evidence is reviewed.

[release]: https://github.com/ormastes/simple/tree/cc2c5d38520034e0fee7d4f773ace4c02a3cf185
[mcp-guide]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/doc/07_guide/app/mcp/mcp.md#L3-L19
[mcp-main]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/mcp/main.spl#L1-L17
[mcp-table]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/mcp/tool_table.spl#L1-L17
[cli]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/cli/command_registry.spl#L1-L17
[code-entry]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/cli/code_entry.spl
[cli-passthrough]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/mcp/cli_passthrough.spl
[ext-host]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/lib/editor/extensions/host.spl
[provider-registry]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/lib/nogc_sync_mut/composition/cli_registry.spl
[lsp-handler]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/lsp/nogc_sync_mut/lsp_handlers.spl#L1629-L1653
[lsp-dsl]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/lsp/nogc_sync_mut/lsp_dsl_service.spl
[lsp-inproc]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/simple_lsp_mcp/lsp_query_inproc.spl#L1-L26
[interp-pipeline]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/compiler/80.driver/driver_interpret_pipeline_v1.spl
[smf]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/compiler/70.backend/codegen.spl#L766-L785
[caret]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/llm_caret/tools.spl#L1-L28
[mcp-start]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/doc/07_guide/app/mcp/startup_performance.md#L16-L58
[mcp-profile]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/doc/07_guide/app/mcp/startup_performance.md#L174-L203
[mcp-win]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/.mcp.json#L4-L17
[mcp-read]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/mcp/tool_table.spl#L482-L486
[mcp-search]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/mcp/tool_table.spl#L678-L682
[mcp-query]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/mcp/tool_table.spl#L523-L539
[manifest]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/lib/editor/extensions/manifest_sdn.spl#L1-L25
[ide-adapter]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/ide/plugin_manifest.spl#L1-L28
[spipe]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/app/spipe_mcp/main.spl#L1-L28
[caret-integration]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/plugins/llm_caret_messaging/integration.sdn
[interp-bench]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/scripts/check/check-interpreter-hash-memo-perf.shs
[plugin-plan]: https://chatgpt.com/library?file_id=libfile_fde3_f-edc6a1b261788191af9d05e0ab62a21d_d42b59d4f8f08191864ae013c9e4242e&account_id=personal
[cache-plan]: https://chatgpt.com/library?file_id=libfile_fde3_f-e261d3f487c081918ab9c9701f7d35af_d42b59d4f8f08191864ae013c9e4242e&account_id=personal
[cs-plan]: https://chatgpt.com/library?file_id=libfile_fde3_f-a43b1da75ff88191b28787c941051be6_d42b59d4f8f08191b28787c941051be6&account_id=personal
[anthropic]: https://www.anthropic.com/research/code-execution-with-mcp
[cloudflare]: https://developers.cloudflare.com/agents/model-context-protocol/guides/build-codemode-mcp-server/
[mcp-schema]: https://modelcontextprotocol.io/specification/2026-07-28/basic/index#ref-resolution
[mcp-changes]: https://modelcontextprotocol.io/specification/2026-07-28/changelog
[mcp-versions]: https://modelcontextprotocol.io/specification/2026-07-28/basic/versioning
[mcp-old-tools]: https://modelcontextprotocol.io/specification/2025-11-25/server/tools
[mcp-tools]: https://modelcontextprotocol.io/specification/2026-07-28/server/tools
[mcp-conf]: https://github.com/modelcontextprotocol/conformance
[lsp-spec]: https://microsoft.github.io/language-server-protocol/specifications/lsp/3.17/specification/
[cf-blog]: https://blog.cloudflare.com/code-mode-mcp/
[cf-server]: https://github.com/cloudflare/mcp/blob/616f5db42c1cb2eecf39d5d3abcbd20541346ca6/src/server.ts#L92-L168
[cf-modes]: https://github.com/cloudflare/mcp/blob/616f5db42c1cb2eecf39d5d3abcbd20541346ca6/src/mcp-handler.ts#L44-L62
[cf-modern]: https://github.com/cloudflare/mcp/blob/616f5db42c1cb2eecf39d5d3abcbd20541346ca6/tests/mcp-modern.test.ts#L72-L141
[cf-search]: https://github.com/cloudflare/mcp/blob/616f5db42c1cb2eecf39d5d3abcbd20541346ca6/src/forge-tools/search.ts#L20-L55
[cf-execute]: https://github.com/cloudflare/mcp/blob/616f5db42c1cb2eecf39d5d3abcbd20541346ca6/src/tools/execute.ts#L160-L241
[cf-launch]: https://github.com/cloudflare/mcp/blob/616f5db42c1cb2eecf39d5d3abcbd20541346ca6/src/tools/execute.ts#L262-L307
[cf-truncate]: https://github.com/cloudflare/mcp/blob/616f5db42c1cb2eecf39d5d3abcbd20541346ca6/src/truncate.ts#L8-L52
[cf-replay]: https://github.com/cloudflare/mcp/blob/616f5db42c1cb2eecf39d5d3abcbd20541346ca6/src/tools/execute.ts#L892-L949
[cf-sdk-bridge]: https://github.com/cloudflare/agents/blob/1e22659ab14a52762165c66f8b21deb13259fdd1/packages/codemode/src/mcp.ts#L122-L208
[cf-sdk-openapi]: https://github.com/cloudflare/agents/blob/1e22659ab14a52762165c66f8b21deb13259fdd1/packages/codemode/src/mcp.ts#L419-L549
[cf-sdk-executor]: https://github.com/cloudflare/agents/blob/1e22659ab14a52762165c66f8b21deb13259fdd1/packages/codemode/src/executor.ts#L603-L657
[simple-mcp-transport]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/lib/nogc_sync_mut/mcp_sdk/transport/transport.spl#L1-L42
[simple-mcp-state]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/lib/nogc_sync_mut/mcp_sdk/server/app.spl#L21-L35
[simple-mcp-dispatch]: https://github.com/ormastes/simple/blob/cc2c5d38520034e0fee7d4f773ace4c02a3cf185/src/lib/nogc_sync_mut/mcp_sdk/server/app.spl#L242-L308
[mcp-http]: https://modelcontextprotocol.io/specification/2026-07-28/basic/transports/streamable-http
[mcp-auth]: https://modelcontextprotocol.io/specification/2026-07-28/basic/authorization
[claude-client]: https://code.claude.com/docs/en/mcp
[kimi-client]: https://moonshotai.github.io/kimi-code/en/customization/mcp
[codex-client]: https://learn.chatgpt.com/docs/extend/mcp?surface=cli
[agy-client]: https://antigravity.google/docs/mcp/
