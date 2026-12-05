# Opening Simple files through the right tool
## SPipe skill enforcement, Caret runtime evidence, and the SDN CLI

**Decision proposal · 5 December 2026**  
**Baseline:** Simple `release/1.0.0` at [53e5d981c6ef](https://github.com/ormastes/simple/commit/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936) and standalone SPipe `main` at [42f85bda6789](https://github.com/ormastes/Spipe/commit/42f85bda67899a5fee6422b2430daede69231204). Commands marked **proposed** are implementation contracts. Two existing hook self-tests were run on Linux. Provider behavior below combines source inspection and vendor documentation. End-to-end enforcement remains to be qualified on each installed client.

## 1. Decision

Give a human and an agent the same entry point: **open this file and tell me what I can do with it**. For a tracked database, show tables and queries. For a source file, show symbols, references and diagnostics. For a Markdown document, show the outline and let the reader select a section. Caret should offer these actions on opening the file. An LLM should get a copyable one-shot CLI command or the equivalent structured MCP call.

Use three existing owners. **Simple** identifies formats and runs their readers. **SPipe** resolves required skills and mediates access for each main or child agent. **Caret** displays the resulting events. Put the rules in one shared policy and connect the existing provider hooks to it. The first delivery should follow a delegated TestDB lookup through all three components.

| Approach | What it can establish | Where to use it |
|---|---|---|
| Skill description or child prompt | The workflow was offered. Activation depends on the client and the task wording. | Teach the common interface and deliver short task-specific instructions. |
| Provider pre/post hooks | A participating tool call was intercepted, denied or observed. Coverage varies by tool and version. | Fast feedback in native Claude, Codex, Antigravity and Kimi sessions. |
| Managed workspace plus typed reader | The protected resource was accessible to this worker only through the declared interface. | Required routes where direct access must be prevented. |
| Reader result plus task completion check | A specified operation really ran on the assigned resource and revision. | Verify skill obligations and drive Caret status. |

This design enforces observable behavior. For a prose-only skill, delivery is the strongest defensible claim unless the skill defines a checkable outcome.

## 2. What the current code explains

| Finding on the pinned revisions | Design consequence |
|---|---|
| Simple registers Claude `PreToolUse` handlers for `Read`, `Grep`, `Bash` and `Agent\|Task`. The agent hook appends a context-management block, skips a prompt already containing its marker, and proceeds unchanged if prerequisites such as `jq` or the block file are absent. It can widen a Bash child to general-purpose. [Settings][settings] · [Agent hook][agent-hook] | Preserve useful context hints for advisory work. At managed spawn, resolve the actual skills, bind the child, and select a worker with the minimum necessary tools. Neither the text marker nor a widened role establishes delivery. |
| The current read hook suggests a generic context executor only for an unwindowed read over 200 lines by default. A small database or any offset/limit read escapes the hint. The script counts lines before emitting it. Its purpose is transcript size. [Read hook][read-hook] | Put role-aware routing before line-count logic. A three-line protected database follows the same rule as a large one. Keep size hints for ordinary files where useful. |
| SPipe already exposes `spipe_hook_event`, `spipe_hook_render` and `spipe_hook_rules`. Its v1 normalizer builds the event ID from client, event name and tool name. Two calls of the same kind can have identical IDs. It maps pre/post tools but has no explicit child-start/child-stop phase in that function. Kimi and Antigravity lack dedicated rule tables there. [Hook model][normalizer] · [MCP/CLI dispatch][spipe-mcp] | Extend the existing protocol with a typed v2 event and decision. Preserve v1 rendering for callers. A caller-submitted hook payload is diagnostic input and cannot mint a trusted receipt. |
| Standalone SPipe already resolves portable package locations and documents the distinction between common and private workspace state. Its bootstrap guide identifies shared authorized context export as an integration target. [Bootstrap guide][bootstrap] | Ship common policy discovery and the adapter protocol through SPipe. Keep Simple-specific file associations in the Simple workspace. Version the contract across both distributions. |
| `simple sdn`'s inspected source-mode entry point accepts recognized operations, checks arity and can print `status: planned` with exit 0. By contrast, the TestDB query implementation has a read-only open, bounded queries and domain errors. [SDN entry point][sdn-main] · [TestDB CLI][test-cli] | Qualify each CLI entry path with a known-value round trip. Build the first managed route on the real TestDB reader. A plan, a help screen or an exit code alone cannot satisfy a lookup. |
| The editor routes both `.spl` and `.shs` to Simple LSP. The LSP MCP code exposes named operations including symbols, definitions, references and diagnostics. The Markdown server handles document symbols, folding, definitions and code actions. [Editor configuration][editor] · [LSP MCP][lsp] · [Markdown handler][md] | Reuse those handlers and negotiate capabilities per language, operation and document version. The Claude hook scripts themselves illustrate why the dialect matters: several tracked `.shs` files start with `#!/bin/sh`. |
| Caret has a common session contract with a generation. Its pane adapter explicitly warns that a pane child can differ from a manager-owned child. Its Claude UI can also display “Skills restored”. [Session contract][session] · [Pane source][pane] · [Restored skills][restored] | Bind a receipt to the provider child and generation. Reconnect and restored-context events remain visible without counting as fresh execution. |

**Checks performed.** I ran the release versions of the read-hint and agent-routing self-tests with their helper and prompt block. Both passed. The read test exercised hint versus silent cases. The spawn test exercised two prompt modifications and three silent cases. These tests verify the existing hook scripts, not installation in a live provider session.

## 3. Which Simple files need which reader?

At the pinned commit I traversed the Git trees and counted **154,750 regular tracked file entries**, excluding 66 symlinks and 3 gitlinks. Counts include fixtures, vendored files and checked-in outputs. Suffix counts use the final case-sensitive suffix, so a notebook ending in `.snb.sdn` belongs to the `.sdn` count. There were **zero regular files with the literal suffix `.ext`**.

| Final suffix | Files | Final suffix | Files |
|---|---:|---|---:|
| `.spl` | 51,122 | `.md` | 40,568 |
| `.shs` | 3,856 | `.sdn` | 2,404 |
| `.csm` | 1,092 | `.lean` | 150 |
| `.vhd` | 72 | `.cmm` | 55 |
| `.feature` | 17 | `.tla` | 7 |
| `.simple-theme` | 6 | `.t32` | 5 |
| `.simple` | 5 | `.sui` | 3 |
| `.sdnstream` | 1 | `.spipe` | 1 |

These counts prioritize the default routes. A rare format can still need a dedicated reader. Conversely, the UI recognizes `.sscript` even though the snapshot has no tracked file with that suffix.

### First release and extensions that need separate treatment

| File or role found in Simple | First useful view | Reader and scope |
|---|---|---|
| `*.spl`, including `*_spec.spl` | Symbol outline, definition, references, callers and bounded excerpt. SSpec adds scenarios and linked evidence. | Simple LSP/MCP. For SSpec, add scenario navigation and open TestDB on demand. Opening a spec does not run its tests. |
| `*.shs` | Identify dialect, show commands/functions, diagnostics and ranges. | Simple LSP where the operation is supported. If the shebang selects POSIX shell, use shell-aware static inspection. Preserve the original dialect and line mapping. Never run the script to open it. |
| `*.simple`, `*.sscript` | Script dialect, outline and diagnostics. | The UI recognizes these suffixes. Enable semantic operations after a capability test for each one. [UI dispatcher][ui] |
| `*.md`, including `SKILL.md` and generated spec manuals | Heading tree, selected section, links and related diagnostics. | Markdown LSP. For a skill, also show canonical skill ID and revision. For generated docs, show the generating spec when trace metadata exists. |
| Ordinary `*.sdn`, e.g. `targets.sdn` | Top-level keys, value types, table names, schema and selected value. | Full SDN parser with limits. Select the schema by owner where available. [Root inventory][root-index] · [SDN limits][sdn-limits] |
| Registered TestDB, BugDB and feature tracking SDNs | Case/attempt, defect or feature first. Include available tables and schema. | Resolve the registered domain store. Use TestDB's existing query for case semantics. Qualify BugDB and feature operations separately. Preserve seal and snapshot rules. [DB attributes][attributes] · [TestDB usage][test-skill] |
| `*.csm` SDN seal sidecars | Associated SDN path, expected digest/algorithm, applicable seal policy and verification status. | A valid seal sidecar can be empty. Use the existing seal judge to distinguish OK, corrupt, missing, legacy and competing seals. Opening a sidecar never reseals the store. [Seal contract][seals] |
| `*.spipe`, `*.feature` | Feature, scenario or spec outline with source locations. | A tracked `.spipe` file uses Simple-like feature/spec syntax. A tracked `.feature` fixture uses Gherkin. Detect the dialect and keep discovery separate from execution. [SPipe specimen][spipespec] · [Feature fixture][bdd] |
| `*.saml` | Declared LLM functions, types, evidence and diagnostics. | Reuse `saml_analyze` and the IDE parser/analysis. The repository guide documents a launcher limitation for `bin/simple saml`; advertise the callable adapter. [SAML guide][saml] · [IDE analyzer][saml-ide] |
| `*.sdnstream` | Event schema, sequence and a bounded page, with an optional follow action. | Record-stream reader. Expose an incomplete trailing record as pending while following an active writer. A fixture actually contains start and finish records. [Stream fixture][stream] |
| `*.snb.sdn`, `*.ui.sdn` | Notebook cells by kind and index, or widget tree with properties and bindings. | Longest compound suffix and validated schema win over generic SDN. Return cells and nodes statically. Kernel launch and UI preview are separate commands. [Notebook codec][notebook] · [UI dispatcher][ui] |
| `*.sui`, `*.simple-theme` | Template regions and embedded languages, or CSS selectors and theme tokens. | Use the web-template frontend and a CSS-aware reader respectively. A real SUI example mixes server/client/template concerns. Opening it must not build or serve the app. [SUI example][sui] · [Theme example][theme] |
| `*.cmm`, `*.t32` | PRACTICE script symbols and ranges, or TRACE32 configuration entries. | Resolve the CMM/T32 tool integration. Probe parser availability. Inspecting debugger input must leave the debugger disconnected. [TRACE32 examples][t32] |
| `*.lean`, `*.tla` and associated model `*.cfg`, `*.vhd` | Theorems/assumptions, model invariants/config or HDL entities/ports. | Offer static structure through registered formal/HDL providers. Run Lean, TLC or simulation only as a requested check. Use the owning model to interpret `.cfg`. [TLA models][tla] · [Embedded examples][embedded] |
| `rules.sdl`, `*.byl` | List policy gates or named configuration lanes with links to their sources. | Use owner-specific readers. Opening the rule registry must not execute the commands it stores. [Rule registry][rules] · [BYL example][byl] |
| `*.smf`, `*.swbc`, native objects/archives, `*.sqlite` | Format/version, then sections, symbols, cache metadata or database schema as applicable. | Identify using header and owner. Use a static inspector or a read-only SQLite adapter for genuine SQLite. Opening an SMF as an inspector must never fall through to the CLI's program-execution dispatch. [Simple CLI][simple-cli] · [Binary and DB fixtures][fixtures] |
| `*.sdn.fixture`, `*.shs.sig`, `*.spl.t`, unknown or extensionless files | Fixture/sidecar identity, associated owner and safe preview options. | Treat outer suffix and path as meaningful. The inspected root-level source examples under `src/` ending in `.spl.t` are zero-byte blobs. A filename containing `.spl` is insufficient evidence of source code. Preserve fixture bytes. [Attributes][attributes] · [Source tree][src-tree] |

An embedded `ext` DSL block is a region inside a source document. Route the containing file to Simple first. Delegate a region and its source map to the domain plugin only when that plugin declares the requested capability. Keep the generic extension registry open to future file types. A literal filename suffix `.ext` must earn its own binding through an owner declaration or verified file signature.

### Resolution rules

1. Check workspace authorization and the requested snapshot. Resolve symlinks, aliases and platform path identity within this scope. A virtual document or unsaved editor buffer gets its own version.
2. Match a registered store or owner role first, then a compound suffix, then an ordinary suffix. Use bounded header/schema probes to disambiguate formats and script dialects. A copied or renamed protected store retains its access class in a managed workspace.
3. Return a short descriptor: kind, dialect, selected reader, producer/owner, supported operations, access mode, version, and an `explain` reason. Each reader declares its supported verbs, versions and resource limits.
4. For an ambiguous file, return candidate readers and safe metadata. For authorized ordinary text, allow a bounded text view. For a corrupt protected DB, return the parser error with offset and a repair-oriented diagnostic. Never silently downgrade a protected file to generic text.
5. Keep the registry in versioned SDN. Admit rules using repository tests for collisions, fixture examples, compound suffix precedence and minimum reader versions. Cache rules per policy digest. Use the Git tree or SCV change set to update the inventory. Keep scanning out of user builds and per-open hooks.

## 4. A CLI an LLM already knows how to use

**Proposed front door:** `simple inspect FILE` works on every registered type. It shows the kind, a short outline and the next commands. `simple sdn` supplies SDN-specific verbs and an interactive shell. Every interactive action has a one-shot equivalent usable without a TTY. Agents receive machine-readable structured results, and humans get a table by default.

| Intent | Proposed one-shot CLI | Interactive SDN equivalent |
|---|---|---|
| Discover content and supported operations | `simple inspect targets.sdn --format json` | `.info`, `.help` |
| List names before guessing the schema | `simple sdn tables FILE --format json` | `.tables` |
| Inspect a table | `simple sdn schema FILE TABLE` | `.schema TABLE` |
| Inspect a map or list | `simple sdn keys FILE`, `simple sdn get FILE '.build.targets[0]'` | `.keys`, `.get .build.targets[0]` |
| Select database rows | `simple sdn rows FILE TABLE --eq state failed --columns id,state --limit 20 --format json` | `.rows TABLE --eq state failed --columns id,state --limit 20` |
| Continue a stable query | `simple sdn next FILE --cursor TOKEN --format json` | `.next` |
| Change display or leave | `--format table\|json\|jsonl\|sdn` | `.mode json`, `.quit` |

`FILE`, `TABLE` and the example field names above are placeholders. `simple sdn shell FILE` opens read-only. `.tables` and `.schema` borrow SQLite conventions. The path form borrows a small jq-like subset: field names, array offsets and quoted keys. Document escaping and missing-key versus explicit null. Use the native SDN parser from byte one. Scope SQL compatibility separately: a later optional read-only SELECT subset can translate to the same query plan if demand justifies it. The first release needs neither SQL parsing nor conversion of SDN into SQLite. [SQLite CLI][sqlite] · [jq manual][jq]

**Worked example using a real table.** The release tree contains the table `seal_policy |glob, algo|`. Its declared row for `doc/08_tracking/test/test_db.sdn` uses `xxh3`. The following proposed commands therefore have a small, reproducible acceptance oracle. [Policy data][sealpolicy]

```sh
simple sdn tables config/check/sdn_seal_policy.sdn
simple sdn schema config/check/sdn_seal_policy.sdn seal_policy
simple sdn rows config/check/sdn_seal_policy.sdn seal_policy \
  --eq glob doc/08_tracking/test/test_db.sdn --columns algo --format json
```

The three results must include `seal_policy`, the columns `glob` and `algo` in declaration order, and exactly one projected row with `algo = xxh3`, respectively. Inspection checks the table data, while a separate seal-verification action checks a store's bytes against its seal.

**An existing command to adopt immediately**, with a placeholder for the case actually selected:

```sh
bin/simple test query 'path/to/spec.spl::case name' --limit 20 --format table
```

The TestDB adapter should retain the distinction between an observed failure, an incomplete attempt, an unknown outcome and a successful search with zero matches. Its existing CLI distinguishes no rows with exit 1. The general reader translates that documented outcome to a completed, empty result while preserving the original exit status. It separately reports missing/unreadable stores. [TestDB query contract][test-skill]

**One result contract across CLI, MCP and Caret.** A proposed MCP call such as `file_inspect(path, operation, arguments, snapshot?, cursor?)` delegates to the same implementation as the CLI. A completed rows response can look like this:

```json
{
  "status": "completed", "kind": "sdn.table", "operation": "rows",
  "snapshot": "snap-18", "columns": ["id", "state"],
  "rows": [], "returned": 0, "truncated": false,
  "next_cursor": null, "receipt_id": "op-91"
}
```

Return distinct `unsupported`, `invalid_query`, `stale_snapshot`, `denied`, `corrupt`, `unavailable` and `planned_only` outcomes. Proposed one-shot commands use exit 0 for completed operations including empty pages and documented nonzero codes for errors. Print structured data to stdout and diagnostics to stderr. A JSONL stream ends with a control record for completeness and cursor. Bind the cursor to the caller scope, store revision, normalized query and sort order. Supply a deterministic tie-break for duplicate sort keys. A new revision invalidates the old cursor or permits continuing the pinned snapshot if the store supports retention. Carry parser byte/record limits and disclose any truncated result.

**Editing.** For source and Markdown, request a version-bound excerpt, preview the patch or LSP workspace edit, apply it to the same buffer version, then read diagnostics for that version. For ordinary SDN, propose a typed set/patch and validate against its schema before atomic replacement. For a registered DB, use its owning mutation API with expected revision and validation, locks or transactions, and the owner's sealing rules. A query session is read-only. If the owner supplies no write operation, explain the supported actions. Preserve byte-exact fixtures, generated views and signed artifacts under their own owner workflows.

## 5. What to change in SPipe and the provider hooks

Keep portable policy in SPipe. A Simple-owned registry maps file roles to readers and skill IDs. A small adapter translates a provider event to the common request and converts the decision back to that provider's documented wire format. The trusted reader opens the file. Only that reader issues a completed-operation receipt.

```mermaid
flowchart TD
  A["Main or child requests a file"] --> B["SPipe resolves skill and file policy"]
  B --> C{"Access decision"}
  C -->|Managed route| D["Simple reader or LSP"]
  C -->|Direct operation denied| E["Return the exact supported command"]
  C -->|Ordinary file| F["Permitted bounded view"]
  D --> G["Versioned result and receipt"]
  E --> H["Caret timeline"]
  F --> H
  G --> H
```

### Hook lifecycle and ownership

| Boundary | Decision or evidence |
|---|---|
| Session start, resume, or context compaction | Resolve the approved common revision, workspace registry, stage and provider capability profile. Record supplied skill revision and delivery mechanism. Replay current assignments after compaction if necessary. Keep restored delivery distinct from a new invocation. |
| Before any delegated launch | Generate a child assignment with parent ID, task/module, stage, policy digest and required skill revisions. The orchestrator binds it to a provider child ID or a managed worker session. Require an acknowledged bind before granting access to protected resources. Re-evaluate at every nested launch. |
| Before read, search, edit or plugin access | Resolve the resource and intent at first relevant access even if the parent never mentioned the file. A raw call on a required route gets a short explanation and an immediately usable replacement. If a provider can safely rewrite only arguments of the same tool, use denial plus replacement for a change of tool. |
| During the operation | The reader fetches a pinned DB snapshot or current document version. It enforces caller scope, bounds, schema and expected revision. Internal reader I/O uses an operation-scoped service capability to avoid recursive hook invocation. Ordinary agents cannot acquire that capability. |
| Tool success, failure, child exit or disconnect | Store the authoritative result and correlate optional provider post-hook observations. A transport success can carry a tool error. Missing post or child lifecycle data means unknown coverage. On restart allocate a new attempt/generation and preserve the previous timeline. |
| Completion | Validate the obligation against operation, file identity, snapshot, agent attempt and result semantics. A task asking whether any failures exist can be satisfied by a complete, empty query. A task asking for a specific failure needs the matching row or an explicit unresolved outcome. |

**Suggested policy entry, illustrative SDN.** Keep skill selection independent of the provider's display name and avoid loading every skill into every agent.

```sdn
testdb_case_lookup:
    file_role: testdb
    intent: inspect_case
    skill: testdb-readonly-query
    reader: testdb
    required_operation: query_case_attempts
    access: managed
    on_reader_unavailable: explain_and_block
```

Match a task-stage rule at launch and a file-role rule at access. Record exactly which rule matched. Optional skills remain discoverable. When two applicable required rules conflict, report the conflicting IDs and stop that operation. A changed module or worktree triggers re-resolution. A child may have a narrower authority scope than its parent. Resolve the required policy within that scope before loading private instructions.

### Provider adapters

| Provider | Native integration to use | Qualification before enabling managed status |
|---|---|---|
| Claude Code | Extend the existing project `Agent\|Task` and `Read` integrations. Use native subagent skill preload where supported, child lifecycle hooks and post-tool observations. | Verify clean launch, custom child, native delegation, and nested delegation. Check the child can reach the broker with its own identity. Preserve existing unrelated hook decisions. [Hooks][claude] · [Subagents][claude-sub] |
| Codex | Adapt documented `SessionStart`, `SubagentStart/Stop` and `PreToolUse/PostToolUse`; include MCP, patch and shell operations exposed by the installed surface. Use explicit skill invocation or managed delivery. | Exercise long-lived exec and later stdin, actual tool aliases, child IDs and specialized paths. The docs explicitly describe gaps in tool-hook coverage. Check broker isolation independently. [Hooks][codex] · [Skills][codex-skills] |
| Antigravity (`agy`) | Use its declared pre-tool `decision` and `reason` contract. Bind the conversation and tool-call identities available in the chosen CLI/IDE/SDK. | Probe child attribution separately. A conversation ID alone is insufficient when concurrent children share it. Use a managed launch where native child identity cannot be observed. Keep this adapter distinct from Gemini CLI. [Hooks][agy] · [Skills][agy-skills] |
| Kimi Code | Map session and subagent start/stop, pre/post tools and documented denial feedback. It supports explicit skill invocation and model-selected discovery. | Test child correlation when the native event supplies an agent name, concurrency of identically named children, and timeout behavior. Kimi documents fail-open hook timeouts. A timed-out hook cannot grant access to protected bytes. [Hooks][kimi] · [Skills][kimi-skills] |

Add a **proposed** `spipe doctor skills --provider PROVIDER --exercise-child`. Run a harmless fixture with a known cell in a fresh main and child. Report discovery path and revision, explicit delivery, observed child identity, directly exercised deny behavior, actual reader result and event replay. Report adapter version, operating system and execution surface. A hook listed in configuration proves installation only. Invalidate cached qualification on relevant client, policy or sandbox changes.

### Where enforcement actually lives

Use three visible modes: **managed** when the qualified worker has only mediated access to the protected resource, **hook-guided** when the client can intercept known calls but also has independent filesystem access, and **observe-only** when reliable interception is unavailable. Classify by operation and workspace. A provider can support managed TestDB access while offering only observed Markdown navigation.

For a managed worker, keep the protected backing store outside the agent-readable namespace. Expose a scoped IPC/MCP connection or a virtual workspace projection. Route direct reader APIs, search, editor buffers and patches through the same policy. Unrestricted shell, generic code executors, a second filesystem MCP server, repository history, an independent checkout or a mounted copy can expose equivalent bytes. Qualify the actual workspace and accessible copies before claiming exclusivity. If general editing needs a full checkout, an enforceable alternative is to run the protected lookup as a separately managed worker and declare the broader editing session hook-guided. Avoid shell-command pattern lists as the trust boundary.

A raw diagnostic view is sometimes the task itself, e.g. locating a malformed byte sequence or repairing a parser fixture. Make it an explicit, bounded operation with file/snapshot, range, reason and expiry. It receives a diagnostic-access record and does not satisfy a semantic-query obligation. Likewise, a normal editor may need exact source lines. A range returned by the source reader plus the correct document version is the supported edit path. For established clients with read-before-edit rules, qualify that workflow or expose the broker's versioned edit API before turning on strict routing.

## 6. Caret runtime view and debugging

Add **Skills & file tools** to the selected agent's existing inspector. Show the same projection in TUI, GUI and a proposed `spipe status skills --run RUN --tree` CLI. Group by main/child, then attempt, module and skill. Keep assignment, delivery, observed invocation and verified operation as separate fields. Attach a selected file or symbol to the existing Caret traceability view with the task/feature/SSpec IDs when present. A skill-use receipt describes process evidence; the SSpec and TestDB remain authoritative for the acceptance result.

**Example live run, illustrative.**

| Agent and module | Skill | Delivery | Latest evidence | Access |
|---|---|---|---|---|
| Main · Claude · verify | verify | Preloaded | Awaiting acceptance check | Hook-guided |
| ↳ Codex · TestDB | testdb-readonly-query | Bound to child attempt 2 | Verified · query returned 3 attempts at snapshot 18 | Managed |
| ↳ Kimi · build scripts | script navigation | Delivered | Blocked · selected SHS dialect lacks references | Hook-guided |
| ↳ agy · docs | Markdown navigation | Unknown | Child identity unavailable | Observe-only |

Report **four required assignments, one verified, one delivered pending evidence, one blocked and one unknown** for this example. Coverage is verified required obligations divided by required obligations for the selected scope. Display unknowns in the denominator. Report tool reliability and duplicate calls separately. Keep superseded attempts available in history and explicitly label whether a summary covers current attempts or all attempts.

For each event retain timestamp, per-emitter sequence, run ID, parent and child IDs, generation, provider/version, stage/module, skill revision, policy rule and digest, tool/operation, file or symbol ID, snapshot, decision/result code, latency and source of evidence. Generate a unique invocation ID at dispatch. Use a separate stable idempotency key for redelivery. A provider retry is a distinct attempt linked to the original. Store an append-only journal with a bounded, scoped retention policy and a rebuildable status index. The broker must authenticate agent and workspace from the transport. Neither an agent-authored log nor a caller-supplied ID can elevate an observation to verified.

**Debug path.** Select a blocked status → inspect the policy match → inspect the requested operation and provider coverage → copy the valid command or open the correct Caret tab → compare the new receipt. Distinguish missing skill, missing tools, wrong common revision, unbound child, stale buffer, planned-only implementation, hook timeout, denied raw access, and reader error. Keep full prompts, source and query row contents out of the default log. Link to a separately authorized result when the user opens details.

## 7. Implementation order and release gates

| Delivery | Work and owning component | Acceptance gate |
|---|---|---|
| 1. Baseline and TestDB pilot | In Simple, adapt the read-only case query. In SPipe, version the hook event, bind main/child and expose a protected lookup. In Caret, add one read-only timeline row and summary. | One main delegates a real lookup. The child gets the correct skill and result. An attempted raw read gives the one-shot command. The UI attributes evidence to the child only. |
| 2. Full SDN reader | Add `inspect`, `tables`, `schema`, `keys/get`, bounded `rows/next`, CLI shell and the matching MCP operations. Connect existing domain owners. | CLI, MCP and Caret return the same typed values and snapshot. Known-value, empty, sealed, corrupt, missing and stale-cursor cases pass on each shipped binary/launcher. |
| 3. Editor and compound types | Reuse LSP connections by workspace and dialect. Add versioned excerpt/edit, Markdown outline, SHS dialect selection, SSpec navigation, notebook and UI subviews. | Dirty buffers, multi-byte locations and compound suffixes resolve correctly. Opening scripts, notebooks, models and UI descriptions has no execution side effect. |
| 4. Provider qualification | Retain native prompts in hook-guided mode. Exercise each supported OS/client surface with the same child fixture. Add broker-only workers for required workflows. | Publish a versioned capability matrix. Unsupported combinations report a specific limitation. No provider gets a blanket managed badge. |
| 5. Expand registry and editors | Register domain readers incrementally. Add new types only with a fixture, owner and operation test. Implement mutation through individual domain owners. | Reconnect and resume preserve history. Unknown extensions keep a usable open path. Patch conflicts return cleanly and invalid updates leave prior state intact. |

**SSpec scenarios to add** (scenario names describe proposed coverage; allocate official IDs through the project's existing traceability process).

| Scenario | Expected observable result |
|---|---|
| Child asks “which test attempt failed?” without naming a skill | File role resolves the required skill. A completed query matches the selected case and child attempt. Parent gets no duplicate credit. |
| Two same-provider children use the same tool simultaneously | Different invocation IDs, correct parent/child/module in both timelines. Replayed delivery of one event does not increment coverage. |
| Protected database is short, read is windowed or alias has a different suffix | All managed accesses resolve to the same protected identity. Denial identifies the supported operation. No bytes escape via alternate authorized tool surfaces in the qualification fixture. |
| Child process or provider hook exits or times out | Managed store stays private. Caret records unavailable/unknown. Resumed child gets a new attempt and needs appropriate fresh evidence. |
| Planned-only handler returns exit 0, or agent reports manual compliance | Neither satisfies the operation. Legitimate empty results remain distinguishable from failures. |
| Source has unsaved edits and non-ASCII identifiers | LSP and excerpt refer to the same document version and negotiated position encoding. An edit based on an old range is rejected with a refreshed range. |
| SDN changes halfway through pagination or between preview and mutation | A pinned cursor continues consistently or returns stale. No rows from mixed snapshots. Wrong expected revision cannot partially apply. |
| `.snb.sdn`, `.ui.sdn`, POSIX `.shs`, `.sdn.fixture`, binary named `.sdn`, and unknown text are opened | Each returns the correct reader, a scoped diagnostic, or a bounded fallback. No execution, database creation, reseal or migration on open. |
| Caret detaches then reconnects; events arrive twice or out of order | Replay reconstructs the same summary. Coverage gaps remain visible until filled. No pane-only attribution. |

**Performance gates to measure.** Start with targets of p95 ≤5 ms for warm in-process policy resolution, ≤25 ms additional warm local broker/IPC overhead excluding reader work, and ≤250 ms from receipt to visible local Caret update. These are engineering targets, not measurements. Benchmark on Linux, macOS and Windows, including native hook-process startup as a separate end-to-end figure. Measure cold LSP start, warm symbol lookup, paged SDN peak memory, log throughput and serialized result size. Cap rows/bytes returned, index by store revision, batch journal writes without losing completion durability, and avoid source walks or full-file line counts for policy decisions. A normal compile outside an agent session should make zero new calls to SPipe or the reader registry.

**Rollout decision.** Start the TestDB pilot in a managed child and leave other resources in their measured modes. Promote each additional route when its reader returns actual values, its edit path is workable where relevant, and the child isolation test passes. This gives users a familiar command immediately and gives Caret a defensible answer to “which agent used this skill here?”

[settings]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/.claude/settings.json
[agent-hook]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/.claude/hooks/agent_routing.shs
[read-hook]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/.claude/hooks/read_analysis_hint.shs
[normalizer]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/lib/nogc_sync_mut/spipe/hook_event.spl
[spipe-mcp]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/app/spipe_mcp/main.spl
[sdn-main]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/app/sdn/main.spl
[test-cli]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/app/test_runner_new/test_query_cli.spl
[editor]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/lib/editor/services/simple_lsp_config.spl
[lsp]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/app/simple_lsp_mcp/tools.spl
[md]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/app/md_lsp/md_lsp_handler.spl
[session]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/app/llm_caret/workbench/session_contract.spl
[pane]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/app/llm_caret/workbench/pane_source.spl
[restored]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/app/llm_caret/claude_full/components/messages/AttachmentMessage.spl
[ui]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/app/ui/main.spl
[root-index]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/FILE.md
[sdn-limits]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/lib/common/sdn/strict_types_v1.spl
[attributes]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/.gitattributes
[test-skill]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/doc/00_llm_process/feature_expert/testdb_readonly_query/skill.md
[stream]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/test/fixtures/scenario_quality_evidence/baseline/legacy_case_events.sdnstream
[notebook]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/lib/nogc_sync_mut/notebook/snb_sdn.spl
[sui]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/compiler_rust/lib/std/examples/browser/todo_app.sui
[theme]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/config/themes/aetheric.simple-theme
[t32]: https://github.com/ormastes/simple/tree/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/examples/10_tooling/trace32_tools/config
[tla]: https://github.com/ormastes/simple/tree/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/spec/tla
[embedded]: https://github.com/ormastes/simple/tree/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/examples/09_embedded
[rules]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/rules.sdl
[byl]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/verification/riscv_product/riscv_product.byl
[simple-cli]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/app/cli/main.spl
[fixtures]: https://github.com/ormastes/simple/tree/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/test/fixtures
[src-tree]: https://github.com/ormastes/simple/tree/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src
[seals]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/doc/00_llm_process/feature_expert/sdn_csm_seals/skill.md
[sealpolicy]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/config/check/sdn_seal_policy.sdn
[spipespec]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/compiler/60.mir_opt/optimization_passes.spipe
[bdd]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/test/fixtures/feature_requests/nvfs/raw_send.feature
[saml]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/doc/07_guide/infra/llm/saml_guide.md
[saml-ide]: https://github.com/ormastes/simple/blob/53e5d981c6ef5eefdfec309f8e6e1ac6116e1936/src/app/ide/saml_analysis.spl
[bootstrap]: https://github.com/ormastes/Spipe/blob/42f85bda67899a5fee6422b2430daede69231204/docs/PLUGIN_AGENT_BOOTSTRAP.md
[sqlite]: https://www.sqlite.org/cli.html
[jq]: https://jqlang.org/manual/
[claude]: https://code.claude.com/docs/en/hooks
[claude-sub]: https://code.claude.com/docs/en/sub-agents
[codex]: https://developers.openai.com/codex/hooks/
[codex-skills]: https://developers.openai.com/codex/skills/
[agy]: https://antigravity.google/docs/hooks/
[agy-skills]: https://antigravity.google/docs/skills/
[kimi]: https://moonshotai.github.io/kimi-cli/en/customization/hooks.html
[kimi-skills]: https://moonshotai.github.io/kimi-cli/en/customization/skills.html
