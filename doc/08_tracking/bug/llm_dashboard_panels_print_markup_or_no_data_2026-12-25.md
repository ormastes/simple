# Panels of the LLM dashboard printed stored text as markup, or no data at all

Status: fixed in source, verification pending natively. Found 2026-12-25 by reading.

| Panel (`src/app/llm_dashboard/gui`) | Fault |
|---|---|
| agent tree, rooms, feed, status bar | model, tool, provider, agent and summary went into HTML unescaped or escaped as JSON |
| office map | the same, also in `title`; it stopped with the first agent, because a parameter with the alias type `AgentPos` did not accept an `AgentPosition` |
| environment, project statistics | names, paths, descriptions, commands and the build time unescaped |
| messages, tasks, cache | a `"""..."""` string does not interpolate, so the page showed `{entries}`, `{cards}`, `{agent_rows}` instead of data |
| tasks | stopped on a pending task: `_state_badge` had no arm for it |
| MCP | stopped with the first server: `McpStats` has no field `estimated_tokens` |
| terminal selectors (`terminal_panel.spl`, no importer in the tree) | session, window and command names through `innerHTML` |

Now every stored text goes through `common.web.html_escape`, after it is cut to
length. The task id is in `data-task-id`: escaping does not protect text inside an
`onclick`, because a browser decodes it before it runs the script. The selectors use
`new Option(...)`. The column "Est. Tokens" of the MCP table is gone: nothing collects
that number.

Test: `test/01_unit/app/llm_dashboard/gui/panel_stored_text_spec.spl`.

## Read, without a finding

The collectors (`diagnostics_jsonl`, `tooling_artifact`, `vllm_control`) and
`web_dashboard/server.spl` escape `& < > "`, enough for the element text and
double-quoted attributes in which they are used.

## Open

- The alias type in a parameter of an interpreted function (see the office map) is
  avoided here, not repaired.
- Not run natively, not looked at in a browser.
