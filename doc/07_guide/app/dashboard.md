# Dashboard CLI Guide

`simple dashboard` is a deprecated alias of `simple agents` (the LLM Agent
Dashboard). Both dispatch to `src/app/llm_dashboard/main.spl` through
`src/app/cli/_CliMain/args_and_os_commands.spl`.

For the `llm_dashboard` web login and Peer Base Pack bootstrap flow, including
`SIMPLE_LLM_DASHBOARD_ADMIN_USER`, `SIMPLE_LLM_DASHBOARD_ADMIN_PASSWORD`, and
`.build/llm_dashboard/auth` session storage, see
[llm_dashboard_web_login.md](llm/llm_dashboard_web_login.md).

---

## Quick Start

```bash
# Show available options
simple agents --help

# Print readiness and selected surface without launching a host
simple agents --status

# Launch the default terminal dashboard (or plain summary on non-TTY)
simple agents

# Launch the browser web dashboard on a custom port
simple agents --web --port 3600

# Launch the iOS-friendly web layout watching an activity directory
simple agents --ios --port 3600 --dir .agent/events
```

`simple dashboard` accepts the exact same options as `simple agents` and prints
a deprecation notice when invoked with `--help`, `-h`, or `help`.

---

## CLI Options (`simple agents` / `simple dashboard`)

Unknown options (for example `--mode=full` or `--sandbox`) are rejected before
startup with exit code `2` by `src/app/cli/llm_dashboard_options.spl`.

### Modes

| Option | Behavior |
| --- | --- |
| *(default)* | Runs the TUI (`--tui`) on an interactive TTY, or prints a plain summary otherwise |
| `--tui` | Render the terminal dashboard surface |
| `--gui`, `--web` | Start the browser web dashboard surface |
| `--ios` | Start the web dashboard with iOS-friendly layout defaults |

### Options

| Option | Description |
| --- | --- |
| `--port N`, `-p N` | Web/iOS surface port (default `3600`; space-separated value) |
| `--dir PATH` | Agent activity directory to watch (space-separated value) |
| `--status`, `status` | Print dashboard mode and readiness without launching a host |
| `--help`, `-h`, `help` | Print usage help |

### Shared Log Options

Supported by `std.cli.log_modes`:
`--human`, `--llm`, `--json`, `--stdout`, `--quiet`, `--verbose`, `--dots`,
`--count`, `--no-progress`, `--log-mode`, `--surface`, `--progress`.

---

## Web Dashboard

The authenticated web dashboard shell is the operator view for LLM diagnostics,
tooling artifacts, and vLLM control evidence.

- `view-diagnostics` renders LLM diagnostics JSONL readback with explicit
  absence text for missing session, event, and tool fields.
- `view-tooling` renders the `llm-tooling-artifacts-panel` from the same local
  source configured for context and Ponytail analysis. The panel reports
  `simple_context` status, `simple_ponytail` audit/simplification status, and
  source/target summaries without exposing internal absence markers.
- `/api/vllm/control` exposes dashboard-safe vLLM control planning. The route
  returns `llm_dashboard_vllm_control_panel` JSONL for authenticated requests,
  accepts query-style `action`, `base_model`, `endpoint`, `vllm_available`, and
  `gpu_available` values, and stays on the dashboard collector boundary instead
  of importing the live process/HTTP executor.
- The embedded vLLM control form posts to `/api/vllm/control` with `start`,
  `probe`, and related actions. Missing local vLLM/GPU resources produce
  explicit skipped evidence rather than live side effects. Runtime-control
  JSONL uses `live_evidence_status=not_live_evidence` for planned, skipped, and
  invalid-pid results; only a runtime-owner probe observation with running
  process, ready models status, and 2xx HTTP response may report
  `live_endpoint_observed`.

Verification:

```bash
release/x86_64-unknown-linux-gnu/simple test test/03_system/feature/app/web_dashboard/web_dashboard_diagnostics_panel_spec.spl --mode=interpreter --clean
release/x86_64-unknown-linux-gnu/simple test test/03_system/feature/app/web_dashboard/vllm_control_route_spec.spl --mode=interpreter --clean
```

---

## Standalone Project Metrics Table CLI (`src/app/dashboard/main.spl`)

`src/app/dashboard/main.spl` is a separate entrypoint that is **not** wired
behind `simple dashboard`. Run it directly with `simple run`:

```bash
simple run src/app/dashboard/main.spl --help
simple run src/app/dashboard/main.spl status
simple run src/app/dashboard/main.spl tables
simple run src/app/dashboard/main.spl status --json
```

Supported subcommands:

| Subcommand | Behavior |
| --- | --- |
| `status` | Summarize the 11 SDN tables under `doc/10_metrics/dashboard/tables/` |
| `tables` | List configured dashboard tables and their row counts |
| `serve` | Migration stub (`status=migrated target=simple-ide`) |
| `gui` | Migration stub (`status=migrated target=simple-ide`) |
| `agents` | Migration stub (`status=migrated target=simple-ide`) |
| `help`, `--help`, `-h` | Show usage text and shared log options |

Any other subcommand exits with code `1` (`Unknown command`). Historical metrics
subcommands (`collect`, `snapshot`, `trends`, `export`, `alert-add`,
`alert-list`, `alert-remove`, `check-alerts`, `compare`, `query`,
`notify-test`, and `config-*`) are not present in either `simple dashboard` or
`src/app/dashboard/main.spl`.

---

## Source Code

- **CLI alias and option validation**: `src/app/cli/_CliMain/args_and_os_commands.spl`, `src/app/cli/llm_dashboard_options.spl`
- **LLM Agent Dashboard (`simple agents` / `simple dashboard`)**: `src/app/llm_dashboard/main.spl`
- **Standalone metrics table CLI**: `src/app/dashboard/main.spl`
- **Metrics table data directory**: `doc/10_metrics/dashboard/tables/`
