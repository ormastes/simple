# CSO-01: Server Configuration Discovery & Child Parity

Unit specification covering `REQ-CSO-01` (`server_config_load_v1` and `cs_orchestrator_v1`).

## Scenarios Verified

1. **Resolution Precedence**: Verifies exact fallback order (`explicit` -> `SIMPLE_SERVERS_CONFIG` -> inline `SIMPLE_SERVERS_SDN` without `HOME` -> `SIMPLE_HOST_CONFIG` / `host.sdn` overridden by `SIMPLE_HOST_SERVER_CONFIG` -> default `servers.sdn` -> built-in default).
2. **Fail-Closed Invalid Overrides & Windows Paths**: Rejects relative/malformed explicit paths and `SIMPLE_HOST_SERVER_CONFIG` overrides while keeping valid Windows drive-letter references working.
3. **Child Env Allowlist & Endpoint Parity**: Confirms `cs_orchestrator_child_env_for_v1` forwards `SIMPLE_HOST_SERVER_CONFIG`, `SIMPLE_ORCHESTRATOR_BINARY`, and `SIMPLE_ORCHESTRATOR_RUNTIME_DIR` without leaking unrelated host secrets (`AWS_SECRET_ACCESS_KEY`), yielding identical resolved controller endpoints in CS and child `caret-serve`.
4. **Actionable Missing-Binary Diagnostics**: Verifies spawn resolution reports searched paths and `SIMPLE_ORCHESTRATOR_BINARY` / `SIMPLE_BINARY` hints.
