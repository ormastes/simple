# Caret checked Kimi CLI process plans

Run `bin/simple test test/02_integration/app/caret_kimi_cli_alias_spec.spl --mode=interpreter` on Unix from the repository root.

The spec probes the fixture version and digest, builds checked plans for Kimi and its alias, and passes each exact argument vector to a fixture with a Claude process between them. Each process must answer the stdin probe with its own marker. Combining the alias agent with the first task must return exit code 3 and empty stdout.

This test covers planning and process arguments. Pane selection and scrollback require the workbench system spec.
