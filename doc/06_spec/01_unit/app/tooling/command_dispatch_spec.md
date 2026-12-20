# Command Dispatch Specification

REQ-APP-TOOLING-001 covers the Simple CLI command table, optional executable
selection, argument forwarding, help routing and test paths. The executable
spec lives in [command_dispatch_spec.spl](../../../../../test/01_unit/app/tooling/command_dispatch_spec.spl).

## Running the spec

Run from the repository root so the relative app paths resolve. The provider
lookup fixture needs a writable temporary directory. It creates files with
candidate executable names and checks the selected paths without running them.

```sh
SIMPLE_LIB=src bin/simple test test/01_unit/app/tooling/command_dispatch_spec.spl --mode=interpreter
```

The suite has 35 active examples. The previous suite counted locally simulated
decisions as separate examples, including contradictory Rust fallback rules.
The current checks call production code. The flag matrix checks routing only.
Individual tools still validate their own arguments.

| Group | Examples | Expected behavior |
|---|---:|---|
| App files | 15 | The named source files exist and the missing-file control fails lookup. |
| Command registry | 5 | Every name appears once in sorted order with its canonical path. No entry requests a Rust override. The runner and daemon use different entries. Formatter and lint share a source entry. |
| Forwarding | 3 | The shared lint provider receives the verb once. Dedicated binaries receive the original tail. Empty values, duplicate values, Unicode, quotes and flag-like names survive. |
| Discovery | 2 | An explicit tool directory wins over the executable directory and PATH. Refusal messages name the package and include a source entry only when one exists. |
| Help | 2 | Bare lint-family commands request help. Bare test runs the suite. A help flag after a path selects help only for test. |
| Argument validation | 8 | The client and parser agree about positional targets. Worker counts and timeouts consume their values. The parser preserves target order and rejects unknown or retired options. |

## Diagnosing a failure

For a path mismatch, compare the projected entry in
`src/app/cli/dispatch/table.spl` with `src/app/cli/command_registry.spl`.
Check installed-tool names and forwarding in
`src/app/cli/optional_tool_dispatch_v1.spl`. For a target-count mismatch,
compare `client_flag_consumes_value` with the test argument parser before
changing either expectation. An incorrect count can make the client reject
a valid invocation or overlook a dropped target.

A mutation check can distinguish a real assertion from a simulation. In an
isolated checkout, remove the verb prefix from the shared lint provider or
make the client count the value of `--max-workers` as a path. The corresponding
example must fail. Keep these mutations out of the release branch.
