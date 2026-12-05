# Configured ponytail hook dispatch

[Executable prevention scenario](../../../../test/01_unit/scripts/ponytail_configured_hook_dispatch_prevention_spec.spl)

Read the ponytail SessionStart and UserPromptSubmit entries from the release
Claude settings. Both commands must source their scripts and have a
30-second timeout. Dispatch those exact commands with external programs
unavailable to each hook.

Startup must activate the level stored in a CRLF `ultra` file.
`do not stop ponytail yet` must preserve `ultra` without output.
`stop ponytail` must emit the off notice and persist `off`.

The direct shell fixture passed. The historical configured wrapper from
before `8fc58f31afd` tried to launch another `sh` and exited 127 under
the same constraint. SSpec execution and generated scenario evidence are
pending an admitted runner.
