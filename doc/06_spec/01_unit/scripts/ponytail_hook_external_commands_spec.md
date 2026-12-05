# Ponytail hook external command dependency

[Executable reproducer](../../../../test/01_unit/scripts/ponytail_hook_external_commands_spec.spl)

Create a temporary level file containing `lite`. Give each release hook an
empty PATH while keeping the launcher available by its absolute path.
Startup must emit the `lite` banner. An ordinary prompt must stay silent
and retain `lite`. Both must exit successfully with empty stderr.

With the same constraint, the historical scripts from before `132df66677e`
reported missing external commands despite exit 0. Startup emitted 351
stderr bytes and the ordinary prompt emitted 883. The current direct shell
fixture reproduced the expected successful result. SSpec execution and
generated scenario evidence are pending an admitted runner.
