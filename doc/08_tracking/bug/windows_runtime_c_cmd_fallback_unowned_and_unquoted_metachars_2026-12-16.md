# Windows runtime-cc cmd.exe fallback: no tree ownership, unquoted metacharacters (P3, open)

Facts from review of PR #17726, `src/compiler/70.backend/backend/runtime_c_compile_pool_v1.spl`:

- (a) When `process_spawn_redirected` is refused (`:127-132`), the `cmd.exe` fallback returns `tree_owned=false`
  (`:140`, `:204`). On Windows it runs through `process_spawn_async` only: `process_kill_tree_support` and
  `process_spawn_session` both return Err there (`process_ops.spl:3728-3729`, `:3749-3750`). So the child has
  no Job-object process-tree ownership, and a kill reaches only the direct child (`:150-151`).
  Not verified: whether the fallback also bypasses the redirected admission guard and quarantine in
  `windows_redirected_process.spl`.
- (b) `_shell_quote_cmd_v1` (`:26-29`) quotes only empty, space or `"` args, so `& | ^ % ( )` stay unquoted.
  It escapes an embedded `"` as `\"`, which cmd does not honor.
- (c) The `/d` (AutoRun disable) switch was dropped because the 2-arg encoder branch (`cmd /S /c "payload"`,
  `:46`) cannot keep it.

(a) and (b) predate #17726. The fallback was already reached before #17726, but the compiler never ran
(`8354382cca8`); #17726 made the fallback functional.

Related: `windows_runtime_c_cmd_fallback_quoting_hides_compiler_error_2026-12-16` (P2, open) is a different
defect. Its `/d /s /c` citations are now stale, and #17726 appears to fix it.
