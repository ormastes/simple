# windows_runtime_c_cmd_fallback_quoting_hides_compiler_error_2026-12-16

**Status:** OPEN (P2)

Observed on Windows 2026-12-16 with the natively built non-Stage-4 slim-core debug CLI built from release/1.0.0 source (phased-selfhost/p4-from-p3b/bin/simple-debug-nostage4.exe, sha256 1e25cb713a5ef0879fff1047c48e283c8dd83094eec3d6ee1f2ff76fc31e5b7f, version Simple v1.0.0-rc.1, passed the bootstrap Hello gate). _runtime_c_shell_invocation_v1 (runtime_c_compile_pool_v1.spl:30-36) builds cmd.exe /d /s /c with the whole line wrapped in quotes, each arg quoted via _shell_quote_cmd_v1 (:25) which escapes a double quote as backslash-quote. cmd received the whole line as one quoted token and printed: '\"C:/.../clang.exe -c ... 2>&1\"' is not recognized as an internal or external command, operable program or batch file. The outer quotes are added raw at :36; which layer turned them into backslash-quote (the argv encoding of process_spawn_session / process_spawn_async) is not verified. So when the direct spawn fails, the fallback did not run the compiler in this run and the real compiler error is lost; the pool reports only: (no compiler output; cc=... exited with code 1 - the compiler crashed or could not start). Related: windows_runtime_c_compile_spawn_fails_past_four_jobs_2026-12-16.

Shard: `db/windows_runtime_c_cmd_fallback_quoting_hides_compiler_error_2026-12-16.sdn`. Status: open.
