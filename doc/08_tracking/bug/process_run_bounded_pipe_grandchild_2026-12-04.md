# process_run_bounded pipe grandchild hang -- NOT REPRODUCED (2026-12-04)

Status: not reproduced. No code change.

Hypothesis: a grandchild inheriting the stdout/stderr pipe keeps it open past
the timeout, so `process_run_bounded` blocks or never returns.

Tried (seed Rust runtime, timeout_ms=2000, binary = deployed seed bin/simple):
- `sh -c "sleep 60 & echo hi"` -> returned in 2002 ms, rc=-1, stdout "hi"
- `sh -c "sleep 60"` -> 2001 ms
- `sh -c "sleep 60 & exec sleep 60"` -> 2006 ms
- `sh -c "(setsid sleep 60 &); echo hi; sleep 60"` (escaped session) -> 2207 ms

Code review: Rust `env_process.rs` already calls `process_group(0)` on timeout
children (`configure_timeout_child_process_group`); C `runtime_process.c`
already `setpgid`s the child and `kill(-pid, ...)`s the group. The C runtime
was not executed here (no pure-Simple/native binary available).

Regression spec: test/01_unit/lib/nogc_sync_mut/io/process_run_bounded_grandchild_spec.spl
