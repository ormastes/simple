# The interpreter has no `umask` (2026-12-23)

- **Status:** open
- **Severity:** P3
- **Where:** interpreter of the Rust seed (`bin/simple run` and `test`), `src/compiler_rust/compiler/src/interpreter_extern/`
- **Compiled programs:** not affected, `umask` is linked from the C library.

`src/lib/nogc_sync_mut/io/linux_agent_bootstrap_environment_v1.spl` declares
`extern fn umask(mask: u32) -> u32`. A program that calls it in the interpreter stops with

    semantic: unknown extern function: umask

So library code that creates a file for its owner only (such as the key of the
table of failed logins) cannot be tested by a spec on Linux.

## Reproduce

In ormastes/simple-os, once the SSH server has landed:
`test/01_unit/os/apps/sshd/account/sshd_event_session_spec.spl`, 15 of 16, red is
"keeps a locked address locked over a restart". Measured on 2026-12-23 with the seed
of sha256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`.

The case stays in the spec and stays red until this is repaired. Meanwhile the compiled
program `test/03_system/os/sshd_hardening/throttle_restart.shs` checks the same point.

## Repair

Register `umask` with the interpreter's file externs on unix, with the effect on the
real process and the previous mask as the result. A stand-in that changes nothing
would make such a spec pass without a private file, so it is not a repair.
Closed when the case above is green on the seed.
