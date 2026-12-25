# On Windows, one `host_os()` depends on the `OS` environment variable

Status: OPEN. Found 2026-12-25 while qualifying a Windows SDK package.

`host_os()` in `src/lib/nogc_async_mut/io/env_ops.spl` answers `windows` only when the
environment has `OS=Windows_NT`. Otherwise it runs `uname -s` through `/bin/sh` and
falls back to `linux`. `host_os()` in `src/lib/nogc_sync_mut/rt_path_prims.spl` asks the
runtime and does not depend on the environment, so the two can disagree.

Measured with the rc.84 Windows compiler under `env -i` plus a fixed list of variables:

| `OS` in the environment | Native build of a small program |
|---|---|
| `Windows_NT` | works, and prints the codegen pool line |
| unset | works, but without the codegen pool line |

The portable runner of tools-rc.82 refused its roots ("crosses a reparse directory") with
the variable set and got past that check without it. So a stripped environment changes
which safety checks run.

A normal Windows session always has the variable. A caller that builds its own
environment, such as gate 3 of `scripts/release/qualify-sdk-install.shs`, must pass it;
that gate now does.

**Proposed fix (not started):** make the `env_ops` version use the runtime answer too, and
check every caller that branches on it.
