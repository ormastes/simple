# P4 interpreter: orchestrator/container row specs stop on interpreter runtime errors (final6)

- **Date:** 2026-12-01
- **Status:** open. One cause is measured (`secure_temp_dir` fails, the self-hosted interpreter binds no `rt_secure_temp_dir_*`). The other four errors are not triaged.
- **Area:** self-hosted HIR interpreter (`src/compiler/70.backend/backend/interpreter_*.spl`) running release specs
- **Seen in:** P4 diagnostic `final6` (hand-packaged by the Rust seed interpreter; backports #13146/#13194/#13235/#13266/#13323/#13333/#13339 as `@workaround`), exe sha256 `ca27041c…7f84`, `libsimple-std.so` `bcb6249da871…`, `libsimple-compiler.so` `23b3e8bbe04a…`.
- **Follows:** TODO 510 (`p4_test_runner_rejects_green_spec_no_summary_2026-12-01.md`). With the MC/DC manifest fix these specs now get past HIR and into their examples, which is where these errors appear.

The interpreter is P3a-compiled from the frozen hand tree (`be698e8279c` plus
backports). The spec and library source it interprets is a `release/1.0.0`
worktree at `f538ac35fd5`. So an error here can be an interpreter gap already
fixed on release but not in the frozen tree; that is checked only where stated.

## Errors

Each was reproduced with `P4 run <spec>` from the release worktree, with
`SIMPLE_MCDC_MODE=on`, under `systemd-run --user --scope -p MemoryMax=24G -p MemorySwapMax=0`.
Under `P4 test` the same children end in `Process exited with code 1` with no
captured output, except `pipeline_runner_spec`, whose first two examples
print.

| Spec | Last line of `P4 run` | Before it |
|---|---|---|
| `test/02_integration/app/ci/pipeline_runner_spec.spl` | `Interpret error in test.02_integration.app.ci.pipeline_runner_spec: invalid operands for <` | example 1 `ok`; example 2 `FAILED: Expected 0 to be greater than 0; Expected true, got false` (`secure_temp_dir` returned `Err`, see below) |
| `test/01_unit/lib/nogc_async_mut/container/providers/linux/oci_runtime_v1_spec.spl` | `Interpret error in test.01_unit…oci_runtime_v1_spec: no such field: mounts` | the `describe` header only |
| `test/02_integration/lib/container/oci_restart_recover_live_spec.spl` | `Interpret error in test.02_integration.lib.container.oci_restart_recover_live_spec: indexing requires an array` | no example; no container was created (`podman ps -a` empty after) |
| `test/03_system/app/orchestrator/feature/caret_controller_cli_acceptance_spec.spl` | `Interpret error in test.03_system…caret_controller_cli_acceptance_spec: field access on non-struct value` | the `describe` header only |

## `secure_temp_dir` fails under the P4 interpreter (measured)

Probe from the release worktree (`run`, 2.4 GB):

```
use std.nogc_sync_mut.io.file_ops.{secure_temp_dir}
...
temp=err secure temporary directory creation failed
```

`secure_temp_dir_raw` (`src/lib/nogc_sync_mut/io/file_ops.spl`) calls the three
SOSIX facades in `src/lib/nogc_sync_mut/sosix/secure_temp_dir.spl`, which call
the externs `rt_secure_temp_dir_set_parent`, `rt_secure_temp_dir_set_prefix`
and `rt_secure_temp_dir_make`. That file says they have "interpreter twins";
those are the Rust seed's. In `src/compiler`, the only file naming
`rt_secure_temp_dir_set_parent`/`_make` is the MIR text-ABI table
`50.mir/text_extern_abi.spl`. There is no interpreter arm, either on
`release/1.0.0` (`f538ac35fd5`) or in the frozen hand tree. **Inferred cause:** the same
`unregistered_extern_silent_nil` class as `rt_platform_name`
(`p4_interpreter_rt_platform_name_silent_nil_2026-12-01.md`): the extern's
empty body returns nil, `set_parent` is not `1`, and the caller returns `""`.
Unlike that bug, this one is not fixed on release.

Fix direction: bind the three externs in `interpreter_run_abi`. The C
contract is the split slot pair, so a twin must keep the parent and prefix
per interpreter thread and `make` must consume both. A one-call twin over
`rt_secure_temp_dir` would also do.

## Not triaged

- `no such field: mounts`: `LinuxOciRequestV1` (`providers/linux/request_v1.spl`) has a defaulted `mounts` field that the spec's constructor omits. That the interpreter does not fill omitted default fields is **inferred**, not measured.
- `invalid operands for <` (pipeline_runner, after example 2), `indexing requires an array` (oci_restart_recover_live) and `field access on non-struct value` (caret_controller_cli): sites not located. The earlier `<=` case of the same shape was an unbound extern returning nil (`hir_interpreter_extern_rt_atomic_int_new_unbound_le_on_nil_2026-12-01.md`), so nil from another unbound extern is the first thing to check.

## Evidence

Logs, not committed: `/home/yoon/dev/orch-p4-evidence-20261201/final6/`
(`<row>.log`, `direct_<row>.log`, `probe13333.spl` / `.log`).
