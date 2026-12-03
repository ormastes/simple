# P4 interpreter: orchestrator/container row specs stop on interpreter runtime errors (final6)

- **Date:** 2026-12-01
- **Status:** fixed in source on `release/1.0.0` (branch `work/p4-interp-orch-rows-20261201`), 2026-12-01. All five errors are traced to a root cause in the release interpreter and each has a red→green seed spec. **Not yet verified on a P4 binary:** final6's interpreter is compiled in, so the fixes only reach P4 after a rebuild. Remaining risk: many more externs have no interpreter arm (see "Unbound extern census").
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

## Root causes and fixes (2026-12-01)

Method: each failing spec was run with `SIMPLE_INTERP_TRACE=1` on a byte copy of
final6 (`rel/` copied out of the P4 lane; exe sha256 `ca27041c…7f84`,
`$ORIGIN` runpath), from a fresh `release/1.0.0` worktree at `a415802821c`.
The last `[EE]` lines name the failing site. Each site was then reduced to a
spec example and run red→green on the Rust seed. The seed is **diagnostic**
(binary sha256 `b71aa5634bc1…`); it interprets the release interpreter source.

A fresh worktree needs its SCV cache seeded first. Otherwise every P4 `run`
stops with `SCV-E-ADMISSION: snapshot-chunk-publish-failed:src/app/__init__.spl`.
The seed used here is the Stage 2 `native-build` of `hello_world.spl` (`preseed.log`).

| Spec | Error | Root cause | Fix | Seed spec red → green |
|---|---|---|---|---|
| pipeline_runner (example 2) | `secure_temp_dir` returned `Err` | `rt_secure_temp_dir_set_parent`/`_set_prefix`/`_make` had no arm, so `set_parent` read as nil | `interpreter_run_abi` passes through to the compiled SOSIX facades. The slots stay per host thread. | `native_interpreter_gaps_spec` "binds the rt_secure_temp_dir slot pair": `parent-unset` → path under `/tmp` |
| pipeline_runner (example 3) | `invalid operands for <` | `rt_time_now_unix_micros` had no arm. `time_ops.time_now_unix_micros` compared nil with 0 (first call: `current_time_ms()` for the nonce). Not caused by `secure_temp_dir`. | arm backed by `time_sample_unix_micros_or_failure` | "binds rt_time_now_unix_micros": `invalid operands for >` → `int:1` |
| oci_runtime_v1 | `no such field: mounts` | `try_construct_struct` bound only the fields the call named. A defaulted field the call omits (`LinuxOciRequestV1.mounts = []`) was never set. | Evaluate each omitted default in the declaring module. A default's eval error now propagates (signature `Result<Value, BackendError>?`). | same-module: "fills struct and class fields the constructor call omits" `no such field: mounts` → `int:39`; imported: `interpreter_backend_cross_module_spec` → `int:7` |
| oci_restart_recover_live | `indexing requires an array` | `rt_process_run_timeout` had no arm, so `io_runtime._io_runtime_process_run_timeout_raw` returned nil and its caller read `r[0]` | arm backed by `process_ops._process_run_timeout_raw`, returning the same `(stdout, stderr, exit)` tuple | "binds rt_process_run_timeout": `indexing requires an array` → `string:out\|err\|3` |
| caret_controller_cli_acceptance | `field access on non-struct value` | **P4 site:** the tail `AssuranceStrictness.Moderate` of `AssuranceStrictness.from_name` in `policy_schema.spl`, inside the enum's own module. The trace shows the eight `raw ==` tests of `from_name`, then `Field` over `NamedVar AssuranceStrictness` → `NamedVar fallback`. **That site does not reproduce from source:** a same-module tail unit variant passes on the seed for both release and the frozen tree `be698e8279c`, because source lowering emits `EnumLit` there. P4's natively compiled HIR lowering emitted `Field` instead, so this is a P4 build defect, not a source one. **A second bug one expression later does reproduce from source**, on release and frozen alike. `skip_governance.spl` imports the enum without braces (`use …policy_schema.AssuranceStrictness`), so `AssuranceStrictness.Critical` there lowers to `Field(NamedVar, "Critical")`. | Wherever the interpreter used to error, a `Field` whose base is a `NamedVar` naming an enum in the current module now evaluates to that unit variant. Such a variant lowers as `Tuple([])` as well as `Unit`. That covers the source bug. It is expected to cover the P4 site too, because the arm keys on the same `Field`-over-type shape, but this is **unverified until a P4 rebuild**. It assumes `ctx.module` carries the enum declaration when `from_name` runs. | `interpreter_backend_cross_module_spec` "reads unit variants of an imported enum…": `field access on non-struct value` → `int:1010` |

Seed runs, release base → this branch:
- `native_interpreter_gaps_spec`: 34/34 → 40/40, with six new examples, each red before its fix.
- `interpreter_backend_cross_module_spec`: 4/6 → 6/6. Its two new failing examples are the imported default and the no-brace enum.

Regression check on the seed: these interpreter specs pass unchanged.
- `interpreter_backend_spec`
- `interpreter_backend_walker_slice1`–`5`
- `call_frame`
- `extern_atomic_mutex`
- `hotpath_perf`
- `option_methods_tls`
- `value_constructor_retirement`
- `jit_runtime_extern_interpreter_parity`
- `strict_mem`

`interpreter_process_governor_abi_spec` (4/5) and `interpreter_binary_file_abi_spec`
(0/1) fail identically on the base, so neither failure comes from this change.

Memory and time, seed (same binary): `native_interpreter_gaps_spec` peaks at
either ~278 MB or ~850–875 MB on both base and branch. The bimodality is
runner-side and appears in back-to-back runs of the same tree. Wall time is
15–24 s on both. The struct-default loop runs once per construction and only
over declared fields. The enum fallback runs only where the interpreter used
to return an error.

### HIR shape left in place

The no-brace import case is fixed in the interpreter only. HIR lowering
(`declared_enum_unit_value_expr`) still emits `Field` for it, because the
imported type's symbol is not the declaring owner. Compiled code is not known
to be affected. Changing the lowering is a compile-wide change and was not
made here.

Separately, P4's natively compiled lowering emitted `Field` for a
same-module `Enum.Unit` (`policy_schema.spl`'s `from_name` tail), where
source lowering on the seed emits `EnumLit`. That is a P3a/P4 codegen
divergence in `declared_enum_unit_value_expr` or its callers. It is not
localised here.

## Unbound extern census (remaining risk)

All five errors share one class: an extern with no arm in `interpreter_run_abi`
runs its empty body and returns nil. The failure then appears one call
later, as a type error.

**Census, 2026-12-03.** Run `sh scripts/census/interpreter_extern_arm_census.shs --list`.
The script follows the `use std.*` / `use app.*` import closure of the 83
orchestrator, container and caret specs
(`test/**/{*orchestrator*,oci*,caret*,pipeline_runner*,host_identity*}_spec.spl`).
It lists every declared extern that has no name arm, builtin-tag key or
prefix family in `backend/interpreter*.spl`.

| | unbound (closure) | of which declared in `io_runtime.spl` |
|---|---|---|
| `release/1.0.0` before this lane | 1084 of 1231 | 24 |
| after `interpreter_io_runtime_abi` | 1064 of 1231 | 4 |

The closure covers 1288 modules; 67 non-`std`/`app` use roots (e.g.
`compiler.*`) are not followed. This is a declaration census, not a call-path
trace, so many of the 1064 are never called from these specs. Of the 1064,
170 are `rt_{file,dir,env,time,process,shell,thread}_*`.

Between 2026-12-01 and 2026-12-03, other lanes bound `rt_file_exists`,
`rt_file_read_text`, `rt_file_read_bytes`, `rt_file_write_text`, `rt_env_get`,
`rt_env_set`, `rt_env_remove`, `rt_getpid`, `rt_dir_walk` and
`rt_time_now_{nanos,micros,seconds}`. This lane added pass-through arms for 20
more, each with a red→green `gap_run` example in
`native_interpreter_gaps_spec`:
`rt_dir_create`, `rt_dir_create_all`, `rt_dir_exists`, `rt_dir_list`,
`rt_dir_remove`, `rt_dir_remove_all`, `rt_file_size`, `rt_file_delete`,
`rt_file_copy`, `rt_file_move`, `rt_file_rename`, `rt_file_hash_sha256`,
`rt_env_cwd`, `rt_env_get_i64`, `rt_time_now_monotonic_ms`, `rt_thread_sleep`,
`rt_hash_text`, `rt_shell_exec`, `rt_process_is_running`, `rt_process_kill`.
Four `io_runtime` externs are still unbound, each for a stated reason:
- `rt_exit` would end the interpreter's host process.
- `rt_file_is_char_device` has no raw facade. `io_runtime.is_char_device`
  rewrites the path.
- `rt_process_run` and `rt_process_spawn_async_value` have no public raw
  facade. The public wrappers re-resolve the tool, and spawn also rewrites the
  path, so neither is a pass-through. The private `sffi.system` raw wrappers
  raise `[visibility-warning]` when imported.

`rt_time_format` (`io/time_ops.spl`) is also still unbound.

Some externs are reached only through std wrappers that `lookup_builtin_tag`
intercepts by wrapper name, for example `file_exists`, `file_read` and
`env_get`. Those wrappers are safe. A direct call to the extern is not. Two
ways to close the class:
- A fail-closed default: an unbound extern becomes an interpreter error, not nil.
- A table-driven pass-through over the compiled std raw wrappers.

Either way it needs an owner decision. See `unregistered_extern_silent_nil`.

## P4 errors after the split (traced 2026-12-03)

After #13904 cut `host_identity_v1_spec` to 186 modules, `final6` stopped it
with two more errors. Both come from interpreter fixes that landed after
`final6` was built. Probes ran on the `final6` copy
(`orch-rss-evidence-20261203/rel/simple`), `SIMPLE_MCDC_MODE=on`, one at a
time, each capped at 10 GB, from a repro worktree at `9132cff388a`.

**`invalid operands for <=` (before the first `describe`).**
- Bisected by probes that import only some modules and contain one trivial `it`:
  - pass: `key_v1`, `host_identity_store_linux_v1`, the two Windows stores, `pipe`/`group_process_owner`/`log`, `sosix.host`, `sosix.time`, `sha256`, `secure_memory`, `stdin_command_v1`, `host_identity_store_v1`;
  - fail: `command_v1`, and `sosix.host` + `sosix.time` + `sha256` + `secure_memory` + `stdin_command_v1` together.
- So the error depends on which modules are loaded together, not on one module.
- Cause: the module constant `val identity_linux_pid_v1: i32 = getpid()` (`host_identity_store_linux_v1.spl:224`).
  - It means the libc `extern fn getpid() -> i32` (imported through `host_identity_store_abi_v1.*`).
  - The interpreter resolves a bare cross-module call by name: the first provider that defines the name wins, in provider order (`interpreter.spl` `fn_owner`). With `io_runtime` loaded, the call went to `io_runtime.getpid`.
  - `io_runtime.getpid` calls `rt_getpid()`, which had no arm in `final6`, so `pid <= 0` compared nil.
- Evidence:
  - A trace print in `io_runtime.getpid` fires four times before the error: two binding passes, the retry, then the error.
  - With line 224 set to a literal, `final6` runs the real spec past loading. It prints the first `describe` and stops at its first example (`is_ok`, 26:28).
  - `final6`'s `libsimple-compiler.so` lacks the arm's string `rt_getpid takes no arguments`. It has the `rt_mutex_new` and `rt_atomic_int_*` arms (`edaa442f643`), so those are not the cause.
- Fixed in source by #13657, which binds `rt_getpid`.
- The libc `getpid` extern was still unbound at HEAD. The seed example `extern fn getpid() -> i32` returned nil ("invalid operands for >"). It is now bound beside `rt_getpid` in `interpreter_run_abi`.
- The 2026-12-01 `main.spl` run that ended with the same message used `final5`. `final5` also lacks the `rt_getpid` arm, and today's `main.spl` closure holds both the linux store and `io_runtime`. That fits the same cause, but it was not re-run and is not proven.

**`unresolved method call: is_ok (receiver kind result)`.**
- `final6` has no `Value.Result` arm in the method fallback. That arm (`is_ok`/`is_err`/`unwrap`/`unwrap_err`/`unwrap_or`) came with #13468, and `final6` lacks its string `unwrap_err of Ok`.
- A three-line probe with no orchestrator import (`fn give -> Result`, then `r.is_ok()`) reproduces it on `final6`.
- Now pinned in `native_interpreter_gaps_spec` "Result queries": red with the arm removed, green at HEAD.

**Fixed 2026-12-03 (work/interp-scoped-fn-resolution): bare-name
cross-module resolution.** Provider order, not the caller's imports, decided
which `getpid` (or any other duplicated name) a call reached. At #13931 both
candidates returned the pid, so this spec was unaffected. Any other
duplicated name whose definitions differ behaved differently depending on
which modules were loaded. In the 143-module probe closure (`sosix.host` +
`sosix.time` + `sha256` + `secure_memory` + `stdin_command_v1`), 77 function
names are defined in more than one module.

- **Fix.** `provider_context_for` (`interpreter_calls.spl`) first asks
  `scoped_owner_module`, which uses the resolver's own answer:
  - It looks up the caller's module-scope binding
    (`symbols.root_scope_symbols[name]`). HIR import registration fills that
    binding for explicit, glob and re-exported imports.
  - It takes that symbol's `defining_module`. Import registration already
    records the declaring module there, through re-exports too, so no walk
    is needed. An imported `extern fn` is in its owner's `functions`
    (`is_extern`), so it resolves the same way.
  - Owner names are compared through `hir_symbol_owner_module`.
    `HirModule.name` is the source path (`xm_main.spl`), while
    `defining_module` is the module name (`xm_real`). Comparing them raw
    matched nothing, which was the first green attempt's failure. A probe
    with driver-shaped rows (canonical `lib.nogc_sync_mut.xm.real` plus a
    `std.xm.real` alias row, imported through the alias) showed
    `defining_module` = `lib.nogc_sync_mut.xm.real`, which equals the
    normalized path name.
  - The answer is cached in the calling module's
    `InterpModuleIndex.scope_owner` / `scope_unbound`. These Dicts are
    shared by reference, so a repeat call costs what a `fn_owner` hit costs.
  - The global first-provider `fn_owner` is now only the fallback for names
    that the caller's scope does not bind.
- **Red → green** (`interpreter_backend_cross_module_spec`, seed
  `ea197a54…`, decoy loaded first). Five cases went red to green: explicit
  import, glob import, `pub use` re-export, `export use` re-export, and a
  call inside a provider (the `getpid` shape). The red results were `int:1`
  for the first four and `int:10` for the provider case. Three cases were
  already green and now pin behaviour: a provider's own definition, the
  entry's own definition, and the decoy loaded last.
- **Still open:**
  - Aliased imports (`use m.{f as g}`) take the old path.
  - `try_construct_struct` still uses first-provider `fn_owner` for imported
    type names.
  - A `Value.Function` passed across modules resolves in the module that
    invokes it.
  - Not re-run on a P4 binary. The fix is source-only and needs the next P4
    rebuild.

Logs, not committed: `/home/yoon/dev/p4-le-isok-evidence-20261203/`
(`probe_*.log`, `trace_*.log`, `trace2_gb.log`, `hostid_pidlit.log`,
`seed_gaps_red.log`, `seed_result_red.log`, `seed_gaps_green*.log`,
`seed_gaps_base2.log`).

## Next

Rebuild P4 with these rows (`interpreter_run_abi`, `interpreter_places`,
`interpreter_expr`) and re-run the four orchestrator/container rows. The next
unbound extern on each path will then show up.

## Evidence

Logs, not committed: `/home/yoon/dev/orch-p4-evidence-20261201/final6/`
(`<row>.log`, `direct_<row>.log`, `probe13333.spl` / `.log`).
Fix-lane traces and seed red/green logs: `/home/yoon/dev/interp-orch-rows-ev/`
(`*_trace.tail`, `gaps_red*.log`/`gaps_green*.log`, `xm_base.log`, `xm3.log`,
`reg_*.log`, `base_*.log`, `lane_on|off.*`).
