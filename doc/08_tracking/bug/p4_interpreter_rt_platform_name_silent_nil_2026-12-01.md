# P4 interpreter: `rt_platform_name` returns nil (host_path `.lower()` on nil)

- Status: fixed on `release/1.0.0` (this change); not yet verified in a rebuilt P4
- Class: `unregistered_extern_silent_nil` (see `unregistered_extern_silent_nil_2026-08-01.md`)
- Found by: TODO 510 follow-up (PR #13323, `pipeline_runner_spec` on P4 `final5`)

## Symptom

P4 `final5` (sha256 `ca27041c…7f84`, hand-packaged, diagnostic) running
`test/02_integration/app/ci/pipeline_runner_spec.spl` with MC/DC on and an empty
include scope stopped with:

```
unresolved method call: lower (receiver kind nil) at src/lib/nogc_sync_mut/fs/host_path.spl:46:16
```

`46:16` is `val name = platform.lower()` in `_host_is_windows`, which is the
file as it stood from `4e266c671ee` to `10c69a462d1`. The interpreted source
was that older revision.

## Root cause

The self-hosted interpreter dispatches extern calls through
`interpreter_run_abi` (`src/compiler/70.backend/backend/interpreter_run_abi.spl`).
`rt_platform_name` had no arm there. An unhandled extern falls through to
`call_hir_function`, evaluates the extern's empty body and returns
`Value.Nil`. So `platform_name_raw()` was nil under P4, although every
declarer types it as non-optional `text` and the C runtime always returns a
name.

Probe on P4 `final5`, release-tip source, `run` (2.0 GB, 2:31):

```
platform_missing=yes
abs=yes
```

## Already masked on release

`10c69a462d1` ("Stage verified packages through root-relative binary
operations") added the `provider_unavailable` guard in `_host_is_windows` and
switched to `str_to_lower`. On release-tip source the crash is gone, but the
name is still nil, so every other `platform_name_raw()` caller still misreads
the host.

## Fix

`interpreter_run_abi` binds `rt_platform_name` (no arguments) to the compiled
`platform_name_raw()` for every declaring module. All declarers return
non-optional `text`. No nil acceptance was added.

Spec: `test/01_unit/compiler/backend/interpreter_binary_file_abi_spec.spl`,
"Interpreted platform-name ABI". On the Rust seed (diagnostic, sha256
`db800f2d8252…`) it was red before (`expected Option::None to equal
Option::Some(Result::Ok(Value::String(linux)))`) and green after.

The other example in that file fails on the seed both before and after. The
cause is unrelated seed visibility: `_read_no_follow_failure_code` is private.

## Second defect behind it: `text.lower()` unresolved

Re-run on P4 `final5` with release-tip source and the same env (6.41 GB peak, 4:00).
The run got past `host_path`, then stopped at:

```
unresolved method call: lower (receiver kind text) at src/lib/nogc_sync_mut/spec.spl:50:15
```

The interpreter's text-method table (`interpreter_control.spl`) handled only
`to_lower`/`to_upper`. std calls `.lower()` in 319 files. So even a non-nil
platform name would have failed in the older `host_path`. The fix adds `lower` and
`upper` as aliases.

Spec: `native_interpreter_gaps_spec.spl`, "accepts the lower and upper spellings
that std uses". On the seed it was red before, with the exact P4 message, and green
after (33/33).

## Not verified

The binding takes effect only in a P4 rebuilt from a tree that carries it
(TODO 508). Re-verify there:

```sh
cd <git checkout> && systemd-run --user --scope -p MemoryMax=24G -p MemorySwapMax=0 \
  env SIMPLE_MCDC_MODE=on SIMPLE_MCDC_INCLUDE=no/such/dir <p4>/simple run <probe printing platform_name_raw()>
```

The expected output is a non-nil host name.
