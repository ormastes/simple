# Disk headroom extern returns 0 under `simple test`; the free-space reserve fails open

- **Date:** 2026-11-30
- **Status:** open (follow-up 1 fixed in the seed source; follow-up 2, the fail-closed reserve, waits for a deployed seed built with that fix)
- **Area:** `src/lib/nogc_sync_mut/io/disk_admission.spl`, `rt_host_disk_headroom_bytes_v1` (seed: `src/compiler_rust/compiler/src/interpreter_extern/host_capacity.rs`)
- **Found while:** fixing `native_build_relaunch_reuses_no_frontend_or_hir_cache_2026-11-30.md` (PR #12931)

## Observation

Rust seed `~/.cache/cargo-target-wr-seed1126b/release/simple`, sha256
`fb80903917d6…`, Linux x86_64, same working directory for both commands:

| Command | `"."` | `"/home/yoon/dev"` | `"build"` | missing path | `""` |
|---|---|---|---|---|---|
| `simple run probe.spl` | 437881360384 (a later run) | 448277278720 | 448277278720 | 0 | 0 |
| `simple test probe_spec.spl` | 0 | 0 | 0 | not probed | not probed |

The probe is one line per path:
`rt_host_disk_headroom_bytes_v1(path)`.

Why the test runner differs was not investigated. The interpreter adapter
(`host_capacity.rs`) decodes the path and calls the platform function with
no test-mode branch, so the difference is in how `simple test` dispatches
the extern.

## Why it matters

`disk_publish_admitted` treats 0 as "cannot measure" and admits the write
(`disk_admission.spl`, `disk_admission_decide`: `available <= 0` returns
true; `disk_admission_decide_free`: `None` returns true). So:

- under the test runner the reserve never refuses anything, and no spec can
  observe a real refusal through `disk_publish_admitted`;
- a volume with no space left for the caller also reports 0 and is
  admitted, which is the case the reserve exists for;
- any host or path the runtime cannot measure is unguarded.

PR #12931 raised the HIR cache default to 4 GiB and the frontend cache
default to 2 GiB, so this reserve carries more of the protection against
filling a volume than it did.

## What was tried

Refusing on an unmeasured volume (with a walk to the nearest existing
ancestor for directories not created yet, and
`SIMPLE_CACHE_MIN_FREE_BYTES=0` as an opt-out) was implemented in PR #12931
and withdrawn. Because the extern returns 0 under `simple test`, every
cache publish in the test lane was refused:

- `test/01_unit/compiler/frontend/cache_dir_evict_spec.spl`, "stores and
  reloads an exact cache payload": failed;
- `test/01_unit/compiler/driver/cache_relaunch_eviction_reuse_spec.spl`
  and `hir_cache_parser_classification_spec.spl`: HIR stores refused.

Under `simple run` the same code admitted `"."` and a missing
subdirectory, and refused `""`.

## Follow-up, in order

1. Make `rt_host_disk_headroom_bytes_v1` return the real value under the
   test runner (or find out why it does not, if that is deliberate).
2. Then make the reserve fail closed in its own PR: refuse on
   `available <= 0` and on an unmeasurable volume with a one-time message,
   measure a not-yet-created directory through its nearest existing
   ancestor, and update `disk_admission_spec.spl`, which pins the
   admit-on-0 behaviour today.

Separate, seen on the same seed: `disk_admission_spec.spl` reports one
semantic error of five examples on the unmodified file
(`cannot cast i64 to FreeBytes`, in "decides on the typed value and admits
when unmeasured").

## Root cause of the 0 (2026-11-30)

`simple test` runs the interpreter, and the interpreter resolves
`rt_host_disk_headroom_bytes_v1` through `EXTERN_DISPATCH`
(`interpreter_extern/mod.rs`) to `host_capacity::disk_headroom`. Its platform
half, `host_capacity_platform.rs`, only measured on Windows; every other
host got a stub that returned 0. `simple run` JIT-links the runtime symbol
(`runtime/src/value/sffi/file_io/file_ops.rs`), which calls `statvfs`, so
the two commands disagreed. Two Rust tests pinned the stub's 0 on
non-Windows hosts.

The Unix adapter now makes the same `statvfs` measurement as the runtime
twin. The memory and commit headroom stubs are unchanged.

The reserve itself still admits on 0. It cannot degrade gracefully on an
older seed, because the stub's 0 is indistinguishable from a full volume,
so it changes only after `bin/simple` resolves to a seed built with the
adapter fix.
