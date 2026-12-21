# Linux Phase 2 links the ordinary runtime and fails with 96 undefined symbols

- id: linux_phase2_ordinary_runtime_link_undefined_2026-12-17
- severity: high (blocks the Linux phase ladder at Phase 2, so Phase 3/4 too)
- Status: CLOSED (2026-12-21)
- found: 2026-12-16 local ladder climb, worktree at 56fa03ea1f8 (rel100-fnvalue)

## Symptom

`phase-ladder-step.shs linux-x86_64 ... 4` compiled all 1615 Phase 2 objects,
then the link failed and the ladder fell back to the Rust seed:

```
ld.lld: error: undefined symbol: rt_cranelift_bconst
...
Phase 2 build with build/bootstrap/stage1/simple failed (rc=1); falling back to the Rust seed
```

With `-Wl,--error-limit=0` the replayed link reports 96 undefined symbols.

## Cause

`scripts/bootstrap/build-next-phase-ci.shs` passed `--runtime-bundle
core-c-bootstrap` only on Windows MSVC. Every other platform linked the
`ordinary` runtime profile (`runtime_object_profile_v1` -> "ordinary"), whose
archive (monolithic `runtime.o` + media owners) does not contain the core-C
owners the compiler now calls. `src/runtime/runtime_c_sources.sdn` marks them
`ordinary=false`. All 96 symbols live in exactly these owners:

| owner | symbols |
|---|---|
| runtime_cranelift_bridge_stub.c | 75 (`rt_cranelift_*`, `spl_cranelift_aot_*_v2`) |
| platform/async_driver.c | 10 (`rt_driver_*`) |
| runtime_cache_host_authority_v1.c | 9 (`rt_cache_host_*_v1`) |
| runtime_core_io_exports.c | 1 (`rt_path_normalize`) |
| runtime_core_host_services.c | 1 (`rt_process_exists`) |
| platform/async_linux_epoll.c, async_linux_uring.c | `spl_driver_create_epoll/uring` (needed by async_driver) |

The canonical bootstrap (`bootstrap-phase-verification.shs`) already builds
every stage with `core-c-bootstrap`; only the ladder's next-phase path differed.

## Diagnosis evidence (diagnostic only, not admission evidence)

Replaying the retained link command with those 7 owners compiled by clang-23
and appended: link rc=0, 0 undefined, `--version` = `Simple v1.0.0-rc.1`, and
the result native-builds and runs a hello program (`hello from diag p2`).

## Fix

`build-next-phase-ci.shs` defaults `SIMPLE_NATIVE_RUNTIME_BUNDLE` to
`core-c-bootstrap` on every platform and passes `--runtime-bundle` (an
explicit env value still wins). `check-no-shard-build-default.shs` now fails if
that unconditional `--runtime-bundle` line is removed (negative run: rc=1).

## Close condition

A Linux phase-ladder Phase 2 built with the fix links and passes Hello; the
reproducer is that climb, the prevention is `check-no-shard-build-default.shs`.
Changing the bundle changes the runtime fingerprint, so the first rebuild is cold.

## Closure Evidence (2026-12-21)

- `scripts/bootstrap/build-next-phase-ci.shs` fix (`--runtime-bundle core-c-bootstrap` on all platforms) landed pre-squash in `7a26d97c111`.
- Companion `scripts/bootstrap/phase-ladder-step.shs` `build_essentials()` omission merged on `release/1.0.0` in PR `#18615` (`39ca173c91d`).
- Linux `core-c-bootstrap` Phase 2 (`2d4224fb…`), Phase 3 (`cfc5d872…`), Phase 4 (`303df736…`), and `p4/essentials/simple_cli` (`34ed7da7…`, `1,632/1,632` objects) linked with `0` undefined symbols and passed native Hello smoke.
- Prevention gate `sh scripts/check/check-no-shard-build-default.shs` passed (`68,055` files scanned, `4` bootstrap default-mode scripts checked).
- Evidence note: `doc/08_tracking/evidence/rel100_p4_stage4_bugclose_2026-12-21.md`.
