# Self-hosted stage2-admitted binary exits 0 when main returns 1

- Date: 2026-12-11
- **Status:** CLOSED (fixed — verified on linux-aarch64 2026-12-16)
- Severity: P2
- Area: pure-Simple self-hosted CLI, `run` / bare-file exit status
- Found by: sub4-p2-native-verify, while verifying
  `stage2_binary_vulkan_backend_init_segfault_2026-08-09`

## Binary

`/home/yoon/dev/simple-stage2-unblock/build/s2tip/stage3/aarch64-unknown-linux-gnu/stage2-admitted/simple`

| Property | Value |
|----------|-------|
| Size | 132965360 B |
| Built | 2026-12-11 09:36 |
| sha256 | `b7e200439cbbe154…` |
| Source commit | `8a7484785a2` |
| `--version` | `Simple v1.0.0-rc.1` |

Host: linux aarch64. Run from a release/1.0.0 `6cba93d6007` checkout.

## Reproducer

```simple
fn main() -> i64:
    print "returning 1"
    1
```

```
<stage2> run exit1.spl ; echo $?   # prints "returning 1", then 0   <- wrong
<stage2> exit1.spl     ; echo $?   # 0                              <- wrong
bin/local/simple exit1.spl ; echo $?   # Rust seed control: 1
```

The program runs, because the print appears, but its return value from
`main` is not propagated as the process exit status. The same thing happened
on the Vulkan probe: `main` returned 1 after `INIT_FAIL`, and the process
exited 0.

## Impact

Any script or test harness that judges success by the exit status of a
self-hosted `run` reads every failure as success. That is fail-open.

## Next

Find where the self-hosted CLI `run` path drops `main`'s i64 return value
before `exit`. Not fixed in the lane that found it.

## Implementation follow-up

The script entry selected non-capturing interpretation, and CLI success
reporting ignored the status payload. Script runs now capture integer main
results using the driver's 0–255 command status contract. A unit main keeps
its normal success or spec verdict even when the backend retains an expression
value. The script argv shape and cached SMF admission policy are unchanged.

Eight direct Cranelift checks of the completion and CLI success arms passed
using reduced type definitions and a pass-through verdict. The integration
spec now includes bare-file and argument-bearing i64 cases. The available
x86-64 Stage 2 stopped at SCV git-status admission before execution in this
worktree. Keep open until a rebuilt Stage 2 passes both process-level routes.

- **Closure Receipt (2026-12-16, thor):** Verified on thor (linux-aarch64): STAGE2-97F762A run and bare-file dispatchers returned exit 0 (EXIT0_OK) and exit 1 (EXIT1_OK) across S2_RUN_0=0, S2_RUN_1=1, S2_BARE_0=0, S2_BARE_1=1. See `doc/09_report/evidence/p5_app_rel100_20261216/thor_linux_qemu_receipts.sdn` (`close_evidence reproducer=test/02_integration/app/run_exit_code_spec.spl prevention=test/01_unit/app/cli/run_semantic_error_exit_code_spec.spl`).
