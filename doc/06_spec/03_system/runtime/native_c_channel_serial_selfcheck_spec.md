# Native C Channel Checked-Send & Fail-Closed Serial Baud Selfcheck

> Verifies the standalone core-C runtime implementation directly by compiling and executing `src/runtime/test/rt_serial_baud_and_channel_checked_selfcheck.c` against `src/runtime/runtime_native.c` and `src/runtime/runtime_core_io_exports.c`, and confirms multi-platform CI wiring in `.github/workflows/runtime-link-completeness-platforms.yml`: 1. `rt_channel_new_bounded` rejects non-positive capacities (`0`, `-1`) with `-1`, `rt_channel_send_checked` distinguishes open `Full` (`2`) from `Closed` (`0`) and `Accepted` (`1`), real `0` payloads round-trip intact, buffered items drain in FIFO order after `rt_channel_close`, and legacy `rt_channel_send` returns `1` on accept and `0` on full or closed. 2. `rt_serial_open` fails closed (returns `0`) on unsupported baud speeds (`0`, `-9600`, `12345`, `999999`) and on empty or invalid device paths without falling through to `B115200` or `B38400`. 3. `.github/workflows/runtime-link-completeness-platforms.yml` executes `sh scripts/check/check-serial-baud-and-channel-checked.shs` on Linux and macOS lanes while keeping the Windows matrix job cleanly guarded.

| Tests | Active | Skipped | Pending |
|-------|--------|---------|--------:|
| 3 | 3 | 0 | 0 |

<details>
<summary>Full Scenario Manual</summary>

# Native C Channel Checked-Send & Fail-Closed Serial Baud Selfcheck

Verifies the standalone core-C runtime implementation directly by compiling and executing `src/runtime/test/rt_serial_baud_and_channel_checked_selfcheck.c` against `src/runtime/runtime_native.c` and `src/runtime/runtime_core_io_exports.c`, and confirms multi-platform CI wiring in `.github/workflows/runtime-link-completeness-platforms.yml`: 1. `rt_channel_new_bounded` rejects non-positive capacities (`0`, `-1`) with `-1`, `rt_channel_send_checked` distinguishes open `Full` (`2`) from `Closed` (`0`) and `Accepted` (`1`), real `0` payloads round-trip intact, buffered items drain in FIFO order after `rt_channel_close`, and legacy `rt_channel_send` returns `1` on accept and `0` on full or closed. 2. `rt_serial_open` fails closed (returns `0`) on unsupported baud speeds (`0`, `-9600`, `12345`, `999999`) and on empty or invalid device paths without falling through to `B115200` or `B38400`. 3. `.github/workflows/runtime-link-completeness-platforms.yml` executes `sh scripts/check/check-serial-baud-and-channel-checked.shs` on Linux and macOS lanes while keeping the Windows matrix job cleanly guarded.

## At a Glance

| Field | Value |
|-------|-------|
| Feature IDs | #PROD-005 |
| Category | Runtime & Concurrency |
| Status | Active |
| Requirements | doc/02_requirements/feature/simple_1_0_production_readiness.md |
| Plan | doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md |
| Design | doc/05_design/simple_1_0_production_readiness_design.md |
| Research | N/A |
| Source | `test/03_system/runtime/native_c_channel_serial_selfcheck_spec.spl` |
| Updated | 2026-12-06 |
| Generator | `simple spipe-docgen` (Simple) |

## Overview
Verifies the standalone core-C runtime implementation directly by compiling and
executing `src/runtime/test/rt_serial_baud_and_channel_checked_selfcheck.c`
against `src/runtime/runtime_native.c` and `src/runtime/runtime_core_io_exports.c`,
and confirms multi-platform CI wiring in `.github/workflows/runtime-link-completeness-platforms.yml`:
1. `rt_channel_new_bounded` rejects non-positive capacities (`0`, `-1`) with `-1`,
   `rt_channel_send_checked` distinguishes open `Full` (`2`) from `Closed` (`0`)
   and `Accepted` (`1`), real `0` payloads round-trip intact, buffered items drain
   in FIFO order after `rt_channel_close`, and legacy `rt_channel_send` returns
   `1` on accept and `0` on full or closed.
2. `rt_serial_open` fails closed (returns `0`) on unsupported baud speeds
   (`0`, `-9600`, `12345`, `999999`) and on empty or invalid device paths without
   falling through to `B115200` or `B38400`.
3. `.github/workflows/runtime-link-completeness-platforms.yml` executes
   `sh scripts/check/check-serial-baud-and-channel-checked.shs` on Linux and
   macOS lanes while keeping the Windows matrix job cleanly guarded.

## Syntax
```bash
sh scripts/check/check-serial-baud-and-channel-checked.shs
```

## Operator workflow
```bash
bin/simple test test/03_system/runtime/native_c_channel_serial_selfcheck_spec.spl
```

## Compatibility and limitations
The POSIX native C selfcheck targets Linux and macOS hosts where POSIX
pthreads channels and `termios` serial baud mapping are compiled. On Windows,
the workflow step is guarded to `Linux` and `macOS`, and the shell runner exits
`77` (`UNAVAILABLE`) if invoked on unsupported operating systems.

## Scenarios

### Native C channel checked-send and fail-closed serial baud selfcheck

#### live standalone C selfcheck execution

#### compiles and passes native C checks for bounded channels and fail-closed serial baud

- Run scripts/check/check-serial-baud-and-channel-checked.shs against the standalone C runtime
- Assert native C selfcheck exits 0 and prints PASS
   - Expected: result.2 equals `0`


<details>
<summary>Executable SSpec</summary>

Runnable source: 6 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Run scripts/check/check-serial-baud-and-channel-checked.shs against the standalone C runtime")
val result = process_run("sh", ["scripts/check/check-serial-baud-and-channel-checked.shs"])

step("Assert native C selfcheck exits 0 and prints PASS")
expect(result.2).to_equal(0)
expect(result.0).to_contain("rt_serial_baud_and_channel_checked_selfcheck: PASS")
```

</details>

#### covers both bounded/checked channel ABI and serial fail-closed baud ABI in the C selfcheck source

- Inspect src/runtime/test/rt_serial_baud_and_channel_checked_selfcheck.c
- Assert channel capacity, Full=2 vs Closed=0, zero payload, legacy send, and bad baud checks exist


<details>
<summary>Executable SSpec</summary>

Runnable source: 10 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Inspect src/runtime/test/rt_serial_baud_and_channel_checked_selfcheck.c")
val src = file_read("src/runtime/test/rt_serial_baud_and_channel_checked_selfcheck.c")

step("Assert channel capacity, Full=2 vs Closed=0, zero payload, legacy send, and bad baud checks exist")
expect(src).to_contain("rt_channel_new_bounded")
expect(src).to_contain("rt_channel_send_checked")
expect(src).to_contain("rt_channel_send(")
expect(src).to_contain("rt_serial_open")
expect(src).to_contain("12345")
expect(src).to_contain("999999")
```

</details>

#### multi-platform CI workflow wiring

#### wires check-serial-baud-and-channel-checked.shs into runtime-link-completeness-platforms.yml for Linux and macOS

- Read .github/workflows/runtime-link-completeness-platforms.yml
- Assert the workflow tracks the script in paths and executes it on Linux and macOS


<details>
<summary>Executable SSpec</summary>

Runnable source: 7 lines folded for reproduction.
Reproduction: this block contains the complete executable scenario source.

```simple
step("Read .github/workflows/runtime-link-completeness-platforms.yml")
val wf = file_read(".github/workflows/runtime-link-completeness-platforms.yml")

step("Assert the workflow tracks the script in paths and executes it on Linux and macOS")
expect(wf).to_contain("scripts/check/check-serial-baud-and-channel-checked.shs")
expect(wf).to_contain("run: sh scripts/check/check-serial-baud-and-channel-checked.shs")
expect(wf).to_contain("if: runner.os == 'Linux' || runner.os == 'macOS'")
```

</details>

## Scenario Summary

| Metric | Count |
|--------|------:|
| Total scenarios | 3 |
| Active scenarios | 3 |
| Slow scenarios | 0 |
| Skipped scenarios | 0 |
| Pending scenarios | 0 |


## Related Documentation

- **Requirements:** `doc/02_requirements/feature/simple_1_0_production_readiness.md`
- **Plan:** `doc/03_plan/release/1.0.0/simple_1_0_production_readiness_2026-12-06.md`
- **Design:** `doc/05_design/simple_1_0_production_readiness_design.md`


</details>
