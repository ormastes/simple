# Seed std: epoch microseconds are declared i32, so timestamps give 1969

Status: closed

Found 2026-12-22. P1, fixed, waiting for a landed-seed run.

`host/async_nogc_mut/datetime.spl` and `tooling/time_utils.spl` under
`src/compiler_rust/lib/std/src` declared `rt_time_now_unix_micros` and the
`rt_timestamp_*` externs with `i32`. `DateTime.from_timestamp(t.timestamp())`
returned 1969-12-31 for a date in 2026. The declarations, `timestamp`,
`from_timestamp` and `Duration.total_microseconds` are now `i64`.

Spec: `test/01_unit/lib/host/seed_std_datetime_epoch_width_spec.spl`, 1/3 before,
3/3 after, interpreter only. `datetime.spl` does not lower on the compiled lanes
("Type mismatch: expected TypeId(12), found TypeId(4)"); that is older than this
change and not looked into. `time_utils.spl` has the same declaration change, but
its functions are private and nothing imports them, so it was not run.

Other narrow declarations were compared with the runtime definitions. No other
one loses a value: `rt_memcmp` (sign), `rt_random_randint` (bounded by its `i32`
arguments), `rt_process_spawn` (a pid), `rt_screenshot_capture_count` (a count)
and the byte-sized push results all fit.

## Closure

Closed `fixed` on 2026-12-22 (Wave 3 Lane 12, `source_sha=6bbfd89f48ad991f0c37ad859fe5e0fd295b7fb2`, fix commit `5f15d53576d`):

- `test/01_unit/lib/host/seed_std_datetime_epoch_width_spec.spl`: 3/3 PASS (`--mode=interpreter`, `rust_seed` SHA-256 `8fa24ec3f70f7103e1b59f238edf6d55e88568f2faa5bcbda5d64ee35d58eb11`).
- `test/01_unit/lib/host/seed_std_datetime_epoch_width_prevention_spec.spl`: 3/3 PASS (`--mode=interpreter`, post-Y2038 timestamp round-trip, 64-bit `Duration.total_microseconds`, and `i64` extern declaration guards across both `datetime.spl` and `tooling/time_utils.spl`).
- Evidence: `doc/08_tracking/evidence/vp_close_wave3_lane12_2026-12-22.md`.
