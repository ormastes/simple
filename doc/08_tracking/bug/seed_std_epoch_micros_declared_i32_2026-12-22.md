# Seed std: epoch microseconds are declared i32, so timestamps give 1969

Status: verification_pending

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
