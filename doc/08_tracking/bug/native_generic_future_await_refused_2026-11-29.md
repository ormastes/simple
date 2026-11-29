# Seed refuses a native build of the generic Future / await_now path; native compiler keeps the direct stage calls

- **ID:** native_generic_future_await_refused_2026-11-29
- **Priority:** P2 (blocks turning on the awaiting lane in a natively built compiler)
- **Status:** open; production seams gated (native keeps the direct call). Native
  verification **pending**: this Windows host has no native link lane.
- **Owner area:** seed compilability analysis
  (`src/compiler_rust/compiler/src/compilability.rs`, refusal at
  `src/compiler_rust/compiler/src/pipeline/execution.rs` "cannot compile to standalone
  native binary") and native generic class/enum specialization (see related bug below)
- **Found by:** pi-engine S1 lane (`work/pi-engine-s1-20261128`), seed
  `C:/dev/keep/seeds/simple-local-20261128f.exe`

## Symptom

A program that awaits a `Future<T>` through a generic bridge is refused by the
seed's native build:

```
error: semantic: cannot compile to standalone native binary: 24 function(s) contain
constructs that require the interpreter:
  - acknowledge: [Decorators]
  - cwd: [TryOperator]
  - poll: [Decorators]
  - poll_launch_v6: [Decorators]
  ...
```

Probes (`simple compile <probe>.spl --native`, under `build/test_tmp/native_probe/`):

| probe | result |
|---|---|
| `await_probe.spl` (imports `compiler.driver.cache.stage_async_v1.await_now`) | refused, 82 functions |
| `await_local_probe.spl` (local copy of `await_polls<T>` / `await_now<T>` over `std.async.future.Future`) | refused, 24 functions |
| `poll_probe.spl` (`std.async.poll.Poll` only) | passes compilability; fails at link (`undefined symbol: rt_value_eq`, no native lane on this host) |
| `hello_probe.spl` | passes compilability; same link failure |

The generic bridge functions themselves (`await_polls_probe`, `await_now_probe`)
are **not** in the refused list; the refusal is the closure that
`std.async.future` pulls in (decorated / `?` functions reached through
`std.nogc_sync_mut.io.process_ops`). So the seed cannot produce a native binary
that exercises the awaiting path at all, and its native behaviour is unverified.

Independently, `native_generic_future_value_erasure_2026_08_03.md` records that
when `Future<i64>` / `Poll<i64>` do compile natively, `Future.from_value(41)`
polls `Ready` with a wrong value. Native code generation of the awaiting path is
therefore not trusted even where it builds.

## Production seams on the awaiting path

Both seams were moved onto `await_now(<stage Future>)` by S1-1 / S1-2:

1. `src/compiler/80.driver/cache/retained_source_traversal_observation_v1.spl:270`
   — default driver parse seam (`parse_retained_source_with_observation_v1`,
   `case None:` awaits `driver_parse_async_v1`).
2. `src/compiler/80.driver/driver_stage_hir_v1.spl:159` — check-mode HIR seam
   (`stage_lower_hir_check_v1` awaits `lower_hir_async`).

A third, same-shape seam: `src/compiler/80.driver/cache/source_reader_v1.spl:57`
(`FileReader.read_src` awaits `parse_async`).

## Does a native build of the compiler take these seams?

Yes. All three are on the default path of a natively built compiler (parse of
every retained source, `check` mode HIR, the synchronous source reader), and the
compiler's import closure already contained `std.async.future` before S1
(`source_reader_v1.spl`, `tldr_table_v1.spl`, `cache_single_flight_v1.spl` at
`94af735ea66`), so the S1 change adds no new import, only new awaiting calls.

## Workaround in place

`stage_await_lane_v1()` (`src/compiler/80.driver/cache/stage_async_v1.spl`)
selects the lane per call:

- interpreter runtime (`rt_is_interpreter_runtime()` true) -> `Awaited`;
- natively compiled compiler (and seed JIT) -> `Direct`, the pre-S1 direct
  stage call;
- `SIMPLE_STAGE_FUTURES=1` forces `Awaited` (to verify on a native build),
  `=0` forces `Direct`.

The selector carries the tag `@workaround bug=native_generic_future_await_refused_2026-11-29`;
the seams branch on it. Both lanes are covered by
`stage_async_v1_spec`, `driver_parse_async_v1_spec` and
`driver_stage_async_v1_spec` (direct lane forced, results equal to the awaiting lane).

## Exit criteria

1. A native build (Linux or macOS lane) of a program importing
   `std.async.future` and awaiting through `await_now<T>` is admitted by the
   compilability analysis.
2. The ready/pending value fixture of
   `native_generic_future_value_erasure_2026_08_03.md` returns the published value.
3. A natively built compiler run with `SIMPLE_STAGE_FUTURES=1` produces the same
   parse / check-mode results as `SIMPLE_STAGE_FUTURES=0` on the three seams.

Then make `Awaited` the native default and delete `StageAwaitLaneV1`.
