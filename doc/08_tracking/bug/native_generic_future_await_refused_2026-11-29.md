# Seed refuses a native build of the generic Future / await_now path; native compiler keeps the direct stage calls

- **ID:** native_generic_future_await_refused_2026-11-29
- **Priority:** P2 (blocks turning on the awaiting lane in a natively built compiler)
- **Status:** VERIFICATION_PENDING (held 2026-12-23, vpclean-l1). The parse and check-mode seams agree on Stage 2. Missing: the source reader seam (`FileReader.read_src`). See `doc/08_tracking/evidence/vpclean_l1_2026-12-23.md`.
- **Previous status:** fix-implemented-verification-pending (seed AOT directive-decorator skip + MIR reachability scoping implemented; awaiting deployed Rust seed rebuild); production seams gated (native keeps the direct call; the `=1`
  override is refused on native without the verification override). Native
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
decides the lane once per process (cached; `stage_await_lane_reset_v1()`
drops it) through `stage_await_lane_decide_v1`:

- AOT-native runtime (`process_runtime_is_aot_native_v1()` true) -> `Direct`,
  the pre-S1 direct stage call;
- interpreter or seed JIT -> `Awaited`;
- `SIMPLE_STAGE_FUTURES=0` forces `Direct`;
- `SIMPLE_STAGE_FUTURES=1` forces `Awaited`, except on an AOT-native runtime,
  where it is honoured only with `SIMPLE_STAGE_FUTURES_NATIVE_VERIFY=1` (the
  native verification run). Without it the override is **refused**: the seams
  stay direct and the refusal is reported once on stderr, so a native build
  never runs the generic Future path by accident.

The selector carries the tag `@workaround bug=native_generic_future_await_refused_2026-11-29`;
the seams branch on it. Both lanes are covered by `stage_async_v1_spec`
(including the native decisions and the refusal), `driver_parse_async_v1_spec`
and `driver_stage_async_v1_spec` (direct lane forced, results equal to the
awaiting lane).

## Accepted risk (owner decision 2026-11-29: land with the risk recorded)

The awaiting seams are the first generic `await_now<T>` call sites on the
compiler's default path. Under the gate a native compiler never executes
them, but it still has to **compile** them: whether a Linux or macOS native
build of the compiler admits and correctly lowers these `await_now<T>` sites is
**not yet verified** (this host has no native lane). If that build refuses or
mis-lowers them, the fix is in native generic specialization (or the sites
move behind a non-generic bridge), not in the gate.

## Follow-ups noticed in review (pre-existing, not changed here)

- Cache daemon trash-name collision: `_evict_file_v1`
  (`cache_daemon_queue_v1.spl`) names the trashed file `<name>.<pid>`, so two
  evictions of same-named files from one directory in one daemon process
  collide in `.trash`.
- Cache daemon give-up orphan: `_give_up_reply_v1` (`cache_daemon_queue_v1.spl`)
  writes nothing for a given-up reply that carries no bytes, so that waiter is
  never answered; and for a reply whose `.blob` was written but whose `.resp`
  never was, the `.blob` file stays behind with nothing naming it.

## Exit criteria

1. A native build (Linux or macOS lane) of a program importing
   `std.async.future` and awaiting through `await_now<T>` is admitted by the
   compilability analysis.
2. The ready/pending value fixture of
   `native_generic_future_value_erasure_2026_08_03.md` returns the published value.
3. A natively built compiler run with `SIMPLE_STAGE_FUTURES=1` produces the same
   parse / check-mode results as `SIMPLE_STAGE_FUTURES=0` on the three seams
   (run with `SIMPLE_STAGE_FUTURES_NATIVE_VERIFY=1`).

Then make `Awaited` the native default and delete `StageAwaitLaneV1`.

## Addendum 2026-12-08 (lane goal-a2-v6)

- Re-verified `test/01_unit/compiler/driver/native_generic_future_await_prevention_spec.spl` (`3/3` PASS in `--mode=interpreter` on ARM64 Linux).
- Fixed visibility of `atomic_int_*` wrappers (`pub fn`) in `src/lib/nogc_sync_mut/sffi/concurrent.spl` so `process_runtime_is_aot_native_v1()` in `process_ops.spl` resolves cleanly, unblocking `test/01_unit/compiler/driver/stage_async_v1_spec.spl` (`14/14` PASS, up from `10/14`).
- Deployed Rust seed `/home/yoon/dev/simple/bin/local/simple` (built `2026-12-05`, commit `f900ca27a82`) predates the `2026-12-07` `compilability.rs` / `execution.rs` fix, so seed rebuild + native `Future<T>` / `await_now` execution verification remains pending (`wait-verify`).

## 2026-12-18 Verification Check (`lane6_seed_w2`, `windows-x86_64`)

- **Verdict:** `verification_pending` (held on `41218f7ceb05cdf1a53cc475bae8cd2aa8f53686`).
- `cargo test -p simple-compiler --lib compilability::tests`: `32 passed; 0 failed`.
- `test/01_unit/compiler/driver/native_generic_future_await_prevention_spec.spl`: `3 total, 3 passed, 0 failed` (`RC=0`).
- `test/01_unit/compiler/driver/stage_async_v1_spec.spl`: `14 total, 14 passed, 0 failed` (`RC=0`).
- **Reason kept `verification_pending`:** Native AOT verification with `SIMPLE_STAGE_FUTURES=1 SIMPLE_STAGE_FUTURES_NATIVE_VERIFY=1` remains pending.

## 2026-12-21 Verification Check (`wave-e2`, `linux_aarch64`)

- **Verdict:** `verification_pending` (held at base `33830126f46bca03c42c22ff38d9a3f9bab297e7`, tip Rust seed `sha256: b85c5cfd21cb5af6d010806dcedfbfe85bd34b2d4868b7bc4d04e74952c36d6e`).
- **Phase 0 Cargo:** `cargo test -p simple-compiler --lib -- compilability::tests`: `32 passed; 0 failed`.
- **Interpreter specs (`--no-db --mode=interpreter`):**
  - `test/01_unit/compiler/driver/native_generic_future_await_prevention_spec.spl`: `3 total, 3 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/driver/stage_async_v1_spec.spl`: `14 total, 14 passed, 0 failed` (`RC=0`).
  - `test/01_unit/compiler/driver/driver_stage_async_v1_spec.spl`: `5 total, 5 passed, 0 failed` (`RC=0`).
- **Live native AOT probes:**
  - `<scratch>/future_value_probe.spl` (`Future<i64>.from_value(41).poll()`): `BUILD_RC=0` (3436344 bytes), stdout `ready=41`, `RUN_RC=30` (Exit criterion 2: PASS).
  - `<scratch>/await_local_probe.spl` (local `await_polls<T>`/`await_now<T>` over `std.async.future.Future`, built and run with `SIMPLE_STAGE_FUTURES=1 SIMPLE_STAGE_FUTURES_NATIVE_VERIFY=1`): `BUILD_RC=0` (3436472 bytes), stdout `direct=41 awaited=41`, `RUN_RC=0` (Exit criterion 1: PASS).
  - `<scratch>/await_probe.spl` (importing `compiler.driver.cache.stage_async_v1.await_now`): `BUILD_RC=1` (`E1034: cannot resolve import: module path segment 'compiler' not found` when compiled from outside the repo root).
- **Reason kept `verification_pending`:** Exit criterion 3 (running a natively built pure-Simple compiler with `SIMPLE_STAGE_FUTURES=1 SIMPLE_STAGE_FUTURES_NATIVE_VERIFY=1` vs `SIMPLE_STAGE_FUTURES=0` across the three seams and confirming equal parse/check-mode results, then making `Awaited` the native default and deleting `StageAwaitLaneV1`) remains unmet in this seed-only lane. Evidence: `doc/08_tracking/evidence/wave_e2_hir_interp_vp_closures_2026-12-21.md`.
