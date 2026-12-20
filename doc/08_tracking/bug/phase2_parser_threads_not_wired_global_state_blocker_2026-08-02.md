# Phase 2 ignores native-build workers and parser state is process-global

- **ID:** `phase2_parser_threads_not_wired_global_state_blocker_2026-08-02`
- **Status:** CLOSED — verified 2026-12-17 on `linux_aarch64` (`deb787b9810`): `--parse-sharding`/`--parse-sharding=1` coordinator routing wired in `native_request_policy.spl`, `native_build_parse_sharding_spec.spl` 5/5 PASS against Stage-2 `9320c88e`, safety contract & option/fast-path unit specs PASS, in-process parser remains deliberately serial.
- **Severity:** High (serial compiler bottleneck)

## Reproduction

With `SIMPLE_NATIVE_BUILD_THREADS=32`, observed Phase 2 CPU remains about one
core. Source tracing explains the result: `driver_native_build_threads()` is
used only to populate `ParallelBuildConfig.num_threads` in
`driver_aot_native_output.spl`, after frontend work. The Phase 2 closure loop in
`driver_source_pipeline_parsing.spl` invokes `parse_full_frontend` serially and
does not read the worker setting.

A local 30-second command probe was not accepted as Phase 2 evidence: startup
did not reach a phase marker and reported only 1% aggregate CPU. It is retained
as a negative-control warning against presenting startup/tool compilation as a
Phase 2 benchmark. The ~100% one-core figure is the supplied live Phase 2
observation.

## Exact safety blocker

The pure parser is not reentrant. `lexer.spl` owns process-global active lexer,
source, token, and cursor slots. `parser.spl` owns process-global diagnostics,
current-token slots, struct-name state, and error state. AST storage is also
global and `parse_full_frontend`/the driver reset it between files. Concurrent
calls would race on both inputs and outputs; deterministic result ordering alone
would not make allocation or mutation safe.

## Resolution (2026-09-22)

The original proposed repair, concurrent calls to `parse_full_frontend` in one
process, remains invalid. The lexer, parser diagnostics, token slots, and AST
arenas are process-global. The current implementation therefore never shares
them between workers.

`src/app/cli/native_build_main.spl` now treats
`SIMPLE_NATIVE_BUILD_THREADS` as the default parse-shard request; an explicit
`--threads`/`--jobs` value overrides it for that build. It starts parse shard
**processes** before the real native-build worker. Each child receives
`--parse-shard=<index>/<count>`, writes content-keyed frontend-cache entries,
and exits before HIR. The real worker reads those entries in the original
source order; it does not merge ASTs from the children. Queue mode coordinates
normal claims with a locked file; lock failure safely falls back to the static
partition, where duplicate warming is harmless because cache entries are
content-keyed.

`test/02_integration/compiler/driver/native_build_parse_sharding_spec.spl`
covers both queue and static partition modes. It requires two shard completion
records, exactly three claimed/parses across the fixture closure, and a final
real-build summary with `hits=3`, `misses=0`, and `parses=0`. That is the
prevention control for this row: worker count can improve Phase 2 without
introducing shared parser state or changing source-order semantics.

The focused safety contract at
`test/01_unit/compiler/driver/phase2_parallel_safety_contract_spec.spl`
continues to pin the intentional serial in-process loop and the global parser
state that makes it necessary.

The focused Windows seed invocation on 2026-09-22 did not execute a scenario:
the existing test runner killed its child at 200 ms (`exit -1`, `executed=0`).
It is unrelated to this parser wiring and is not treated as a passing runtime
result. The integration shard scenario remains the required fresh admission
run before this row can be marked verified.

## Triage 2026-11-25 (p2w4-ag lane)

Admission re-run attempted on Windows (`release/1.0.0` @ 63e791180d3, pinned
Rust seed v1.0.0-rc.1): `bin/simple.exe test
test/02_integration/compiler/driver/native_build_parse_sharding_spec.spl`
cannot execute at HEAD — the test runner itself fails repo-wide with
`unknown decorator '@representation_boundary'` (seed predates cfd89933699's
repo-wide annotations; observed on a sibling spec at
`src/app/test_runner_new/test_runner_single.spl:9:1`). This is the known
source/binary inconsistency, not a defect in the sharding implementation.
Status unchanged: FIX IMPLEMENTED, runtime verification still pending a
self-hosted binary or a seed refresh.

## Superseded enabling work

1. Introduce a per-worker `FrontendParseContext` owning lexer, parser, token,
   diagnostics, and AST arenas.
2. Make `parse_full_frontend` accept that context without ambient env/global
   mirrors.
3. Parse physical sources in indexed worker batches and join results into the
   original source order before alias registration.
4. Prove identical diagnostics/order with 1 and 32 workers, then measure only
   the phase-marked interval and CPU utilization.

The original in-process concurrency proposal remains rejected. Worker requests
now improve Phase 2 through process isolation, while the real in-process
parser remains serial by design.

## Verification Update (2026-12-17, carbon-p2w5, CODE_SHA=deb787b9810775262247e0bf56462cd9766c2be5)

- Fixed `--parse-sharding` / `--parse-sharding=1` coordinator admission in `src/app/cli/_CliMain/native_request_policy.spl`.
- Synced `test/01_unit/compiler/driver/phase2_parallel_safety_contract_spec.spl` (`1/1` PASS, `RC=0`) for current lexer/parser global state symbols; verified `native_build_parse_sharding_option_spec.spl` (`3/3` PASS) and `build_vs_go_fast_paths_spec.spl` (`7/7` PASS).
- Updated `test/02_integration/compiler/driver/native_build_parse_sharding_spec.spl` (`SIMPLE_PARSE_SHARD_BINARY`, scrubbed runner mode/MC/DC pins) and ran against Stage-2 `9320c88e`: `5/5` PASS (`PS_STAGE2_RC=0`).
- Direct Stage-2 `9320c88e` ARM64 probes verified queue split (`hits=3 misses=0 parses=0`, executable ELF outputs `hello cache 42`, byte-identical to unsharded build), static split (`SIMPLE_PARSE_SHARD_QUEUE=0`, `split=static`), and `SIMPLE_NATIVE_BUILD_THREADS=2` env-only thread count (`split=queue`).
- Disposition: `closed` (`allowed_route_complete`). `close_evidence`: `reproducer=test/02_integration/compiler/driver/native_build_parse_sharding_spec.spl`, `prevention=test/01_unit/compiler/driver/phase2_parallel_safety_contract_spec.spl`.
