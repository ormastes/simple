# CS host provider facade exports

Status: CLOSED (2026-12-27)

Actual4cca CS closure reports missing print_raw and positionedfile names. CanonicalSoSix rawoutput alias and asyncIO reexports bind the existing syncIO positioned providers. Hostfixture then exposed an existing syncIO selfreexport for thread_sleep_ms without an imported provider. Canonical concurrent.thread.thread_sleep supplies the alias; concurrent.thread has no imports, so this adds no IOcycle. No appRT access or host implementation changed.

Real native fixture test/fixtures/lib/caret_cs_host_alias/main.spl verifies missingfile readErr/writefailure and successful SoSix terminalwrite. First failure retained at /home/ormastes/simple-phase4-web-a0-parallel-20261010/leaf-fixtures/cs-host-alias/evidence.json. Followup qualification UNEXECUTED.

**Revalidated 2026-11-02: still plausible because OPEN; changed-owner native qualification pending; no merged fix commit with a passing regression is cited in this doc.**

## Addendum 2026-11-11 — lane p3-caret1: FIXED — native qualification executed

Traversed on work/p3-caret1-20261111 (origin/release/1.0.0 tip 79d5af6723f6).

- Source fix 6320be38309 ("fix(io): bind canonical millisecond thread sleep
  facade owner") IS an ancestor of tip.
- Native build (Rust engine, `SIMPLE_NATIVE_BUILD_RUST=1`, llvm-mingw
  20260922-ucrt-x86_64 on PATH): `bin/simple.exe native-build
  test/fixtures/lib/caret_cs_host_alias/main.spl` — build exit 0
  (log: build/review/p3fix-caret1-20261111-logs/row4_native_build2.log).
- Fixture run: exit 0, stdout exactly `caret-cs-host-alias-ok`
  (log: build/review/p3fix-caret1-20261111-logs/row4_fixture_run.log).
  Exit 0 proves all three checks: missing-file read returned Err (not ok),
  missing-dir write failed (written < 0), and the SoSix `print_raw` alias
  emitted successfully.

The "seed cannot verify" caveat applied to the seed *interpreter*; the Rust
engine native-build path qualifies the changed owners natively, and it is green.

## Addendum 2026-12-27 — Wave 14 Lane C14-A: CLOSED

Verified on `linux_aarch64_thor` at base `1727048299f` using Phase 3a LLVM pure-Simple compiler `/tmp/carbon-selfhost-w13b/phase3-a/simple` (`sha256: e20aa7ff2f7a7c5149fe6e2a2561536ff281a491af5f98daeefe632f97c658cf`):

- Confirmed `src/lib/nogc_sync_mut/io.spl:126,173` bind and export `thread_sleep as thread_sleep_ms`.
- `test/01_unit/lib/nogc_sync_mut/io/io_facade_thread_sleep_ms_spec.spl`: `outcome=OK executed=1 passed=1 failed=0` (111s, `peak_rss=1549744KiB`).
- `test/01_unit/lib/nogc_async_mut/io/io_facade_positioned_file_spec.spl`: `outcome=OK executed=3 passed=3 failed=0` (128s, `peak_rss=1635472KiB`).
- `native-build --backend llvm --source src --entry-closure --entry test/fixtures/lib/caret_cs_host_alias/main.spl`: `BUILD1_RC=0` (160 modules, 137 objects, 265s), `RUN1_RC=0`, output `caret-cs-host-alias-ok`.
- `native-build --backend llvm --source src --entry-closure --entry tmp/c14a_sleep_probe.spl` (`thread_sleep_ms(200)`): `BUILD2_RC=0` (134 modules, 118 objects, 225s), `RUN2_RC=0`, `SLEEP_MS=206` (>= 200 ms), output `c14a-sleep-ok`.
- Close evidence: `reproducer=test/01_unit/lib/nogc_sync_mut/io/io_facade_thread_sleep_ms_spec.spl`, `prevention=test/01_unit/lib/nogc_async_mut/io/io_facade_positioned_file_spec.spl`.
