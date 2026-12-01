# Controlled native offline package timing

Run `python test/fixtures/pkg/benchmark_offline_install.py --self-check` for the tiny statistics/SDN smoke without launching Simple. The native benchmark is opt-in:

```text
python test/fixtures/pkg/benchmark_offline_install.py <native-simple> <archive.spk> --target=<host-triple> --temp-parent=<owned-scratch> --trials=7 --binary-source-commit=<known-binary-source-sha> --filesystem-description=<operator-description>
```

The default fixture is `@fixture/stream-pack@1.0.0`, library, with one uniquely named `lib/payload.bin`. Use `--package` and `--payload` only for compatible independently packed fixtures. Archives are bounded to 32 MiB because the existing independent signing fixture holds archive bytes; this is not the production client limit. OpenSSL creates disposable fixture signatures. No package is published and no server is started.

Correctness runs before measurement: actual cold activation, independent expected/installed payload SHA-256, warm success with the artifact unavailable, unchanged pointer bytes/mtime, and corrupted-object digest refusal without activation. These invocations are excluded from sample arrays. No deliberate OS page-cache flush occurs; “fresh store” means a new package/worktree/cache root, not a cold kernel disk cache. The warm workload is already-active installation, not prepared-cache installation into another environment.

Each measured command is a fresh native process. Wall timing includes process startup, captured output and command completion; response parsing, assertions, pointer inspection and log writes occur afterward. Every sample must report its exact expected archive digest and activation status. Cold trials get independent stores; warm preparation is unmeasured. Median is recorded as exact decimal nanoseconds, p95 uses nearest rank, and raw samples remain available. Small trial counts produce coarse p95 values; the driver makes no confidence-interval or ecosystem speedup claim.

The SDN report records exact binary/archive/snapshot/binding/toolchain hashes, explicit binary source claim, version output, target, OS/machine/Python, storage location/device/free space and operator filesystem description. Logs and stores remain under the printed scratch root for inspection. File-level work counters, RSS, network-byte counters and decompression counts are uninstrumented and explicitly unavailable. Only observed CLI result counts are reported. Fixture policy expires after approximately 15 minutes; an expired or otherwise failing run produces no successful report. Keep workload/trial count within that window rather than weakening freshness.

Authored native benchmark has not run in this lane while builds are active. This is a reproducible measurement harness, not a measured performance result.
