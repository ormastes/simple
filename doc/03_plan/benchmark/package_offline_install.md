# Controlled native offline package timing

Run `python test/fixtures/pkg/benchmark_offline_install.py --self-check` for the tiny statistics/SDN smoke without launching Simple. The native benchmark is opt-in:

```text
python test/fixtures/pkg/benchmark_offline_install.py <native-simple> <archive.spk> --target=<host-triple> --temp-parent=<owned-scratch> --trials=7 --binary-source-commit=<known-binary-source-sha> --filesystem-description=<operator-description>
```

The default fixture is `@fixture/stream-pack@1.0.0`, library, with one uniquely named `lib/payload.bin`. Use `--package` and `--payload` only for compatible independently packed fixtures. Archives are bounded to 32 MiB because the existing independent signing fixture holds archive bytes; this is not the production client limit. OpenSSL creates disposable fixture signatures. No package is published and no server is started.

Correctness runs before measurement: actual cold activation, independent expected/installed payload SHA-256, warm success with the artifact unavailable, unchanged committed generation files, and corrupted-object digest refusal without activation. These invocations are excluded from sample arrays. No deliberate OS page-cache flush occurs; “fresh store” means a new package/worktree/cache root, not a cold kernel disk cache. The warm workload is already-active installation, not prepared-cache installation into another environment.

Each measured command is a fresh native process. Wall timing includes process startup, captured output and command completion; response parsing, assertions, pointer inspection and log writes occur afterward. Every sample must report its exact expected archive digest and activation status. Cold trials get independent stores; warm preparation is unmeasured. Median is recorded as exact decimal nanoseconds, p95 uses nearest rank, and raw samples remain available. Small trial counts produce coarse p95 values; the driver makes no confidence-interval or ecosystem speedup claim.

The SDN report records exact binary/archive/snapshot/binding/toolchain hashes, explicit binary source claim, version output, target, OS/machine/Python, storage location/device/free space and operator filesystem description. Logs and stores remain under the printed scratch root for inspection. File-level work counters, RSS, network-byte counters and decompression counts are uninstrumented and explicitly unavailable. Only observed CLI result counts are reported. Fixture policy expires after approximately 15 minutes; an expired or otherwise failing run produces no successful report. Keep workload/trial count within that window rather than weakening freshness.

The additional `observed_warm_invariants` record checks the active pointer, its generation receipt, and every installed regular file in the committed generation. It stores the number of checked files and replays. Each warm sample checks paths, reported filesystem device and file identity, file length, and modification time, with independent pointer and receipt SHA-256 checks. The entire committed generation is hashed before and after the warm sequence. The unmeasured unavailable-archive replay checks the same full content and metadata invariants. Hashing and filesystem observations occur outside measured subprocess time and can influence OS page-cache state. These observations demonstrate unchanged committed state at the checks; they do not count internal reads, writes, decode operations, or temporary work. The separate `--self-check` exercises same-size/same-time content changes and added files without running Simple.

## Windows run on 2026-12-01

The harness completed on Windows 11 build 26300, AMD64, using NTFS. It measured seven fresh stores and seven already-active generations with the 17,833,143-byte signed offline `@fixture/stream-pack@1.0.0` archive. The independent correctness checks confirmed payload bytes, an unchanged activation pointer with the artifact unavailable, and refusal of a corrupted object. Each measured command reported the expected digest and status.

| Workload | Median | p95 (nearest rank) |
| --- | ---: | ---: |
| Fresh store | 20.172 s | 20.974 s |
| Already active | 98.484 ms | 107.707 ms |

Fresh-store samples in nanoseconds were `20171549100, 19821304000, 20974384000, 20166421900, 19768117700, 20341076600, 20245748200`. Already-active samples were `93055000, 100229000, 103151300, 95278000, 98484000, 107707300, 96893200`.

The Windows package diagnostic was built from `2d01c7d87031d30a684760b80fc9a7655dcbb312` and had SHA-256 `20187feebf49cc7b4e654439bdabf64f87d15951bc2aa4cdd21092b09661fdfe`. Its optional version probe exited with code 1. Archive SHA-256 was `83b567f4b944e5a9f284daa7e43c635a42639961385149fb01be86fd9c931f7f`. The run used local signed metadata and an uncontrolled OS page cache. It measured end-to-end elapsed time for one package and did not instrument individual install stages.
