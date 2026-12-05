# Release 1.0.0 native Hello pilot, 2026-11-29

This pilot exercises the [performance recovery plan](../../05_design/compiler/perf/compiler_bootstrap_build_runner_performance_recovery.md) on a shared Linux ARM64 host. It uses a retained Stage 2 producer. A qualified current producer and a known-good historical comparison are still required for the baseline campaign.

| Input | Value |
|---|---|
| Release source | `e4249689582876a640a986f9b6886c260fce1249` |
| Main reference at capture | `e4ce64e689f8aae27769f7ee730befa1664bdb0a` |
| Stage 2 producer source pin | `7e773bd04faf0b96433c4509906048fd72739b25` |
| Producer lineage | `phase1_1795848050_phase2_1795849349`, `simple-bootstrap 1.0.0-rc.1` |
| Producer SHA-256 | `81213d00e5ed8e5236446ece0aeb6e94ca7882f5d7e34295415b4efaf2869a57` |
| Fixture | `test/03_system/app/compiler/feature/fixtures/minimal_native_compile_main.spl` |
| Fixture SHA-256 | `e1b4293c73fed2380887367aec7d4ba7b293275ed5baf6fb13428328c8513484` |
| Host | Linux `6.17.0-1032-nvidia`, aarch64, 20 logical CPUs, 121 GiB RAM, shared with other jobs |
| Build route | Cranelift with automatic per-file worker count. The successful follow-up logged 10 workers. |

Run from an isolated checkout at the release source above. Set `SIMPLE_LIB=src`, give the invocation private `XDG_CACHE_HOME` and `TMPDIR` directories, and use the retained producer. Leave OS filesystem caches in their normal state. The checkout started without its source inventory. Keep the same checkout and cache directories for the follow-up. GNU `time` reports maximum RSS in KiB. Process-tree peak was unmeasured.

```sh
fixture=test/03_system/app/compiler/feature/fixtures/minimal_native_compile_main.spl
"$producer" native-build "$fixture" --backend cranelift --no-incremental --output "$scratch/hello"
"$producer" native-build "$fixture" --backend cranelift --output "$scratch/incremental-hello"
"$producer" native-build --source "${fixture%/*}" --entry-closure --entry "$fixture" \
    --backend cranelift --output "$scratch/closure-hello"
```

Use the first command with a 55-second timeout for the cold probe and 120 seconds for its follow-up. Run the second and third commands twice each with the same output path within each pair and a 120-second timeout per invocation. Execute and hash each emitted artifact after a successful command.

| Invocation | Wall time (s) | Maximum RSS (KiB) | Result |
|---|---:|---:|---|
| Cold, `--no-incremental` | 55 s timeout | — | Exit 124. Inventory initialized. No completed build sample. |
| Follow-up, `--no-incremental` | 62.04 | 2,054,320 | Artifact published and exited 0. |
| Incremental, populate output | 58.65 | 2,050,756 | Artifact published and exited 0. |
| Incremental, unchanged positional repeat | 58.10 | 2,053,840 | Linked one object and published the same artifact. |
| Entry closure, populate output | 61.65 | 1,344,720 | Artifact published and exited 0. |
| Entry closure, unchanged repeat | 63.97 | 1,330,592 | Linked one object and published the same artifact. |

The cold inventory scan enumerated 103,418 entries and applied a 47,996-row inventory. In the successful follow-up, the log reached row 45,000 of that inventory in nine distinct decode progress sequences. These are build-log counts. They do not assign elapsed time to the decoder or establish whether the sequences came from the same process. The successful follow-up produced a 45,912-byte executable with SHA-256 `c0732a67903ec16402343d5948d5d9127fbc86819334ee7a7c3a5391227b2db8`.

Both positional incremental invocations produced the same SHA-256 as the successful follow-up. The repeat logged an eight-worker pool and linked one object. The positional command is outside the final-artifact receipt path in `native_build_warm_receipt_prepare`, which requires `--entry-closure` and an explicit output.

The explicit entry-closure pair also produced the same artifact digest. The repeat logged 43 decode progress lines at row 45,000 of 47,996, then linked and published one object. It did not report an exact final-artifact restore. The pilot did not capture which receipt eligibility or admission check prevented restoration.

The existing performance admission spec requires a qualified pure-Simple compiler, a producer-bound receipt, and recorded baseline budgets. This Stage 2 producer rejects the `test` CLI command. These observations establish neither a release performance gate result nor a measured speedup. Retain per-process trace evidence to attribute decode passes before changing source authority validation.

### Where the unchanged entry-closure run spent time

Of the repeat's 63.97 seconds, approximately 55.5 elapsed before the CLI generated the private staging name. The estimate subtracts the recorded wall time from the timing file's modification time to approximate process start, then compares that time with the Unix microseconds in the staging name. The first run reached the same point at approximately 53.4 seconds. These observations use host filesystem and wall-clock timestamps. The repeat's compiler progress log directly measured 2,028 ms in its final link phase.

The two link receipts recorded the same executable digest but different keys. Their linker arguments differed in the private output path and the path to the generated entry object. The native linker hashes the output path into the action key and looks up the receipt beside that output. Each invocation therefore looked in a different location. The CLI publishes the validated executable by renaming it to the requested output. The receipt remained beside the private staging name in both runs.

Both logs contain 20 coordinator pool messages. Without process IDs, those counts cannot distinguish separate launches from repeated output. The interval before final staging is the largest measured interval and still lacks a per-operation breakdown.
