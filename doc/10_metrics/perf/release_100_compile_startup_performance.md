# Release 1.0.0 compile and startup performance

The end-to-end comparison uses the Linux x86-64 rung 1 compiler from [bootstrap run 46320145286](https://github.com/ormastes/simple/actions/runs/46320145286). The source revision was `e331beb4b80b5dddec8a473bfba2ddf749dd6578` and the compiler SHA-256 was `bbba4555acdbfb9a714b13f2539619ed8efa325e87cc6bc5bb90741cecb45032`. The measurements ran on a WSL tmpfs checkout.

## Compile time against Go

The Simple workload is `test/03_system/app/compiler/feature/fixtures/minimal_native_compile_main.spl`. Both toolchains used two workers. Simple used `native-build --backend cranelift --runtime-bundle core-c-bootstrap --threads 2`. The explicit closure run also passed `--source`, `--entry`, `--entry-closure`, and `--mode one-binary`. Go used `GOMAXPROCS=2 go build`. Each run executed the output and checked its result. Warm medians use three repeated builds. RSS is the maximum across those repeats.

| Build | Simple first success | Simple warm median | Simple warm max RSS | Go warm median | Go warm max RSS |
| --- | ---: | ---: | ---: | ---: | ---: |
| Explicit closure | 20.707 s | 4.547 s | 319,224 KiB | 0.320 s | 18,528 KiB |
| Default source selection | 93.735 s | 23.484 s | 687,044 KiB | 0.371 s | 17,888 KiB |

The explicit closure restored the final artifact on all three warm runs. Default source selection restored it on zero of three warm runs. The compile-time target remains open.

## Startup

The baseline measures process spawn through successful exit for each small native executable.

| Executable | Median | P95 | Bytes |
| --- | ---: | ---: | ---: |
| Simple | 1.351 ms | 1.548 ms | 45,336 |
| C | 1.176 ms | 1.478 ms | 15,888 |
| Rust | 1.495 ms | 2.017 ms | 4,485,080 |
| Go | 4.012 ms | 4.543 ms | 1,900,031 |

The baseline Simple executable SHA-256 was `26a875e67bfaf03b2bbf9d056c4417006196cb15680b238278c737c71b881ec4`. A separate replay pinned to one CPU reused captured Simple objects and strict native link arguments. Mold linked in 41.743 ms and produced a 45,336-byte executable with 1.235 ms median startup. LLD linked in 33.460 ms and produced a 19,768-byte executable with 1.132 ms median startup. The C control started in 1.111 ms in the same series. A six-input math control produced identical results with both linkers and retained `libm` when needed. The merged compiler still needs an end-to-end check of linker selection, executable startup, and peak RSS.

## Focused compiler and runtime results

- A native source authority executable measured an unchanged checkout refresh at 1.655 s after alias reuse. The previous control took 3.092 s. Both used the same 16,699-row inventory. The change kept its exact revision and skipped publication. A second control published a genuine alias-target edit and reused the new generation on the following unchanged refresh.
- A publication control reused the decoded, authenticated base rows after rechecking the stored digest. The isolated read step took 66.7 ms CPU versus 413.5 ms CPU in the old control, with one timed sample per variant. The control published a valid edit and rejected a deliberately corrupted generation.

The existing I/O parity workload used 16 iterations over 2 MiB inputs and five interleaved samples. Both Simple variants used the same compiled workload and native link inputs. The candidate replaced the C runtime object with one compiled from the release-integrated tree. Its executable SHA-256 was `1eaa4f591a258573c112f6b6758b88502733da4dfea44d18684a1ba8d67542ac`.

| I/O workload | Simple control | Simple candidate | C | Rust |
| --- | ---: | ---: | ---: | ---: |
| Read text | 1,746 ms | 693 ms | 160 ms |  |
| Mmap text | 3,832 ms | 1,102 ms | 158 ms | 14 ms |
| Positioned append | 2.92 ms | 2.68 ms | 1.70 ms | 1.93 ms |

Byte counts and checksums matched across the measured implementations. The positioned append output also matched by SHA-256. The same candidate matched the C output for the separate 64-iteration append control. The release-integrated registry self-check completed over 141 million lookups with zero false negatives. These measurements cover the relinked runtime. The runtime parity target remains open.
