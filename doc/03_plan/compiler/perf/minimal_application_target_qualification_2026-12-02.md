# Minimal application target qualification

**Source inventory:** release/1.0.0 at 879f159a34ab4ccc868119d06c6721566d3fe9a4.
**Status:** planned, no cross artifact or target execution claimed by this audit.

## Admission and ordering

1. Require admitted, source-matched host compiler with exact executable hash, source tree, runtime family, linker, target and real Hello compile/run receipt. Reuse the independent host bootstrap owner. Never relabel seed, fallback or older binary as current pure-Simple producer.
2. Run one minimal artifact build at a time while host CPU/disk are reserved. Stop if the target toolchain, runtime archive, sysroot or runner is missing, or if the compiler is not admitted. No broad bootstrap duplication or generated source modification.
3. Independently build M00, M10, M20 and M30 from the existing canonical fixtures in test/03_system/app/compiler/feature/fixtures. Preserve exact source and build flags. Do not substitute the older lowercase greeting or omit argv/flush semantics.
4. For each emitted artifact inspect actual binary machine, class, format, entry, import/NEEDED and ABI. Bind the artifact SHA256 and exact linker receipt to the requested target. A successful link alone is cross-link evidence only.
5. The existing test/03_system/app/compiler/feature/compiler_minimal_app_contract_spec.spl executes the native artifacts named by SIMPLE_MINIMAL_APP_BIN_DIR. Run it on the actual target with an admitted target runner, or execute the same exact manifest invocations directly through a supported emulator as a distinct emulation lane. The SSpec runs native targets directly; do not pass an emulator or foreign binary as the native program. Check all expected stdout/stderr bytes and exits, including zero/extra args, mismatch, spaces, quotes, empty Unicode and supplementary characters. No newline normalization.
6. Native-host timing and named peak memory are separate from emulated measurements. Use the established direct-launch/memory collector rather than wrapper elapsed or host peak RSS. No target performance ranking from QEMU relative to native execution.
7. Existing scripts/check/check-cross-compile-matrix.shs is the Linux-host full lint/test-runner matrix for supported triples and both linkers. Reuse its target/preflight/linker proof and bounded memory policy. That script uses --help for execution and cannot alone qualify the minimal-app contracts. For broader lint/test artifact qualification invoke its documented --builder and explicit --targets/--artifacts options, never claim M00–M30 acceptance from its exit status.

## Finite smoke matrix

| Lane | Target triple | Initial evidence scope | Availability gate |
|---|---|---|---|
| 1 | x86_64-pc-windows-gnullvm | Independently built M00–M30, PE machine/entry, direct native exact output, size/startup/peak working set/private commit | Current admitted Windows host compiler; existing startup owner |
| 2 | x86_64-unknown-linux-gnu | Independently built M00–M30, ELF machine/entry, native Linux exact output, size/startup/peak RSS | Admitted Linux producer or authorized cross artifact plus actual Linux host, valid sysroot/runtime |
| 3 | aarch64-unknown-linux-gnu | M00 and M10 cross-link proof, then exact M00–M30 through native hardware or validated qemu-user if available | Appropriate runtime/sysroot linker proof, actual qemu-aarch64 availability |
| 4 | i686-unknown-linux-gnu | ELF32 M00/M10, then M20/M30 if link and runner pass | Appropriate compiler-rt/libunwind/sysroot; actual qemu-i386, no libgcc dependency |
| 5 | riscv64gc-unknown-linux-gnu | ELF64 RISC-V M00/M10, then argv contract when runner available | Supported compiler-rt/sysroot and actual qemu-riscv64 |
| 6 | armv7-unknown-linux-gnueabihf | ELF32 ARM M00/M10, then argv contract when runner available | Supported runtime, sysroot and actual qemu-arm |
| 7 | aarch64-pc-windows-gnullvm | PE32+ ARM64 cross-link and imports | Actual ARM64 llvm-mingw/runtime; native ARM64 device for execution |
| Subsequent | FreeBSD, SimpleOS, freestanding, remaining supported widths | Explicit target-specific acceptance | Actual loader/guest/board and runtime capability, not host substitution |

For GNU Linux x64, arm64, i686, riscv64gc and armv7 the triples are from the existing cross-compile matrix. Record actual supported triple names from the producer's target registry at execution. Win ARM64 remains construction-only without a native target. The existing matrix also lists FreeBSD, SimpleOS and bare metal, but those are deferred until the hosted smoke lanes have valid artifacts. Firmware has no ordinary process argv/exit; use the existing board-specific marker contract, not these hosted fixtures.

## Existing acceptance and receipt

| Gate | Required evidence |
|---|---|
| TGT-01 | Source/producer identity, exact runtime and linker, literal entry/flags, artifact hash, no fallback |
| TGT-02 | Actual format, class, machine and imports; reject wrong-machine, missing/empty executable, libgcc where forbidden and stale link receipt |
| TGT-03 | M00 zero stdout/stderr and exit 0; M10 exact 12 LF bytes; no stdout normalization |
| TGT-04 | M20/M30 exact values and error exits from manifest, direct argv, native quoting/Unicode |
| TGT-05 | Unsupported runner/toolchain gets explicit unmeasured/blocked status, not PASS or zero latency |
| TGT-06 | Artifact/deployment closure, native elapsed and named memory metric in separate timing/profiling receipts |

Use the existing modern SSpec (canonical minimal application contract) rather than a second duplicate fixture implementation. The prior native runner preflight did not reach assertions; actual target execution remains pending. Retain raw stdout/stderr, exit, engine/format receipt, exact argv, clock/collector, cache state, and all negative gate reasons.

## Availability snapshot

Windows: clang, clang-cl, llvm-readobj and x86_64-w64-mingw32-clang are visible. No qemu-system-x86_64 or qemu-aarch64 was found in Windows PATH. Local toolchain directory contains Linux musl sysroot directories for x86_64, x86, arm64 and RISC-V; presence does not prove ABI, target runtime or linker readiness and is not equivalent to GNU sysroots.

WSL ubuntu-p2 is installed but was stopped at inspection. No WSL startup or cross-build was requested by this lane while the admitted host compiler owner reserves resources. The historical WSL environment had restarted during earlier component work; all new receipts must be saved on persistent storage. Current GNU target sysroots, qemu-user binaries, actual runtime archives, host producer and native execution remain unverified. Do not trigger a broad cross build until the host gate and actual resources are established.

This is a finite test plan, not a claim of current target support. Run the independent lowest-cost successful hosted target first, record construction and execution separately, then widen only within available resources.
## Retained Linux P1 diagnostic, 2026-12-05

A retained x86-64 Linux P1 from CI run 47112955590 independently built the four Simple fixtures using its ordinary LLVM native-build entry, one-binary mode and core-c-bootstrap runtime bundle. The runtime sources, backend plugin ABI headers and counterpart SDK headers came from 0420ce10. The hosted entry initialized the actual runtime. C and Rust controls implemented the same fixture contract, including failed writes and argument errors. All three languages passed all 19 cases for exit code and exact stdout/stderr. The Go toolchain was unavailable in this WSL environment.

Each timing measures one direct process launch through exit with captured stdout/stderr, following two warmups with 30 observations per executable. The language order rotated within each fixture. M20 and M30 received World. The p95 is the nearest-rank observation. C used Ubuntu clang 18.1.3 with -O2, section GC and stripping. Rust used rustc 1.100.0 with optimization level 2 and symbol stripping. The Simple sizes describe ordinary emitted files, which retain symbol tables. Sizes are exact artifact bytes with those settings.

| Fixture | Language | ELF bytes | .text | .rodata | .data | .bss | Median ms | p95 ms |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| M00 | Simple | 23,080 | 4,640 | 1,448 | 896 | 49,467 | 1.380 | 1.539 |
| M00 | C | 14,360 | 243 | 0 | 8 | 8 | 1.253 | 1.454 |
| M00 | Rust | 332,432 | 238,579 | 21,644 | 2,632 | 194 | 1.582 | 2.067 |
| M10 | Simple | 84,032 | 25,232 | 216 | 912 | 533,505 | 1.537 | 1.886 |
| M10 | C | 14,520 | 338 | 13 | 8 | 8 | 1.219 | 1.478 |
| M10 | Rust | 336,352 | 240,915 | 21,860 | 2,632 | 194 | 1.513 | 1.694 |
| M20 | Simple | 90,016 | 29,456 | 216 | 912 | 533,521 | 1.455 | 1.723 |
| M20 | C | 14,528 | 441 | 83 | 8 | 8 | 1.302 | 1.707 |
| M20 | Rust | 336,384 | 241,235 | 21,844 | 2,632 | 218 | 1.561 | 1.860 |
| M30 | Simple | 90,888 | 29,904 | 216 | 912 | 533,521 | 1.483 | 1.760 |
| M30 | C | 14,528 | 579 | 57 | 8 | 8 | 1.302 | 1.550 |
| M30 | Rust | 338,728 | 242,739 | 21,908 | 2,632 | 218 | 1.621 | 1.986 |

All C executables list libc.so.6 in DT_NEEDED. The Rust controls also list libgcc_s.so.1 and ld-linux-x86-64.so.2. Simple M00 lists libc.so.6 and ld-linux-x86-64.so.2, with libm.so.6 added for M10–M30. The .bss column measures zero-initialized virtual section size. Lifecycle peak RSS and current-release qualification remain open. The WSL process timings do not measure compile latency.

## Retained Windows diagnostics, 2026-12-05

The published Windows x86-64 MSVC RC71 P4 compiler (SHA-256 3cc67ee38ab1fdf46576b671f47ae6fa429f18d30dd8dc2dacc66ff4490b183f) independently built M00 through native-build with the LLVM backend, core-c-bootstrap runtime bundle and ordinary hosted entry. A private copy of the A01 runtime cache contained 45 verified content-addressed objects. The build log recorded 45 direct-header cache hits. The resulting AMD64 PE (SHA-256 0292f3ade80b9483180522499e83cb7ca1fdffbe1acb5a6303267e21e2689854) exited 0 with empty stdout and stderr.

| Windows M00 artifact | File bytes | Median launch ms | p95 ms |
|---|---:|---:|---:|
| Simple RC71 | 488,960 | 45.400 | 2,618.885 |
| C | 10,752 | 39.291 | 1,287.162 |
| Rust | 122,880 | 46.566 | 1,327.255 |
| Go | 1,227,264 | 47.947 | 1,445.714 |

The direct subprocess controller measured launch through exit with captured output, two warmups and 20 observations per artifact, rotating the language order. Comparator SHA-256 values matched their prior Windows correctness receipts. The long tails prevent a reliable language ranking. The table gives file sizes as built. The RC71 hosted Windows composition and each comparator's original toolchain settings differ from the Linux artifacts and their stripping settings. The Windows measurement applied no additional stripping. The Simple PE imported KERNEL32.dll, WS2_32.dll, MSWSOCK.dll, VCRUNTIME140.dll, and UCRT API sets for stdio, environment, string, runtime, heap, math and locale.

RC71 also attempted M10. It exited with Windows access violation 0xC0000005 during frontend work, with host_path.spl the last file logged. The retained RC75 MSVC compiler (SHA-256 7e957cf7999b891de91709f8f5b3837059bf17a4894a63a462d470315e20386a) attempted M10, M20 and M30 independently with a private runtime cache containing 53 verified objects. All three MIR workers reported 0xC0000005 before claiming any module; the compiler refused the unbounded unsharded fallback. None produced a PE. The Hello, argument and greeting cases therefore remain open on Windows, as does qualification with a current Windows producer.

## Default print and direct ANSI companions, 2026-12-06

The retained x86-64 Linux P1 producer from CI 47112955590 independently built the repository's M10 default-text fixture through its ordinary LLVM native-build hosted entry with the core-c-bootstrap runtime (0420ce10). The single Simple statement `print "Hello World"` produced exactly `Hello World\n`, empty stderr and exit 0. Redirecting stdout to /dev/full also gave empty stderr and exit 0. Keep the checked byte-output M10 as the fixture for write failures.

| M10 application | ELF bytes | .text | .rodata | .data | .bss | Launch median ms | p95 ms |
|---|---:|---:|---:|---:|---:|---:|---:|
| Default text print | 23,488 | 4,736 | 1,464 | 896 | 49,467 | 1.262 | 1.471 |
| Checked byte output | 84,032 | 25,232 | 216 | 912 | 533,505 | 1.462 | 1.751 |

The WSL comparison used two warmups followed by 20 fresh direct launches of each artifact through exit, alternating order and capturing stdout/stderr. The print executable called rt_println_str and listed libc.so.6 and ld-linux-x86-64.so.2 in DT_NEEDED. The checked writer also listed libm.so.6 and retained the byte-buffer packing path, rt_mem_guard_slots and rt_enum_intern_table. Both included the renderer startup check. The .bss figure describes a virtual section and does not measure resident memory.

The core-C print and println string entry points return void. The lower-level rt_fd_write takes an explicit pointer and length, can return a short count, and returns -1 on Windows in this runtime owner. It does not establish a portable checked-text stdout API. The verified public descriptor writer takes a byte array and returns a success flag. A checked-text companion would need a supported text representation and portable complete-write and failure semantics.

### U01 direct ANSI-owner profile

The [direct terminal-mode fixture](../../../../test/05_perf/fixtures/tui_startup/direct_ansi_entry.spl) introduced in [PR #14584](https://github.com/ormastes/simple/pull/14584) imported the four ANSI producers from their canonical owner. The historical P1 processed two source files and produced a 66,320-byte ELF. The executable exited 0 with empty stderr. Its six newline-terminated stdout records contained alternate-screen entry, cursor hide, Simple TUI, cursor show, alternate-screen exit and UI closed. The four controls had hex bytes 1b5b3f3130343968, 1b5b3f32356c, 1b5b3f323568 and 1b5b3f313034396c, respectively.

The existing screen-facade fixture selected a 126-file source surface. Its emitted application object matched the direct fixture's application object byte for byte (SHA-256 a8fe76d9fbe03f9d13e49c14879d6d2b62f0b2115120f68aad22937a82950c02). The full facade build reached its 300-second limit. Across 20 direct companion launches, completion median/p95 were 1.831/1.914 ms. The controller observed the complete stdout sequence at 1.842/1.924 ms median/p95. Observation could occur after exit. Actual terminal presentation and current product qualification remain unmeasured.


## Six minimal application variations on Linux and Windows

This replay used the retained Linux x86-64 P1 and Windows x86-64 RC71 executables described above. Every cell gives executable bytes / median milliseconds / p95 milliseconds. The controller rotated executable order, captured stdout and stderr, and checked exact output and exit status on every launch. Each available executable had two warmups and twenty timed launches on a shared host. Timing covers direct process launch through exit. M20 and M30 received `World`.

| Simple fixture | Linux x86-64 | Windows x86-64 |
|---|---:|---:|
| M00 empty main | 23,080 / 1.351 / 1.407 | 488,960 / 68.876 / 1585.101 |
| M10 checked greeting | 84,032 / 1.539 / 1.737 | Unavailable |
| M20 owning argument, silent success | 90,016 / 1.449 / 1.820 | Unavailable |
| M30 owning argument, checked greeting | 90,888 / 1.477 / 1.606 | Unavailable |
| M10 checked leaf output | 83,192 / 1.534 / 1.676 | Unavailable |
| M30 borrowed argument, checked greeting | Unavailable | Unavailable |
| Additional default print, unchecked | 23,488 / 1.284 / 1.475 | Unavailable |

M10 leaf preserves the failed-write contract. Default print returns success on `/dev/full`. Windows M10, M20 and M30 build failures are recorded above. The public argument API returns owned text, so the borrowed M30 row still requires a lifetime-aware API on both targets.

| Reference executables | M00 | M10 | M20 | M30 |
|---|---:|---:|---:|---:|
| Linux C | 14,360 / 1.239 / 1.391 | 14,520 / 1.252 / 1.574 | 14,528 / 1.251 / 1.465 | 14,528 / 1.273 / 1.559 |
| Linux Rust | 332,432 / 1.572 / 1.797 | 336,352 / 1.629 / 1.790 | 336,384 / 1.534 / 1.733 | 338,728 / 1.562 / 1.792 |
| Windows C | 10,752 / 65.532 / 1514.444 | 10,752 / 65.927 / 1581.968 | 10,752 / 66.230 / 115.088 | 11,264 / 66.422 / 1762.808 |
| Windows Rust | 122,880 / 67.833 / 1402.504 | 126,464 / 74.000 / 1644.738 | 132,096 / 69.006 / 1469.060 | 135,680 / 68.130 / 85.888 |
| Windows Go | 1,227,264 / 77.646 / 1625.758 | 1,496,064 / 78.989 / 135.760 | 1,497,088 / 80.402 / 1569.046 | 1,497,088 / 81.425 / 1561.487 |

### Argv publication and checked output

Linux M00 (`eca460a8`) contains a three-byte application main. Its hosted entry also calls renderer preinitialization, `spl_init_args`, the startup-extension hook, runtime initialization and shutdown. With no application arguments, the runtime publishes argv[0] in inline storage and installs the crash handler. M00 exited 125 for an absent declared extension and exited 0 when the same token followed `--`. The tested Windows x64 strict Hello binaries both occupied 13,824 bytes with and without argv publication. An initializer lost its arguments in the omission control. A compile-time omission decision requires coverage of the application, initializers and selected runtime. [Windows component controls](windows_strict_hosted_startup.md)

The retained Linux P1 also built the checked M10 from source dependencies at `561151a9` using the core-C runtime from `0420ce10`. Ordinary `.bytes()` creates tagged integer slots. The descriptor writer packs and validates them before writing. Replacing the fixture's extraction with `boxed_text_bytes_checked` preserved successful and failed writes but increased ELF size from 83,552 to 84,752 bytes. Both ELFs retained the generic write fallback, guard slots and enum table, with 533,505 bytes of virtual `.bss`.

A separate native workload wrote the same payload to a descriptor in both modes. After two warmups, fifteen alternating launches of ten 2,048-byte writes had median/p95 times of 2.188/2.462 ms for `.bytes()` and 1.530/1.747 ms for packed extraction. Both registered 41 heap objects across those writes. An experimental writer that bypassed its buffer-selection helper for packed data increased ordinary M10 to 85,000 bytes and failed its first packed 12-byte write. The existing writer passed that control.

### Windows x64 empty executable size attribution (2026-12-06)

The historical RC71 Windows M00 was 488,960 bytes and its C peer was 10,752 bytes. Both PE32+ images use 1,024-byte headers, 512-byte file alignment and 4,096-byte section alignment. Neither contains a debug directory, COFF symbol table or appended overlay. RC71 linked through the Microsoft CRT startup entry point and LLVM LLD with `/OPT:REF,ICF /DEBUG:NONE`.

| On-disk section | RC71 M00 bytes | C M00 bytes | Difference |
|---|---:|---:|---:|
| .text | 349,184 | 4,608 | +344,576 |
| .rdata | 66,560 | 3,584 | +62,976 |
| .data | 3,072 | 512 | +2,560 |
| .pdata | 4,608 | 512 | +4,096 |
| .tls | 62,464 | 0 | +62,464 |
| .reloc | 2,048 | 512 | +1,536 |
| **Total difference** | | | **+478,208** |

Recompiling the one-function M00 with RC71 reused all 45 runtime cache entries. Replaying the 47 captured COFF inputs with LLD maps reproduced the original executable byte for byte apart from the COFF timestamp. Simple imported 103 names across 11 DLLs and had 345 unwind records. C imported 32 names across nine DLLs and had 15 unwind records.

The largest contributor was `runtime_audio.obj`, with 332,776 bytes of code, 30,288 bytes of read-only data and 3,468 bytes of unwind entries. Ordinary read-only and writable data sections of 18,408 and 1,376 bytes contained 506 and 99 relocations. These roots retained a 24,211-byte FLAC decoder routine through `ma_flac_ds_read` and a 15,413-byte MP3 decoder through `ma_mp3_ds_seek`. The empty program had no audio calls.

| Audio object experiment with the other RC71 inputs fixed | Empty M00 bytes | Audio consumer bytes |
|---|---:|---:|
| Historical loose object | 488,960 | — |
| Historical object in a one-member archive | 97,280 | 595,456 |
| Audio source recompiled with clang-cl 23.1.2, /O2 /Gy /Gw- /MD /std:c11, loose | 488,960 | — |
| Same compilation with /Gw, loose | 97,280 | 536,576 |
| Same /Gw object in an archive | 97,280 | 536,576 |

The release source at `eda01420` already passes `/Gy /Gw` in the MSVC runtime compilation path. The audio source blob `152bbe8a6d4a415376c3557f65cbb24c83fa31ce` matched the fixture and release trees. Switching only `/Gw` removed 391,680 bytes (80.1%) from the historical link. Every populated cell launched on Windows and returned zero. The native audio consumer checked the uninitialized state, initialized the engine, set and read master volume 0.375, shut down, and verified the backend returned to its uninitialized state. Omitting the historical provider yielded an empty executable identical to the archived-provider result and failed the audio consumer link on undefined audio symbols. Full current-compiler qualification remains open.

| Same 47 M00 objects with /Gw audio and 18 sealed libraries | PE bytes | Sections | Unwind records | Native M00 |
|---|---:|---:|---:|---|
| LLD | 97,280 | 6 | 56 | exit 0, empty output |
| Retained pure-Simple COFF linker | 98,816 | 11 | 56 | exit 0, empty output |

All 18 supplied archive hashes matched their original installed copies. The pure writer used separate .xdata, .gehcont, .rtc, .idata and zero-raw .bss sections. Its file was 1,536 bytes larger. Both images had a 62,336-byte TLS template with 21 nonzero bytes and 57,744 trailing zero bytes. LLD recorded TLS directory characteristics 0x500000 and the pure writer recorded zero. Both recorded zero in SizeOfZeroFill. TLS callback and alignment parity require independent threaded controls.

In the historical map, 53,400 TLS bytes came from the process runtime, including two pipe-read buffers with 24,592-byte symbol intervals. The native and dynamic-loading runtimes contributed another 4,464 and 4,352 TLS bytes. The .data section's 14,004,440-byte virtual size includes two 4 MiB GPU queue text arrays and a 1.5 MiB thread-pool handle table. Only 3,072 .data bytes occupy the file. Resident memory and process-startup cost require separate measurement.

SHA-256 identities for the historical Simple and C PE files are `0292f3ade80b9483180522499e83cb7ca1fdffbe1acb5a6303267e21e2689854` and `fa4e3ddfbc0e577f6f8e466bfd79346b23e399971a8ea63d9d8651c4b410cb81`. The matched /Gw LLD and pure outputs are `b9dc5499da3743c7a2b1d2c4466837eb5605471768c1eefe604ad378dcd3c53b` and `454bd24f6dd3278dd1efeae83bafacc92dd4298ca1447cdf831dc593aeaa110f`. The retained pure linker harness is `e1c3e2dde3b12fb08afd8bbf20e545a68ab239e21a37f119118d21c3bb4680ce`.

### Windows and Linux resident pages in the minimal program (2026-12-06)

The Windows replay used the RC71 M00 application, startup object and historical runtime inputs. It substituted the five runtime owners `runtime_native`, `runtime_process`, `runtime_thread`, `runtime_dynload` and `platform/async_driver` compiled from `a7ab41bb` with clang-cl 23.1.2 and the core-C MSVC `/O2 /Gy /Gw /MD` settings. The sixth substitution was the preceding `/Gw` audio object, whose source blob also matches `a7ab41bb`. The pure writer was built from the component reviewed at `7752febc`. Each linker received the same 47 objects for each program and the same 18 sealed library files. The rebuilt LLD outputs matched the installed-library replay except for the COFF timestamp. This is a mixed-source component comparison. Full current-compiler qualification remains open.

| Native Windows program | LLD file bytes | Pure file bytes | TLS template bytes in both | LLD / pure TLS raw bytes |
|---|---:|---:|---:|---:|
| M00 | 27,648 | 29,184 | 128 | 512 / 512 |
| Split-pipe consumer | 99,840 | 52,736 | 49,400 | 49,664 / 512 |

All four launched and exited zero. The pipe consumer spawned a child with independent stdout and stderr. The child split a three-byte UTF-8 character on stdout and a four-byte character on stderr across writes, waiting for a parent acknowledgement between them. The parent verified both decoded strings and closed the child. Both stream buffers appeared in its LLD map. In M00 neither stream buffer, the PTY read buffer, either 4 MiB GPU queue text array, nor the 1.5 MiB pool handle table survived. The pure M00 image has a 145,272-byte virtual .bss with zero raw bytes. LLD combines the remaining data into a 145,656-byte virtual .data with 512 raw bytes.

**Working-set observations.** Separate, instrumented Windows controls paused in a CRT initializer and at Simple main. An external parent called `QueryWorkingSetEx` while the child waited. Counts below cover complete 4 KiB pages inside the specified intervals unless marked otherwise. The original executable sizes in the table above exclude instrumentation.

| Windows checkpoint at Simple main | Complete .data pages resident / covered | Active main-thread TLS |
|---|---:|---|
| Historical owners with the /Gw audio object and GPU positive control | 3 / 3,414 | All 14 complete template pages resident and private |
| Six substitutions with an empty checkpoint and no GPU calls | 2 / 38 | The 128-byte template intersected one private resident page |

At the historical checkpoint each 4 MiB GPU queue had **0 / 1,023** complete interior pages resident. After the control enqueued and submitted 16 packets, each had **15 / 1,023** resident. The thread-pool table stayed at **0 / 383**. Both pipe buffers already had all five of their complete interior pages private and resident at the CRT checkpoint. A separate aligned two-page control gained exactly one resident page after a single deliberate write. Working-set membership measures residency at that instant. Static buffer declarations alone do not establish process RSS or a count of reads.

The retained Linux M00 contains a 49,467-byte .bss and an ELF TLS segment with four initialized bytes and 48 virtual bytes. A preload observer bracketed the existing hosted main. The parent inspected page presence, cleared soft-dirty flags before the call, and inspected them again after it returned. Of 11 complete .bss pages, zero were present before the call and one was present and newly written afterward. The only nonzero bytes on that page (RVA 0xa000) belonged to `rt_core_argv` and `rt_core_argc`. The seven complete pages of `core_float_slab_dir` and the complete interior page of each 8 KiB immortal registry table remained absent. A deliberate write to the observer's own control page set both its present and soft-dirty flags. The observer's memory is outside these application-section counts.

SHA-256 of the pure M00 is `1b493c2250df201be09ed481f82d852bf51eaa89fdae8100c7bf3be68ae235cb`. The pure pipe consumer is `fc1786347c5761fb5e9f2291e4062973eaea508462dd8aa4e99756e42d09b7e6`. The ordered input-object digest lists, hashed as concatenated binary SHA-256 values, identify the M00 and pipe replays as `4fc5ac3dc9c0a862d6b23244982cef7f0e208a0901502e2547e13024a84e0f72` and `63bce0e68c534663bf517360a6e38b8c35cbb91232382e9006032f94d18e2be0`.


### Spy, loader and argument paths in the minimal executables (2026-12-06)

The measured Linux M00, M10, M20 and M30 carried no XRay map sections or named Spy/XRay hooks. The Windows M00 link map contained neither the resident XRay startup hook nor the native trampoline. Linux M00/M10 omitted `rt_cli_get_args`, `spl_arg_count` and `spl_get_arg` from their symbol tables. The argument-consuming M20/M30 retained all three. None of the four retained the named declarative CLI parser or file-mapping API. M00 still executes hosted argument publication, renderer preinitialization and the startup extension check before its three-byte release application entry.

An explicit development-profile control used the same P1 compiler from run 47112955590, M00 source, Linux LLVM backend and core C runtime sources from `0420ce10`. Enabling `--xray` grew the final ELF from 30,144 to 118,904 bytes and `__simple_main` from 7 to 29 bytes. Only the enabled ELF contained `__xray_init`, `xray_instr_map`, `xray_fn_idx` and `simple_xray_semantic_v1`. Both executables exited 0 with empty output and created no files in an empty working directory under the default tracing environment. This control measures the cost of including XRay instrumentation. A recording session would require independent evidence of captured events. The plain and enabled ELF SHA-256 hashes are `5da0e1d12094c09dcf1c07a23048fb8a4d272fcd73d5dcbc3d80e5ebcd77f537` and `7f4a684503d65fa1a385f1c54228e6ced885d21f6508c51c4669e4373704be46`.

The Linux SIGPROF sampler is a separate opt-in constructor. Loader diagnostics showed only the ELF loader and libc initializing in the default M00. A valid library supplied as `--startup-extension=PATH` loaded and called its initializer. Placing the same token after `--` left it application-owned. Setting `SIMPLE_PROF_SAMPLE_FILE` created a sample file. The short run establishes activation, without a claim about the number of sampled PCs. Both Windows M00 linkers also exercised the positive extension initializer and the delimiter control.

M10, M20 and M30 import `mmap` and `munmap`. Disassembly identifies the guarded allocator among the callers. A test observer counted no program-visible libc mapping calls during the four default application runs. With `SIMPLE_MEM_GUARD_RATE=1`, the same M10 printed its expected output and made two anonymous mappings. These counts cover calls crossing the observed libc interface, excluding the ELF loader's internal mappings.

A seventh Windows object substitution rebuilt `platform/async_windows.c` from `26a5d1f4` with the release's existing clang-cl options. On that exact source, changing only `/Gw-` to `/Gw` reduced the mixed-input LLD M00 from 27,648 to 18,944 bytes. With `/Gw-`, the empty program retained `iocp_vtable`, receive, send, sendfile and poll. With `/Gw`, the vtable disappeared and imports fell from 87 to 64. Separately instrumented M00 controls confirmed that WS2_32.dll and MSWSOCK.dll were loaded with the historical async object and absent with the current object at both CRT initialization and Simple main.

| Same 47 object inputs per case and 18 sealed libraries | LLD file bytes | Pure file bytes | Imports per linker | Native Windows result |
|---|---:|---:|---:|---|
| M00 with seven substitutions | 18,944 | 20,480 | 64 across 9 DLLs | Both exit 0 with empty output |
| IOCP driver consumer | 28,672 | 30,720 | 92 across 11 DLLs | Both create the IOCP driver, complete the submitted timer and destroy the driver |

Against the 10,752-byte Windows C control, the 18,944-byte LLD Simple M00 adds 2,048 raw bytes in .text, 5,632 in .rdata and 512 in .tls. These three sections account for the full 8,192-byte difference. The C control imports 32 symbols across nine DLLs.

Import sets matched within each pair. Both M00 files contain 6,656 raw bytes of .text. The pure writer emits separate aligned .xdata, .gehcont and .rtc sections that together account for 1,536 bytes. Its .rdata plus .idata totals the same 9,216 bytes as LLD's .rdata. In separate checkpoint controls, both linkers loaded seven images for M00 and ten for the IOCP consumer. The two networking DLLs were present at both IOCP checkpoints. These are historical RC71 application and startup inputs with selected runtime-object replacements. Integrated current-source size and startup qualification remains open.

The pure and LLD M00 hashes are `f645d5d41e46e324969385c1fc3b559cc4a5a273a9b138e1fc6e5df3e770a0d5` and `9487f31bbe5598cd96caeaa8f06ba31e116615908ee884d7fc01e8da6b142820`. The corresponding IOCP hashes are `6282ed7c4eccab512888189dc54ca11094e0f0965a8147fa1d11e2ce261f5723` and `964976a7327277e305c11d140e19e791e8ee3d2bb0316ada7452f3129c06ff4c`.

### Linux smoke candidate, current C runtime and matched ELF linkers (2026-12-06)

Run 47627857821 built compiler SHA-256 `ef38c16477aaa12d54fcde760335fa43f397b8c1b30602e6fb5e4a5b696874cd` from `676eb35feeaf2c7c35576942681accd2d67ea7b5`. Stage2 rejected it when the full CLI build timed out at status 124. The separately retained compiler and runtime receipts matched on run, attempt, commit, snapshot, seed, candidate and capsule identities. The four existing entry fixtures matched their earlier SHA-256 values. This is application-level diagnostic evidence.

The first M00 build supplied the explicit frozen archive pair and stopped at runtime source discovery. The successful build used that same pair plus the normal linker’s C sources, backend plugin ABI headers and counterpart SDK headers from the exact commit (Git archive SHA-256 `c3d71682224dab931502639cf5c974fb879299c752cc53099602765aa952d480`). Each compiler process opened both archives. The captured M20 final mold command linked 53 cached C runtime objects, 9 application objects, a generated entry object, 5 system CRT objects and system libraries. Neither retained archive was a final M20 linker input.

The C comparison used clang 18.1.3 with `-O2 -Wl,--gc-sections -s`. The Simple sizes are from normal `--profile=prod --opt-level=standard` builds without an explicit strip flag. Each median covers nine direct warm process launches under WSL Linux x86-64, alternating the Simple and C executables. Each peak is a separate GNU time lifecycle observation in KiB. Small-process peaks include a collector-dependent floor.

| Fixture | Simple / C file bytes | Simple / C spawn-to-exit median ms | Simple / C peak KiB |
|---|---:|---:|---:|
| M00 empty main | 49,504 / 14,360 | 1.443 / 1.205 | 1,308 / 668 |
| M10 checked Hello World | 84,752 / 14,520 | 1.496 / 1.290 | 1,312 / 1,336 |
| M20 validate one argument | 91,088 / 14,528 | 1.419 / 1.253 | 1,324 / 1,320 |
| M30 greet one argument | 91,976 / 14,528 | 1.608 / 1.327 | 1,332 / 668 |

All applications passed byte-exact stdout, stderr and exit checks. M20/M30 also passed missing-argument checks. M20 rejected a wrong argument, M30 greeted the alternate name, and M10/M30 returned status 1 for unwritable stdout.

M10 took 92.945 s with a cold C cache. M20 and M30 each started with a fresh application cache and reused the same C cache. Their 54 cached C objects kept the same inode, size and mtime. The full builds took 41.332 and 41.037 s. M20 spent 20.953 s compiling the first eight library modules. Its final worker reported 268 ms for the link phase. The HIR pool fell back when it encountered `SIMPLE_WORKTREE_STORAGE_ROOT`. These durations describe distinct application builds.

The M20 linker arguments and inputs were captured from the live process. Replaying them with the recovered compiler-generated entry object reproduced the normal SHA-256. For M00, replacing the application objects with the same compiler’s M00 object also reproduced its normal SHA-256. In both comparisons only the ELF linker executable changed. Each pair passed the native program oracle, including the M20 wrong-argument case.

| Fixture and engine | File bytes | Undefined dynamic names | Names referenced by a dynamic relocation | ELF needed libraries |
|---|---:|---:|---:|---|
| M00 mold 2.30.0 | 49,504 | 334 | 39 | libc, ELF loader, libm |
| M00 LLD 18.1.3 | 23,080 | 44 | 43 | libc, ELF loader |
| M20 mold 2.30.0 | 91,088 | 334 | 57 | libc, ELF loader, libm |
| M20 LLD 18.1.3 | 63,488 | 62 | 61 | libc, ELF loader |

Both the normal current mold M00 and historical LLD M00 have 4,640 bytes in .text and zero defined dynamic exports. Against the historical file, the normal current mold result has 10,344 more bytes in .symtab, 6,960 in .dynsym, 4,629 in .strtab and 3,326 in .dynstr. Standalone stripped copies of the current and historical files measured 27,536 and 16,096 bytes and both exited 0. The existing POSIX linker selector accepts `SIMPLE_LINKER=lld` when LLD is available. The matched numbers above come from direct final-link replay.

The normal M00 and M20 mold SHA-256 values are `e0226e5e482a02af7c37a5c8fbef6477eaa1e67d258278f8667247bc41dcaf48` and `6611abb0295663fd3ef166fe887184d9782e8d0be0734da181ef51014bd23885`. The corresponding LLD outputs are `030c8fbe5a0c8923a35d3f55df5bf221baca5b6563888339b983a50e7da18b74` and `b05b57f29b484606322ee1de00e120b4081fef112d2de432cfd1cb2d17d6a557`.

### Compiler image size and the cost of a full-file SHA-256 (2026-12-06)

The rejected Stage2 ELF from run 47627857821 occupies 187,061,432 bytes. The historical Linux P1 from run 47112955590 occupies 66,650,728 bytes (SHA-256 `765d694965b856596ce25116f7609f4fa373f72aec81d6690592d984b4af143b`). These are different compiler generations. Static inspection attributes most of the 120,410,704-byte difference to read-only data and machine code.

| ELF section group, file bytes | Stage2 | Historical P1 |
|---|---:|---:|
| .rodata | 62,616,501 | 2,471,003 |
| .text | 81,591,968 | 43,267,792 |
| .symtab and .strtab | 28,191,822 | 14,196,028 |
| .eh_frame and .eh_frame_hdr | 9,581,740 | 2,312,028 |
| .debug sections | 3,237,155 | 3,541,497 |

The Stage2 ELF retained all-target LLVM initialization wrappers and Inkwell’s `Target::initialize_all`. Its .rodata contains a 4,193,592-byte AMDGPU operand matcher, 3,665,400 bytes of AMDGPU register-class storage, a 2,849,333-byte RISC-V instruction-selection table, and 1,950,672 bytes of Hexagon transition information. P1’s defined symbols lack these all-target initialization wrappers. These symbol sizes identify concrete retained tables without assigning every byte of the size difference to LLVM.

| Static construction | Stage2 file bytes | Stage2 SHA-256 ms | P1 file bytes | P1 SHA-256 ms |
|---|---:|---:|---:|---:|
| Original | 187,061,432 | 652.32 | 66,650,728 | 226.24 |
| GNU strip --strip-debug | 183,630,000 | — | 63,060,712 | — |
| GNU strip --strip-all | 155,631,448 | 521.12 | 48,912,120 | 167.55 |

Hash times are medians of five alternating warm tmpfs measurements under WSL Linux x86-64 using `/usr/bin/sha256sum`. Each observation includes process launch, reading the entire file and computing its digest. One Stage2 pass exceeded the 500 ms application-build target on this host even after stripping. The timings describe this hash tool and host. They do not isolate time spent inside the compiler's hash implementation.

The stripped constructions were separate read-only diagnostic files. Their entry addresses, program-header layouts, and all allocated section addresses, sizes and contents matched their respective originals. This includes loaded code, unwind data and dynamic-symbol information. Full stripping removed the static symbol and debug information used by offline diagnostics and changed the executable digest. The constructions were inspected without execution.

At `676eb35f`, the Stage2 bootstrap native-build invocation omits `--strip`. The focused native-build parser defaults stripping to false and accepts the explicit option. The Rust seed's Cargo bootstrap size profile is a separate build path. The Linux Rust compiler dependency configuration preserves the complete static LLVM target set. The Simple `backends_host_only` overlay restricts the Simple static backend registry. The LLVM 23.1 provider setup accepts a separate `--targets` list, including an X86-only construction. FreeBSD has an explicit RISC-V-only Inkwell dependency configuration. A Linux compiler linked with a reduced target provider would need its own host and cross-target capability tests and size measurement.

### SHA-256 dispatch and LLVM target registration controls (2026-12-06)

The Rust-hosted file hash implementation reads 64 KiB at a time into ring 0.17.14. The existing profile of compiler `ef38c164` placed 685 of 804 program-counter samples in `ring_core_0_17_14__sha256_block_data_order_avx`. The x86-64 host advertised AVX, AVX2, SSSE3 and BMI2, with the SHA-NI CPU flag absent.

A separate streaming harness used the AVX block routine from the verified native-all archive (member SHA-256 `5d285f29fd38bda729ee9cf9edafa34ed3724717bd7e1d26a231830cd0a020cb`). Thirteen independent digest controls covered empty input, SHA-256 padding boundaries, and the 64 KiB read boundary. Against the same read-only 187,061,432-byte Stage2 ELF on tmpfs, every provider produced the expected `ef38c164` digest. Six alternating warm process measurements gave medians of 726.25 ms for the ring AVX harness, 669.55 ms for installed OpenSSL 3.0.13 and 652.48 ms for GNU coreutils 9.4. The harness isolates the selected compression implementation and streaming pattern. These observations give no evidence of missed SHA-NI dispatch on this machine.

Two Linux ELF components linked the exact frozen `libsimple_native_all.a` (SHA-256 `0a563b13ee1318f3bd37c1797a95e0428d524cae5a57a9088208aeda3b61594d`). The same fixture creates an LLVM module returning 37 and asks the target machine to emit an object. Both builds used the installed LLVM 18 C declarations, identical stripped LLD options, and the LLVM implementations from the frozen archive. The only fixture change selected native registration or full registration for targets, parsers, printers and disassemblers. Their dynamic library sets matched, with no dynamic LLVM dependency.

| Registration in standalone component | File bytes | .text bytes | .rodata bytes | x86-64 emission | AArch64 emission |
|---|---:|---:|---:|---|---|
| Native | 42,215,904 | 22,509,200 | 15,061,696 | 784-byte object, linked program exited 37 | Target unavailable, no output |
| All | 112,641,624 | 43,996,048 | 59,617,984 | Same 784-byte object and exit 37 | 824-byte AArch64 ELF object |

Both x86-64 objects had SHA-256 `3ad4a1db018a5df7272ef51fd7365eb5b0b59570bdb77a97bc7015b3cbc12dac`. The 70,425,720-byte difference measures these two provider components. Whole-compiler size and compiler-reported target capability remain unmeasured for a native-only Linux compiler.

**Proposed integration with the existing build owners.** The Simple `backends_host_only` registry overlay selects Simple backend families. The Rust driver and native-all package each forward their existing `llvm` feature to the compiler crate. At `676eb35f` the bootstrap owner selects `--features llvm` and records that feature selection in the seed recipe. A Linux native-only option needs a consistent selection before either Rust package builds.

1. Preserve the current full target set and cross-target behavior as the default. Give the optional native configuration a distinct feature selection in both the driver and native-all manifests, with an explicit rule for conflicting Cargo feature requests. Use the same provider capability in the Simple registry and the Rust target selector.
2. Check the normalized requested target and host ABI before AOT module creation, object emission, JIT target setup and GPU paths. The two `initialize_all` roots in `backend_core.rs`, the separate GPU registration, and JIT’s per-architecture registration all need to honor the selected capability. Native LLVM registration alone is insufficient to enforce a full target-triple or ABI restriction.
3. Bind the selected target set and pinned LLVM 23 provider identity into the existing bootstrap fingerprint and runtime-capsule lineage. Distinguish the two products throughout archive selection and caching. Verify a host executable from each product, a foreign object from the full product, and an early unsupported-target diagnostic with no output from the native-only product.
4. Measure each resulting compiler image and its application-build behavior. The retained static archive sufficed for the component comparison. This host exposed LLVM 18 development tools, so there is no integrated LLVM 23 Rust build or bootstrap qualification for the proposed option here.
