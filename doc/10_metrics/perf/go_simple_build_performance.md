# Go and Simple build performance

## Original no-op build baseline

These provisional Linux results use the same no-op program behavior for Simple and Go. The warm median covers three runs per language. The empty-cache result covers one run per language.

| Cache state | Simple | Go 1.27.4 | Simple / Go |
|---|---:|---:|---:|
| Everything warm, including the project | 3.919 s | 0.335 s | 11.7× |
| Empty build caches | 76.640 s | 6.005 s | 12.8× |

The empty-cache Simple build initialized the checkout’s SCV inventory and built its native runtime. The worker compiled one Simple module. Go started with an empty `GOCACHE`. That run measured total elapsed time. The Go dependency action counts in the separate Hello World experiment below describe that experiment’s own warm-up program.

## Hello World with warm toolchain dependencies

Each language first built a seed program that prints a different message. This populated Go’s standard-library dependency cache and Simple’s SCV inventory and native runtime object cache. Both seed and measured Go programs import `fmt`. The measured Simple program uses `print` and the same native runtime bundle as its seed. All Simple source fixtures were present before the seed build.

Each measured Hello World target used a fresh source path and had no prior executable or project artifact. Each timed repeat used the exact same source path and existing output. The Simple fixtures were untracked files inside the selected source root. The Go fixtures were outside the Simple checkout. Every produced executable was run outside its build timer and checked for `Hello, world!` followed by a newline.

| Hello World cache state | Simple median | Go median | Simple / Go |
|---|---:|---:|---:|
| **Dependencies warm, Hello World cold** | **17.841 s** | **0.567 s** | **31.5×** |
| Same Hello World target and executable warm | 7.597 s | 0.366 s | 20.8× |

Three new targets per language ran in alternating order. Simple cold-target samples were **17.592, 17.841, and 17.896 s**. Go samples were **0.56694, 0.56727, and 0.56709 s**.

| What happened in the cold Hello World build | Simple | Go |
|---|---|---|
| Project compilation | One module rebuilt per run | One project compiler action per run |
| Dependency reuse | The same 54 cached runtime objects retained their sizes and modification times | Zero dependency compiler actions per run |
| Linking | One link per run, median **0.297 s** in the worker log | One link per run, phase duration untimed |
| Full logged worker interval | Median **2.759 s**, including linking | Untimed |
| Outside the logged worker interval | Median **15.082 s**, calculated per run | Untimed |

The Go seed had 58 dependency compiler actions. On the warm repeats, Go invoked neither compiler nor linker, and Simple restored the exact previously built executable on all three runs. Each Simple warm repeat logged three SCV inventory decodes. The old **3.919 s** result was a different, tracked no-op fixture. These two sets do not isolate the cost of tracking status.

## Recheck with tracked Simple fixtures

The recheck used the same pinned compiler and build flags in a fresh scratch checkout. A private local commit tracked only the four Simple fixtures before warming the dependencies. Every timed cold target had a new source path and output. All outputs matched.

The default 24 GiB memory guard refused the first attempt. A 16 GiB reserve allowed dependency warm-up, then available memory dropped below that threshold before the first timed target. Once memory recovered, the measured pass reused the verified warm caches with the default reserve.

| Tracked-fixture case | Simple median | Go median | Simple / Go |
|---|---:|---:|---:|
| Dependencies warm, Hello World cold | **14.430 s** | **0.517 s** | 27.9× |
| Same Hello World target and executable warm | **4.384 s** | **0.366 s** | 12.0× |

| Round | Simple, cold target | Go, cold target | Simple, repeat | Go, repeat |
|---|---:|---:|---:|---:|
| 1 | 14.9319028 | 0.5164817 | 4.2325372 | 0.3662616 |
| 2 | 14.4296317 | 0.5168889 | 4.9363592 | 0.3661031 |
| 3 | 14.4272894 | 0.5674273 | 4.3840606 | 0.3663361 |

Cold Simple builds each rebuilt one module and retained the same 54 runtime objects. Each resulting Simple executable was byte-identical to its untracked counterpart. The median logged worker interval was 2.733 s, including a median 0.282 s link. The median outside the worker interval was 11.697 s. Go logged one project compile and one link per run, with zero dependency compiles.

Per-run SCV inventory decodes on Simple’s warm repeats were 1, 1, 1. Tracking status was tested in a fresh checkout, so the two run sets also include between-run variation.

## Startup baseline

On the original no-op binaries, median Linux process spawn-and-exit time was **1.216 ms** for Simple and **4.044 ms** for Go. The C and Rust controls measured **1.151 ms** and **1.510 ms** respectively. This measured startup of emitted executables.

## What warm Simple still does

The separate **4.73 s** traced no-op build spent **2.25 s** on source admission, **0.89 s** on receipt preparation, and **2.3 ms** restoring the executable. Git status and alias listing took **1.06 s** within admission. Inventory hashing and decoding took **0.68 s** within admission. The compiler worker was skipped. About **1.59 s** fell outside the three top-level timers. Go’s original baseline recorded total time only.

## When SCV refreshes and freezes source

The first ordinary build without an inventory initializes it from the relevant checkout roots. On later builds, SCV checks for changes in the roots it needs. It can detect unstaged edits and new, unignored files without `git add` or `git commit`. An unchanged source snapshot can be reused after validation. Changed inputs can produce a new snapshot. The compiler coordinator hands an admitted snapshot to its workers so a single build uses a consistent source view.

Go uses the selected source files and dependency build identities to key package build actions. `go build` reads the working tree directly. A pinned checkout supplies a fixed source view when one is required.

[Simple source authority at the benchmark revision](https://github.com/ormastes/simple/blob/21e97c6330dab128fcd8e3716746bdba186857f1/src/app/compiler_entrypoint/source_authority.spl) · [Go build-action inputs](https://go.dev/src/cmd/go/internal/work/exec.go)

## Environment and scope

- WSL Linux x86-64. The timed workspace and caches were in RAM-backed `/dev/shm`. Windows reports a GenMachine NVMe SSD for the host drive.
- Simple was the checksum-verified, provisional rung 1 seed-native compiler from release revision `21e97c6330dab128fcd8e3716746bdba186857f1`, SHA-256 `7ac04df8c68871b413b06e8729a3f5bd395539997b53aa789efbdc58da5be7a9`. It used Cranelift, the `core-c-bootstrap` runtime bundle, and two requested threads. Go used `GOMAXPROCS=2`, with cgo and module mode disabled for the new case.
- The Hello World build command used the default `prod` profile and optimization level 3. The compiler driving it was a separate artifact. Its rung 1 receipt describes it as `seed-native` with `admission: none`.
- The published RC.72 compiler asset targets Windows x86-64. The Linux benchmark uses the Actions artifact described above. The two compiler distributions need separate measurements.
- New Hello World timings include Go’s `-x` action logging and Simple’s native build logging. They cover one tiny program and its dependency setup. Broader startup, runtime, and JIT parity require separate measurements.

[Bootstrap run](https://github.com/ormastes/simple/actions/runs/46519460628) · [Default native build profile at the pinned revision](https://github.com/ormastes/simple/blob/21e97c6330dab128fcd8e3716746bdba186857f1/src/app/cli/bootstrap_focused_native_build_args.spl) · [Published RC.72 assets](https://github.com/ormastes/simple/releases/tag/rc-1.0.0-rc.72)

## Raw build samples

Elapsed time in seconds, measured with `CLOCK_MONOTONIC_RAW`.

| No-op round | Simple | Go |
|---|---:|---:|
| 0 | 76.639699 | 6.004921 |
| 1 | 4.193134 | 0.335995 |
| 2 | 3.904880 | 0.335096 |
| 3 | 3.919327 | 0.331629 |

Round 0 started with empty build caches. In Go round 1 the separate wall-clock field
recorded 14.798440 s during a clock interruption. The warm median is the same to three decimal places
under either clock.

| Hello World round | Simple, cold target | Go, cold target | Simple, repeat | Go, repeat |
|---|---:|---:|---:|---:|
| 1 | 17.5922881 | 0.5669379 | 7.5965545 | 0.3659654 |
| 2 | 17.8407868 | 0.5672745 | 7.7977709 | 0.3660181 |
| 3 | 17.8961535 | 0.5670869 | 7.2449840 | 0.3660171 |

## Reproducing the Hello World case

Use a fresh benchmark checkout and create all target paths before warming Simple’s source inventory.
Keep one build cache per language. Build a seed with a different message using the same toolchain
dependencies, then build a fresh Hello World target. Keep the target output and repeat it for the warm case.
Run each executable outside the build timer and check its output.

The Simple fixtures call `print("Hello, world!")` from `main` and return zero. They live in
`test/03_system/app/compiler/feature/fixtures`, and the command uses that directory as `--source`.
Use `--entry-closure --mode one-binary --backend cranelift --runtime-bundle core-c-bootstrap --threads 2`
and keep `--cache-dir` and `SIMPLE_RT_OBJ_CACHE_DIR` fixed across runs. The Go fixtures call
`fmt.Println("Hello, world!")` from `main`. Use `go build -x -o OUTPUT SOURCE` with the same
`GOCACHE` across runs. The action logs show whether Go invokes a compiler for any dependency.
