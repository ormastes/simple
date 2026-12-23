# simple-core smoke with Stage 2 S2C, 2026-12-24

Lane vpclean-l2, linux_aarch64. One run, for `pure_hosted_tui_missing_runtime_abi_2026-12-13`.

| Item | Value |
|---|---|
| Tree | release `4a137f932b7a3238fb0d1ca905d0d421d664d9fb`, clean before and after |
| Compiler | Stage 2, sha256 `e5941fe64de1041f7e8070d40f3bbbfde77055a9f533905aca379902f0840e6b`, source `52511d7e419` |
| Command | `SIMPLE_LIB=src SIMPLE_BINARY=<stage2> SIMPLE_CORE_BACKEND=llvm BUILD_DIR=build/l2e/smoke SIMPLE_CORE_BUILD_DIR=build/l2e/core sh scripts/check/check-simple-core-runtime-smoke.shs` |
| Limits | 7200 s, 30 GB, no swap |
| Time | 03:52:16 to 04:10:43; exit 1; memory peak 1.7 GB; no OOM kill |
| Tools | LLVM 23 through `scripts/setup/llvm-toolchain-env.shs`; ripgrep 14.1.1 from the Claude Code binary, because no rg is installed |

No sharding, file-worker or phased variable was set. The script passes `--threads 1` for the archive
parts itself. A first launch ended after one second, before the script, because my wrapper called
`/usr/bin/time`, which is not installed.

**Result**

- Archive: 70 of 70 parts compiled. `libsimple_runtime.a` has sha256
  `63ae223b65a06e814b09d932c118156b445718caad5218d5a68e1eec91c9003b`. It passed the checks for required
  symbols and for the archive index; `rt_mutex_new`, `rt_stdin_read_line` and `rt_strlen` are defined.
- Hello build: failed. `error: native-build failed to remove clean cache scope build/native_cache/s97cab9009ddc8dcfd8ca38ce8851e717`
  (log sha256 `bfd504d6e1d23b8450b496244c6f63dafe56582692922d00ef4eb7e237976d41`).
- The TUI programs were not reached. There is no verdict on them.

**The fault is another one.** Small builds of `hello_native.spl` with the same compiler and archive, each with
its own log, on `72a4ce60b78a33524b356d421918228da0b6040b`:

| Log | Build | Its cache scope directory | Result | Log sha256 |
|---|---|---|---|---|
| `build_1_clean_absent.log` | `--clean` | absent | exit 1, same error | `18283d741c91c0c8feadfb2389f16f9a7986803d272c05e1f1663ed551e6f73f` |
| `build_2_noclean.log` | no `--clean` | another one | exit 0, prints Hello World | `f5f21870b817666a97a44c6e9a1fd31b60fa1b7ef43c1b2a9b08e58b16c2dc49` |
| `build_3_clean_absent_again.log` | `--clean` | absent | exit 1, same error | `f73b3c0805771ca98acd2867f42976ebd5ca5c66b5ec05cb7c9c770ce97e880d` |
| `build_4_clean_present.log` | `--clean` | absent (see below) | exit 1, same error | `61f75c115a087b63415ee0babc7b68770ec4bd388c70110000d31e1166d0fce0` |
| `build_5_clean_present_right_scope.log` | `--clean` | made by hand, with a stale file | exit 0, prints Hello World; the stale file is gone | `32d1942ca12475cf6a52de60560ba679b780aa8a53d192680464c01d0fd57f8c` |
| `build_6_noclean.log` | no `--clean` | another one | exit 0, prints Hello World | `1ade18d40ef6bb7ad4506392c16b3de85600b808f065ef2901f689415e7bb916` |

Build 4 was meant to have the directory present, but I had made the one of an earlier commit; the scope name
changes with the tree. Build 5 is the correct form. The first series, on `4a137f932b7`, wrote all builds
to one `probe.log`, so only its last build is backed; this series replaces it.

The logs, the scripts (`hello3.sh`, `hello4.sh`) and the summary `builds.txt` are on the host `linux_aarch64` in
`~/.cache/vpclean-20261223/l2e/`; the smoke logs are there too (`run.log`, `hello_build.log`). They are not in git.

The runtimes disagree about an absent root. `rt_dir_remove_all` in `src/runtime/runtime_legacy_core.c:956` reports
it as removed; `rt_dir_remove_all_cpath` in `src/runtime/platform/unix_common.h:193` returns false. The Stage 2
used here returns false.

Filed as `native_build_clean_fails_when_cache_scope_absent_2026-12-24`. The fault was known in a comment of the
smoke script and in `simpleos_userland_lint_test_runner_xc_gaps_2026-11-15.md`, but had no row.
