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

**The fault is another one.** Small builds of `hello_native.spl` with the same compiler and archive:

| Build | Cache scope directory | Result |
|---|---|---|
| `--clean` | absent | exit 1, same error (twice) |
| no `--clean` | absent | exit 0, prints Hello World |
| `--clean` | made by hand | exit 0, prints Hello World |

Filed as `native_build_clean_fails_when_cache_scope_absent_2026-12-24`. The fault was known in a comment of the
smoke script and in `simpleos_userland_lint_test_runner_xc_gaps_2026-11-15.md`, but had no row.
